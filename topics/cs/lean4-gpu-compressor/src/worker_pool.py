"""Persistent multi-worker Lean 4.36.0 snapshot verification pool (zero Mathlib reload)."""

from __future__ import annotations

import json
import os
import queue
import statistics
import subprocess
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Tuple


@dataclass
class VerifyResult:
    req_id: str
    decl: str
    ok: bool
    signature_ok: bool
    axioms_ok: bool
    single_cmd: bool
    axioms: List[str]
    heartbeats: int
    elapsed_ms: int
    wall_ms: float
    errors: List[str]
    warnings: List[str]
    raw: Dict[str, Any] = field(default_factory=dict)


def _resolve_lake_env(workdir: str) -> Dict[str, str]:
    """Capture the exact `lake env` environment once so workers spawn directly without 840MB `lake` wrappers."""
    env = os.environ.copy()
    elan_bin = os.path.expanduser("~/.elan/bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    out = subprocess.check_output(["lake", "env", "env"], cwd=workdir, env=env, text=True)
    resolved = env.copy()
    for line in out.splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            if k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LD_LIBRARY_PATH", "PATH", "DYLD_LIBRARY_PATH"):
                resolved[k] = v
    return resolved


class _SingleWorker:
    """One persistent `lean_proof_worker` subprocess (spawned directly with resolved `LEAN_PATH`)."""

    def __init__(
        self,
        workdir: str,
        worker_bin: str,
        file_path: str,
        module_name: str,
        lake_env: Dict[str, str],
        extract_subgoals: bool = False,
    ):
        self.workdir = workdir
        self.worker_bin = worker_bin
        self.file_path = file_path
        self.module_name = module_name
        self.lake_env = lake_env
        self.extract_subgoals = extract_subgoals
        self._lock = threading.Lock()
        self.proc: Optional[subprocess.Popen] = None
        self.ready_info: Dict[str, Any] = {}
        self._start()

    def _start(self) -> None:
        cmd = [
            self.worker_bin,
            "--file", self.file_path,
            "--module", self.module_name,
        ]
        if self.extract_subgoals:
            cmd.append("--extract-subgoals")
        self.proc = subprocess.Popen(
            cmd,
            cwd=self.workdir,
            env=self.lake_env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
            start_new_session=True,
        )
        ready_line = self.proc.stdout.readline()
        if not ready_line:
            err = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"Worker failed to start for {self.module_name}: {err}")
        self.ready_info = json.loads(ready_line)
        if self.ready_info.get("event") != "ready":
            raise RuntimeError(f"Unexpected startup payload: {self.ready_info}")

    def _restart(self) -> None:
        self.close()
        self._start()

    def request(self, payload: Dict[str, Any], timeout: float = 25.0) -> Dict[str, Any]:
        with self._lock:
            if self.proc is None or self.proc.poll() is not None:
                self._restart()
            t0 = time.perf_counter()
            try:
                assert self.proc is not None and self.proc.stdin is not None and self.proc.stdout is not None
                self.proc.stdin.write(json.dumps(payload) + "\n")
                self.proc.stdin.flush()

                # Read with timeout using a helper thread so hangs cannot block the pool
                res_box: List[Optional[str]] = [None]
                def _reader() -> None:
                    try:
                        res_box[0] = self.proc.stdout.readline()
                    except Exception:
                        res_box[0] = None

                rt = threading.Thread(target=_reader, daemon=True)
                rt.start()
                rt.join(timeout=timeout)
                if rt.is_alive() or not res_box[0]:
                    # Hung or crashed worker -> kill and respawn cleanly
                    self._restart()
                    return {
                        "id": payload.get("id", ""),
                        "decl": payload.get("decl", ""),
                        "ok": False,
                        "signature_ok": False,
                        "axioms_ok": False,
                        "single_cmd": False,
                        "axioms": [],
                        "heartbeats": 0,
                        "elapsed_ms": int((time.perf_counter() - t0) * 1000),
                        "errors": [f"Verification timed out after {timeout:.1f}s (worker respawned)"],
                        "warnings": [],
                        "wall_ms": (time.perf_counter() - t0) * 1000.0,
                    }
                resp = json.loads(res_box[0])
                resp["wall_ms"] = (time.perf_counter() - t0) * 1000.0
                return resp
            except Exception as e:
                self._restart()
                return {
                    "id": payload.get("id", ""),
                    "decl": payload.get("decl", ""),
                    "ok": False,
                    "signature_ok": False,
                    "axioms_ok": False,
                    "single_cmd": False,
                    "axioms": [],
                    "heartbeats": 0,
                    "elapsed_ms": int((time.perf_counter() - t0) * 1000),
                    "errors": [f"Worker IPC error: {e}"],
                    "warnings": [],
                    "wall_ms": (time.perf_counter() - t0) * 1000.0,
                }

    def close(self) -> None:
        if self.proc is not None:
            try:
                if self.proc.poll() is None and self.proc.stdin is not None:
                    self.proc.stdin.write(json.dumps({"op": "quit"}) + "\n")
                    self.proc.stdin.flush()
                    self.proc.wait(timeout=2)
            except Exception:
                pass
            try:
                if self.proc.poll() is None:
                    import signal
                    os.killpg(os.getpgid(self.proc.pid), signal.SIGKILL)
                    self.proc.wait(timeout=2)
            except Exception:
                try:
                    self.proc.kill()
                except Exception:
                    pass
            self.proc = None


class MultiFileVerifierPool:
    """
    Pool of persistent Lean 4.36.0 snapshot workers across multiple Lean files.
    Workers stay resident in RAM with all Mathlib/Paper imports loaded once.
    """

    def __init__(
        self,
        workdir: str,
        worker_bin: str,
        file_specs: List[Tuple[str, str, int]],  # [(rel_path, module_name, n_workers), ...]
        extract_subgoals_first: bool = True,
    ):
        self.workdir = workdir
        self.worker_bin = worker_bin
        self.file_specs = file_specs
        self.queues: Dict[str, queue.Queue[_SingleWorker]] = {}
        self.all_workers: List[_SingleWorker] = []
        self.decl_to_file: Dict[str, str] = {}
        self.declarations: Dict[str, Dict[str, Any]] = {}
        self.file_startup: Dict[str, Dict[str, Any]] = {}

        # Telemetry
        self._stats_lock = threading.Lock()
        self.total_verifications = 0
        self.total_passed = 0
        self.total_verify_wall_sec = 0.0
        self.total_worker_cpu_ms = 0.0

        t0 = time.perf_counter()
        self.lake_env = _resolve_lake_env(workdir)
        # Spawn workers in parallel for fast startup
        spawn_tasks = []
        for fpath, mod, nw in file_specs:
            self.queues[fpath] = queue.Queue()
            for idx in range(nw):
                spawn_tasks.append((fpath, mod, extract_subgoals_first and idx == 0))

        with ThreadPoolExecutor(max_workers=min(len(spawn_tasks), 12)) as ex:
            futs = {
                ex.submit(_SingleWorker, workdir, worker_bin, fpath, mod, self.lake_env, sg): (fpath, mod, sg)
                for fpath, mod, sg in spawn_tasks
            }
            for fut in as_completed(futs):
                fpath, mod, sg = futs[fut]
                w = fut.result()
                self.all_workers.append(w)
                self.queues[fpath].put(w)
                if sg or fpath not in self.file_startup:
                    self.file_startup[fpath] = w.ready_info

        # Build collision-free declaration map across all files.
        # If `user_name` is unique across the paper, its key is `user_name`;
        # if two files share a `private` `user_name`, disambiguate with `<fpath>::<user_name>`.
        uname_counts: Dict[str, int] = {}
        for fpath, _, _ in file_specs:
            for d in self.file_startup.get(fpath, {}).get("declarations", []):
                uname = d["user_name"]
                uname_counts[uname] = uname_counts.get(uname, 0) + 1

        self.decl_to_worker_name: Dict[str, str] = {}
        for fpath, mod, _ in file_specs:
            for d in self.file_startup.get(fpath, {}).get("declarations", []):
                uname = d["user_name"]
                dkey = uname if uname_counts[uname] == 1 else f"{fpath}::{uname}"
                d["decl_key"] = dkey
                d_copy = dict(d)
                d_copy["file_path"] = fpath
                d_copy["module_name"] = mod
                self.decl_to_file[dkey] = fpath
                self.decl_to_worker_name[dkey] = uname
                self.declarations[dkey] = d_copy

        self.startup_sec = time.perf_counter() - t0

    def export_lemmas(self, fpath: str, out_path: str) -> int:
        q = self.queues[fpath]
        w = q.get()
        try:
            resp = w.request({"op": "export_lemmas", "out": out_path}, timeout=60.0)
            return int(resp.get("count", 0))
        finally:
            q.put(w)

    def _resolve_decl_target(self, decl: str) -> Tuple[str, str]:
        if decl in self.decl_to_file:
            return self.decl_to_file[decl], self.decl_to_worker_name[decl]
        if "::" in decl:
            fp, raw_u = decl.split("::", 1)
            return fp, raw_u
        raise KeyError(f"Unknown declaration key: {decl}")

    def verify_one(self, decl: str, code: str, req_id: str = "", timeout: float = 20.0) -> VerifyResult:
        fpath, worker_decl = self._resolve_decl_target(decl)
        q = self.queues[fpath]
        w = q.get()
        try:
            resp = w.request(
                {"op": "verify", "id": req_id, "decl": worker_decl, "code": code},
                timeout=timeout,
            )
        finally:
            q.put(w)
        vr = VerifyResult(
            req_id=str(resp.get("id", req_id)),
            decl=decl,
            ok=bool(resp.get("ok", False)),
            signature_ok=bool(resp.get("signature_ok", False)),
            axioms_ok=bool(resp.get("axioms_ok", False)),
            single_cmd=bool(resp.get("single_cmd", False)),
            axioms=list(resp.get("axioms", [])),
            heartbeats=int(resp.get("heartbeats", 0)),
            elapsed_ms=int(resp.get("elapsed_ms", 0)),
            wall_ms=float(resp.get("wall_ms", 0.0)),
            errors=list(resp.get("errors", [])),
            warnings=list(resp.get("warnings", [])),
            raw=resp,
        )
        with self._stats_lock:
            self.total_verifications += 1
            if vr.ok:
                self.total_passed += 1
            self.total_worker_cpu_ms += vr.wall_ms
        return vr

    def verify_batch(
        self,
        items: List[Tuple[str, str, str]],  # [(req_id, decl, code), ...]
        timeout: float = 20.0,
    ) -> List[VerifyResult]:
        """Verify a batch of candidates concurrently across all persistent workers."""
        if not items:
            return []
        t0 = time.perf_counter()
        results: List[Optional[VerifyResult]] = [None] * len(items)
        max_threads = max(1, len(self.all_workers))
        with ThreadPoolExecutor(max_workers=max_threads) as ex:
            fut_map = {
                ex.submit(self.verify_one, decl, code, req_id, timeout): idx
                for idx, (req_id, decl, code) in enumerate(items)
            }
            for fut in as_completed(fut_map):
                idx = fut_map[fut]
                results[idx] = fut.result()
        dt = time.perf_counter() - t0
        with self._stats_lock:
            self.total_verify_wall_sec += dt
        return [r for r in results if r is not None]

    def measure_median_heartbeats(self, decl: str, code: str, repeats: int = 3, timeout: float = 25.0) -> Tuple[VerifyResult, int, int]:
        """Run `repeats` verifications and return `(last_valid_result, median_hb, median_ms)`."""
        hbs: List[int] = []
        mss: List[int] = []
        last_vr: Optional[VerifyResult] = None
        for r in range(repeats):
            vr = self.verify_one(decl, code, req_id=f"med_{r}", timeout=timeout)
            last_vr = vr
            if not vr.ok:
                return vr, vr.heartbeats, vr.elapsed_ms
            hbs.append(vr.heartbeats)
            mss.append(vr.elapsed_ms)
        assert last_vr is not None
        med_hb = int(statistics.median(hbs))
        med_ms = int(statistics.median(mss))
        return last_vr, med_hb, med_ms

    def measure_median_batch(
        self,
        items: List[Tuple[str, str]],  # [(decl, code), ...]
        repeats: int = 3,
        timeout: float = 30.0,
    ) -> Dict[str, Tuple[VerifyResult, int, int]]:
        """Measure median-of-`repeats` heartbeats concurrently across all workers."""
        if not items:
            return {}
        out: Dict[str, Tuple[VerifyResult, int, int]] = {}
        max_threads = max(1, len(self.all_workers))
        with ThreadPoolExecutor(max_workers=max_threads) as ex:
            futs = {
                ex.submit(self.measure_median_heartbeats, decl, code, repeats, timeout): decl
                for decl, code in items
            }
            for fut in as_completed(futs):
                decl = futs[fut]
                out[decl] = fut.result()
        return out

    def stats(self) -> Dict[str, Any]:
        with self._stats_lock:
            wall = max(self.total_verify_wall_sec, 1e-6)
            return {
                "num_workers": len(self.all_workers),
                "startup_sec": round(self.startup_sec, 2),
                "total_verifications": self.total_verifications,
                "total_passed": self.total_passed,
                "batch_wall_sec": round(self.total_verify_wall_sec, 3),
                "effective_verifications_per_sec": round(self.total_verifications / wall, 2),
                "avg_single_check_ms": round(
                    self.total_worker_cpu_ms / max(1, self.total_verifications), 2
                ),
            }

    def close(self) -> None:
        for w in self.all_workers:
            w.close()
        self.all_workers.clear()

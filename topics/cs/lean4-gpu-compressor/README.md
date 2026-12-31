---
title: Lean 4 GPU Proof Compression Engine (Colab Pro L4 MVP)
domain: cs
subfield: 形式化驗證與神經定理證明
source: antigravity
source_context: Colab Pro L4 實驗與本機暫存工作區 D:\Antigravity\ColabWork\lean4-compressor
date: 2026-12-31
status: verified-v2
files_uploaded: true
---

# Lean 4 GPU Proof Compression Engine（Colab Pro L4 MVP）

> 在 Colab Pro L4 GPU（22.5 GiB VRAM / 12 vCPU / 52 GiB RAM）上建置「高吞吐 vLLM 批次神經重證 ＋ Lean 4.36.0 原生常駐快照驗證池 ＋ 局部子目標編譯回饋修正 ＋ 雙目標帕累托裁判」四層證明壓縮引擎，並以 `google-deepmind/formal-papers-2026` 論文 `arxiv/2610.35990`（*Quadratic Reciprocity via Vandermonde Matrix*）完成首次端到端實戰驗證。

## 主要成果（已通過獨立端到端 Lean 4.36.0 編譯與公理稽核 — Phase 2 完成）
- **四層累計壓縮成果（全部 37 條定理／引理，27 條非平凡策略證明，0 新增輔助引理）**：
  - 成功壓縮 **22 / 37** 條宣告（**21 / 27** 條非平凡證明，**77.8%**）。
  - 證明體非註解行數：`772 → 529`（**−243 行，−31.48%**，所有行嚴格符合 Mathlib `≤ 100` 字元規範）。
  - 證明體 Lean 詞法 Token：`9,000 → 6,384`（**−2,616 tokens，−29.07%**）；完整宣告 Token：`11,009 → 8,393`（−23.76%）。
  - 編譯 Heartbeats（3 次中位數）：全篇總計 `109.10M → 74.41M`（**−31.80%，減少 34.70M Heartbeats**）；22 條壓縮宣告平均 **−15.96%**、P95 **+8.92%**、最大 **+9.56%**（嚴格遵守 `≤ +10%` 紅線）；全篇 `lake build` 由 14.9s 加速至 **11.3s**（`QuadraticReciprocity` 由 6.8s 降至 **4.1s**）。
- **四層分層貢獻總帳**（詳見 [`COMPRESSION_REPORT.md`](COMPRESSION_REPORT.md) §2–§3）：
  - **Stage 0**（零 GPU 確定性清理，CPU 391.9s）：`−358` tokens（13.7%）、−27 行。
  - **Stage 1–3**（Colab Pro L4 14B 雙模型批次重證 ＋ InfoTree 子目標回饋 ＋ 100 字元排版，140.5 min）：追加 `−334` tokens（12.8%）、−50 行。
  - **Stage 4**（零 GPU Top-6 長定理數學結構重構，Colab CPU-Only 17.2 min）：追加 **`−1,924` tokens（73.5%）**、−166 行、**−35.54M Heartbeats**；6 條長定理單條縮減 38.6%–82.5%（代表作 `sign_antiDiagReflect` 73L/770T → 14L/135T −82.5%；`law_of_quadratic_reciprocity` 34.5M → 8.1M HB −76.5%）。
- **引擎 v2 瘦身升級**（已回寫 `src/` 並通過 9/9 單元測試）：
  - **動態分流**（`metrics.route_declaration`、`--short-line-threshold 20`）：短證明（≤20 行）走 Stage 1＋2；中長證明跳過整條重證，將 L4 預算全數投入 Stage 2 子目標切片與多輪編譯回饋。
  - **即時子目標引理檢索**（`retriever.py` `index_paper_modules` + `query_for_subgoal`）：接入 Stage 2 初始與錯誤回饋 prompt，即時注入相關 Mathlib 4.36.0 與專案本地定理簽名。
  - **前置 100 字元與 Mathlib Linter 閘門**（`metrics.check_mathlib_style` + `wrap_decl_proof_lines`）：於驗證與評分前自動排版並過濾 `longLine`、`unusedSimpArgs` 與非終端 `simp`。
  - **防灌水輔助引理淨計帳**（`metrics.compute_net_accounting`）：強制將任何新增 `private lemma` 完整行數／Token 納入總帳。
- **實證 L4 三模型 A/B/C 基準測試**（詳見 [`COMPRESSION_REPORT.md`](COMPRESSION_REPORT.md) §2）：
  - `Qwen/Qwen2.5-Coder-14B-Instruct-AWQ`（AWQ-Marlin，321.8 tok/s）：50s 內 43/48 較短、2 條通過 kernel 驗證、節省 **88 tokens** → 選為 Pass 1 主力模型。
  - `Qwen/Qwen3-14B-AWQ`（AWQ-Marlin，293.3 tok/s）：50s 內 43/48 較短、1 條通過 kernel 驗證、節省 **15 tokens** → 選為 Pass 2 局部子目標修復模型。
  - `Goedel-LM/Goedel-Prover-V2-8B`（FP8，492.8 tok/s）：Lean 4.9 競賽語法幻覺嚴重，僅 11/48 較短、**0 條通過 kernel 驗證、0 tokens 節省** → 依實測淘汰。
- **系統效能與獨立稽核**：
  - 原生 Lean 4.36.0 `module` 系統常駐快照驗證池（`LeanProofWorker.lean`）：12 常駐 workers 透過 Linux CoW 僅佔 ~5.4 GiB RAM，累計完成 **6,339 次** kernel 驗證（GPU 階段平均 6.95 次/秒、批次峰值 **135.3 次/秒**）；L4 累計執行 **140.5 分鐘**（至銷毀共約 2.37 小時，低於 3.0 小時上限）。
  - 獨立驗收（[`scripts/verify_submission.sh`](scripts/verify_submission.sh)）：`all_headers_byte_identical = True`、`lake build`（`warningAsError = true`）PASS、`lake exe axioms --root Papers` PASS（僅 `["propext","Classical.choice","Quot.sound"]`）、`lake exe module-system` PASS、`lake exe runLinter` PASS、`#print axioms` PASS。

## 跨領域實測（零 GPU，2026-12-30）

同一套引擎（只跑 Stage 0 與 Stage 4，沒有用 GPU）套用到另外兩篇不同領域的論文。上游同為 `formal-papers-2026` @ `f9d1bd9`、Lean 4.36.0。表中數字取自各篇的 `results/final_compressed.json`。

| 論文 | 領域 | 壓縮／總宣告 | 證明行數 | 證明 Token | Heartbeats |
|---|---|---|---|---|---|
| [`2610.35990`](results/final_compressed.json)（二次互反律，含 GPU 階段，對照用） | 數論 | 22 / 37 | 772 → 529（−31.48%） | 9,000 → 6,384（−29.07%） | 109.10M → 74.41M（−31.80%） |
| [`2608.16777`](benchmarks/2608.16777/)（*Arrow Operations in Categories of Lattice-valued Relations*） | 範疇論 | 23 / 157 | 945 → 729（−22.86%） | 10,743 → 7,084（−34.06%） | 53.91M → 47.17M（−12.50%） |
| [`2608.21912`](benchmarks/2608.21912/)（*The Parameterized Periodicity Lemma*） | 字串演算法 | 24 / 99 | 1,875 → 1,282（−31.63%） | 21,280 → 16,329（−23.27%） | 112.89M → 89.72M（−20.53%） |
| **三篇合計** | | **69 / 293** | **3,592 → 2,540（−29.29%）** | **41,023 → 29,797（−27.37%）** | **275.90M → 211.30M（−23.42%）** |
| [`2604.14157`](benchmarks/2604.14157/)（Berinde 弱壓縮映射） | 度量空間 | 未完成 | 只做完 Stage 0 | 不列入合計 | 不列入合計 |

- 兩篇新論文都沒有新增輔助引理，宣告標頭逐位元組相同。
- 節省幾乎都來自 Stage 4 結構重構：`2608.16777` 佔 Token 節省的 96.4%（3,529 / 3,659），`2608.21912` 佔 91.3%（4,520 / 4,951）。

### 獨立重驗（Claude，2026-12-31）

在另一個 Linux 環境，從 Google 上游重新下載原始檔，不使用本專案的 `apply_and_verify.py`，對三篇完成的論文各做一次：

| 檢查 | 結果 |
|---|---|
| 定理敘述與定義 | 去除註解後逐條比對，三篇皆無差異 |
| 編譯出的公開宣告名稱與型別 | 三篇的原版與壓縮版雜湊值皆相同 |
| `lake build`（`warningAsError = true`） | 三篇的原版與壓縮版皆通過 |
| 公理 | 只有 `propext`、`Classical.choice`、`Quot.sound` |
| 合併 patch 套到乾淨上游 | 兩篇新論文套用後與 `compressed/` 逐位元組相同 |
| Heartbeats | `2610.35990` 112.1M → 77.6M；`2608.16777` 79.4M → 73.2M；`2608.21912` 127.7M → 104.6M |

- **Heartbeats 的算法不同**：重驗用 `#count_heartbeats in` 量整個宣告，把敘述、定義與 instance 也算進去，所以分母較大、百分比較小（−30.8%、−7.8%、−18.0%）。省下的絕對量與上表相近。對外引用百分比時請註明算法。
- **重驗範圍**：編譯用只含 Mathlib 的精簡專案，沒有重跑上游的 `lake exe axioms`、`module-system`、`runLinter`。這三項的結果見各篇的 `independent_audit.json`。

## 檔案對照（原工作區 → 本 repo）
原工作區：`D:\Antigravity\ColabWork\lean4-compressor`（未納入 `.lake/`、`upstream_ref/`、原始 `.log` 檔與模型權重）

| 原路徑 | 本 repo | 內容 |
|---|---|---|
| `COMPRESSION_REPORT.md` | [`COMPRESSION_REPORT.md`](COMPRESSION_REPORT.md) | 完整結構化審計報表（KPI、3 模型基準、37 條定理逐條對照、Stage 3 輸出、失敗剖析、衛生證明） |
| `UPSTREAM_MANIFEST.json` | [`UPSTREAM_MANIFEST.json`](UPSTREAM_MANIFEST.json) | 上游倉庫 URL、鎖定 commit SHA、`lean-toolchain`、CC-BY-4.0 / Apache-2.0 授權與署名 |
| `src/LeanProofWorker.lean` | [`src/LeanProofWorker.lean`](src/LeanProofWorker.lean) | Lean 4.36.0 原生常駐快照驗證器與 InfoTree `have`/`suffices` 子目標抽取器 |
| `src/metrics.py`, `worker_pool.py`, `retriever.py` | [`src/`](src/) | Lean 詞法計數器、防作弊靜態檢查、帕累托裁判、直連式多檔驗證池、BM25 Mathlib 引理檢索器 |
| `src/stage0_deterministic.py`, `benchmark_models.py`, `stage1_2_gpu_prover.py`, `stage2_subgoal_feedback.py`, `stage3_style_wrap.py`, `stage4_flagship_refactor.py` | [`src/`](src/) | Stage 0 確定性壓縮、L4 三模型評測、Engine v2 動態分流與檢索增強 Stage 1–2、Stage 3 排版閘門、Stage 4 Top-6 零 GPU 結構重構 |
| `src/apply_and_verify.py`, `generate_report.py` | [`src/`](src/) | Stage 3 獨立套用／編譯／公理稽核引擎與四層審計報表產生器 |
| `scripts/colab_l4_bootstrap.sh`, `verify_submission.sh` | [`scripts/`](scripts/) | Colab Pro L4 一鍵部署腳本（含 4 秒 PaperLib 稀疏預種）與獨立驗收腳本 |
| `tests/test_metrics.py` | [`tests/test_metrics.py`](tests/test_metrics.py) | 詞法分析、宣告切分、防作弊、帕累托裁判、v2 動態分流／風格閘門／引理檢索／輔助引理淨計帳單元測試（12/12 通過） |
| `patches/*.patch`（4 個） | [`patches/`](patches/) | 合併與分檔 unified diff patch（可套用於上游 clean checkout） |
| `compressed/*.lean`（3 個） | [`compressed/`](compressed/) | 壓縮後完整 `.lean` 檔案（完整保留上游原作者版權與 CC-BY-4.0 / Apache-2.0 標頭） |
| `results/*.json`（8 個） | [`results/`](results/) | Stage 0 基線／壓縮結果、Pass 1 與最終結果、3 模型評測數據、Stage 3 獨立稽核證據 |
| —（本 repo 新增） | [`src/stage4_apply.py`](src/stage4_apply.py) | 通用版 Stage 4：讀取各論文的重構候選並逐條驗證 |
| —（本 repo 新增） | [`benchmarks/`](benchmarks/) | 其他論文的實測，每篇一個資料夾（上游資訊、壓縮後 `.lean`、patch、結果與稽核 JSON、該篇的 `stage4_refactor.py`） |

## 怎麼重現

### 1. 僅重跑獨立驗收（適用任意具 Lean 4.36.0 / `elan` 的 Linux 環境或 Colab CPU/L4）
```bash
# 步驟 A：建立乾淨上游稀疏檢出與預編譯快取（約 2–5 分鐘）
WORK_ROOT="$(pwd)" REPO_DIR="/tmp/fp2026" bash scripts/colab_l4_bootstrap.sh

# 步驟 B：重跑單元測試（預期 Ran 12 tests ... OK）
PYTHONPATH=src python3 tests/test_metrics.py

# 步驟 C：從乾淨上游重跑完整 Stage 3 獨立驗證（套用 → 標頭比對 → lake build → axioms → module-system → runLinter → #print axioms）
cd /tmp/fp2026/arxiv/2610.35990 && git checkout -- Papers/arxiv_2610_35990/ && cd -
bash scripts/verify_submission.sh /tmp/fp2026/arxiv/2610.35990 results/final_compressed.json /tmp/independent_audit.json
```
預期結尾輸出：`[Stage 3] ALL INDEPENDENT END-TO-END VERIFICATION CHECKS PASSED!`。

### 2. 重跑完整 Stage 0–3 壓縮流水線（需 Colab Pro L4 GPU，約 2.3 小時）
```bash
# Stage 0（零 GPU 確定性清理）
PYTHONPATH=src python3 -u src/stage0_deterministic.py \
  --paper-dir /content/fp2026/arxiv/2610.35990 \
  --worker-bin /content/compressor/lean_proof_worker \
  --out-baseline results/stage0_baseline.json \
  --out-compressed results/stage0_compressed.json

# Stage 1–2 Pass 1（Qwen2.5-Coder-14B-Instruct-AWQ）與 Pass 2（Qwen3-14B-AWQ 局部子目標編譯回饋）
PYTHONPATH=src python3 -u src/stage1_2_gpu_prover.py \
  --paper-dir /content/fp2026/arxiv/2610.35990 \
  --worker-bin /content/compressor/lean_proof_worker \
  --stage0-json results/stage0_compressed.json \
  --out-json results/pass1_qwen25coder14b.json \
  --model Qwen/Qwen2.5-Coder-14B-Instruct-AWQ --quantization awq_marlin

PYTHONPATH=src python3 -u src/stage2_subgoal_feedback.py \
  --paper-dir /content/fp2026/arxiv/2610.35990 \
  --worker-bin /content/compressor/lean_proof_worker \
  --in-json results/pass1_qwen25coder14b.json \
  --out-json results/final_compressed_prewrap.json \
  --model Qwen/Qwen3-14B-AWQ --quantization awq_marlin

# Stage 3 排版正規化（≤100 字元）＋獨立驗收
PYTHONPATH=src python3 -u src/stage3_style_wrap.py \
  --paper-dir /content/fp2026/arxiv/2610.35990 \
  --worker-bin /content/compressor/lean_proof_worker \
  --in-json results/final_compressed_prewrap.json \
  --out-json results/final_compressed.json
bash scripts/verify_submission.sh /content/fp2026/arxiv/2610.35990 results/final_compressed.json results/independent_audit.json
```

### 3. 重驗 `benchmarks/` 的論文
```bash
# 以 2608.16777 為例；2608.21912 把編號換掉即可
ENGINE="$(pwd)"
git clone --filter=blob:none --sparse https://github.com/google-deepmind/formal-papers-2026 /tmp/fp2026-bench
cd /tmp/fp2026-bench
git sparse-checkout set arxiv/2608.16777
git checkout f9d1bd914e884d4f49573abc7aa3f2ba82fec413
cd arxiv/2608.16777
lake exe cache get
patch -p1 < "$ENGINE/benchmarks/2608.16777/patches/arxiv_2608_16777_compressed.patch"
lake build
```
> 以上是上游套件的標準流程，獨立重驗時沒有逐行執行：重驗確認了 patch 可套用到乾淨上游，編譯則在精簡專案完成。
>
> **不要**直接用 `scripts/verify_submission.sh` 驗這些論文：它的 patch 與 `compressed/` 輸出路徑寫死在專案根目錄，會跟 `2610.35990` 的檔案混在一起。要用原稽核器，請直接呼叫 `src/apply_and_verify.py` 並自行指定 `--patch-dir`、`--compressed-dir`、`--audit-json`。

## 矛盾 / 待驗證
- **`2608.21912` 的基線有兩個版本**：`stage0_baseline.json` 是 1,884 行／21,365 Token，`final_compressed.json` 是 1,875 行／21,280 Token。差別只在 `theorem_tightness_parametric`：舊版切分把敘述裡的 `let … :=` 誤算成證明，`metrics.py` 已修正。上表採用修正後的數字。
- **單條 Heartbeats 會受檔案內順序影響**：重驗時 `paramEquiv_refl`（69 → 93，單位千）與 `antiDiagReflect_apply_of_ne_zero`（133 → 171）看似變慢，但前者根本沒被改過，後者換回原證明後數字不變。這是同檔其他宣告改動後，啟動成本分攤到別條造成的，不是壓縮造成的退步。
- **全檔 Linter 與單宣告驗證器差異**：`LeanProofWorker.lean` 單宣告 elaboration 會在內部攔截語意／型別／公理／警告，但 `linter.style.longLine`（於 EOI 觸發）與部分 `linter.unusedSimpArgs` 僅於全檔 `lake build` 觸發；目前由 Stage 3 `stage3_style_wrap.py` 與完整 `lake build` 嚴格把關，未來可直接在 `LeanProofWorker.lean` 內部補上行寬檢查與 top-level command linter pass 以進一步省去事後回捲。
- **14B 單次重證對超長代數證明的極限**：對於 45–78 行跨區塊重構型證明（如 `legendreSym_congr_detV_pow`、`sign_antiDiagReflect`、`det_vandermondeRoots_sq`、`int_cast_mem_ideal_span_iff_dvd`、`law_of_quadratic_reciprocity`），14B 量化模型只能靠局部子目標回饋收割 1.6%–3.3% 壓縮量，需更高推理能力旗艦模型單點重構（候選清單見 [`COMPRESSION_REPORT.md`](COMPRESSION_REPORT.md) §5）。
- **（已解決）分支尚未合併至 `main` 或推送遠端**：`feat/lean4-gpu-compressor-mvp` 已於 2026-12-30 合併進 `main`。

## 下一步
- [x] Phase 1：完成 Stage 0–3 流水線開發、L4 實戰壓縮、Stage 3 獨立驗證與 L4 Runtime 銷毀確認
- [x] Phase 2：完成零 GPU Stage 4 Top-6 長定理結構重構（全篇 Token −29.07%、Heartbeats −31.80%）與引擎 v2 瘦身升級（9/9 單元測試通過、`verify_submission.sh` 全項 PASS、`colab_list_runtimes == {}`）
- [x] 待使用者審核後決定是否合併進 `main` 或推送遠端（2026-12-30 已合併）
- [x] 跨領域零 GPU 實測：`2608.16777`、`2608.21912` 完成並通過獨立重驗
- [ ] `2604.14157`：補完 Engine v2 GPU 實測、Stage 4 與獨立驗收
- [ ] 以 Engine v2 在下一篇大型 `formal-papers-2026` 論文上進行 L4 單位算力產出實測

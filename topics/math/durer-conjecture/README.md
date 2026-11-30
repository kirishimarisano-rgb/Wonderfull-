---
title: Dürer 猜想（凸多面體邊展開）
domain: math
subfield: 計算幾何
source: antigravity
source_context: Antigravity 專案資料夾 D:\Antigravity\durer-conjecture
date: 2026-11-30
status: raw
files_uploaded: true
---

# Dürer 猜想：循環多胞體與曲線族的展開

> 研究「每個凸多面體都能沿邊剪開、攤平成不重疊的平面展開圖」這個猜想，在特定多面體族上的證明與反例搜尋。

## 主要成果（依原專案自述，尚未驗證）
- **定理 1**：三維循環多胞體的展開定理（用區間算術驗證，並以 2,000 個例子檢驗）
- **定理 2**：ECT 曲線族的展開（1,500 個例子）
- **定理 3**：仿射變換下的最小反例，n=5（另寫了一支不共用程式碼的獨立驗證器）
- 半圈螺旋線：20 區間 Lipschitz 解析證明，加上 1,000 個例子的檢驗
- 已整理出一般性證明的四大障礙（[`docs/PROOF_ATTEMPT.md`](docs/PROOF_ATTEMPT.md)）
- 有可直接編譯的 LaTeX 論文手稿

## 檔案對照（原路徑 → 本 repo）
原專案根目錄：`D:\Antigravity\durer-conjecture`（未上傳 `node_modules/`）

| 原專案 | 本 repo | 內容 |
|---|---|---|
| `paper/durer_cyclic_unfolding.tex`, `paper/references.bib` | [`paper/`](paper/) | LaTeX 論文手稿與參考文獻 |
| `PAPER_SUMMARY_ZH.md` | [`docs/PAPER_SUMMARY_ZH.md`](docs/PAPER_SUMMARY_ZH.md) | 論文中文總結與編譯指南（**從這裡開始讀**） |
| `CYCLIC_POLYTOPE_THEOREM.md` | [`docs/CYCLIC_POLYTOPE_THEOREM.md`](docs/CYCLIC_POLYTOPE_THEOREM.md) | 定理 1：三維循環多胞體展開 |
| `ECT_AND_AFFINE_THEOREMS.md` | [`docs/ECT_AND_AFFINE_THEOREMS.md`](docs/ECT_AND_AFFINE_THEOREMS.md) | 定理 2（ECT 曲線）、定理 3（仿射最小反例） |
| `PROOF_ATTEMPT.md` | [`docs/PROOF_ATTEMPT.md`](docs/PROOF_ATTEMPT.md) | 基礎證明與一般性證明的四大障礙 |
| `RESEARCH_REPORT.md` | [`docs/RESEARCH_REPORT.md`](docs/RESEARCH_REPORT.md) | 初期計算實驗報告 |
| `package.json` | [`package.json`](package.json) | Node.js 專案設定（無外部相依套件） |
| `src/convex_hull_3d.mjs`, `unfold.mjs`, `families.mjs`, `heuristics.mjs`, `exact_solver.mjs` | [`src/`](src/) | 核心引擎：3D 凸包、2D 展開與 SAT 重疊檢測、多面體生成器、9 種展開演算法、Branch-and-Bound 精確求解 |
| `src/verify_all_paper_claims.mjs`, `certify_cyclic_theorem.mjs`, `certify_ect_and_affine.mjs`, `certify_affine_counterexample.mjs` | [`src/`](src/) | 定理認證與獨立驗證器 |
| `src/experiments.mjs`, `proof_attack.mjs`, `discovery_hunt.mjs`, `hunt_isolated.mjs`, `hunt_discoveries_v2.mjs` | [`src/`](src/) | 實驗與探索腳本 |
| `tests/verify_engine.mjs` | [`tests/`](tests/) | 引擎單元測試 |
| `results/*.json`（6 個） | [`results/`](results/) | 認證與實驗數據 |
| `results/*.svg`（9 個） | [`results/`](results/) | 展開圖 |

docs 裡原本指向 `file:///d:/Antigravity/...` 的連結已改成 repo 內相對路徑。

## 怎麼重現
需要 Node.js 18 以上，不用 `npm install`（沒有外部套件）。**在本資料夾執行**（程式用相對路徑 `results/` 讀寫）：

```bash
cd topics/math/durer-conjecture
npm test                                   # 引擎單元測試，預期結尾 "ALL VERIFICATION TESTS PASSED."
node src/verify_all_paper_claims.mjs       # 論文數值 → results/paper_verified_numbers.json
node src/certify_cyclic_theorem.mjs        # 定理 1 → results/cyclic_theorem_certificate.json
node src/certify_ect_and_affine.mjs        # 定理 2、3 → results/ect_and_affine_discoveries.json
node src/certify_affine_counterexample.mjs # 獨立驗證定理 3 的反例
```
2026-11-30 上傳時已在雲端環境跑過 `npm test`，通過；其他 certify 腳本尚未重跑。

## 矛盾 / 待驗證
- 「定理」目前都是 AI 自己宣稱的成果，還沒有人工或其他 AI 獨立審查。
- `docs/PROOF_ATTEMPT.md` 提到 `results/test1_pyramid_petal_counterexample.svg`，但原資料夾裡沒有這個檔案。
- 定理 3 的「反例」只是在特定設定下的反例，要確認它沒有推翻原本的 Dürer 猜想（原猜想至今仍未解決）。

## 下一步
- [x] 上傳原始檔案到各子資料夾（2026-11-30）
- [x] 執行 `tests/`（通過）
- [ ] 執行各個 `certify_*.mjs`，確認結果能重現
- [ ] 請另一個 AI 審查論文的證明

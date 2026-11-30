---
title: Dürer 猜想（凸多面體邊展開）
domain: math
subfield: 計算幾何
source: antigravity
source_context: Antigravity 專案資料夾 D:\Antigravity\durer-conjecture
status: raw
files_uploaded: false
---

# Dürer 猜想：循環多胞體與曲線族的展開

> 研究「每個凸多面體都能沿邊剪開、攤平成不重疊的平面展開圖」這個猜想，在特定多面體族上的證明與反例搜尋。

## 主要成果（依原專案自述，尚未驗證）
- **定理 1**：三維循環多胞體的展開定理（用區間算術驗證，並以 2,000 個例子檢驗）
- **定理 2**：ECT 曲線族的展開（1,500 個例子）
- **定理 3**：仿射變換下的最小反例，n=5（另寫了一支不共用程式碼的獨立驗證器）
- 半圈螺旋線：20 區間 Lipschitz 解析證明，加上 1,000 個例子的檢驗
- 已整理出一般性證明的四大障礙（`PROOF_ATTEMPT.md`）
- 有可直接編譯的 LaTeX 論文手稿

## 檔案對照（原路徑 → 本 repo）
| 原專案 | 本 repo | 內容 |
|---|---|---|
| `paper/*.tex`, `references.bib` | `paper/` | 論文手稿 |
| `PAPER_SUMMARY_ZH.md`, `CYCLIC_POLYTOPE_THEOREM.md`, `ECT_AND_AFFINE_THEOREMS.md`, `PROOF_ATTEMPT.md`, `RESEARCH_REPORT.md` | `docs/` | 中文報告與定理說明 |
| `src/*.mjs`, `package.json` | `src/`（`package.json` 放本資料夾根目錄） | 計算引擎（凸包、展開、精確求解器、9 種展開演算法）與驗證程式 |
| `tests/verify_engine.mjs` | `tests/` | 單元測試 |
| `results/*.json`, `*.svg` | `results/` | 驗證結果數據與展開圖 |

## 矛盾 / 待驗證
- 「定理」目前都是 AI 自己宣稱的成果，還沒有人工或其他 AI 獨立審查。
- 定理 3 的「反例」只是在特定設定下的反例，要確認它沒有推翻原本的 Dürer 猜想（原猜想至今仍未解決）。

## 下一步
- [ ] 上傳原始檔案到各子資料夾
- [ ] 在這裡執行 `tests/` 和各個 `certify_*.mjs`，確認結果能重現
- [ ] 請另一個 AI 審查論文的證明

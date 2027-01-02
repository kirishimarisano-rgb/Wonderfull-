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
>
> **這個猜想已在 2026-11-27 被 Barish 推翻**（276 個頂點的反例，Lean 4 形式化）。本專案的定理談的是特定多面體族，不受影響。出處見 [`docs/LITERATURE_CHECK_2026-12-31.md`](docs/LITERATURE_CHECK_2026-12-31.md)。

## 主要成果（論文的定理 1 到 5 和兩個命題都有 Lean 驗證，定理 6 部分驗證；其餘 AI 複查過，尚未人工審查）
論文的貢獻是「雙漢米爾頓展開」（沿一條路徑剪開，面也排成一條鏈）。這些多面體有無重疊展開這件事本身是已知結果的推論。

2026-12-31 複查時更正了 9 處錯誤，見 [`docs/ERRATA_2026-12-31.md`](docs/ERRATA_2026-12-31.md)。

- **定理 1**：三維循環多胞體的展開定理。**已由 Lean 4 完整驗證**（2026-12-31，見 [`lean/`](lean/README.md)），另有區間算術驗證和 2,000 個例子的檢驗
- **定理 2**：ECT 曲線族的展開。**已由 Lean 4 完整驗證**，包含推論的五個曲線族（2026-12-31，見 [`lean/`](lean/README.md)），另有 1,500 個例子的檢驗
- **定理 3**（論文的定理 4）：同一種剪法在仿射變換下會失敗，整數反例 n=4（最小）和 n=5。**已由 Lean 4 完整驗證**（2027-01-01，換成新的精確例子，原因見 [`docs/ERRATA_2027-01-01.md`](docs/ERRATA_2027-01-01.md)）
- **半圈螺旋線**（論文的定理 3）：**已由 Lean 4 完整驗證**，包含扇角上界 π/2 + arctan(cπ/2R)（2026-12-31，見 [`lean/`](lean/README.md)），另有 1,000 個例子的檢驗
- **命題 1（星狀引理）和命題 2（橋接分離）**：**已由 Lean 4 完整驗證**（2027-01-01，見 [`lean/`](lean/README.md)）。命題 1 是已知結果，換成不靠 Aronov–O'Rourke 定理的直接證明；命題 2 原本沒寫證明，現在補上
- **定理 5（四面體）**：**已由 Lean 4 完整驗證**（2027-01-02）。四面體的每個漢米爾頓環都有一條邊，留著它、剪開其餘三條，就得到不重疊的雙漢米爾頓展開。這是 Bistar-Bridge 猜想的 n=4
- **定理 6（五個頂點）**：**手寫證明，Lean 4 驗證了一部分**（2027-01-02）。五個頂點、面都是三角形的凸多面體，六個漢米爾頓環的每一個都有一條邊，留著它、剪開其餘四條，就得到不重疊的雙漢米爾頓展開。這是 Bistar-Bridge 猜想的 n=5。Lean 驗證了角度和分類的部分，「重疊就會圍出一個洞」這一步只有紙上證明和數值測試
- **凸角錐、V=4、V=5**：必有無重疊展開（附證明，都是文獻已知結果）
- 已整理出一般性證明的四大障礙（[`docs/PROOF_ATTEMPT.md`](docs/PROOF_ATTEMPT.md)）
- 有可直接編譯的 LaTeX 論文手稿

## 檔案對照（原路徑 → 本 repo）
原專案根目錄：`D:\Antigravity\durer-conjecture`（未上傳 `node_modules/`）

| 原專案 | 本 repo | 內容 |
|---|---|---|
| `paper/durer_cyclic_unfolding.tex`, `paper/references.bib` | [`paper/`](paper/) | LaTeX 論文手稿與參考文獻 |
| `PAPER_SUMMARY_ZH.md` | [`docs/PAPER_SUMMARY_ZH.md`](docs/PAPER_SUMMARY_ZH.md) | 論文中文總結與編譯指南（**從這裡開始讀**） |
| `CYCLIC_POLYTOPE_THEOREM.md` | [`docs/CYCLIC_POLYTOPE_THEOREM.md`](docs/CYCLIC_POLYTOPE_THEOREM.md) | 定理 1：三維循環多胞體展開 |
| `ECT_AND_AFFINE_THEOREMS.md` | [`docs/ECT_AND_AFFINE_THEOREMS.md`](docs/ECT_AND_AFFINE_THEOREMS.md) | 定理 2（ECT 曲線）、定理 3（仿射反例） |
| （2026-12-31 新增） | [`docs/ERRATA_2026-12-31.md`](docs/ERRATA_2026-12-31.md) | 勘誤：原本的說法、問題、修正 |
| （2026-12-31 新增） | [`docs/LITERATURE_CHECK_2026-12-31.md`](docs/LITERATURE_CHECK_2026-12-31.md) | 文獻查核：猜想現況、新穎性、逐筆核對 |
| `PROOF_ATTEMPT.md` | [`docs/PROOF_ATTEMPT.md`](docs/PROOF_ATTEMPT.md) | 基礎證明與一般性證明的四大障礙 |
| `RESEARCH_REPORT.md` | [`docs/RESEARCH_REPORT.md`](docs/RESEARCH_REPORT.md) | 初期計算實驗報告 |
| `package.json` | [`package.json`](package.json) | Node.js 專案設定（無外部相依套件） |
| `src/convex_hull_3d.mjs`, `unfold.mjs`, `families.mjs`, `heuristics.mjs`, `exact_solver.mjs` | [`src/`](src/) | 核心引擎：3D 凸包、2D 展開與 SAT 重疊檢測、多面體生成器、9 種展開演算法、Branch-and-Bound 精確求解 |
| `src/verify_all_paper_claims.mjs`, `certify_cyclic_theorem.mjs`, `certify_ect_and_affine.mjs`, `certify_affine_counterexample.mjs` | [`src/`](src/) | 定理認證與獨立驗證器 |
| `src/experiments.mjs`, `proof_attack.mjs`, `discovery_hunt.mjs`, `hunt_isolated.mjs`, `hunt_discoveries_v2.mjs` | [`src/`](src/) | 實驗與探索腳本 |
| `tests/verify_engine.mjs` | [`tests/`](tests/) | 引擎單元測試；`verify_proofs.mjs`（2026-12-31 新增）檢查證明和程式一致 |
| （2026-12-31 新增） | [`lean/`](lean/README.md) | 論文定理 1 到 5、兩個命題和定理 6 一部分的 Lean 4 形式化驗證；`tests/sanity_lean_*.py` 另外檢查 Lean 的定義 |
| `results/*.json`（7 個） | [`results/`](results/) | 認證與實驗數據 |
| `results/*.svg`（10 個） | [`results/`](results/) | 展開圖 |

docs 裡原本指向 `file:///d:/Antigravity/...` 的連結已改成 repo 內相對路徑。

## 怎麼重現
需要 Node.js 18 以上，不用 `npm install`（沒有外部套件）。**在本資料夾執行**（程式用相對路徑 `results/` 讀寫）：

```bash
cd topics/math/durer-conjecture
npm test                                   # 單元測試＋證明檢查，預期結尾 "ALL PROOF CHECKS PASSED."
node src/verify_all_paper_claims.mjs       # 論文數值 → results/paper_verified_numbers.json
node src/certify_cyclic_theorem.mjs        # 定理 1 原本的證明 → results/cyclic_theorem_certificate.json
node src/certify_ect_and_affine.mjs        # 定理 2、3 → results/ect_and_affine_discoveries.json
node src/certify_affine_counterexample.mjs # 獨立驗證定理 3 的反例（n=5 和 n=4）
node src/proof_attack.mjs                  # 角錐、雙錐等壓力測試 → results/proof_attack_summary.json
```
2026-12-31 在雲端環境（Node 22）全部重跑，通過。論文用 TeX Live 編譯通過。

## 矛盾 / 待驗證
- 定理 1 的論文證明已換成 Lean 驗證過的新證明（2026-12-31）。原本的證明（Crofton 單調性＋區間算術）移到 [`paper/archive/`](paper/archive/theorem1_original_proof.tex)，它本身沒有被 Lean 檢查。
- 定理 2 的論文證明也換成 Lean 驗證過的新證明（2026-12-31，Rolle 定理＋凸鏈收縮）。原本的證明（Pólya 定理＋Crofton 單調性）移到 [`paper/archive/`](paper/archive/theorem2_original_proof.tex)，它本身沒有被 Lean 檢查。
- 論文的定理 3（半圈螺旋線）證明也換成 Lean 驗證過的新證明（2027-01-01，凸鏈收縮）。原本的證明連同它用的引理 3（Crofton 單調性）移到 [`paper/archive/`](paper/archive/theorem3_original_proof.tex)，本身沒有被 Lean 檢查。
- 論文的引理編號在 2027-01-01 變過：原引理 3 移除，原引理 4（切線鏈收縮）、5（凸鏈收縮）現在是引理 3、4。`paper/archive/` 和較早的紀錄用的是舊編號。
- 「推論」數值上半圈螺旋線的扇角上確界是 90°，比論文的上界小，還沒有證明。
- 論文定理 4 的舊例子有兩個問題（2027-01-01 發現並更換）：n=4 的例子跨內部邊橋接其實會重疊；n=5 的例子座標經過四捨五入，沒有證明恰好是仿射像。見 [`docs/ERRATA_2027-01-01.md`](docs/ERRATA_2027-01-01.md)。`results/` 的舊資料和 `docs/ECT_AND_AFFINE_THEOREMS.md` 第二部分仍是舊例子。
- 論文的命題 1 證明也換成 Lean 驗證過的新證明（2027-01-01，截面弧＋臂引理）。原本的證明移到 [`paper/archive/`](paper/archive/proposition1_original_proof.tex)，沒有發現錯誤，但沒有被 Lean 檢查。
- 論文的公式編號在 2027-01-01 變過：新增式 (1)（距離不變短），原本的式 (1)、(2) 現在是式 (2)、(3)。
- 「推論」命題 1 的直接證明可能早就有人寫過，沒有找到，但只查了一次。用到的臂引理推廣和「截面弧攤平不自交」是 O'Rourke 2001 年的結果。
- 猜想說的是「面排成一條鏈」的展開。2027-01-02 發現：`n≥5` 時只有跨 `v_nv_1`、`v_1v_2`、`v_{n-1}v_n` 三條邊的接法符合，但原本的 2,996 次試驗把 n 條邊都算進去，所以只支持比較弱的版本。另外對 5 到 9 個頂點的約 3.7 萬個隨機多面體只試這三條邊，也都成功。論文已經寫清楚。
- 「推論」四面體一定有不重疊展開是已知的（DiBiase 1990）；「沿漢米爾頓路徑剪」的版本沒有找到前人的證明，但查得不徹底。
- 定理 6（五個頂點）只有部分由 Lean 驗證：「兩半重疊時，邊界會圍出一個洞」（論文的引理 5）只有手寫證明。數值測試約 3.2 萬個重疊的攤平方式都找得到洞，沒有例外（2027-01-02）。
- 「推論」五個頂點的凸多面體一定有不重疊展開是已知的（DiBiase 1990）；「沿漢米爾頓路徑剪」的版本沒有找到前人的證明，但查得不徹底。
- Lean 沒有涵蓋：Bistar-Bridge 猜想的 `n≥6`，和所有數值結果（146.33°、β*、隨機試驗）。
- 其餘「定理」經過一次 AI 複查，還沒有人工審查。文獻查過一次，沒找到定理 1 到 3 的更早證明，但不能保證沒有。
- 定理編號不一致：本 README 和 `ECT_AND_AFFINE_THEOREMS.md` 的定理 3 是仿射反例，論文裡是定理 4（論文的定理 3 是半圈螺旋線）。
- 仿射反例只否定「沿曲線剪開」這一種剪法，和 Barish 推翻 Dürer 猜想的反例無關。

## 下一步
- [x] 上傳原始檔案到各子資料夾（2026-11-30）
- [x] 執行 `tests/`（通過）
- [x] 執行各個 `certify_*.mjs`，確認結果能重現（2026-12-31）
- [x] 請另一個 AI 審查論文的證明（2026-12-31，見勘誤）
- [x] 查證參考文獻和新穎性（2026-12-31）
- [x] 證明三角雙錐，補完 V=5（2026-12-31，用已知的星狀引理）
- [x] 用 Lean 4 驗證定理 1（2026-12-31）
- [x] 把新證明寫進論文，取代數值認證（2026-12-31）
- [x] 用 Lean 4 驗證定理 2 和它的推論（2026-12-31）
- [x] 把定理 2 的新證明寫進論文（2026-12-31）
- [x] 用 Lean 4 驗證論文的定理 3（半圈螺旋線）（2026-12-31）
- [x] 把定理 3 的新證明寫進論文（2027-01-01）
- [x] 用 Lean 4 驗證論文的定理 4（仿射反例），並證明兩扇三角形就是整個表面（2027-01-01）
- [x] 把定理 4 的新例子寫進論文（2027-01-01）
- [x] 用 Lean 4 驗證命題 1 和命題 2，並寫進論文（2027-01-01）
- [x] 證明 Bistar-Bridge 猜想的四面體情形（定理 5），用 Lean 4 驗證並寫進論文（2027-01-02）
- [x] 證明 Bistar-Bridge 猜想的五頂點情形（定理 6），寫進論文，角度和分類的部分用 Lean 4 驗證（2027-01-02）
- [ ] 用 Lean 4 驗證定理 6 剩下的部分（論文的引理 5：重疊就有洞）
- [ ] 用同樣的方法試六個頂點
- [ ] 請人審查

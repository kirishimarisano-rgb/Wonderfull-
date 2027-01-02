---
title: Dürer 猜想專案文獻查核
date: 2026-12-31
source: claude-code
topic: math/durer-conjecture
status: ai-reviewed
---

# 文獻查核（2026-12-31）

查了三件事：猜想的現況、論文結果是不是新的、參考文獻對不對。查核者是 AI，用 Crossref、arXiv 和網路搜尋，並下載原文確認關鍵句子。

## 1. 丟勒猜想已被推翻

Robert D. Barish 在 2026-11-27 公布一個 276 個頂點、548 個面的凸多面體，壓扁到一定程度後，每一種沿邊展開都會重疊。證明是電腦輔助，用 Lean 4 形式化。

| 來源 | 說了什麼 |
| --- | --- |
| [Kamata、Shiota、Uehara，arXiv 2612.42907](https://arxiv.org/abs/2612.42907)（2026-12-26） | 引言寫明 Barish 在 2026 年 11 月以反例否定此問題，並記載目前最小的例子是 60 個頂點、66 個面 |
| [Demaine、O'Rourke，arXiv 2612.32785](https://arxiv.org/abs/2612.32785)（2026-12-20） | 引言寫明 Barish 證明答案是「否」 |
| [Demaine 的 repo](https://github.com/edemaine/ununfoldable-convex) | 更多反例，附精確算術驗證程式和 Lean 證明 |
| [MathWorld](https://mathworld.wolfram.com/DuerersConjecture.html) | 列為已被推翻的猜想 |

**沒有做的**：沒有在本機重跑這些驗證程式，也沒有直接讀 Barish 的 repo 和 Shiota–Kamata 的 Zenodo 紀錄，內容依上表的來源轉述。反例還沒看到經同儕審查的期刊版本。

## 2. 新穎性

| 論文裡的結果 | 判斷 | 依據 |
| --- | --- | --- |
| 循環多胞體、ECT 曲線、螺旋線「有」無重疊展開 | **已知結果的直接推論** | 這些多面體的 $v_1$、$v_n$ 和所有頂點相連。[Schevon 1987 年的貼文](https://ics.uci.edu/~eppstein/gina/unfold.html)記載了星狀引理：剪開這種頂點的所有邊就不重疊。它也由 [Aronov–O'Rourke 1992](https://doi.org/10.1007/BF02293047) 推出 |
| 沿曲線剪開得到**雙漢米爾頓**展開（定理 1 到 3） | **沒找到更早的證明** | 「哪些凸多面體有雙漢米爾頓展開」是 [Demaine 等人 2010](https://erikdemaine.org/papers/Zippers_CCCG2010/short.pdf) 的公開問題 1。[2025 年 9 月的已知類別清單](https://gfalop.org/updates/22.5.pdf)沒有列出循環多胞體 |
| 有些四面體的展開會重疊（定理 4 的 $n=4$） | **已知** | [O'Rourke 2023](https://arxiv.org/abs/2212.14721) 稱扁四面體的重疊為眾所周知，並引用 Demaine–O'Rourke 2007 的圖 28.2。整數例子和仿射矩陣是我們算的 |
| 凸角錐的花瓣展開不重疊 | **已知** | arXiv 2612.32785 把角錐列為顯然的類別。`PROOF_ATTEMPT.md` 的證明可以保留，但不能說是新結果 |
| $V=5$ 必有無重疊展開 | **已知** | 一般歸功於 DiBiase 1990 年的論文（$V\le6$）。五個頂點的兩種多面體都有全連頂點，用星狀引理就能證 |
| 跨一條共用邊接合兩半（命題 2） | **做法已有前例** | [O'Rourke 2022](https://arxiv.org/abs/2206.05353) 對擬測地線的情形用同樣的接法，兩半都是凸多邊形 |
| Bistar-Bridge 猜想 | **沒找到相同的敘述** | 不受 Barish 反例影響，因為這類多面體一定有無重疊展開，未知的只是雙漢米爾頓的形式 |

沒找到不等於沒有。投稿前最好直接問熟悉這個領域的人。

## 3. 參考文獻逐筆核對

| 條目 | 結果 |
| --- | --- |
| `shephard1975`、`gale1963`、`polya1922`、`ghomi2014` | 正確（Crossref） |
| `karlin1966` | 書名和作者由 Crossref 上的書評確認 |
| `demaine2007` | 作者、書名、年份由其他論文的引用確認 |
| `schlickenrieder1997` | 由 arXiv 2612.42907 的文獻表確認 |
| `santalo1976` | Crossref 只有 2004 年劍橋版，1976 年原版沒有直接查到 |
| `durer1525` | 年份和書名由 arXiv 2612.42907 確認 |
| `barvinok2020` | 正確，補上期號 3 |
| `lucier2009` | **卷內資料錯**：原寫 42(9)、858–872，應為 42(5)、495–504 |
| `demaine2010zipper` | **兩篇混成一篇**：2010 年是 "Zipper unfoldings of polyhedral complexes"（Demaine、Demaine、Lubiw、Shallit、Shallit）；"domes and prismoids" 是 2013 年（Demaine、Demaine、Uehara）。已拆成兩筆 |
| `orourke2013` | **查無此題名**：最接近的是未投稿的 arXiv 1205.2048 "Unfolding Prismatoids as Convex Patches"。改引用 2026 年解決整個類別的 arXiv 2612.32785 |
| `horiyama2024` | **題名和作者不對**：正式版是 Shiota 等七人的 "The number of non-overlapping unfoldings in convex polyhedra"（CCCG 2025，133–139 頁）。和論文主張無關，已移除 |
| `akitaya2026` | **漏列團體作者** MIT CompGeom Group；它談的是重疊厚度，不是剪法失敗。已移除 |

2027-01-02 補查（四面體，定理 5）：
- 「每個四面體都有不重疊的邊展開」是已知的（DiBiase 1990，轉引自 [arXiv 2612.42907](https://arxiv.org/abs/2612.42907) 的 Theorem 5）。
- 「沿漢米爾頓路徑剪」的版本：看過 [Demaine 等人 2010](https://erikdemaine.org/papers/Zippers_CCCG2010/short.pdf)（「哪些凸多面體有雙漢米爾頓展開」列為 Open Problem 1）和 O'Rourke 的 [1105.5401](https://arxiv.org/abs/1105.5401)、[1010.2450](https://arxiv.org/abs/1010.2450)，都沒有一般四面體的結果。網路搜尋兩次也沒有找到，不算徹底。
- arXiv 2612.42907（2026-12-26）找到 5 個頂點、5 個面而且無法展開的方錐。它**不是凸的**，所以和命題 1（凸角錐一定能展開）不衝突。

2027-01-02 補查（五個頂點，定理 6）：
- 「頂點不超過六個的凸多面體都有不重疊的邊展開」是已知的（DiBiase 1990）。
- 「沿漢米爾頓路徑剪」的版本：網路搜尋兩次（三角雙錐、五個頂點、zipper unfolding），沒有找到。不算徹底的文獻查核。

2027-01-01 新增：O'Rourke 2001（[臂引理的推廣](https://arxiv.org/abs/cs/0006035)，命題 1 的新證明用到；定理內容看過 arXiv 版，頁碼用 Crossref 核對）。

新增：Barish 2026、Demaine 2026、Shiota–Kamata 2026、Demaine–O'Rourke 2025 和 2026、DiBiase 1990、Schevon 1987、Aronov–O'Rourke 1992、O'Rourke 2022 和 2023。

DiBiase 1990 的原文沒有取得。[Langerman 的摘要](https://github.com/slef/EdgeUnfoldings)指出它只處理全三角形面的情形，有幾個引理以今天的標準不夠嚴謹，所以 $V=6$ 引用時要小心。$V=5$ 不依賴它。

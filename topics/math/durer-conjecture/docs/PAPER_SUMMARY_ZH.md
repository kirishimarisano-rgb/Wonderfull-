# 完整論文總結與編譯指南

> **2026-12-31 更正**：本檔有內容經複查後修改，原本的說法和修改原因見 [ERRATA_2026-12-31.md](ERRATA_2026-12-31.md)。

數學成果整理成完整的 LaTeX 論文手稿。定理 1 的證明在 2026-12-31 換成不需要數值認證的新證明，並已用 Lean 4 驗證（見 [`../lean/README.md`](../lean/README.md)）；所有證明現在都是純解析的。引用文獻和新穎性已在 2026-12-31 查過一次（見 [LITERATURE_CHECK_2026-12-31.md](LITERATURE_CHECK_2026-12-31.md)），手稿還沒有人工審查。檔案：
- 主論文：[paper/durer_cyclic_unfolding.tex](../paper/durer_cyclic_unfolding.tex)
- 參考文獻：[paper/references.bib](../paper/references.bib)

---

## 論文定位（2026-12-31 改寫）
- 「這些多面體有無重疊展開」是已知結果的直接推論：循環多胞體的 $v_1$ 和 $v_n$ 與所有頂點相連，剪開其中一點的所有邊就行（星狀引理，論文的命題 1；2027-01-01 起附直接的證明，並已用 Lean 4 驗證）。
- 論文的貢獻是更強的**雙漢米爾頓展開**：沿一條路徑剪開，而且面也排成一條鏈。「哪些凸多面體有雙漢米爾頓展開」是 Demaine 等人 2010 年論文的公開問題 1，定理 1 到 3 給出無窮多族答案。
- 沒有找到更早的證明，但搜尋不可能保證完整。

## 論文核心架構（六大定理 + 二命題 + 一新猜想）

1. **定理 1（三維循環多胞體萬有雙漢米爾頓展開定理）**：
   - **新證明（2026-12-31）**：從 $v_1$ 看出去的方向在平面 $x=1$ 上走出拋物線，用切線鏈和角度的三角不等式把整個扇角壓到最多四個角，再用反餘切加法公式和兩個單變數多項式不等式得到小於 $\pi$。已用 Lean 4 完整驗證。
   - 原本的證明（Crofton 單調性、20 區間 Lipschitz 表、1,000 段區間算術）保留在 [`paper/archive/theorem1_original_proof.tex`](../paper/archive/theorem1_original_proof.tex)，沒有發現錯誤，只是被較短的證明取代。
2. **定理 2（單調象限 ECT 凸曲線展開定理，純符號證明）**：
   - 修正為「存在某組正交座標系」之嚴謹敘述，結合 Pólya Wronskian 定理與初等球面凸弧單調性（2026-12-31 起改用 Rolle 定理與凸鏈收縮，並已用 Lean 4 完整驗證；原本的證明在 [`paper/archive/theorem2_original_proof.tex`](../paper/archive/theorem2_original_proof.tex)），一口氣涵蓋指數、正冪、雙曲、對數二次與四分之一圈螺旋線五大無窮家族（`1,500/1,500` 實測通過）。
3. **定理 3（半圈圓柱螺旋線展開定理）**：
   - **2026-12-31**：已用 Lean 4 完整驗證，包含扇角上界，見 [`../lean/README.md`](../lean/README.md)。論文在 2027-01-01 改用同一個證明（凸鏈收縮）；原本的證明在 [`paper/archive/theorem3_original_proof.tex`](../paper/archive/theorem3_original_proof.tex)。
   - 證明對任意半徑 $R>0$、螺距 $c>0$ 與張角 $\theta_n - \theta_1 \le \pi$ 之圓柱螺旋線，沿 $T_{\text{curve}}$ 剪開皆恆得嚴格無重疊展開圖（$\Theta_L, \Theta_U < \frac{\pi}{2} + \arctan(\frac{c\pi}{2R}) < \pi$），經 `1,000/1,000` 極端螺旋線驗證通過（[helix_halfturn_unfolding.svg](../results/helix_halfturn_unfolding.svg)）。
4. **定理 4（仿射度量崩潰定理與整數反例）**：
   - **2027-01-01**：換成兩個精確的整數例子（平面座標全是有理數），並用 Lean 4 完整驗證：沿曲線剪開怎麼攤都重疊，跨內部邊 v2v3 橋接則得到簡單展開圖。舊例子的問題見 [ERRATA_2027-01-01.md](ERRATA_2027-01-01.md)，舊證明在 [`paper/archive/theorem4_original_proof.tex`](../paper/archive/theorem4_original_proof.tex)。下一行說的是舊例子。
   - 獨立驗證器認證 $n=4$（四面體，最小頂點數）與 $n=5$ ($V=5, F=6$) 精確整數仿射反例。
5. **命題 2 與 Bistar-Bridge Zipper 猜想**：
   - **2027-01-01**：命題 2 原本只有敘述，現在補上證明，並已用 Lean 4 完整驗證：凸包條件成立時，兩扇沿那條邊接起來一定不重疊。
   - **2027-01-02**：猜想的四面體情形（$n=4$）已經證明，成為論文的**定理 5**，並用 Lean 4 完整驗證。
   - **2027-01-02**：猜想的五頂點情形（$n=5$）也已經證明，成為論文的**定理 6**。想法是：兩半重疊時，邊界會圍出一個洞，洞的內角和給出很強的條件，三條邊不可能同時都有洞。角度和分類的部分已用 Lean 4 驗證，「重疊就有洞」只有手寫證明。$n\ge6$ 還沒有證明。
   - 「共同凸包橋接分離引理」，並基於 `2,996/2,996 (100%)` 極端仿射測試（$n\in[5,20]$）與 20,000 個隨機四面體（$n=4$）提出猜想。注意：$n\ge5$ 時只有三條邊的接法會讓面排成一條鏈，這個統計把所有邊都算進去，見 [`../README.md`](../README.md) 的「矛盾 / 待驗證」。

---

## 如何編譯 PDF
將 [paper/durer_cyclic_unfolding.tex](../paper/durer_cyclic_unfolding.tex) 與 [paper/references.bib](../paper/references.bib) 上傳至 Overleaf，或在本機使用 TeX Live 執行：
```bash
pdflatex durer_cyclic_unfolding.tex
bibtex durer_cyclic_unfolding
pdflatex durer_cyclic_unfolding.tex
pdflatex durer_cyclic_unfolding.tex
```

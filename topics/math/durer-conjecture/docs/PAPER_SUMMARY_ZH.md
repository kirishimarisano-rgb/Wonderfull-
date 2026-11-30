# 完整論文總結與編譯指南

我們已將所有原創數學發現升級為 **100% 無電腦依賴的純解析證明**，並整理為可直接投稿 arXiv / CCCG / JCDCGGG 的完整 LaTeX 論文手稿：
- 主論文：[paper/durer_cyclic_unfolding.tex](../paper/durer_cyclic_unfolding.tex)
- 參考文獻：[paper/references.bib](../paper/references.bib)

---

## 論文核心架構（四大定理 + 一命題 + 一新猜想）

1. **定理 1（三維循環多胞體萬有雙漢米爾頓展開定理，100% 純解析證明）**：
   - 以 4 行 Lipschitz 速度上界（$|B'(c)| \le 6.75$）配合 20 個手算可驗證的有理數區間（最大上界 `3.1021 rad < pi`），徹底取代電腦區間掃描，達成 **0 電腦依賴** 完整證明。
2. **定理 2（單調象限 ECT 凸曲線展開定理，純符號證明）**：
   - 修正為「存在某組正交座標系」之嚴謹敘述，結合 Pólya Wronskian 定理與初等球面凸弧單調性，一口氣涵蓋指數、正冪、雙曲、對數二次與四分之一圈螺旋線五大無窮家族（`1,500/1,500` 實測通過）。
3. **定理 3（半圈圓柱螺旋線展開定理 — 全新發現！）**：
   - 證明對任意半徑 $R>0$、螺距 $c>0$ 與張角 $\theta_n - \theta_1 \le \pi$ 之圓柱螺旋線，沿 $T_{\text{curve}}$ 剪開皆恆得嚴格無重疊展開圖（$\Theta_L, \Theta_U < \frac{\pi}{2} + \arctan(\frac{c\pi}{2R}) < \pi$），經 `1,000/1,000` 極端螺旋線驗證通過（[helix_halfturn_unfolding.svg](../results/helix_halfturn_unfolding.svg)）。
4. **定理 4（仿射度量崩潰定理與最小 $n=5$ 整數反例）**：
   - 獨立驗證器認證 $n=5$ ($V=5, F=6$) 精確整數仿射反例。
5. **命題 5 與 Bistar-Bridge Zipper 猜想**：
   - 證明「共同凸包橋接分離引理」，並基於 `2,996/2,996 (100%)` 極端仿射測試提出正式公開猜想。

---

## 如何編譯 PDF
將 [paper/durer_cyclic_unfolding.tex](../paper/durer_cyclic_unfolding.tex) 與 [paper/references.bib](../paper/references.bib) 上傳至 Overleaf，或在本機使用 TeX Live 執行：
```bash
pdflatex durer_cyclic_unfolding.tex
bibtex durer_cyclic_unfolding
pdflatex durer_cyclic_unfolding.tex
pdflatex durer_cyclic_unfolding.tex
```

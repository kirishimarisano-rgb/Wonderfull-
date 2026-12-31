# 丟勒猜想（Dürer's Conjecture）計算幾何與結構分析研究報告

> **2026-12-31 更新**：丟勒猜想已被推翻（Barish，2026-11-27）。下面第 1 節寫於反例公布之前，「未解決」已過時。出處見 [LITERATURE_CHECK_2026-12-31.md](LITERATURE_CHECK_2026-12-31.md)。

## 1. 問題狀態確認（截至 2026 年 11 月，已過時）
**丟勒猜想（Dürer's Conjecture / Shephard's Conjecture, 1525 / 1975）** 至今仍**未解決（Open）**：
- **命題**：是否每一個三維凸多面體（convex polyhedron）都存在至少一棵邊界剪開生成樹（edge-unfolding spanning tree），使其表面能沿著邊剪開並等距攤平（isometrically unfolded）到二維平面上，成為單一相連且內部互不重疊的多邊形網格（net）？
- **最新文獻脈絡**：包括 Ghomi（2014）的仿射變換展開定理、Barvinok–Ghomi（2019/2020）的擬邊（pseudo-edge）反例，以及 MIT CompGeom 團隊（Akitaya, Demaine, Frei, Langerman, Lubiw, O'Rourke, arXiv:2607.09606, 2026 年 7 月）對任意重疊厚度展開的研究，但原版嚴格沿邊展開猜想仍既未被證明，也尚未找到反例。

---

## 2. 研究平台與數學驗證
我們在 Node.js v24.13.0 環境下從零建構了完整的零依賴計算幾何與精確驗證引擎：
- [src/convex_hull_3d.mjs](../src/convex_hull_3d.mjs)：增量式 3D 凸包（含共面合併）、對偶圖 $G^*$、外二面角 $\delta(e)$、頂點高斯曲率 $\kappa(v)$，以及嚴格拓撲／幾何驗證器 `validatePolyhedron`（歐拉示性數 $V-E+F=2$、流形邊檢查、高斯–博內定理 $\sum \kappa(v) = 4\pi$、全頂點凸性）。
- [src/unfold.mjs](../src/unfold.mjs)：精確 2D 等距展開引擎、分離軸定理（SAT）凸多邊形重疊檢測器、SVG 視覺化輸出。
- [src/families.mjs](../src/families.mjs)：標準多面體與 5 種對抗性（adversarial）凸多面體家族生成器。
- [src/heuristics.mjs](../src/heuristics.mjs)：Wilson 均勻隨機生成樹取樣、60 方向最陡邊展開（Steepest-Edge）、Flat/Sharp MST、曲率葉節點剪枝樹（Curvature-Leaf Cut Tree）、Ghomi 仿射拉回展開（Ghomi Affine Pullback）及模擬退火局部搜尋（`treeLocalSearch`）。
- [src/exact_solver.mjs](../src/exact_solver.mjs)：無重複標準邊分割分支定界（Branch-and-Bound）精確求解器，以及 Kirchhoff 矩陣樹定理（Matrix-Tree Theorem）計數器。

### 驗證測試結果（`node tests/verify_engine.mjs`）
- **多面體幾何驗證**：全部 13 種標準與對抗性多面體 100% 通過歐拉公式、高斯–博內定理與凸性檢查。
- **精確生成樹計數（Kirchhoff vs Exact Solver）**：
  - 正四面體（Tetrahedron）：`16 / 16`（完全吻合）
  - 三角柱（Triangular Prism）：`75 / 75`（完全吻合）
  - 正方體（Cube）：`384 / 384`（完全吻合）
  - 正八面體（Octahedron）：`384 / 384`（完全吻合）
- **等距誤差**：所有展開面的邊長誤差皆 $< 10^{-11}$，面積誤差 $< 10^{-10}$ 且方向恆正。

---

## 3. 實驗結果與數據分析（`node src/experiments.mjs`）

### 實驗一：5 大對抗性家族壓力測試（共 150 個凸多面體）

| 家族名稱 | 平均隨機重疊率 | 最高隨機重疊率 | Steepest-Edge (60向) | Flat MST | Curvature-Leaf | Ghomi Affine Pullback |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `twistedStackedAntiprism` | 45.6% | 92.5% | 30/30 | 30/30 | 19/30 | 30/30 |
| `flatCappedSpindle` | 26.3% | 50.0% | 30/30 | 30/30 | 30/30 | 30/30 |
| `needlePolyhedron` | **84.2%** | **97.5%** | 30/30 | 30/30 | 8/30 | 30/30 |
| `barvinokGhomiInspiredDome` | 24.6% | 55.0% | 30/30 | 30/30 | 30/30 | 30/30 |
| `randomEllipsoidHull` | 57.0% | 87.5% | 30/30 | **29/30** | 11/30 | 30/30 |

- **重要發現**：`Flat MST` 在 `randomEllipsoidHull` 中出現了 **1 個失敗反例**（29/30），而 `Curvature-Leaf` 在高長寬比針狀多面體上失敗率高達 73%。相對地，**60 方向最陡邊展開**與 **Ghomi 仿射拉回展開**在全部 150 個多面體上達成 **100% 展開成功**。

### 實驗二：對抗性反例搜尋
- 在對抗性參數搜尋中，最極端的候選者為 **`needle_6`**（$V=18, F=32, E=48$），其均勻隨機生成樹的**重疊率高達 97.50%**。
- 然而透過 `treeLocalSearch`（模擬退火剪貼移動），我們仍然在 `needle_6` 上找到了**零重疊的合法展開圖**（`totalPenetration = 0.000000`）。
- 本次實驗**未發現丟勒猜想的反例**，但成功將隨機展開的失敗率推升至 97.5%。
- 視覺化展開圖已輸出至：
  - [hardest_failed_heuristic.svg](../results/hardest_failed_heuristic.svg)
  - [hardest_valid_survivor.svg](../results/hardest_valid_survivor.svg)

### 實驗三：倖存合法展開樹 vs 重疊展開樹的結構解剖（`needle_6`）

| 結構不變量 | 重疊展開樹（$n=108$） | 合法倖存樹（$n=13$） | 幾何意義解讀 |
| :--- | :---: | :---: | :--- |
| 平均鉸鏈二面角 `meanHingeDelta` | 0.5725 | **0.5475** | 合法展開傾向沿著較平緩的邊折疊 |
| 平均剪開二面角 `meanCutDelta` | 0.5937 | **0.6393** | 合法展開傾向剪開較銳利的稜邊 |
| 對偶樹葉節點數 `dualLeaves` | 8.96 | **9.15** | 略高 |
| 對偶樹直徑 `dualDiameter` | 17.72 | **17.69** | 相近 |
| **剪開樹葉節點曲率佔比** `primalLeafCurvatureShare` | 0.3242 | **0.4054** | **合法展開顯著將更多高斯曲率集中在剪開樹的葉節點上（+25%）** |

---

## 4. 理論啟示與下一步研究方向
1. **曲率集中效應**：在極端針狀多面體中，為何超過 97.5% 的隨機剪法都會重疊，卻仍有少數合法展開得以倖存？結構解剖顯示，合法展開的剪開樹（primal cut tree）將 **40.5% 的總高斯曲率**放在葉節點（相較於重疊樹的 32.4%），這減少了展開帶在中間節點累積的角虧（angular defect）偏轉，避免帶狀多邊形在平面上自我捲曲碰撞。
2. **下一步攻擊方向**：
   - 若要尋找真正的反例，應構造**多極點分散高曲率**且**沒有單一方向可同時避開自交**的複合多面體（例如將多個 Barvinok–Ghomi 螺旋曲率陷阱以正交軸向拼接）。
   - 若要嘗試證明，實驗中 **Ghomi 仿射拉回（Affine Pullback）** 與 **60 方向 Steepest-Edge** 的 100% 表現顯示「局部單調高度方向」與「仿射不變組合樹」之間存在極強的幾何保護機制。

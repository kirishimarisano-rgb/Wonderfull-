# 單調象限 ECT 凸曲線展開定理與仿射循環多胞體之精確度量邊界
**The Monotone-Octant ECT Convex-Curve Edge-Unfolding Theorem & Sharp Affine Breakdown**

> **2026-12-31 更正**：本檔有內容經複查後修改，原本的說法和修改原因見 [ERRATA_2026-12-31.md](ERRATA_2026-12-31.md)。
>
> **2026-12-31 Lean 驗證**：定理 2 和它的五個曲線族已用 Lean 4 完整驗證，見 [`../lean/README.md`](../lean/README.md)。Lean 用的是另一種證明（Rolle 定理＋凸鏈收縮，不需要 Pólya 定理和 Crofton 公式），論文也已改用這個證明。下面寫的是**原本的證明**，保留作紀錄，本身沒有被 Lean 檢查。

繼 [CYCLIC_POLYTOPE_THEOREM.md](CYCLIC_POLYTOPE_THEOREM.md) 之後，我們進一步發現並嚴格證明了兩項原創數學成果：
1. **定理 2（單調象限 ECT 凸曲線萬有展開定理）**：一條**無窮維、100% 純符號證明**的定理，將 $T_{\text{curve}}$ 無重疊展開定理從單一動差曲線推廣至所有具單調切線與非零 Wronskian 之空間凸曲線族（包含指數曲線、任意正冪曲線、雙曲曲線、對數二次曲線、以及四分之一圈圓柱螺旋線）。
2. **定理 3（$T_{\text{curve}}$ 之仿射度量崩潰定理與整數反例）**：證明 $T_{\text{curve}}$ 的成功是**真正的幾何度量現象**，而非純組合性質——我們構造出 **$n = 4$**（最小頂點數，即四面體）與 **$n = 5$**（$V=5, F=6$）的**精確整數座標**仿射循環多胞體反例，並通過零共用程式碼獨立驗證器認證其 $T_{\text{curve}}$ 嚴格自交，且可由 Bistar-Bridge 割法完美救援。

---

## 第一部分：定理 2（單調象限 ECT 凸曲線萬有展開定理）

**定理 2**：設 $\gamma(x) = (x, f(x), g(x))$ 為區間 $I \subseteq \mathbb{R}$ 上之 $C^3$ 空間曲線，滿足：
1. $f'(x)$ 與 $g'(x)$ 在 $I$ 上皆不變號；
2. $f''(x) \neq 0$、$g''(x) \neq 0$；
3. 三階 Wronskian 行列式 $W_3(x) = f''(x)g'''(x) - f'''(x)g''(x) \neq 0$ 在 $I$ 上處處成立。

則對**任意** $n \ge 4$、**任意**遞增參數 $x_1 < x_2 < \dots < x_n \in I$、以及**任意**可逆對角縮放 $\operatorname{diag}(\alpha, \beta, \lambda)$（$\alpha, \beta, \lambda \neq 0$），沿著曲線漢米爾頓路徑 $T_{\text{curve}}$ 剪開 $\operatorname{conv}\{\gamma(x_1), \dots, \gamma(x_n)\}$，**恆**產生嚴格無重疊且由脊線邊 $(v_1, v_n)$ 直線分離兩扇的平面展開圖。

### 純符號證明（Purely Symbolic Proof）
1. **組合結構（Pólya–ECT 定理）**：由 $W_3(x) \neq 0$ 與 $f'', g'' \neq 0$，函數組 $\{1, x, f(x), g(x)\}$ 在 $I$ 上構成一個**擴展完全切比雪夫系統（Extended Complete Chebyshev System, ECT）**，故任四點不共面且對偶組合結構與三維循環多胞體完全同構（Gale 雙扇結構）。
2. **割線曲線凸性與象限鎖定**：固定 $x_1$，對所有 $s > x_1$，單位射線 $\mathbf{u}(s) = \frac{\gamma(s) - \gamma(x_1)}{\|\gamma(s) - \gamma(x_1)\|}$ 在經 $y,z$ 座標反射正規化至第一卦限後，其投影位於平面 $X = 1$ 上。因 $f'',g''$ 不為零，兩個差商座標各自嚴格單調（可以一增一減，例如 $(x,\ln x,x^2)$）；又因任四點不共面，曲線上任三點不共線，所以它是單調函數的圖形，嚴格凸或嚴格凹。
3. **球面 Crofton 單調性上界**：曲線落在兩端點張成的軸對齊矩形內，且在弦的一側，所以被矩形的兩條邊（經過其中一個角 $P$）包住。兩端點和 $P$ 都在第一卦限且第一座標為 $1$，兩兩內積為正，故每條邊的球面長度小於 $\frac{\pi}{2}$。由球面 Crofton 凸弧周長單調性定理：
   $$\Theta_L < \frac{\pi}{2} + \frac{\pi}{2} = \pi$$
   同理，反轉參數方向後 $\Theta_U < \pi$ 亦成立。依雙星半平面分離引理，展開圖嚴格無重疊。$\blacksquare$

### 立即推論與 1,500 例實測驗證（`node src/certify_ect_and_affine.mjs`）

| ECT 曲線家族 | 參數曲線形式 | 實測數 | 通過率 | 最大觀測 $\Theta_L$ | 最大觀測 $\Theta_U$ |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **指數動差曲線** | $(\alpha e^{at}, \beta e^{bt}, \lambda e^{ct}),\; 0<a<b<c$ | 300 | **300/300** | $68.35^\circ$ | $21.94^\circ$ |
| **正冪動差曲線** | $(\alpha x, \beta x^p, \lambda x^q),\; 1<p<q, x>0$ | 300 | **300/300** | $113.67^\circ$ | $31.16^\circ$ |
| **雙曲曲線** | $(\alpha x, \beta \cosh x, \lambda \sinh x),\; x>0$ | 300 | **300/300** | $60.89^\circ$ | $25.88^\circ$ |
| **對數二次曲線** | $(\alpha x, \beta \ln x, \lambda x^2),\; x>0$ | 300 | **300/300** | $68.39^\circ$ | $39.12^\circ$ |
| **四分之一圈螺旋線** | $(R\cos\theta, R\sin\theta, c\theta),\; \theta \in (0, \frac{\pi}{2})$ | 300 | **300/300** | $42.65^\circ$ | $42.60^\circ$ |

視覺化圖檔：[ect_exponential_unfolding.svg](../results/ect_exponential_unfolding.svg)、[ect_helix_unfolding.svg](../results/ect_helix_unfolding.svg)

---

## 第二部分：定理 3（$T_{\text{curve}}$ 之仿射度量崩潰與整數反例）

> **2027-01-01 更正**：論文（定理 4）已換成新的精確例子，並用 Lean 4 驗證。下面是**舊例子**，保留作紀錄：n=4 跨內部邊 v2v3 橋接其實會重疊（跨 v1v2 才成功），n=5 的座標經過四捨五入。見 [ERRATA_2027-01-01.md](ERRATA_2027-01-01.md)。

**定理 3**：雖然 $T_{\text{curve}}$ 對所有標準循環多胞體與所有單調象限 ECT 曲線恆成立，但此性質**並非仿射不變**：在 **$n = 4$**（最小頂點數）與 **$n = 5$**（$V=5, F=6, E=9$）都存在凸仿射循環多胞體 $P = A \cdot C(t_1, \dots, t_n)$，使得 $T_{\text{curve}}$ 展開後**嚴格自交**；且當改以內部曲線邊 $(v_k, v_{k+1})$ 作為雙扇橋接（Bistar-Bridge）時，展開圖隨即恢復嚴格無重疊。

### 獨立認證報告（`node src/certify_affine_counterexample.mjs`）
**$n=4$**：頂點 $(0,0,0),(6,5,1),(3,2,0),(5,4,0)$ 是 $C(0,1,2,3)$ 的仿射像（矩陣見 [affine_tcurve_counterexample_n4.json](../results/affine_tcurve_counterexample_n4.json)）。上扇在 $v_4$ 的總扇角約 $288.98^\circ$，繞回來撞上下扇，穿透深度 `0.596`。任何四面體都是 $C(0,1,2,3)$ 的仿射像，所以這就是「有些四面體的路徑展開會重疊」。

**$n=5$**：我們將反例放大至整數座標（`scale = 100`，詳見 [ect_and_affine_discoveries.json](../results/ect_and_affine_discoveries.json)），並以**零共用程式碼獨立驗證器**完成認證：
- **拓撲與凸性**：$V = 5, E = 9, F = 6$，$V - E + F = 2$，全部頂點嚴格滿足凸半空間不等式。
- **$T_{\text{curve}}$ 嚴格自交認證**：獨立線段相交與嚴格點在三角形內檢測確認存在 `1` 對嚴格內部重疊面（最大穿透深度 `9.5724`）。
- **Bistar-Bridge 救援認證**：改以內部曲線邊橋接後，獨立驗證器確認嚴格重疊數為 **`0`**。

視覺化對比：
- 自交反例（$n=4$）：[affine_tcurve_counterexample_n4.svg](../results/affine_tcurve_counterexample_n4.svg)
- 自交反例（$n=5$）：[affine_tcurve_counterexample.svg](../results/affine_tcurve_counterexample.svg)
- Bistar-Bridge 救援成功：[affine_tcurve_rescued.svg](../results/affine_tcurve_rescued.svg)

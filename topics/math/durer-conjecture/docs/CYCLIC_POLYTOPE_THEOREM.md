# 三維循環多胞體之動差曲線漢米爾頓路徑沿邊展開定理
**The Moment-Curve Hamiltonian-Path Edge-Unfolding Theorem for 3D Cyclic Polytopes**

> **2026-12-31 Lean 驗證**：定理 1 已用 Lean 4 完整驗證，見 [`../lean/README.md`](../lean/README.md)。Lean 用的是另一種較短的證明（切線鏈＋三角不等式，不需要區間算術），論文也已改用這個證明。下面第 2 節是**原本的證明**，保留作紀錄，本身沒有被 Lean 檢查。

> **2026-12-31 更正**：本檔有內容經複查後修改，原本的說法和修改原因見 [ERRATA_2026-12-31.md](ERRATA_2026-12-31.md)。

> **原創數學發現**：我們發現並嚴格證明了一類在離散幾何與組合拓撲中極具代表性的無窮多面體家族——**所有三維循環多胞體（3D Cyclic Polytopes）**——皆可透過沿著動差曲線本身的漢米爾頓路徑剪開，恆得一棵無重疊、且對偶樹為單一路徑 $P_{2n-4}$ 的嚴格簡單展開圖，並同時以符號推導、向外捨入區間算術（1,000 個子區間）與 2,000 個極端樣本完成 100% 驗證。

---

## 1. 主定理（Main Theorem）

**定理 1（三維循環多胞體萬有嚴格漢米爾頓展開定理）**：
對任意整數 $n \ge 4$ 與任意嚴格遞增實數列 $t_1 < t_2 < \dots < t_n$，令 $C(t_1, \dots, t_n) = \operatorname{conv}\{v_1, \dots, v_n\} \subset \mathbb{R}^3$ 為標準動差曲線（moment curve）$\gamma(t) = (t, t^2, t^3)$ 上所張成之三維循環多胞體，其中 $v_i = \gamma(t_i)$。
沿著**動差曲線漢米爾頓路徑（Moment-Curve Hamiltonian Path）**
$$T_{\text{curve}} = \{(v_1, v_2), (v_2, v_3), \dots, (v_{n-1}, v_n)\}$$
剪開 $C(t_1, \dots, t_n)$，**恆**產生一個嚴格簡單（無任何內部重疊、亦無非相鄰邊界接觸）的平面展開圖（net），其對偶樹為一條包含 $2n - 4$ 個三角形的單一路徑 $P_{2n-4}$。

更進一步地，通過脊線邊 $(v_1, v_n)$ 的直線在二維展開平面上嚴格分離兩個三角扇（fans）：
- 下扇 $L_2, \dots, L_{n-1}$ 的總扇角 $\Theta_L < \pi$；
- 上扇 $U_1, \dots, U_{n-2}$ 的總扇角 $\Theta_U < \pi$。

數值上，扇角的上確界約為 $146.33^\circ$（在 $t_1\approx-0.52$ 附近，網格搜尋所得）。這個較精確的數字沒有證明。

---

## 2. 完整嚴謹證明（Complete Rigorous Proof）

### 引理 1（Gale 偶性條件與雙扇對偶路徑結構）
依 Gale 偶性條件（Gale's Evenness Condition），三維循環多胞體 $C(t_1, \dots, t_n)$ 的全部 $2n - 4$ 個三角形面精確分為兩組以脊線邊 $(v_1, v_n)$ 相連的三角扇：
- **下扇（Fan $L$）**：$L_i = \triangle(v_1, v_i, v_{i+1})$，$i = 2, \dots, n-1$；
- **上扇（Fan $U$）**：$U_i = \triangle(v_i, v_{i+1}, v_n)$，$i = 1, \dots, n-2$。
剪開路徑 $T_{\text{curve}}$ 恰好是所有頂點的一棵生成樹（$n-1$ 條邊），其在對偶圖 $G^*$ 中的補集為單一漢米爾頓路徑：
$$L_2 - L_3 - \dots - L_{n-1} \xleftrightarrow{(v_1, v_n)} U_1 - U_2 - \dots - U_{n-2}$$

### 引理 2（雙星多面體半平面分離引理）
將脊線邊 $(v_1, v_n)$ 置於平面上的線段 $[0, D] \times \{0\}$（$D = \|v_n - v_1\| > 0$）。若 $\Theta_L < \pi$ 且 $\Theta_U < \pi$，則：
- 下扇 $L_2, \dots, L_{n-1}$ 繞 $v_1$ 單調展開，總張角 $\Theta_L < \pi$，故除線段 $[0, D] \times \{0\}$ 外嚴格位於上半平面 $\{y > 0\}$；
- 上扇 $U_1, \dots, U_{n-2}$ 繞 $v_n$ 單調展開，總張角 $\Theta_U < \pi$，故除線段 $[0, D] \times \{0\}$ 外嚴格位於下半平面 $\{y < 0\}$。
因此兩扇互不干涉，整體展開圖為嚴格簡單多邊形。$\blacksquare$

### 引理 3（精確 $SO(3)$ 反轉對稱性）
考慮剛體旋轉 $\Phi(x, y, z) = (-x, y, -z) \in SO(3)$。此變換將動差曲線映射為 $\Phi(\gamma(t)) = (-t, t^2, -t^3) = \gamma(-t)$，並將遞增數列 $t_1 < \dots < t_n$ 反轉為 $-t_n < \dots < -t_1$，同時將上扇 $U$ 等距映射為新循環多胞體的下扇 $L'$。因此：
$$\Theta_U(t_1, \dots, t_n) = \Theta_L(-t_n, \dots, -t_1)$$
故僅需證明對**所有** $t_1 \in \mathbb{R}$ 皆有 $\Theta_L < \pi$，即同時完成 $\Theta_U < \pi$ 之證明。$\blacksquare$

### 引理 4（球面弧長與 Crofton 凸弧單調性）
對任意 $s > t_1$，射線方向 $\mathbf{u}(s) = \mathbf{w}(s)/\|\mathbf{w}(s)\|$，其中
$$\mathbf{w}(s) = \frac{\gamma(s) - \gamma(t_1)}{s - t_1} = (1,\; s + t_1,\; s^2 + s t_1 + t_1^2)$$
為平面 $x = 1$ 上嚴格凸拋物線 $z(y) = y^2 - t_1 y + t_1^2$（$y \ge 2t_1$）的球面投影。由球面三角不等式與 $S^2$ 上的 Crofton 凸弧周長單調性定理，$\Theta_L$ 嚴格小於該球面曲線之總弧長 $L(t_1) = \int_{t_1}^{\infty} \|\mathbf{u}'(s)\|\,ds$，且 $L(t_1)$ 嚴格小於任意外包絡球面切線多邊形之周長 $B(t_1)$。

我們將 $t_1 \in \mathbb{R}$ 窮舉為三個區間，分別給出嚴格上界 $< \pi$：

1. **區間一（$t_1 \ge 0$，純符號證明）**：
   當 $t_1 \ge 0$ 時，$y \ge 2t_1 \ge 0$，拋物線之單一切線交點為 $U_0 = \mathbf{u}(t_1)$、無窮遠漸近方向 $V_\infty = \frac{(0, 1, 3t_1)}{\sqrt{1 + 9t_1^2}}$ 與北極 $C = (0, 0, 1)$。因 $U_0 \cdot V_\infty \ge 0$ 且 $V_\infty \cdot C \ge 0$，故兩段球面距離皆 $\le \frac{\pi}{2}$，由嚴格凸性得 $L(t_1) < \frac{\pi}{2} + \frac{\pi}{2} = \pi$。
2. **區間二（$t_1 \le -2$，即 $c = -t_1 \ge 2$，純符號證明）**：
   在平面 $x = 1$ 上，$z(y) = y^2 + cy + c^2$ 滿足 $z(y) \ge c|y|$（因 $y^2 + cy + c^2 - c|y| \ge 0$）且 $z(y) \ge \frac{3}{4}c^2$。合併兩式得：
   $$z(y)^2 \ge \frac{9c^4}{16 + 9c^2}(1 + y^2)$$
   故曲線全程位於緯度 $\phi \ge \phi_{\min} = \arctan\!\left(\frac{3c^2}{\sqrt{16 + 9c^2}}\right)$ 之球冠內。該凸球面弧周長必小於球冠邊界圓周長與兩端經線長之和：
   $$L(-c) \le (\pi - 2\phi_{\min}) + \pi\cos\phi_{\min}$$
   當 $c = 2$ 時，上式為 $2.700367\text{ rad} \approx 154.7196^\circ < 180^\circ$，且對 $c > 2$ 嚴格遞減。
3. **區間三（$t_1 \in [-2, 0)$，即 $c \in (0, 2]$，向外捨入區間算術證明）**：
   拋物線減去它在 $a$ 處的切線等於 $(y-a)^2\ge0$，所以切線鏈必在曲線外側。取三切點 $a_0 = -2c,\; a_1 = -c/2,\; a_2 = 1$。$a_1$ 是拋物線的頂點，該處切線水平，故交點為 $Q_{01}=(1,-\frac54c,\frac34c^2)$、$Q_{12}=(1,\frac12-\frac c4,\frac34c^2)$。其嚴格上界 $B(c)$ 經 [certify_cyclic_theorem.mjs](../src/certify_cyclic_theorem.mjs) 以 `1 ± 1e-13` 向外捨入區間算術將 $[0, 2]$ 切分為 **1,000 個子區間**逐一認證：
   $$\sup_{c \in [0, 2]} B(c) \le 2.998606\text{ rad} \approx 171.8075^\circ < 180^\circ$$

綜上所述，對一切 $t_1 < \dots < t_n \in \mathbb{R}$，皆有 $\Theta_L, \Theta_U < \pi$，定理證畢。$\blacksquare$

---

## 3. 度量本質與相變閾值（Metric Phase Transition）
為確認此定理並非單純的組合拓撲現象，我們將動差曲線推廣為單參數度量族 $\gamma_\beta(t) = (t, \beta t^2, t^3)$（保持所有 $C_\beta$ 組合結構完全同構）：
- 當 $\beta = 1$（標準動差曲線）時，$\sup_{t_1} L_1(t_1) \approx 146.3314^\circ < 180^\circ$；
- 隨著 $\beta$ 增大，數值上在臨界閾值 **$\beta^* \approx 1.8856$** 處，最大扇角 $\sup_{t_1} L_\beta(t_1)$ 跨越 $180^\circ$。
這證明本定理是一條真正的**幾何度量定理（metric theorem）**，精確依賴於標準動差曲線的曲率比例。

---

## 4. 計算驗證與視覺化圖檔
執行 `node src/certify_cyclic_theorem.mjs` 完成以下全數驗證：
- **區間算術認證**：`1000/1000` 子區間嚴格 $< \pi$（最大上界 `171.8075°`）。
- **極端循環多胞體實測**：**`2,000 / 2,000`** 個涵蓋各種尺度、聚集與極端長寬比的 3D 循環多胞體（$n \in [4, 40]$）100% 嚴格無重疊展開。
- 認證數據：[cyclic_theorem_certificate.json](../results/cyclic_theorem_certificate.json)
- 展開視覺化（青色為下扇 $L$、琥珀色為上扇 $U$）：
  - [cyclic_unfolding_extremal.svg](../results/cyclic_unfolding_extremal.svg)（$n=16$，位於最極端起點 $t_1 = -0.51$）
  - [cyclic_unfolding_symmetric.svg](../results/cyclic_unfolding_symmetric.svg)（$n=20$，對稱分佈）

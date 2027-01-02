---
title: 論文定理 1 到 6 與兩個命題的 Lean 4 形式化驗證（定理 6 是部分驗證）
date: 2027-01-02
source: claude
topic: math/durer-conjecture
status: verified
---

# 論文定理與命題的 Lean 4 驗證

（編號照論文：定理 3 是半圈螺旋線，定理 4 是仿射反例，定理 5 是四面體，定理 6 是五個頂點。）

**結論：定理 1 到 5、命題 1 和命題 2 都成立，已由 Lean 完整驗證。定理 6 只驗證了一部分：角度和分類有驗證，「重疊就有洞」沒有。** 沒有 `sorry`，通過 `leanchecker` 的核心重查，只用到 Lean 的三條標準公理（`propext`、`Classical.choice`、`Quot.sound`）。

論文（[`paper/durer_cyclic_unfolding.tex`](../paper/durer_cyclic_unfolding.tex)）的 Theorem 1 到 5 和 Proposition 1、2 用的就是這裡的證明，不需要區間算術、積分或 Crofton 定理。定理 2 也不需要引用 Pólya 定理。論文原本的舊證明在 [`paper/archive/`](../paper/archive/)（[定理 1](../paper/archive/theorem1_original_proof.tex)、[定理 2](../paper/archive/theorem2_original_proof.tex)、[定理 3](../paper/archive/theorem3_original_proof.tex)、[命題 1](../paper/archive/proposition1_original_proof.tex)），沒有被 Lean 檢查過。

## 驗證了什麼

### 定理 1（動差曲線）

設 `n ≥ 3`、`t 0 < t 1 < … < t n`，頂點是動差曲線 `γ(s) = (s, s², s³)` 上的 `n + 1` 個點（注意：這裡編號從 0 開始，論文從 1 開始）。

主定理是 [`moment_curve_unfolding`](CyclicUnfolding/Main.lean)，包含三件事：

1. **面**：多胞體的三角形面恰好是 `0, i, i+1`（下扇）和 `i, i+1, n`（上扇）。另外 `not_coplanar` 證明沒有四點共面，所以每個面都是三角形。
2. **表面**：這兩扇三角形的聯集恰好是整個多胞體的表面（`frontier (convexHull …) = fans …`）。
3. **展開圖**：沿路徑 `γ(t 0), γ(t 1), …, γ(t n)` 剪開後，存在平面上的擺法 `P`、`Q`，滿足：
   - 每個平面三角形都和對應的面全等。
   - 兩扇沿著邊 `0 n` 接在一起。
   - 任兩個三角形只在共用的邊或頂點相交，其他地方完全不碰。每一對的交集都有精確寫出，見 [`IsSimpleNet`](CyclicUnfolding/Net.lean)。

論文裡的扇角結論是單獨兩條定理：`lower_fan_angle_lt_pi` 和 `upper_fan_angle_lt_pi`（[`Fan.lean`](CyclicUnfolding/Fan.lean)），兩側的總扇角都嚴格小於 180°。

### 定理 2（單調凸曲線）

設 `f`、`g` 在區間 `I` 上三次連續可微，`f'`、`g'` 不變號，`f''`、`g''` 和 `f''g''' - f'''g''` 在 `I` 上都沒有零點。取 `n ≥ 3`、`x 0 < … < x n` 在 `I` 裡、`a, b, c ≠ 0`，以及任一線性等距變換 `e`（對應論文的「在某個正交座標系裡」）。頂點是 `e (a·x i, b·f(x i), c·g(x i))`。

主定理 [`ect_curve_unfolding`](CyclicUnfolding/ECT.lean) 的結論和定理 1 一樣：面恰好是那兩扇三角形，沿曲線順序剪開得到 `IsSimpleNet`。區間可以是開的、閉的或無界的，端點用單側導數。

- `monotone_ect_unfolding` 是導數寫成明確函數的版本，條件更弱：不要求三階導數連續。
- 論文推論的五個曲線族也都驗證了（[`Families.lean`](CyclicUnfolding/Families.lean)）：`power_unfolding`、`exp_unfolding`、`hyperbolic_unfolding`、`log_quadratic_unfolding`、`quarter_helix_unfolding`。這同時說明定理的條件真的有例子滿足。

### 定理 3（半圈螺旋線）

設 `R, c > 0`、`n ≥ 3`、`θ 0 < … < θ n`，而且 `θ n - θ 0 ≤ π`。頂點是 `(R cos θ i, R sin θ i, c·θ i)`。

主定理 [`half_turn_helix_unfolding`](CyclicUnfolding/Helix.lean) 的結論和前兩個定理一樣。論文的扇角上界也一起驗證了：`helix_lower_fan` 和 `helix_upper_fan` 證明兩側扇角都嚴格小於 `π/2 + arctan(cπ/(2R))`，`helix_bound_lt_pi` 證明這個上界小於 `π`。

### 定理 4（仿射反例）

主定理 [`affine_breakdown_four` 和 `affine_breakdown_five`](CyclicUnfolding/Affine.lean) 各給出一個整數頂點的多胞體，它恰好是 `A · C(t)`，`det A > 0`，而且：

- **沿曲線剪開必定重疊**（[`PathCutFails`](CyclicUnfolding/Overlap.lean)）：攤平的方式存在，而**每一種**攤平方式都有兩個三角形內部相交。所以不存在定理 1 那種簡單展開圖。
- **跨內部邊橋接就成功**（[`IsSimpleBridgeNet`](CyclicUnfolding/Overlap.lean)）：改成沿邊 `1 2`（論文的 v2v3）接合兩扇，就得到簡單展開圖，任兩個三角形恰好交在它們共用頂點的凸包。

「每一種」靠的是一條通用定理 [`IsUnfolding.unique`](CyclicUnfolding/Layout.lean)：同一種剪法的攤平方式在全等意義下唯一。

例子和 2026-12-31 版論文的不同，原因見 [`../docs/ERRATA_2027-01-01.md`](../docs/ERRATA_2027-01-01.md)。

### 命題 1（星狀引理）

設凸多面體的頂點 `D` 和其他所有頂點都相鄰，`V` 是其他頂點的集合（至少 3 個）。條件 [`AdjacentToAll`](CyclicUnfolding/Star.lean) 的意思是：對每個 `x ∈ V`，都有一個線性函數恰好只在 `D` 和 `x` 取到最大值，也就是線段 `D x` 是一條邊。

主定理 [`spanning_star`](CyclicUnfolding/Star.lean) 證明：

1. **順序**：`V` 可以列成 `w 0, …, w m`，繞著 `D` 排一圈。
2. **表面**：三角形 `w l, D, w (l+1)`，加上不含 `D` 的那些面的一個三角剖分 `T`，恰好是整個表面，而且彼此沒有共同的內部點。面不必是三角形。
3. **可以攤平**：剪開 `D` 的所有邊後，攤平的方式存在（`IsStarUnfolding`）。
4. **不重疊**：**每一種**攤平方式裡，任兩個三角形的內部都不相交。

過程中證明了更強的 [`IsStarUnfolding.expand`](CyclicUnfolding/StarNet.lean)：攤平後，表面上任兩點的平面距離都不小於原本的空間距離。

### 命題 2（橋接分離）

設 `n ≥ 3`，`v 0, …, v n` 中所有含 `v 0` 或 `v n` 的遞增四點組方向都一致（[`Bistar`](CyclicUnfolding/Bridge.lean)）。`Bistar.frontier_eq_fans` 證明這時表面恰好是上下兩扇三角形。循環多胞體和它的任何仿射像都符合（`Alternating.bistar`）。

沿環 `v 0, v 1, …, v n, v 0` 剪開，只留一條邊 `e`。主定理 [`bridge_separation`](CyclicUnfolding/Bridge.lean)：如果 `e` 在兩扇各自攤平後的凸包邊界上，那麼

- 兩扇可以沿 `e` 接起來，一扇在一側；
- 不管怎麼接，全部 `2(n-1)` 個三角形的內部兩兩不相交。

`exists_lowerFan` 和 `exists_upperFan` 證明兩扇各自的攤平方式存在。扇角可以超過 180°。

### 定理 5（四面體，Bistar-Bridge 猜想的 n = 4）

設 `v 0, v 1, v 2, v 3` 是四面體的頂點（只假設仿射獨立，順序任意）。主定理 [`tetrahedron_zipper`](CyclicUnfolding/Tetra.lean) 證明：沿環 `v 0, v 1, v 2, v 3, v 0` 剪開時，一定有一條邊 `k` 可以留著不剪，使得

- 攤平的方式存在；
- **每一種**攤平方式都是簡單多邊形（`IsSimpleTetraNet`）：每一半的兩個三角形恰好交於共同邊，兩半的凸包恰好交於留著的那條邊。

頂點順序任意，所以四面體的三個漢米爾頓環都適用。「四個面排成一條鏈」只在論文用一句話說明，沒有寫成 Lean 敘述。

### 定理 6（五個頂點，Bistar-Bridge 猜想的 n = 5）：部分驗證

設 `v 0, …, v 4` 是三角雙錐的頂點，`v 1`、`v 3` 是不相鄰的兩個（`Bistar 4`）。論文證明：沿環 `v 0, …, v 4` 剪開時，邊 `v 0 v 4`、`v 0 v 1`、`v 3 v 4` 至少有一條可以留著不剪，使得攤平後不重疊。證明分兩步：

1. **重疊就有洞**（論文的引理 5）：兩半沿一條邊接起來如果重疊，它們的邊界會圍出一個多邊形的洞，洞的每個內角都由兩半的角度決定。**這一步沒有寫成 Lean，只有紙上證明。**
2. **三條邊不可能同時都有洞**：這一步由 Lean 驗證，主定理是 [`Bistar.no_three_holes`](CyclicUnfolding/Holes.lean)。

[`IsHole`](CyclicUnfolding/Holes.lean) 就是第 1 步的結論：經過的頂點數、洞的內角和，以及洞是三角形時的兩個長度條件。`Bistar.no_three_holes` 對空間中真正的五個點成立，沒有其他假設。過程中也證明了三稜或四稜凸角錐的面角和小於 360°（[`VertexSum.lean`](CyclicUnfolding/VertexSum.lean)）。

## 沒有涵蓋的部分

- 定理 6 的「重疊就有洞」（論文的引理 5）只有紙上證明。所以「五個頂點一定有這種展開」這句話還沒有被 Lean 完整驗證。
- Bistar-Bridge 猜想在 `n ≥ 6` 還沒有證明，命題 2 只說「凸包條件成立時會成功」。
- 命題 1、2 的「不重疊」是指內部不相交，攤平後的邊界可能互相碰到。定理 1 到 5 比較強，連邊界都不碰。
- 「面恰好是那兩扇三角形」反過來推出 `Bistar` 條件，只在論文用一句話說明，沒有在 Lean 證明。
- 扇角上確界約 146.33° 只是數值結果，沒有證明。
- 相變閾值 β* 只是數值結果，不在這裡。
- 定理 3 的上界不是最好的。數值上，半圈螺旋線的扇角上確界是 90°（`c/R → 0` 時趨近），沒有證明。

## 定理 1 的證明概要

從頂點 `γ(a)` 看出去，`γ(s)` 的方向是 `w(s) = (1, s+a, s²+sa+a²)`，在平面 `x = 1` 上走出一條拋物線。

1. **切線交點有簡單公式**：拋物線在 `s`、`r` 兩點的切線交於 `T(s,r) = (1, (s+r)/2+a, sr+a(s+r)/2+a²)`。固定一個變數時，它對另一個變數是一次式。
2. **切線鏈收縮**：對 `s ≤ r ≤ p`，`∠(w(s),w(r))` 加上從 `r` 到 `p` 的切線鏈角度，不超過從 `s` 到 `p` 的切線鏈角度。只用到角度的三角不等式，以及同一平面上角度可以相加。
3. **只剩四個角**：所以整個扇角不超過一條切線鏈的角度和。起點 `a ≥ 0` 時直接小於 180°。`a = -c < 0` 時，`c ≤ 1` 取切點 `c/2, 1+c`，`c ≥ 1` 取切點 `c/2, 3c/2`，都只剩四個角。
4. **四個角相加**：用反餘切的加法公式分成兩組。`c ≤ 1` 時以餘切值 `(3-4c)/5` 當分界，剩下兩個單變數多項式不等式，改寫成係數全為正的形式就得證。
5. **上扇**：由旋轉 `(x,y,z) ↦ (-x,y,-z)` 化為下扇。

## 定理 2 的證明概要

1. **四點不共面**：如果曲線上有四點共面，就有一個 `1, x, f, g` 的組合在四個點為零。連用兩次 Rolle 定理，`g''/f''` 會在兩個不同的點取相同的值；再用一次，它的導數有零點，和 `f''g''' - f'''g'' ≠ 0` 矛盾。
2. **方向一致**：所有遞增的四點組構成一個凸集合，四面體的有號體積在上面連續而且沒有零點，所以符號固定。面的列表由此得到，不需要引用 Pólya 定理。
3. **凸鏈收縮**（`chain_le`）：方向 `p 0, …, p m` 排成凸鏈，而且落在三角形 `p 0, P, p m` 裡，那麼相鄰夾角的和不超過 `∠(p 0, P) + ∠(P, p m)`。做法是對長度歸納：把線段 `p 0 → p 1` 延長到 `P` 到 `p m` 的邊上，交點當新的角落。只用角度的三角不等式和同平面角度相加，不需要積分。
4. **選角落**：從一個頂點看出去，方向是 `(a, b·F, c·G)`，`F`、`G` 是割線斜率，嚴格單調而且不變號。外接矩形兩個角落的其中一個可以當 `P`。相關向量的內積都是正的，所以兩個角都小於 90°，總和小於 180°。
5. **攤平**：`unfolding_of_alternating` 對任何「四點方向一致、兩側扇角小於 180°」的點列都成立，三個定理共用。

## 定理 3 的證明概要

1. **方向一致**：把參數平移到以 0 為中心的半圈，`cos'' = -cos` 在區間內部沒有零點，`f''g''' - f'''g'' = 1`，所以定理 2 的 Rolle 論證可以直接用。那裡的非零條件只需要在區間內部成立。符號用一組對稱的點（±60°、±90°）算出來是正的。
2. **角落是水平指向軸的方向**：設第一個頂點在 `θ = 0`。從它看出去，轉了 `φ` 的頂點方向是 `(R(cos φ - 1)/φ, R sin φ/φ, c)`。取 `D = (-1, 0, 0)` 當角落，也就是從第一個頂點水平指向螺旋軸的方向。因為 `sin φ/φ` 在 `(0, π]` 上嚴格遞減，凸鏈收縮引理的條件剛好都成立。
3. **上界**：把鏈延長到 `φ = π`。第一段和 `D` 的夾角小於 90°，`D` 和終點方向的夾角恰好是 `arctan(cπ/(2R))`。
4. **上扇**：由旋轉 `(x,y,z) ↦ (x,-y,-z)` 化為下扇。

## 定理 4 的證明概要

1. **挑例子**：選每個面的面積都是有理數、且有一條邊長平方是兩個平方數之和的整數多胞體。這樣兩種剪法的平面座標全部是有理數，所有檢查都是精確算術。
2. **唯一性**：一個三角形的位置，加上鄰居在共用邊的哪一側，就決定鄰居的位置。所以任兩種攤平方式只差一個平面運動，檢查一種就夠。
3. **重疊**：寫出一個點在兩個三角形裡的重心座標，全部嚴格為正。
4. **橋接展開圖**：每一對三角形都給一條分離直線，它和兩個三角形最多只碰在共用的頂點或邊。

## 命題 1 的證明概要

論文原本引用 Aronov–O'Rourke 的星狀展開定理再取極限。這裡換成直接的證明：

1. **化為頂點**：兩點用重心座標表示時，「平面距離平方減空間距離平方」是各對頂點的同一個量的加權和，權重非負。所以只要檢查頂點對頂點。
2. **切一刀**：取通過 `D` 和兩個頂點的平面（其中一點是 `D` 的像時，改成通過 `D`、那條底邊的中點和另一個頂點）。這個平面和剪開的邊只交在 `D` 或那兩個頂點，所以截面多邊形上有一段弧完全留在展開圖裡。
3. **攤平只會變直**：弧在空間中是凸的。攤平後每段長度不變，每個轉角的大小不超過原本的轉角，因為方向和邊的夾角不變，再用角度的三角不等式。
4. **臂引理**：轉角變小（允許反向，但不超過原本大小）時，兩端距離不會變短。這是 Cauchy 臂引理的推廣，O'Rourke 2001 年的論文有這個版本，這裡在 `Arm.lean` 另外寫了證明。
5. **所以不重疊**：如果攤平後兩點重合，空間中也重合，那就是同一個三角形。

## 命題 2 的證明概要

1. **一扇自己不重疊**：下扇是「剪開 `v n` 的所有邊」那個展開圖的一部分，上扇是 `v 0` 的。所以直接用命題 1 的距離不等式。
2. **兩扇互不重疊**：`e` 在凸包邊界上，所以整扇都在 `e` 所在直線的同一側。兩扇分在兩側，內部就不相交。

## 定理 5 的證明概要

1. 剪開整個環後，兩半各自攤平成四邊形 0123，可能是凹的。下半由對角線 02 分成兩個三角形，上半由對角線 13 分成兩個。
2. 用 [ijk] 表示有向面積。四邊形兩種切法的總面積相同：[012] + [023] = [123] + [013]。
3. 下半的左邊為正，所以 [123] 或 [013] 為正。前者讓邊 12、23 的另外兩個頂點都嚴格在同一側，後者讓邊 30、01 如此。
4. 上半同理，得到「01、12」或「23、30」。
5. 四種組合都有一條共同的邊。沿它接起來，兩半就在直線的兩側，只碰到這條邊。
6. 每一半的攤平方式只差一個剛體運動，所以這條邊的選擇不依賴攤平方式。

這個論證不能直接推廣：5 個頂點起，兩扇可能沒有共同的凸包邊。

## 定理 6 第 2 步的證明概要

1. 設 `L i`、`U i` 是下半、上半在 `v i` 的角度。兩邊的總和都是 540°，每個頂點 `L i + U i < 360°`，再加上幾個來自三角形內角和、角度三角不等式的關係（`HalfAngles`）。
2. 洞的內角和公式排除大部分的可能，只剩三型：三角形（A）、同一半經過兩個頂點的四邊形（B）、兩半共經過三個頂點的五邊形（C）。
3. 假設三條邊都有洞。由對稱性，可以設第一個洞在 `v 0`。三種情況各自對其餘兩條邊的所有型別用線性不等式排除。
4. 只有一種組合需要多一個事實：兩個三角形的洞共用 `v 2` 的角時，它們都落在同一個平面三角形裡。Lean 用正弦定理的形式證明這件事（`corner`）。

## 表面的證明概要

[`frontier_eq_fans`](CyclicUnfolding/Boundary.lean)：表面上的點有支撐平面（Hahn–Banach 定理）。平面碰到的頂點不超過三個；碰到三個就是面；碰到兩個時，五點的仿射相依關係排除「兩個都不是端點、又不相鄰」的情形，其餘情形都落在某個三角形裡。

| 檔案 | 內容 |
|---|---|
| `Angle.lean` | 角度相加、反餘切上界（一般工具） |
| `Chain.lean` | 切線鏈與收縮步驟 |
| `Bound.lean` | 起始角度和小於 180° |
| `Fan.lean` | 上下兩扇的扇角定理 |
| `ConvexChain.lean` | 凸鏈收縮引理 |
| `Facets.lean` | 面的刻畫（三維的 Gale 偶性條件），適用任何方向一致的點列 |
| `Boundary.lean` | 表面就是兩扇三角形的聯集 |
| `Net.lean` | 平面三角形、扇形引理、`IsSimpleNet` 的定義 |
| `Unfold.lean` | 共用的展開定理 `unfolding_of_alternating` |
| `Main.lean` | 定理 1 |
| `MonotoneFan.lean` | 單調凸鏈的扇角小於 180° |
| `Chebyshev.lean` | Rolle 論證、方向一致、割線斜率單調 |
| `ECT.lean` | 定理 2 |
| `Families.lean` | 定理 2 推論的五個曲線族 |
| `Helix.lean` | 定理 3 |
| `Layout.lean` | 可能重疊的攤平方式、全等意義下的唯一性 |
| `Overlap.lean` | 「剪法失敗」和橋接展開圖的定義與工具 |
| `Affine.lean` | 定理 4 的兩個例子 |
| `Arm.lean` | 臂引理的推廣，寫成沿著弧前進時保持的不變量 |
| `StarArc.lean` | 弧穿過一個三角形 |
| `StarExpand.lean` | 弧穿過整個三角剖分，頂點之間的距離不變短 |
| `StarFaces.lean` | 不含 `D` 的面的三角剖分存在、所有三角形合起來是表面 |
| `StarNet.lean` | 任兩點的距離不變短、不重疊、攤平方式存在 |
| `Star.lean` | 頂點的環狀順序、命題 1 |
| `Bridge.lean` | 命題 2 |
| `Tetra.lean` | 定理 5 |
| `VertexSum.lean` | 三稜、四稜凸角錐的面角和小於 360° |
| `Holes.lean` | 定理 6 的角度與分類部分 |

## 重現

需要 [elan](https://github.com/leanprover/elan)。版本固定在 Lean 4.37.0 和 Mathlib v4.37.0，下載的 Mathlib 快取約數 GB。

```bash
cd topics/math/durer-conjecture/lean
lake exe cache get
lake build
lake env lean Check.lean    # 列出公理，並代入一個具體例子
```

定義是否如實描述「攤平」，另外用不共用程式碼的 Python 檢查過：

```bash
python3 topics/math/durer-conjecture/tests/sanity_lean_statement.py
```

它照 `IsSimpleNet` 的定義重新算出平面座標，在 1,455 組隨機參數上沒有發現重疊。兩個對照組都有抓到重疊：本專案已知會重疊的仿射反例，以及故意把上扇擺到同一側的 200 組。

定理 2 另有一支（約 40 秒）：

```bash
python3 topics/math/durer-conjecture/tests/sanity_lean_theorem2.py
```

它在五個曲線族上跑約 4 萬組隨機參數，檢查面的列表、扇角和重疊，沒有失敗。對照組：拿掉「單調」條件後，1,500 組裡有 82 組扇角達到或超過 180°；把兩個頂點對調，面的檢查也會失敗。

定理 3 也有一支（約 25 秒）：

```bash
python3 topics/math/durer-conjecture/tests/sanity_lean_theorem3.py
```

它跑約 2.7 萬組隨機螺旋線，檢查面的列表、扇角上界和重疊，沒有失敗。對照組：跨度改成 1.8π 後，500 組全部超過上界。

定理 4 的檢查直接讀 `Affine.lean` 裡的數字，用精確分數和另一種方法（多邊形裁切）重做一次：

```bash
python3 topics/math/durer-conjecture/tests/sanity_lean_theorem4.py
```

定理 5 的一支（約 45 秒）：

```bash
python3 topics/math/durer-conjecture/tests/sanity_lean_tetrahedra.py
```

- 四面體：約 8.6 萬組（四面體和環），每組都找得到共同的邊，沿它接起來都不重疊。對照組：改用其他邊，15.0 萬次裡有 1.5 萬次重疊。
- 定理沒有涵蓋的 5 到 9 個頂點：約 3.7 萬個隨機雙星多面體裡有 272 個（0.7%）沒有共同的凸包邊，但「面排成鏈」的三種接法裡都至少有一種不重疊。

定理 6 的一支（約 45 秒）：

```bash
python3 topics/math/durer-conjecture/tests/sanity_lean_five_vertices.py
```

- 約 9.2 萬組（三角雙錐和環），三條邊的接法從來沒有同時失敗。對照組：固定只用其中一條邊，約 10% 到 14% 會重疊。
- 沒有寫成 Lean 的那一步：約 3.2 萬個重疊的攤平方式，沿兩半的邊界實際走一遍，每一個都找得到洞，符合 `IsHole`，而且只有 A、B、C 三型。
- `HalfAngles` 的關係全部成立。對照組：把環上兩個頂點對調，就有一半以上不成立。

兩個命題也有一支（約 45 秒）：

```bash
python3 topics/math/durer-conjecture/tests/sanity_lean_propositions.py
```

- 命題 1：約 3.8 萬個隨機多面體，沒有重疊，也沒有任何頂點距離變短。對照組：同樣的多面體改用隨機生成樹剪開，有 1,203 個重疊。
- 命題 2：約 4.7 萬條符合凸包條件的邊，全部不重疊，其中 1,543 條的扇角超過 180°，671 條來自「雙星但不是循環順序」的多面體。對照組：不符合凸包條件的 3.7 萬條邊裡有 1,553 條重疊。

每次跑的數量會隨機器速度變動。

## 論文與 Lean 的對照

| 論文 | Lean |
|---|---|
| Proposition 1 的環狀順序 | `exists_cyclic_order` |
| Proposition 1 的化為頂點 | `norm_bary_le` |
| Proposition 1 的截面和臂引理 | `Inv.start`、`Inv.step`、`Inv.finish`、`Triang.expand_vertex`、`Triang.expand_flap`、`Triang.expand_root` |
| Proposition 1 | `cone_star`、`spanning_star` |
| Theorem 5 的式 (4) | `cr_quad` |
| Theorem 5 的共同邊 | `IsLowerFan.free`、`IsUpperFan.free`、`exists_free` |
| Theorem 5 | `IsZipper.isSimpleTetraNet`、`tetrahedron_zipper` |
| Theorem 6 的式 (5)–(7) | `angle_sum3_lt`、`angle_sum4_lt`、`triangle_angles`、`Bistar.halfAngles` |
| Theorem 6 的洞的類型（式 (8) 之後） | `IsHole`、`IsHole.types` |
| Theorem 6 的式 (9) | `corner`、`TypeA.corner` |
| Theorem 6 的分類討論 | `HalfAngles.aux`、`HalfAngles.no_three_holes`、`Bistar.no_three_holes` |
| Lemma 5（重疊就有洞） | 沒有 Lean 版本 |
| Proposition 2 | `IsLowerFan.disjoint`、`IsUpperFan.disjoint`、`exists_hinge`、`bridge_separation` |
| Lemma 1（面的列表） | `isFacet_iff`、`not_coplanar_of_vol`、`not_coplanar`、`frontier_eq_fans` |
| Lemma 2（兩扇分開） | `fan_inter`、`isSimpleNet` |
| 式 (1)（距離不變短） | `IsStarUnfolding.corner_le`、`IsStarUnfolding.expand` |
| 式 (2)（同平面角度相加） | `angle_add_eq_of_between` |
| 式 (3)（反餘切加法） | `acot_add_acot_le` |
| Lemma 3（切線鏈收縮） | `angle_add_G_le`、`angle_add_H_le` |
| 情況 `a ≥ 0` | `H_lt_pi` |
| 情況 `0 < c ≤ 1`、`c ≥ 1` | `start_lt_pi_of_le_one`、`start_lt_pi_of_one_le` |
| `I(c) ≥ 0`、`J(c) ≥ 0` | `poly_I`、`poly_II` |
| Theorem 1 | `lower_fan_angle_lt_pi`、`upper_fan_angle_lt_pi`、`moment_curve_unfolding` |
| Lemma 4（凸鏈收縮） | `chain_le` |
| Theorem 2 的 Step 1（方向一致） | `planar_ne_zero`、`ChebyshevCurve.vol_ne_zero`、`ChebyshevCurve.exists_orientation` |
| Theorem 2 的 Step 2（割線斜率） | `exists_slope_sign`、`slope_mul_slope_nonneg`、`vol_crv_eq` |
| Theorem 2 的 Step 3（角落） | `det3_dir`、`monotone_chain_lt_pi` |
| Theorem 2 | `ect_curve_unfolding`、`monotone_ect_unfolding` |
| Theorem 2 的推論 | `Families.lean` 的五條定理 |
| Theorem 3 的 Step 1（方向一致） | `chebyshevCurve_helix`、`vol_helix_pos` |
| Theorem 3 的 Step 2（方向和 `D`） | `angle_helix`、`sinc_lt` |
| Theorem 3 的 Step 3（上界） | `helix_chain_lt`、`helix_lower_fan`、`angle_helix_neg`、`helix_upper_fan`、`helix_bound_lt_pi` |
| Theorem 3 | `half_turn_helix_unfolding` |
| Theorem 4 的唯一性 | `IsUnfolding.unique`、`IsSimpleNet.isUnfolding` |
| Theorem 4 的平面座標 | `curveP₄`、`curveQ₄`、`bridgeP₄`、`bridgeQ₄`，以及 `₅` 的版本 |
| Theorem 4 | `affine_breakdown_four`、`affine_breakdown_five` |

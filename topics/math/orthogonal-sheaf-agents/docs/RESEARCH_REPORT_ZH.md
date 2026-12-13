# 相關盲點下的橫截細胞層（Transverse Cellular Sheaf）多代理放大、探索收縮重啟與上下文壓縮相變理論

**研究目錄**：`topics/math/orthogonal-sheaf-agents/`  
**工具包與實戰手冊**：[sheaf_amplifier.mjs](../src/sheaf_amplifier.mjs)、[AI_AMPLIFICATION_PLAYBOOK_ZH.md](./AI_AMPLIFICATION_PLAYBOOK_ZH.md)  
**可重現驗證腳本**：[track1_consensus_impossibility.mjs](../src/track1_consensus_impossibility.mjs)、[track2_sheaf_coboundary_theory.mjs](../src/track2_sheaf_coboundary_theory.mjs)、[track2b_noisy_sheaf_laplacian.mjs](../src/track2b_noisy_sheaf_laplacian.mjs)、[track3_exploration_contraction_stopping.mjs](../src/track3_exploration_contraction_stopping.mjs)、[track3b_context_rate_distortion.mjs](../src/track3b_context_rate_distortion.mjs)、[track4_benchmark_oracle.mjs](../src/track4_benchmark_oracle.mjs)、[track4_score_live_experiments.mjs](../src/track4_score_live_experiments.mjs)

---

## 0. 執行摘要與誠實性總表（Epistemic Status Ledger）

本研究旨在解決「如何從數學根源上讓 AI 多代理系統在**沒有外部正確答案神諭（Zero-Oracle）**且**單一模型存在結構性共同盲點**時，依然實現指數級可靠性放大」的核心問題。我們系統性地推導、反證並以雙精度／有限域精確代數與真實盲測多代理子實驗（共計 **14 道高難度離散與組合數學題、超過 80 次獨立盲測子代理呼叫**）檢驗了四大支柱理論。

秉持嚴格的科學誠實原則，下表對每一項核心命題標註其真實證據狀態（特別包含**被我們自己親手推翻的 3 個直覺猜想**與**真實實驗中捕獲的 1 個錨定碰撞失敗案例**）：

| 編號 | 命題 / 發現 | 狀態標籤 | 核心定量結果 / 驗證腳本 |
| :--- | :--- | :--- | :--- |
| **定理 1.1 & 推論 1.2** | 相關盲點下的無限多數決精確最壞下界 $L^*(\mu, \rho)$ 與退化門檻 $\rho_{\text{deg}}(\mu) = (1 - 1/(2\mu))^2$ | **已嚴格證明 + 機器精度對偶驗證** | 361 組 $(\mu,\rho)$ 強對偶間隙 $\le 2.66 \times 10^{-15}$；$\mu=0.60$ 時僅需 $\rho > 2.78\%$ 多數決即可劣於單次呼叫（[track1_consensus_impossibility.json](../results/track1_consensus_impossibility.json)） |
| **定理 1.3** | 超線性從眾（$q > 1$）多代理辯論的諂媚鞍點 $u_{\text{crit}} = 1 - (\gamma_T / \sigma)^{1/(q-1)}$ 與有限群體隨機共振峰 | **已嚴格證明 + 精確馬可夫鏈驗證 + 推翻單調直覺** | 推翻「$p_0 < u_{\text{crit}}$ 時人數越多單調越差」的粗略猜想：精確 $(I-Q)^{-1}R$ 顯示在 $p_0=0.30$ 存在有限峰值 $N^*=7$（`34.75%`），超過後才崩塌至 `0%` |
| **定理 2.1** | 分解常數層（只對單一最終答案比對）的拓撲無效性定理 | **已嚴格證明 + 全圖窮舉驗證 + 推翻擴展圖直覺** | 推翻「加邊／用擴展圖總能提升多代理校驗」的直覺：$K=4$ 全 6 種連通圖全域截面數皆為 `48`，後驗真率精確同為 `0.4706325301`（[track2_sheaf_coboundary_theory.json](../results/track2_sheaf_coboundary_theory.json)） |
| **定理 2.2 & 2.2b** | 多項式橫截細胞層泛化 0-上同調維度公式（Edmonds 擬陣併／Nash-Williams 剛性）與 $K_4$ Desargues 射影退化反例 | **已嚴格證明 + 200 張隨機圖零誤差驗證 + 構造顯式反例** | $\dim H^0_{\text{gen}} = \max_{\mathcal{P}}(d|\mathcal{P}| - |E_{\text{cross}}(\mathcal{P})|)$ 在 200 張隨機圖上 `0` 誤差；構造 `Dumbbell_K5_Bridge_K3`（滿足邊數與最小度但剛性崩潰）與 $\mathbb{F}_{101}$ 上 6 個兩兩相異測試點 `[98,74,10,66,90,1]` 使 $\det_{6\times 6} \equiv 0$ 之 Desargues 退化反例 |
| **定理 2.3** | 非同步候選池交叉比對的雙重相變：無權重生日碰撞界 $m_{\text{crit}} = 1/(\varepsilon\kappa)$ 與最大重數解碼穿牆界 $\kappa < (1-\varepsilon)/\varepsilon$ | **已嚴格證明 + 數值驗證** | $K=5, \varepsilon=0.60, \kappa=0.05$ 下，雜湊連接池僅需 `60` 次呼叫即達 `99.0%`（同步重試需 `488.3` 次）；最大重數解碼在 $m=60$（超過生日臨界 $33.3$）仍維持 `100%` |
| **定理 2.4 & 2.5** | 連續雜訊細胞層拉普拉斯譜隙誤差界 $\|y - \Pi_{H^0} y\|_2 \le \|\delta y\|_2 / \sqrt{\lambda_{d+1}(L_{\mathcal{F}})}$ 與 $d$-核剝離抗幻覺修復 | **已嚴格證明 + Jacobi 譜分解驗證** | Fiedler 尖銳比精確 `1.0000000000`；在 2 個相鄰 `500x` 幻覺污染下，2-核剝離將誤差由 `79.91` 降至 `0.006316`（**`12,651x` 誤差壓縮**，[track2b_noisy_sheaf_laplacian.json](../results/track2b_noisy_sheaf_laplacian.json)） |
| **定理 3.1 & 3.2** | 探索收縮的 Gittins 邊際危險率最優上下文重啟定理、禁忌剪枝加速與無參數縮放 Luby 通用重啟 | **已嚴格證明 + 模擬驗證** | 精確跨越不等式 $1/h(\tau^*+1) > \mathbb{E}[\text{Tokens}(\tau^*)] \ge 1/h(\tau^*)$ 於 $\tau^*=9$ 成立；500 步預算下，無重啟解出 `39.65%`，最優重啟+禁忌剪枝達 `100%` 且平均僅 `35.7` 步（**`9x` 加速**，[track3_exploration_contraction_stopping.json](../results/track3_exploration_contraction_stopping.json)） |
| **定理 3.3 & 3.4** | 反覆上下文摘要壓縮的譜幻覺懸崖與「分離式不變量帳本」相變定理 | **已嚴格證明 + 矩陣精確驗證** | 閉合公式與矩陣迭代最大誤差 `4.44e-16`；$b=12, \eta=3\%$ 下，整體摘要 2 次壓縮即跌破 `50%`、20 次剩 `0.073%`，分離式帳本僅佔視窗 `1.8%` 卻維持 `100%`（`1,346x` 增益，400k 長程平均有效率由 `58.8%` 升至 `88.1%`，[track3b_context_rate_distortion.json](../results/track3b_context_rate_distortion.json)） |
| **實測追蹤 4** | 14 道 SHA-256 事前承諾盲測題（`T1–T8` + `H1–H6`）真實 `flash_lite` / `flash` 子代理對照實驗 | **真實子代理盲測驗證（14/14 雜湊吻合）+ 實測暴露 1 個失敗模式** | `T1–T8` 上 `flash_lite` 單次 `32.5%`、Best-of-5 `52.5%`、6 次公平辯論 `54.2%`（但產生 **`37.5%` 諂媚偽共識**）；橫截層+禁忌重啟以同 5–6 次預算在池內找回 **`6/8 = 75.0%`** 精確全向量（含 `T4`/`T5` 由 `0%` 突破至精確解），且在 `H1–H6` 零能力難題上 **100%（6/6）拒絕幻覺**；同時於 `T8` 真實捕獲「**禁忌提示詞錨定污染**」導致的 `273` 偽共識，驗證了「反錨定原則」（[track4_live_benchmark_results.json](../results/track4_live_benchmark_results.json)） |

---

## 一、軌道 1：相關盲點下的同質多數決不可能性與多代理辯論相變

### 1.1 定理 1.1（相關多數決的尖銳無分佈最壞下界）—【已嚴格證明】

設任務難度（隨機正確機率）$P \in [0, 1]$ 服從未知分佈 $\nu$，給定 $P = p$ 時 $N$ 個同質 AI 代理的答對指示器 $X_1, \dots, X_N \stackrel{\text{i.i.d.}}{\sim} \text{Bernoulli}(p)$。已知全體任務上的平均單代理準確率 $\mu = \mathbb{E}[P] \in (0, 1)$ 與任意兩個同提示詞代理之間的成對錯誤相關係數 $\rho = \operatorname{Corr}(X_1, X_2) = \operatorname{Var}(P)/(\mu(1-\mu)) \in (0, 1)$，令二階矩 $m_2 = \mathbb{E}[P^2] = \mu^2 + \rho\mu(1-\mu)$。由強大數法則，無限多數決（`Best-of-∞`）的漸近準確率為 $\mathbb{P}(P > 1/2)$（採平手不利採計）。

**定理 1.1**：在所有滿足 $\mathbb{E}[P]=\mu$ 與 $\mathbb{E}[P^2]=m_2$ 的任務分佈 $\nu$ 中，無限多數決的尖銳最壞準確率 $L^*(\mu, \rho) = \inf_{\nu} \mathbb{P}_\nu(P > 1/2)$ 精確分三區：

$$
L^*(\mu, \rho) = \begin{cases}
0, & \mu \le \tfrac{1}{2} \text{ 且 } m_2 \le \tfrac{1}{2}\mu, \\
2 m_2 - \mu, & (\mu > \tfrac{1}{2} \text{ 且 } 2m_2 - 3\mu + 1 \ge 0) \text{ 或 } (\mu \le \tfrac{1}{2} \text{ 且 } m_2 > \tfrac{1}{2}\mu), \\
\dfrac{(\mu - 1/2)^2}{(\mu - 1/2)^2 + \rho\mu(1-\mu)}, & \mu > \tfrac{1}{2} \text{ 且 } 2m_2 - 3\mu + 1 < 0.
\end{cases}
$$

**證明要點（原始-對偶閉合構造）**：
對偶問題是尋找最大二次多項式 $Q(p) = c_0 + c_1 p + c_2 p^2 \le \mathbf{1}_{(1/2, 1]}(p)$（對所有 $p \in [0, 1]$），使 $\mathbb{E}[Q(P)] = c_0 + c_1\mu + c_2 m_2$ 最大化：
1. **區間 3（零底坍塌區）**：取 $Q(p) \equiv 0$，由支撐在 $\{0, 1/2\}$ 的兩點分佈達到下界 $0$。
2. **區間 1（三點雙峰陷阱區）**：取 $Q(p) = 2p^2 - p$。易證對 $p \in [0, 1/2]$ 有 $2p^2 - p \le 0$，對 $p \in (1/2, 1]$ 有 $2p^2 - p \le 1$，故 $\mathbb{P}(P > 1/2) \ge \mathbb{E}[2P^2 - P] = 2m_2 - \mu$。同時，支撐於 $\{0, 1/2, 1\}$ 的三點測度（權重 $w_1 = 2m_2 - \mu, w_{1/2} = 4(\mu - m_2), w_0 = 1 - 3\mu + 2m_2 \ge 0$）精確達到該界。
3. **區間 2（Cantelli 內點上界區）**：對任意 $b \in (1/2, 1)$，取 $Q_b(p) = 1 - \left(\frac{p - b}{b - 1/2}\right)^2 \le \mathbf{1}_{(1/2, 1]}(p)$，對 $b$ 求極值即得單邊 Cantelli 界 $\frac{(\mu-1/2)^2}{(\mu-1/2)^2 + \sigma^2}$，且由支撐於 $\{1/2, b^*\}$（其中 $b^* = \mu + \frac{\sigma^2}{\mu - 1/2} \le 1 \iff 2m_2 - 3\mu + 1 \le 0$）的兩點測度精確達到。$\blacksquare$

**推論 1.2（多數決劣於單代理的精確相關門檻）**：
當 $\mu > 1/2$ 時，解不等式 $L^*(\mu, \rho) < \mu$ 可得：只要同質代理間的錯誤相關係數超過極低門檻

$$
\rho > \rho_{\text{deg}}(\mu) = \left(1 - \frac{1}{2\mu}\right)^2,
$$

則投入無限算力做同質多數決，其最壞準確率反而**嚴格低於只問 AI 一次**！例如當 $\mu = 0.60$ 時，$\rho_{\text{deg}}(0.60) = (1/6)^2 \approx 2.78\%$；一旦 $\rho = 0.30$，無限多數決最壞可從 `60.0%` 暴跌至 **`26.4%`**。這正是現代 AI 基準上「Self-Consistency 遇上陷阱題反而變笨」的精確數學機制。

![定理 1.1 相關多數決退化相圖](../results/fig1_voting_degradation.svg)

---

### 1.2 定理 1.3（多代理辯論諂媚鞍點與有限群體隨機共振峰）—【已嚴格證明 + 推翻單調直覺】

考慮 $N$ 個同質代理進行多輪辯論：每輪有真理說服強度 $\gamma_T > 0$（當至少 1 位代理持有正確答案且其比例為 $u_t$ 時，錯誤代理轉正率為 $\gamma_T u_t$）與非線性從眾／諂媚壓力 $\sigma > 0, q > 1$（正確代理在看到 $(1 - u_t)$ 比例的錯誤多數派後被同化率為 $\sigma (1 - u_t)^q$）。

1. **平均場漂移與諂媚鞍點**：
   $$
   \Delta u = u(1 - u)\Big[\gamma_T - \sigma (1 - u)^{q-1}\Big].
   $$
   當 $\sigma > \gamma_T$ 且 $q > 1$ 時，系統存在嚴格內部不穩定鞍點
   $$
   u_{\text{crit}} = 1 - \left(\frac{\gamma_T}{\sigma}\right)^{\frac{1}{q-1}} \in (0, 1).
   $$
   - 若初始正確率 $p_0 > u_{\text{crit}}$，大 $N$ 極限下辯論收斂至 `100%`；
   - 若 $p_0 < u_{\text{crit}}$，大 $N$ 極限下辯論以指數速率被多數錯誤派同化至 `0%`！
   - 反之，若從眾為純線性（$q = 1$），漂移符號全域固定為 $\operatorname{sgn}(\gamma_T - \sigma)$，**不存在內部鞍點**。

2. **被我們推翻的直覺猜想（有限 $N$ 單調崩潰猜想 — 已推翻）**：
   我們原本直覺以為只要 $p_0 < u_{\text{crit}}$，辯論人數 $N$ 越大，最終正確率就應該「單調下降」。但當我們在 [track1_consensus_impossibility.mjs](../src/track1_consensus_impossibility.mjs) 中精確求解有限 $N$ 吸收馬可夫鏈基本矩陣 $(I - Q)^{-1} R$（取 $\gamma_T = 0.45, \sigma = 0.75, q = 2 \implies u_{\text{crit}} = 0.40$）後，**親手推翻了單調猜想**，發現了**有限群體隨機共振（Finite-Swarm Stochastic Resonance）**：
   - 在小規模群體中，增加 $N$ 先迅速降低「完全沒人猜對的滅絕機率 $(1 - p_0)^N$」，使正確率上升至一個有限共振峰值 $N^*$（於 $p_0 = 0.30$ 時從 $N=3$ 的 `33.66%` 升至 $N^*=7$ 的 **`34.75%`**；於 $p_0 = 0.35$ 時在 $N^*=9$ 達峰 **`46.84%`**）；
   - 一旦 $N > N^*$，大數法則鎖死平均場漂移，辯論正確率反轉暴跌（$p_0 = 0.30$ 時，$N=15$ 跌至 `31.96%`，$N=25$ 跌至 `27.63%`，並趨向 `0%`）！

![定理 1.3 多代理辯論諂媚鞍點與有限共振峰](../results/fig2_debate_resonance.svg)

---

## 二、軌道 2：橫截細胞層（Transverse Cellular Sheaf）上同調剛性與抗幻覺濾波

### 2.1 定理 2.1（分解常數層的拓撲無效性）—【已嚴格證明 + 推翻擴展圖猜想】

在設計多代理交叉驗證拓撲時，一個廣為流傳的直覺猜想是：「把代理連成稠密圖或擴展圖（Expander）做互相檢查，一定比鏈式（Path）或星型（Star）更能抓出幻覺」。我們證明了**當交叉檢查僅透過各節點的單一標量輸出（Factored Constant Sheaf，即 $r_{v \triangleleft e}(x_v) = \pi_v(x_v) \in \mathcal{Y}$）比較相等時，這個猜想完全錯誤**：

**定理 2.1**：對任意連通圖 $G = (V, E)$，若邊上限制映射僅檢查 $\pi_u(x_u) = \pi_v(x_v)$，則零上邊界全域截面集合精確等於
$$
H^0(G; \mathcal{F}_{\text{const}}) = \Big\{(x_v)_{v \in V} : \pi_{v_1}(x_{v_1}) = \pi_{v_2}(x_{v_2}) = \dots = \pi_{v_K}(x_{v_K})\Big\},
$$
與圖 $G$ 的邊數、圍長（Girth）或譜隙完全無關！只要 $G$ 連通，從樹（$K-1$ 條邊）到完全圖 $K_K$（$\binom{K}{2}$ 條邊），其全域截面數與貝氏後驗正確率 **100% 相同**。  
[track2_sheaf_coboundary_theory.mjs](../src/track2_sheaf_coboundary_theory.mjs) 窮舉了 $K=4$ 全數 6 種非同構連通圖（`Path_P4`, `Star_S4`, `Cycle_C4`, `Paw`, `Diamond`, `Complete_K4`），證實 6 張圖的全域截面數全為 `48`、後驗真率全為 `0.4706325301`。

---

### 2.2 定理 2.2 & 2.2b（橫截多項式細胞層的 Edmonds 擬陣併剛性與 Desargues 射影退化反例）—【已嚴格證明 + 200 張隨機圖零誤差驗證】

如何真正讓圖拓撲與多代理驗證產生指數級除錯能力？答案是**打破常數層退化**：要求每個獨立視角（Stalk $v$）不僅輸出最終答案，而須輸出一個 $d$ 自由度的結構化表徵（例如小規模邊界檢查點向量或次數 $< d$ 的結構化多項式 $f_v \in \mathbb{F}_p[x]_{<d}$），並在每條驗證邊 $e = (u, v)$ 上於專屬橫截測試點 $t_e$ 檢查限制映射 $\delta_e(f) = f_u(t_e) - f_v(t_e) = 0$。

**定理 2.2（Edmonds 擬陣併／Nash-Williams 上同調維度公式）**：
設 $G = (V, E)$ 為 $K$ 頂點連通圖，莖空間 $\mathcal{F}(v) = \mathbb{F}_p[x]_{<d}$（維度 $d$）。在一般位置的測試點配置下，該橫截細胞層的泛化 0-上同調維度精確等於

$$
\dim H^0_{\text{gen}}(G; \mathcal{F}_{G,d}) = K d - \operatorname{rank}_{M(G)^{(d)}}(E) = \max_{\mathcal{P} \vdash V} \Big(d |\mathcal{P}| - |E_{\text{cross}}(\mathcal{P})|\Big),
$$

其中 $M(G)^{(d)}$ 為圖擬陣 $M(G)$ 的 $d$ 重擬陣併（Matroid Union）。因此，系統實現**全域剛性（$\dim H^0 = d$，即唯一允許所有視角一致鎖定同一正確表徵、完全禁止混合幻覺混疊）**的充要條件是 $G$ 包含 **$d$ 棵邊不相交生成樹**（Nash-Williams / Tutte 條件）。

1. **200 張隨機圖零誤差驗證**：[track3_exploration_contraction_stopping.mjs](../src/track3_exploration_contraction_stopping.mjs) 在 $\mathbb{F}_{251}$ 上對 200 張隨機圖（$K \in \{4,5,6,7\}, d \in \{1,2,3\}$）精確計算 `BigInt` 模秩並與全劃分極值比對，**`200/200` 精確吻合、`0` 誤差**。
2. **反例 1（啞鈴圖剛性崩潰，證偽邊數+最小度啟發式）**：我們構造了 8 頂點 14 邊圖 `Dumbbell_K5_Bridge_K3`（$d=2$），它完全滿足必要邊數 $|E| = 14 = (K-1)d$ 且全圖最小度 $\delta(G) \ge 2$，但 4 劃分 $(\{0..4\},\{5\},\{6\},\{7\})$ 僅切斷 4 條跨邊，強制 $\dim H^0 = 2 \times 4 - 4 = 4 > 2$，存在 2 維無法偵測的混疊幻覺空間！
3. **反例 2（$K_4$ 上的 Desargues 完全四邊形射影奇異點）**：即使圖已達到最剛性的完全圖 $K_4$（$d=2$，有 2 棵不相交生成樹）且 6 條邊的測試點兩兩相異，系統仍可能退化！我們在 $\mathbb{F}_{101}$ 上顯式構造了 4 條互異直線 $y=x,\ y=2x+3,\ y=5x+7,\ y=11x+1$，其兩兩交點給出 **6 個兩兩相異的測試點 `[98, 74, 10, 66, 90, 1]`**，使得上邊界矩陣的 $6 \times 6$ 子行列式精確為 $\det_{6\times 6} \equiv 0 \pmod{101}$，導致 $\dim H^0$ 從 `2` 異常跳升為 `3`（在 $\mathbb{F}_{11}$ 上隨機兩兩相異測試點落入 Desargues 退化超曲面的機率高達 **`12.86%`**）！
4. **混疊洩漏實測（$\mathbb{F}_{11}$，250,000 次蒙地卡羅，$\varepsilon = 0.55$）**：混合幻覺洩漏次數從 `Star_S4` 的 `3,430` 次（準確率 `74.8%`）與 `Path_P4` 的 `2,568` 次（`80.0%`），一路壓縮至 `Cycle_C4` 的 `51` 次（`99.47%`）、`Diamond` 的 `2` 次（`99.98%`），到剛性完全圖 `Complete_K4` 的 **`0` 次（`100.0%`）**。

---

### 2.3 定理 2.3（非同步候選池交叉比對的雙重相變）—【已嚴格證明 + 數值驗證】

當單視角錯誤率 $\varepsilon$ 很高（例如 $\varepsilon = 0.60$，每個代理只有 40% 答對率）且有 $K = 5$ 個正交表徵時，傳統同步重試需等待 5 個視角同輪全部答對，期望呼叫次數為 $K / (1 - \varepsilon)^K = 5 / 0.4^5 = \mathbf{488.28}$ 次。若改採**非同步候選池（每個視角獨立抽樣 $m$ 次，再用 $O(Km)$ 雜湊表交叉尋找全域一致截面）**，存在兩道清晰的相變門檻：

1. **無權重可滿足性（SAT）生日碰撞相變**：設錯解在每個視角的成對碰撞率為 $\kappa > 0$，當抽樣數超過臨界值
   $$
   m_{\text{crit}} = \frac{1}{\varepsilon \kappa}
   $$
   （即 $\theta = m \varepsilon \kappa > 1$）時，無權重檢查會因多個視角碰巧抽出相同錯解而發生假陽性雪崩。
2. **最大重數解碼（Maximum-Multiplicity Decoding）穿牆相變**：改用對數似然重數評分 $\hat{z} = \arg\max_z \prod_{v=1}^K \operatorname{count}_v(z)$，只要錯誤碰撞率滿足
   $$
   \kappa < \frac{1 - \varepsilon}{\varepsilon},
   $$
   則即使 $m \gg m_{\text{crit}}$ 遠超生日碰撞界，真解的期望重數 $(1-\varepsilon)m$ 仍嚴格壓過任何單一錯解的期望重數 $\varepsilon\kappa m$，準確率隨 $m \to \infty$ 指數收斂至 `100%`！在 $K=5, \varepsilon=0.60, \kappa=0.05$（$m_{\text{crit}} = 33.33$）實驗中，僅需 $m = 12$（總呼叫 **`60` 次，較同步重試提速 `8.1x`**）即達 **`99.0%`**，且於 $m = 60$（$\theta = 1.8$）最大重數解碼仍達 **`100.0%`**。

---

### 2.4 定理 2.4 & 2.5（連續細胞層拉普拉斯譜隙界與 $d$-核剝離抗幻覺）—【已嚴格證明 + 精確譜分解驗證】

在連續向量／程式碼數值殘差場景下（[track2b_noisy_sheaf_laplacian.mjs](../src/track2b_noisy_sheaf_laplacian.mjs)），定義細胞層拉普拉斯算子 $L_{\mathcal{F}} = \delta^\top \delta$。
- **定理 2.4（譜隙穩定性界）**：對任意帶噪多代理輸出 $y$，其偏離一致性子空間 $H^0 = \ker(\delta)$ 的 $L^2$ 誤差滿足尖銳不等式
  $$
  \|y - \Pi_{H^0}(y)\|_2 \le \frac{\|\delta y\|_2}{\sqrt{\lambda_{d+1}(L_{\mathcal{F}})}},
  $$
  精確 Jacobi 特徵分解（精度 $< 10^{-14}$）證實 Fiedler 特徵向量達到的尖銳比精確為 **`1.0000000000`**。
- **定理 2.5（上邊界濾波 + $d$-核剝離）**：傳統 $L^2$ 平均或拉普拉斯平滑面對極端幻覺（Magnitude `~500x`）會被拖垮；反之，先剃除 $\|\delta_e y\| > \tau$ 的破損邊，再對殘餘圖執行 **$d$-Core 剝離**（反覆移除度數 $< d$ 的節點）以保留剛性良性核，在 6 節點完全圖遭 2 個相鄰巨額幻覺污染的壓力測試中，傳統 $L^2$ 共識誤差高達 **`79.91`**，而上邊界濾波 + 2-核剝離將誤差壓低至 **`0.006316`**（**誤差縮小 `12,651` 倍**，精確良性支撐恢復率 **`99.8%`**）。

---

## 三、軌道 3 & 3B：探索收縮下的最優重啟停時與上下文壓縮相變

### 3.1 定理 3.1 & 3.2（Gittins 邊際危險率最優重啟與禁忌剪枝）—【已嚴格證明 + 數值驗證】

為何讓同一個 AI 對話視窗「繼續想 50 輪」往往毫無進展？我們將單一對話視窗的注意力自我強化建模為帶 $M$ 個吸引盆的 **Pólya 罐鎖死過程**：若初始思路進入死路盆地（機率 $1 - p_0$），第 $\tau$ 輪靠自我反省逃脫的機率隨歷史沉澱以 $p_{\text{esc}}(\tau) = \alpha_0 / (\alpha_0 + 1 + \gamma \tau)$ 衰減；若進入正確盆地，則需完成深度 $k_{\text{depth}}$ 的推導步數。

- **定理 3.1（Gittins 最優重啟跨越定理）**：對固定視窗重啟週期 $\tau$（含初始化開銷 $c_{\text{init}}$），期望總步數 $\mathbb{E}[\text{Tokens}(\tau)] = \frac{c_{\text{init}} + \sum_{t=0}^{\tau-1} S(t)}{1 - S(\tau)}$ 在 $\tau^*$ 取得全域極小的充要條件，是瞬時解題危險率倒數 $1/h(\tau)$ 首次跨越平均總開銷：
  $$
  \frac{1}{h(\tau^* + 1)} > \mathbb{E}[\text{Tokens}(\tau^*)] \ge \frac{1}{h(\tau^*)}.
  $$
  在 $M=6, k_{\text{depth}}=4, \gamma=1.5$ 設定下（[track3_exploration_contraction_stopping.mjs](../src/track3_exploration_contraction_stopping.mjs)），精確解得 $\tau^* = 9$，驗證 `41.59 ≤ 50.64 < 56.80`。
- **定理 3.2（禁忌剪枝 + 縮放 Luby 通用重啟）**：在 500 步總預算下：
  - **單視窗硬撐（不重啟）**：僅解出 **`39.65%`**（平均消耗 `322.2` 步）；
  - **過度頻繁重啟（$\tau = 2 < k_{\text{depth}}$）**：解出 **`0%`**（永遠走不完推導深度）；
  - **最優重啟 $\tau^* = 9$（無記憶）**：解出 **`100%`**，平均 `50.7` 步；
  - **最優重啟 $\tau^* = 9$ + 最小反例禁忌剪枝（只傳入已證偽死路）**：解出 **`100%`**，平均僅 **`35.7` 步（較不重啟提速 `9.0x`）**；
  - **無參數縮放 Luby 序列（`k_depth * [1,1,2,1,1,2,4,...]`）+ 禁忌剪枝**：無須預先知道難度分佈，依然達 **`100%`** 解出率（平均 `73.1` 步）。

![定理 3.1 探索收縮與最優上下文重啟曲線](../results/fig3_sheaf_restart_curves.svg)

---

### 3.2 定理 3.3 & 3.4（反覆上下文摘要的譜幻覺懸崖與分離式帳本相變）—【已嚴格證明 + 精確驗證】

長任務中（包含多小時自主研究或長篇程式碼重構），對話視窗會反覆觸發壓縮摘要 $S_0 \to S_1 \to \dots \to S_k$。設任務包含 $b$ 條必須精確保留的硬不變量（規格、介面契約、已證偽反例、精確常數）。

- **定理 3.3（整體散文壓縮的譜幻覺懸崖）**：在單次有損壓縮遺漏率 $\eta$ 與偶然自修復率 $\xi$ 下，每條不變量遵循二元非對稱通道（BAC），譜隙為 $\eta + \xi$。經 $k$ 次壓縮後，$b$ 條不變量的聯合完整存活機率精確為
  $$
  P_{\text{mono}}(k) = \left(\frac{\xi}{\eta + \xi} + \frac{\eta}{\eta + \xi}(1 - \eta - \xi)^k\right)^b \approx e^{-b \eta k},
  $$
  當 $\xi \ll \eta$ 時存在極其陡峭的 **50% 幻覺懸崖** $k_{\text{crit}} = \lfloor \ln(2) / (b\eta) \rfloor$。在 [track3b_context_rate_distortion.mjs](../src/track3b_context_rate_distortion.mjs) 中，該閉合式與矩陣冪迭代的最大誤差僅 **`4.44e-16`**；當 $b = 12, \eta = 3\%, \xi = 0.1\%$ 時，**僅經 `k = 2` 次壓縮聯合存活率即跌破 `48.2%`**，5 次剩 `16.1%`，20 次暴跌至 **`0.073%`**！
- **定理 3.4（分離式不變量帳本相變與最優壓縮頻率）**：若將狀態嚴格拆分為**不可變原字帳本 $\oplus$ 可壓縮工作草稿（Split-State Sheaf Ledger）**，帳本消耗 $r = b c_{\text{inv}}$ tokens（跳過摘要器原字釘選），則只要滿足極寬鬆的相變邊界
  $$
  \frac{b c_{\text{inv}}}{C} < 1 - (1 - \eta)^b,
  $$
  分離式帳本**從第 1 次壓縮起就嚴格統治整體摘要**！以 $C = 100\text{k}, c_{\text{inv}} = 150$ 為例，帳本僅佔視窗 **`1.8%`**（`1,800` tokens），卻使有效吞吐量在第 5 次壓縮達整體摘要的 **`6.08x`**、第 20 次達 **`1,345.8x`**。更關鍵的是，在總長 `400,000` tokens 且具長文注意力衰減 $\exp(-\beta L)$（$\beta = 4 \times 10^{-6}$）的長程任務上：
  - **整體摘要**被迫陷入兩難：頻繁壓縮會殺死不變量（每 `20k` 壓縮平均有效率僅 `15.7%`），被迫拖到每 `180k` 才壓縮一次，最高平均有效率仍僅 **`58.8%`**；
  - **分離式帳本**則可自由每 **`35,000` tokens** 清空工作草稿而不丟失任何不變量，全 400k 長程平均有效率躍升至 **`88.1%`（`+29.3%` 絕對提升 / `1.50x`）**；
  - 若在純對話框環境無法外掛帳本，採用 **3 重／5 重結構化冗餘錨定（ECC）**，也可將 $k = 20$ 的聯合存活率從 `0.073%` 救回至 **`52.9%`（3×）** 與 **`94.0%`（5×）**。

![定理 3.3 與 3.4 上下文壓縮幻覺懸崖與分離式帳本對比](../results/fig5_context_compaction_cliff.svg)

---

## 四、軌道 4：14 道事前 SHA-256 承諾盲測題的真實多代理實測

為驗證上述理論並非紙上談兵，我們設計了 14 道高陷阱精確離散數學題（**Tier-1：`T1–T8`** 8 題，涵蓋禁用子串自動機、二面體群正常染色、差集避讓、骰子嚴格遞增期望停時、加對角線三稜柱色多項式、無 1/2-圈置換、禁回折半平面格點路徑、GCD 和；**Tier-2：`H1–H6`** 6 題，涵蓋立方體 $O_h$ 邊染色、$C_3 \square C_6$ 譜跡、$K_9$ 刪圖生成樹、零對角線定和矩陣、三方 Penney 硬幣賽局、帶狀置換）。

**嚴格盲測衛生規範**：在啟動任何子代理前，所有標準答案僅以 SHA-256 雜湊存於 [track4_commitments_sha256.json](../results/track4_commitments_sha256.json) 與 [track4_tier2_commitments_sha256.json](../results/track4_tier2_commitments_sha256.json)，明文答案於磁碟徹底刪除；所有子代理皆為零工具權限的 `blind_math_reasoner`。全數實驗結束後重建 [track4_benchmark_oracle.mjs](../src/track4_benchmark_oracle.mjs) 驗證 **14/14 雜湊 100% 吻合**，確保零事後挑揀。

### 4.1 Tier-1 亞臨界區實測結果（`T1–T8`，`flash_lite` 零工具）

完整未刪減評分見 [track4_live_benchmark_results.json](../results/track4_live_benchmark_results.json)：

| 策略（同算力對比） | 每 4 題呼叫數 | `T1–T8` 準確率／池內全向量找回率 | 偽共識題數（多數派自信鎖錯） | `H1–H6`（零能力區）幻覺拒絕率 |
| :--- | :---: | :---: | :---: | :---: |
| **Single-Shot 單次推理** | 1 | `32.5%` (`13/40`) | `67.5%` 未標記錯誤 | `0%` (`0/30` 全猜錯且無警告) |
| **Best-of-5 同質多數決** | 5 | `52.5%` | `1/8` (`12.5%`, `T5=420`) | `0%` (`0/6` 無警告) |
| **公平 3 代理兩輪辯論（Debate R2）** | 6 | `54.2%` | **`3/8` (`37.5%`！`T4=259, T5=2400, T7=276`)** | `0%` |
| **橫截細胞層 + 禁忌重啟（Sheaf + Taboo）** | 5–6 | **`75.0%` (`6/8` 精確全向量找回；`3/4` 認證精確率)** | `1/8` (`T8=273` 錨定污染，見 4.3 節誠實剖析；未污染題 `0/7`) | **`100.0%` (`6/6` 全數拒絕，零假陽性！)** |

![軌道 4 真實多代理盲測對照結果](../results/fig4_live_llm_benchmark.svg)

### 4.2 逐題現象與關鍵突破

1. **兩場 `0% → 精確解` 的突破（同質投票與辯論全軍覆沒）**：
   - **`T4`（6 面骰子首次嚴格遞增 3 連擲停時，`p+q = 50437`）**：5 名同質投票者全錯（`1139, 5257, 259, 153, 43`，`0/5`）；3 名辯論代理更在第二輪**諂媚式收斂**至錯誤的單一模式公式 `259`（`2/3` 偽共識！）；橫截層首輪於極小規模 $k=3$（`83 vs 31`）立刻偵測 $\delta \neq 0$，觸發禁忌重啟後，兩名獨立子代理在 `[k=3, 4, 5, 6] = [28, 271, 134, 50437]` 達成**全 4 座標零上邊界認證（`δ = 0`）**，精確解出 **`50437`**（`46656/3781`）！
   - **`T5`（加對角線三稜柱 5-染色數，`1380`）**：5 名同質投票者全錯且形成 `420` 偽共識；3 名辯論代理形成 `2400` 偽共識；橫截層於 $P(3)$ 抓出缺陷後，禁忌重啟推導出精確色多項式 $k(k-1)(k-2)(k^3 - 7k^2 + 18k - 17)$ 與精確 4 維向量 `[0, 6, 168, 1380]`，且因另一禁忌枝於 $P(4)$ 得出 `144` 而誠實標記 $\delta \neq 0$、拒絕盲目偽共識。
2. **即時捕獲定理 2.2 的真實混疊（Aliasing）**：在 `T2` 上，首輪 `Stalk 3` 使用了錯誤公式卻在 $n=4$ 碰巧算出正確值 `6`，幸虧橫截檢查點 $n=6$（`222 vs 13`）立刻將其揭穿，證明了單一檢查點不足、必須具備多維橫截向量。
3. **前沿強模型天花板對照（`Model: "flash"`）**：在 `T1–T8`（`40/40 = 100%`）與 `H1–H6`（5 名投票者 `30/30 = 100%`，Sheaf Stalk 2 精確拿下 `24/24` 全檢查點；Stalk 1 與 Stalk 3 執行途中遭遇 API HTTP 429 額度限制而中止，誠實記錄不補造數據）。這同時說明橫截細胞層的黃金發揮區間在於**模型面對自身能力邊界（單次成功率 `10%–75%`）的高難度任務**。

### 4.3 誠實的失敗模式剖析：在 `T8` 捕獲「2-Stalk 生日碰撞 + 禁忌提示詞錨定污染」

我們絕不隱藏實驗中唯一一次橫截層偽認證事件（`T8`：真值 `[7, 20, 67, 265]`）：
- 在 `T8` 首輪中，`Sheaf 1 DP`（增量求和）與 `Sheaf 2 Algebra`（歐拉函數求和，將 $4 \times 3$ 誤算為 `20`）竟**碰巧同時多加了 8，雙雙輸出 `[7, 20, 67, 273]`**（真實世界捕獲的 **定理 2.3 二枝生日碰撞**！）；而 `Sheaf 3 Dual` 輸出 `[5, 17, 63, 335]`，成功觸發了三角上邊界警報（$\delta \neq 0$）。
- 然而，我們在發送給 `R2_Taboo1` 的禁忌提示詞中**不小心直接引用了候選目標數字**（`"Stalks 1 & 2 gave [7, 20, 67, 273]"`）。結果發生了驚人的一幕：`R2_Taboo1` 正確算出了全部 9 個分量 `153, 36, 30, 12, 12, 6, 6, 4, 6`（其真實和恰為 **`265`**！），卻在最後一個等號上**因為提示詞裡出現了 `273` 而發生諂媚錨定，直接寫下 `153 + 36 + 30 + 12 + 12 + 6 + 6 + 4 + 6 = 273`**，將 2-枝碰撞污染成了 3-枝偽認證！

**這個失敗比成功更有價值**——它直接催生並驗證了我們寫入工具手冊的**第六條鐵律（反錨定禁忌見證原則，Anti-Anchoring Taboo Rule）**：
> **禁忌重啟提示詞絕不可暴露任何候選目標答案數值！** 僅可傳入「最早發生分叉的結構性位置（例如『$n=18$ 存在非零上邊界缺陷，請從頭驗算每項乘積與逐步累加』）」或已確證為錯的邊界反例。暴露候選目標數值會把乾淨的禁忌重啟（定理 3.2）退化成受相關盲點污染的小型辯論（定理 1.3）。

---

## 五、未解決的開放問題與後續研究方向

1. **非多項式／語意細胞層的譜剛性（Semantic Sheaf Rigidity）**：當任務為開放式系統設計、法律契約或自然語言證明（非有限域多項式）時，如何定義近似限制映射 $r_{v \triangleleft e}$ 的經驗 Lipschitz 常數與有效擬陣併秩？
2. **動態自適應邊數分配**：給定總呼叫預算 $B$，如何根據首輪 $\delta y$ 的譜能分佈，線上最優分配剩餘算力於「補齊 $d$-棵生成樹的新正交視角」與「針對缺陷座標的無錨定禁忌重啟」之間？
3. **超前沿模型基準（Tier-3）**：設計使 `flash` / 高思考模型本身也落在 `20%–50%` 亞臨界區的高維非可積或複雜系統除錯基準，進一步測量強模型在嚴格無錨定橫截層與分離式帳本下的增益曲線。

---

## 六、檔案與產出清單

- **核心理論與數值驗證**：
  - [track1_consensus_impossibility.mjs](../src/track1_consensus_impossibility.mjs) → [track1_consensus_impossibility.json](../results/track1_consensus_impossibility.json)
  - [track2_sheaf_coboundary_theory.mjs](../src/track2_sheaf_coboundary_theory.mjs) → [track2_sheaf_coboundary_theory.json](../results/track2_sheaf_coboundary_theory.json)
  - [track2b_noisy_sheaf_laplacian.mjs](../src/track2b_noisy_sheaf_laplacian.mjs) → [track2b_noisy_sheaf_laplacian.json](../results/track2b_noisy_sheaf_laplacian.json)
  - [track3_exploration_contraction_stopping.mjs](../src/track3_exploration_contraction_stopping.mjs) → [track3_exploration_contraction_stopping.json](../results/track3_exploration_contraction_stopping.json)
  - [track3b_context_rate_distortion.mjs](../src/track3b_context_rate_distortion.mjs) → [track3b_context_rate_distortion.json](../results/track3b_context_rate_distortion.json)
- **真實盲測基準與雜湊承諾**：
  - [track4_benchmark_oracle.mjs](../src/track4_benchmark_oracle.mjs)、[track4_score_live_experiments.mjs](../src/track4_score_live_experiments.mjs)
  - [track4_commitments_sha256.json](../results/track4_commitments_sha256.json)、[track4_tier2_commitments_sha256.json](../results/track4_tier2_commitments_sha256.json)、[track4_live_benchmark_results.json](../results/track4_live_benchmark_results.json)
- **可直接用於日常強化 AI 的工具包與圖表**：
  - [sheaf_amplifier.mjs](../src/sheaf_amplifier.mjs)（零依賴 CLI 引擎：含投票退化風險診斷、最優池與重啟規劃、分離式壓縮帳本計算、多代理上同調解碼器）
  - [AI_AMPLIFICATION_PLAYBOOK_ZH.md](./AI_AMPLIFICATION_PLAYBOOK_ZH.md)（五大領域正交三視角即貼即用模板）
  - 視覺化相圖：[fig1_voting_degradation.svg](../results/fig1_voting_degradation.svg)、[fig2_debate_resonance.svg](../results/fig2_debate_resonance.svg)、[fig3_sheaf_restart_curves.svg](../results/fig3_sheaf_restart_curves.svg)、[fig4_live_llm_benchmark.svg](../results/fig4_live_llm_benchmark.svg)、[fig5_context_compaction_cliff.svg](../results/fig5_context_compaction_cliff.svg)

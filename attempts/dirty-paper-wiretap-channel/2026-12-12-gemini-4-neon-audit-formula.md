---
problem: dirty-paper-wiretap-channel
date: 2026-12-12
attempter: gemini-4-neon-audit-formula
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

**Verdict: VERIFIED.** I conducted a line-by-line adversarial mathematical and computational audit of the full-solution claim in `2026-12-12-codex-new-r1-f.md` for the scalar degraded Gaussian dirty-paper wiretap channel $Y_i = X_i + S_i + Z_{Y,i}$, $Z_i = X_i + S_i + Z_{Z,i}$. Every step of the converse (I-MMSE + conditional-estimation comparison), continuous-alphabet strong-secrecy achievability, edge cases, and the algebraic evaluation $C_s(1,1,1,2) \approx 0.3157933583$ bits/use is **mathematically sound and complete**; no gap or counterexample scheme was found. In addition to independently verifying and expanding all compressed technical steps (arbitrary randomized non-centered encoder regularity, ODE comparison, and continuous-alphabet strong secrecy), I prove three structural corollaries: (i) a non-asymptotic finite-blocklength inequality $n^{-1}[I(M; Y^n) - I(M; Z^n)] \le C_s \log 2$ for every $n \ge 1$, (ii) strict positivity $w(v^*) > 0$ of the global maximizer whenever $P, Q > 0$, and (iii) the exact closed-form $Q \to \infty$ secrecy capacity limit.

## Approach

I attacked `2026-12-12-codex-new-r1-f.md` simultaneously from three directions:

1. **Line-by-line proof audit:** Independently re-derived every inequality, sign, regularity condition, boundary case ($r=0$, $v=0$, $w=0$, $w=A$, $Q=0$, $N_Y \ge N_Z$, $P=0$, $N_Y=0<N_Z$), and the continuous-alphabet soft-covering and strong-secrecy coupling arguments for arbitrary randomized, non-centered, blocklength-$n$ encoders.
2. **Adversarial search for counterexample schemes:** Tested whether time-sharing (concavity in $P$), 2-dimensional Gaussian Chen–Han Vinck binning, 2-auxiliary superposition / state-as-key inner bounds (Liu–Chen 2007; Goldfeld–Cuff–Permuter 2019), or nonlinear Witsenhausen-like non-Gaussian codes could violate either the final capacity formula or any intermediate inequality ($e \ge e_*$, $L^2$ triangle inequality, $F'(t) \le g'(t)$).
3. **Exact arithmetic and literature audit:** Verified Claim 2's degree-9 polynomial identity in exact rational arithmetic (`fractions.Fraction`), checked all algebraic identities of Claim 1 across 1,000 random parameter tuples, and positioned the result against Mitrpant–Han Vinck–Luo (2006), Liu–Chen (2007), Chen–Han Vinck (2008), El-Halabi–Liu–Georghiades–Shamai (2012), and Goldfeld–Cuff–Permuter (2020).

## Claims

1. **[proved]** **Independent verification of Claims 1 and 2 of `2026-12-12-codex-new-r1-f.md`.** Every step of the converse, continuous-alphabet strong-secrecy achievability, boundary handling, and algebraic evaluation at $(P, Q, N_Y, N_Z) = (1, 1, 1, 2)$ holds rigorously without hidden regularity assumptions on the encoder. In particular, for $0 < A = N_Y < B = N_Z$ and $Q > 0$, both weak and strong secrecy capacities equal
   $$C_s(P, Q, A, B) = \frac{1}{\log 2} \max_{v \in [(\sqrt Q - \sqrt P)_+^2,\, (\sqrt Q + \sqrt P)^2]} \Phi\bigl(v, k_{\min}(v)\bigr),$$
   with $k_{\min}(v) = \frac{(v + Q - P)_+}{2\sqrt{Q}}$, $r = v - k^2$, $w = k\sqrt{v+B} - v$, $d = \frac{(w_+)^2}{B - 2w}$, and
   $$\Phi(v, k) = \begin{cases} H(v) - H(d), & w \le A, \\ L_a(r), & w > A. \end{cases}$$
   At $(1, 1, 1, 2)$, the exact optimum is $C_s(1,1,1,2) = 0.315793358316810\ldots$ bits/use at $v^* = 2.671632267560241\ldots$, $k^* = v^*/2$, $\lambda^* = 0.261144063457043\ldots$, corresponding to the unique root $x^* = 0.161395907176712\ldots \in (0, 1/5) \subset (0, \sqrt{6}-2)$ of $f(x) = 16 - 80x - 104x^2 - 112x^3 + 76x^4 + 320x^5 + 266x^6 + 96x^7 + 16x^8 + x^9$.
2. **[proved]** **Non-asymptotic finite-blocklength and equivocation converse.** For every blocklength $n \ge 1$, every finite-alphabet message $M$ independent of $S^n$, and every (possibly randomized, non-centered) encoder $X^n = f(M, S^n, \Theta)$ satisfying $\frac{1}{n}\mathbb{E}\|X^n\|^2 \le P$,
   $$\frac{1}{n} I(M; Y^n) - \frac{1}{n} I(M; Z^n) \le C_s(P, Q, N_Y, N_Z) \cdot \log 2.$$
   Consequently, even without requiring $n^{-1} I(M; Z^n) \to 0$, every asymptotically reliable rate-equivocation pair $(R, R_e)$ satisfies $R_e \le C_s(P, Q, N_Y, N_Z)$.
3. **[proved]** **Strict positivity of $w$ at the global maximizer.** For all $P > 0$, $Q > 0$, and $0 < A < B$, any global maximizer $v^*$ of $v \mapsto \Phi(v, k_{\min}(v))$ on $[(\sqrt{Q}-\sqrt{P})_+^2, (\sqrt{Q}+\sqrt{P})^2]$ satisfies $w(v^*, k_{\min}(v^*)) > 0$. Thus the optimal operating point always lies in either the interior balanced regime $0 < w^* \le A$ or the genie-limited Costa regime $w^* > A$, never in $w^* \le 0$.
4. **[proved]** **Exact infinite-state ($Q \to \infty$) secrecy capacity limit.** For fixed $P > 0$ and $0 < A = N_Y < B = N_Z$,
   $$\lim_{Q \to \infty} C_s(P, Q, A, B) = \begin{cases} \dfrac{1}{2}\log_2\!\left(\dfrac{B}{A}\right), & B \le P, \\[10pt] \dfrac{1}{2}\log_2\!\left(\dfrac{(B + P)^2}{4 P A + (B - P)^2}\right), & P < B < P + 2A, \\[10pt] \dfrac{1}{2}\log_2\!\left(1 + \dfrac{P}{A}\right), & B \ge P + 2A. \end{cases}$$
   In particular, for $P < B < P + 2A$, even arbitrarily strong known Gaussian interference fails to attain either the state-free Costa limit $\frac{1}{2}\log_2(1 + P/A)$ or the high-SNR wiretap limit $\frac{1}{2}\log_2(B/A)$; e.g., at $(P, A, B) = (1, 1, 2)$, $\lim_{Q\to\infty} C_s = \frac{1}{2}\log_2(9/5) \approx 0.4239984533 < 0.5$ bits/use.

## Details

### 1. Line-by-line Audit of `2026-12-12-codex-new-r1-f.md` (Claim 1)

#### 1.1. Second-moment parameterization and global sign flip
For any blocklength-$n$ code with randomized encoder $X^n = f(M, S^n, \Theta)$ ($\Theta \perp (M, S^n, Z_Y^n, Z_Z^n)$) and $\frac{1}{n}\mathbb{E}\|X^n\|^2 \le P$, set $T^n = X^n + S^n$, $v = \frac{1}{n}\mathbb{E}\|T^n\|^2 \le (\sqrt{P} + \sqrt{Q})^2 < \infty$, and $\tilde k = \frac{1}{n}\mathbb{E}\langle S^n/\sqrt{Q}, T^n\rangle$. Choose the deterministic sign $\sigma \in \{+1, -1\}$ so that $k := \sigma \tilde k = |\tilde k| \ge 0$, and set $G^n := \sigma S^n / \sqrt{Q}$.
- Since $S^n \sim \mathcal{N}(0, Q I_n)$ is symmetric and independent of $M$, $G^n \sim \mathcal{N}(0, I_n)$ remains independent of $M$ and of the channel noise $N^n$.
- By Cauchy–Schwarz, $0 \le k \le \sqrt{v}$.
- Because $k = |\tilde k| \ge \tilde k$, the global sign flip *relaxes* the power constraint in the right direction:
  $$v + Q - 2k\sqrt{Q} \le v + Q - 2\tilde k\sqrt{Q} = \frac{1}{n}\mathbb{E}\|T^n - S^n\|^2 = \frac{1}{n}\mathbb{E}\|X^n\|^2 \le P.$$
- Feasibility of $k \in \bigl[\frac{(v+Q-P)_+}{2\sqrt{Q}}, \sqrt{v}\bigr]$ holds iff $v + Q - P \le 2\sqrt{Qv} \iff (\sqrt{Q}-\sqrt{P})_+^2 \le v \le (\sqrt{Q}+\sqrt{P})^2$.

#### 1.2. Regularity of $F(t)$, I-MMSE, and differential-entropy lower bound
Let $W_t^n = \sqrt{t}\, T^n + N^n$ with $N^n \sim \mathcal{N}(0, I_n)$ independent of $(M, S^n, \Theta, T^n)$, and $F(t) = \frac{1}{n} I(M; W_t^n)$.
- **Smoothness and I-MMSE for arbitrary encoders:** Since $\mathbb{E}\|T^n\|^2 = nv < \infty$ and $M$ has finite support $\mathcal{M}_n$ with $P(M=m) > 0$, we have $\mathbb{E}[\|T^n\|^2 \mid M = m] \le \frac{nv}{P(M=m)} < \infty$ for each $m$. By vector I-MMSE (Guo–Shamai–Verdú 2005, Theorem 2; Guo–Wu–Shamai–Verdú 2011, Theorem 1), both $t \mapsto I(T^n; W_t^n)$ and $t \mapsto I(T^n; W_t^n \mid M = m)$ are $C^\infty$ on $(0, \infty)$ with derivatives $\frac{1}{2}\mathbb{E}\|T^n - \mathbb{E}[T^n \mid W_t^n]\|^2$ and $\frac{1}{2}\mathbb{E}[\|T^n - \mathbb{E}[T^n \mid M=m, W_t^n]\|^2 \mid M = m]$, respectively. Using the Markov chain $M - T^n - W_t^n$, $F(t) = \frac{1}{n}[I(T^n; W_t^n) - I(T^n; W_t^n \mid M)]$ is $C^\infty$ on $(0, \infty)$ with
  $$2F'(t) = \frac{1}{n}\mathbb{E}\|T^n - \mathbb{E}[T^n \mid W_t^n]\|^2 - m(t), \qquad m(t) := \frac{1}{n}\mathbb{E}\|T^n - \mathbb{E}[T^n \mid M, W_t^n]\|^2.$$
  Comparing $\mathbb{E}[T^n \mid W_t^n]$ to the no-intercept linear estimator $\frac{\sqrt{t}\,v}{1+tv} W_t^n$ gives $\frac{1}{n}\mathbb{E}\|T^n - \mathbb{E}[T^n \mid W_t^n]\|^2 \le \frac{v}{1+tv}$ even when $\mathbb{E}[T^n] \ne 0$, because $N^n \perp T^n$ and $\mathbb{E}[N^n] = 0$. Hence $2F'(t) \le \frac{v}{1+tv} - m(t) \le \frac{v}{1+tv}$, which immediately yields $F(a) - F(b) \le H(v)$.
- **Genie bound:** $I(M; W_a^n) \le I(M; W_a^n, G^n) = I(M; W_a^n \mid G^n) \le I(T^n; W_a^n \mid G^n) = h(\sqrt{a}(T^n - kG^n) + N^n \mid G^n) - h(N^n) \le n L_a(r)$, because $\frac{1}{n}\mathbb{E}\|\sqrt{a}(T^n - kG^n) + N^n\|^2 = a(v - k^2) + 1 = 1 + ar$ (again valid without zero-mean assumptions). This covers $r = 0$ (giving $F(a) \le 0$) and $w \ge A$.
- **Gaussian maximum-entropy bound on $e(t)$ without density assumptions:** Set $\hat G^n = \mathbb{E}[G^n \mid M, W_t^n]$ and $e = \frac{1}{n}\mathbb{E}\|G^n - \hat G^n\|^2$. Since $G^n \sim \mathcal{N}(0, I_n)$ and $N^n \sim \mathcal{N}(0, I_n)$ is independent of $(M, G^n, T^n)$, the conditional law of $(G^n, W_t^n)$ given $M = m$ is absolutely continuous with respect to Lebesgue measure on $\mathbb{R}^{2n}$. Even more directly, letting $q(g \mid \hat g) = (2\pi e)^{-n/2}\exp(-\|g - \hat g\|^2/(2e))$ for $e > 0$ and $\phi_1(g) = (2\pi)^{-n/2}\exp(-\|g\|^2/2)$:
  $$\frac{1}{n}I(G^n; M, W_t^n) \ge \frac{1}{n}I(G^n; \hat G^n) = \frac{1}{n}\mathbb{E}\!\left[\log\frac{q(G^n\mid\hat G^n)}{\phi_1(G^n)}\right] + \frac{1}{n}\mathbb{E}\!\left[D_{\mathrm{KL}}\bigl(P_{G^n\mid\hat G^n}\,\|\,q(\cdot\mid\hat G^n)\bigr)\right] \ge -\frac{1}{2}\log e.$$
  Moreover $e = 0$ is impossible since $I(G^n; M, W_t^n) \le I(T^n; W_t^n \mid M) \le n L_t(v) < \infty$, which forces $e \ge (1+tv)^{-1} > 0$.

#### 1.3. Gaussian comparison law and the core $0 < w < A$ converse
For $r = v - k^2 > 0$, under the scalar Gaussian law $T = kG + \sqrt{r}D$, $U = T - \lambda G$, $W_t = \sqrt{t}T + N$:
- Let $M_0 := \sqrt{v+B} - k > 0$ (strict since $k \le \sqrt{v} < \sqrt{v+B}$). Then $\lambda_0 = w/M_0$ satisfies $k - \lambda_0 = r/M_0 > 0$, and
  $$M_0(1+ar)(\lambda_0 - \lambda_C) = w(1+ar) - kM_0 = w(1+ar) - (w + r) = r(aw - 1),$$
  confirming $\lambda_0 \ge \lambda_C \iff w \ge A$ identically.
- At $\lambda = \lambda_0 \in (0, \lambda_C)$ (the regime $0 < w < A$), $I(U; G) = I(U; W_b)$ and
  $$\operatorname{Var}(T \mid U) = \frac{\lambda_0^2 r}{r + (k - \lambda_0)^2} = \frac{w^2}{M_0^2 + r} = \frac{w^2}{B - 2w} = d,$$
  with $B - 2w = M_0^2 + r \ge (\sqrt{v+B}-\sqrt{v})^2 > 0$ strictly. Also $m_* = \operatorname{Var}(T \mid U, W_t) = \frac{d}{1+td} = \lambda^2 e_*$ since $T = U + \lambda G$, and $2g'(t) = \frac{v}{1+tv} - m_*$.
- For $t \in (b, a)$ with $F(t) \ge g(t)$:
  1. $-\frac{1}{2}\log e \le n^{-1}I(G^n; M, W_t^n)$ (Section 1.2).
  2. $I(G^n; M, W_t^n) = I(G^n; W_t^n \mid M) \le I(T^n; W_t^n \mid M)$ using $G^n \perp M$ and the conditional Markov chain $G^n - (M, T^n) - W_t^n$ (valid for randomized encoders because $N^n \perp (M, G^n, \Theta, T^n)$).
  3. $n^{-1}I(T^n; W_t^n \mid M) = n^{-1}I(T^n; W_t^n) - F(t) \le L_t(v) - F(t) \le L_t(v) - g(t)$.
  4. Since $\lambda = \lambda_0 > 0$, $T = U + \lambda G$ is a bijective affine function of $G$ given $U$, so $L_t(v) - g(t) = I(T; W_t) - I(U; W_t) + I(U; G) = I(T; W_t \mid U) + I(U; G) = I(G; W_t \mid U) + I(G; U) = I(G; U, W_t) = -\frac{1}{2}\log e_*$.
  Thus $e \ge e_*$.
- Choosing $c = \frac{\operatorname{Cov}(G, U \mid W_t)}{\operatorname{Cov}(T, U \mid W_t)} = \frac{k - \lambda(1+tr)}{v - \lambda k}$:
  - Since $0 < \lambda < \lambda_C = \frac{k}{1+ar}$ and $t < a$, we have $k - \lambda(1+tr) > k - \lambda_C(1+ar) = 0$ and $v - \lambda k > v - k^2 = r > 0$, so $c > 0$.
  - $1 - c\lambda = \frac{r + (k-\lambda)^2 + t\lambda^2 r}{v - \lambda k} > 0$.
  - Under the scalar Gaussian law, $\operatorname{Cov}(G - cT, U \mid W_t) = 0$, so $G - cT \perp U \mid W_t$, whence $\operatorname{Var}(G - cT \mid W_t) = \operatorname{Var}(G - cT \mid U, W_t) = (1 - c\lambda)^2 e_*$.
  - The scalar linear MMSE estimator $\alpha W_t$ with $\alpha = \frac{\sqrt{t}(k - cv)}{1+tv}$ applied coordinatewise to $W_t^n$ has per-coordinate MSE
    $$\frac{1}{n}\mathbb{E}\|G^n - cT^n - \alpha W_t^n\|^2 = 1 - 2(c + \alpha\sqrt{t})k + (c + \alpha\sqrt{t})^2 v + \alpha^2 = (1 - c\lambda)^2 e_*,$$
    depending **only** on the three matched raw second moments $(1, k, v)$ and $N^n \perp (G^n, T^n)$, $\mathbb{E}[N^n] = 0$, $\frac{1}{n}\mathbb{E}\|N^n\|^2 = 1$ — valid for arbitrary non-centered, correlated, non-Gaussian block codes.
  - Because $\hat G^n := \alpha W_t^n + c\mathbb{E}[T^n \mid M, W_t^n]$ is a function of $(M, W_t^n)$, MMSE optimality and Minkowski's inequality give
    $$\sqrt{e_*} \le \sqrt{e} \le \left(\frac{1}{n}\mathbb{E}\|G^n - \hat G^n\|^2\right)^{1/2} \le (1 - c\lambda)\sqrt{e_*} + c\sqrt{m},$$
    so dividing by $c > 0$ yields $\lambda\sqrt{e_*} \le \sqrt{m}$, i.e., $m \ge \lambda^2 e_* = m_*$, and therefore $F'(t) \le g'(t)$.
- **Exact ODE / no-upward-crossing argument:** Let $D(t) := F(t) - g(t) \in C^1([b, a])$. Since $g(b) = 0$, $D(b) = F(b) \ge 0$. Suppose for contradiction that $D(a) > D(b)$. Set $t_0 := \sup\{t \in [b, a] : D(t) \le D(b)\}$. By continuity, $t_0 < a$, $D(t_0) = D(b)$, and $D(t) > D(b) \ge 0$ for all $t \in (t_0, a]$. Hence $D'(t) \le 0$ for all $t \in (t_0, a)$, so by the Mean Value Theorem $D(a) \le D(t_0) = D(b)$, a contradiction. Thus $F(a) - g(a) \le F(b)$.
- **Branch continuity and $k$-monotonicity:** At $w = A$, $\lambda_0 = \lambda_C$, so $H(v) - H(d) = I(U; W_a) - I(U; G) = I(U; W_a \mid G) = L_a(r)$. For fixed $v$, $w$ increases strictly in $k$, $r$ decreases strictly in $k$, $d = (w_+)^2/(B-2w)$ increases weakly in $k$ (since $B-2w > 0$ decreases as $w > 0$ increases), and $H'(d) = \frac{a-b}{2(1+ad)(1+bd)} > 0$. Hence $\Phi(v, k)$ is continuous and weakly decreasing in $k$, maximized at $k = k_{\min}(v)$.

#### 1.4. Audit of continuous-alphabet strong-secrecy achievability
Every step in lines 155–196 of `2026-12-12-codex-new-r1-f.md` is rigorous:
- **Strict power slack via scaling:** Whenever the target rate is positive, the optimal Gaussian law has $r > 0$ and $\operatorname{Var}(X) > 0$. Scaling $X \mapsto X_\epsilon = (1-\epsilon)X$ while keeping $(U, G)$ fixed preserves the deterministic map $(U, G) \mapsto X_\epsilon = (1-\epsilon)(U + (\lambda - \sqrt{Q})G)$ and yields $\operatorname{Var}(X_\epsilon) = (1-\epsilon)^2 \operatorname{Var}(X) < P$ with continuous convergence of $I(U; W_{a,\epsilon})$ and $I(U; W_{b,\epsilon})$ (since $\operatorname{Var}(U) \ge r > 0$ and $\operatorname{Var}(W_{t,\epsilon} \mid U) \ge 1$).
- **Threshold decoding:** For any rate $R < C_s$, choose $R' \in (R\log 2, C_s\log 2)$ and $J > \max\{I(U; G), I(U; W_{b,\epsilon})\}$ with $R' + J < \tau < I(U; W_{a,\epsilon})$. Rounding sizes down ($\mathcal{M}_n = \lfloor e^{nR'}\rfloor \ge 2^{nR}$ for large $n$, $\mathcal{J}_n = \lfloor e^{nJ}\rfloor$) gives missed-detection error $\to 0$ by WLLN and false-alarm error $\le e^{-n(\tau - R' - J)} \to 0$.
- **Continuous-alphabet soft covering in TV:** For $V \in \{G, W_{b,\epsilon}\}$, $|\rho_{U,V}| < 1$ strictly (since $r > 0$ and $W_{b,\epsilon}$ contains independent unit Gaussian noise), so the Gaussian information density $\iota(U; V) = \log\frac{p_{V|U}(V|U)}{p_V(V)}$ has finite MGF in an open neighborhood of $0$. For $I(U; V) < s < J$, truncating $\tilde p(v^n \mid u^n) = p(v^n \mid u^n)\mathbf{1}\{p(v^n\mid u^n)/p(v^n) \le e^{ns}\}$ yields discarded mass $\eta_n = \mathbb{P}[\iota_n(U^n; V^n) > ns] \le e^{-n\gamma}$ by Cramér/Chernoff, and for each $v^n$ the truncated likelihood-ratio bin average $\tilde q_m(v^n)/p_V^n(v^n)$ has variance at most $e^{ns}/\mathcal{J}_n$. Integrating $\mathbb{E}|\tilde q_m(v^n)/p_V^n(v^n) - \mu(v^n)/p_V^n(v^n)| \le \sqrt{e^{ns}/\mathcal{J}_n}$ against $p_V^n(v^n)\,dv^n$ by Tonelli gives $\mathbb{E}_{\mathcal{C}}\|q_m - p_V^n\|_{\mathrm{TV}} \le \eta_n + \frac{1}{2}\sqrt{e^{ns}/\mathcal{J}_n} = O(e^{-n\beta})$.
- **Real encoder, peak-power truncation, and strong secrecy:** Sampling $L$ from the well-defined ideal posterior $P^{\mathrm{id}}_{\mathcal{C}}(L \mid M=m, G^n)$ (denominator strictly positive everywhere) shifts TV by exactly $\frac{1}{\mathcal{M}_n}\sum_m \|q_m - p_G^n\|_{\mathrm{TV}}$. Zeroing out blocks with $\|\tilde X^n\|^2 > nP$ guarantees even a per-block peak power constraint $\|X^n\|^2 \le nP$ a.s. while changing TV by $O(e^{-n\beta'})$ (Chernoff bound on $\chi^2_n$). Markov's inequality selects a deterministic codebook with $P_e^{(n)} \to 0$ and $\delta_n := \|P_{\mathcal{C}_n}(M, W_b^n) - P_M P_{W_b}^n\|_{\mathrm{TV}} = O(e^{-n\beta''})$. In a maximal coupling of $(M, W_b^n)$ and $(M', W_b'^n) \sim P_M P_{W_b}^n$ with mismatch indicator $E = \mathbf{1}\{(M, W_b^n) \ne (M', W_b'^n)\}$,
  $$I(M; W_b^n) = H(M' \mid W_b'^n) - H(M \mid W_b^n) \le H(E) + \bigl[H(M' \mid W_b'^n, E) - H(M \mid W_b^n, E)\bigr] \le h_2(\delta_n) + \delta_n \log \mathcal{M}_n \to 0,$$
  which holds for continuous $W_b^n$ because $M$ and $E$ are finite discrete variables (and is even tighter by a factor of 2 on $h_2(\delta_n)$ than the $2h_2(\delta_n)$ noted in `2026-12-12-codex-new-r1-f.md`).
- **Edge cases ($N_Y \ge N_Z$, $Q=0$, $P=0$, $N_Y=0<N_Z$):** All verified. In particular, as `2026-12-12-codex-new-r1-f.md` notes, for the identical-gain model $Y_i = X_i + S_i + Z_{Y,i}$, $Z_i = X_i + S_i + Z_{Z,i}$, when $N_Y \ge N_Z$ Bob is stochastically degraded with respect to Eve, so $C_s = 0$ (the contrary remark in `problems/dirty-paper-wiretap-channel.md` applies only to unequal state gains, e.g., $Z = X + \beta S + Z_Z$ with $\beta \ne 1$).

#### 1.5. Audit of Claim 2
At $(P, Q, A, B) = (1, 1, 1, 2)$, the feasible range is $v \in [0, 4]$ with $k = v/2$.
- For $v \in [0, 2]$, $\sqrt{v+2} \le 2$, so $w = \frac{v}{2}(\sqrt{v+2}-2) \le 0$, $d = 0$, and the objective is strictly increasing $H(v)$ up to $H(2)/\log 2 = \frac{1}{2}\log_2(3/2) \approx 0.2924812504$.
- For $v \in [0, 4]$, $w < 1 = A$ everywhere because $v^2(v+2) - 4(v+1)^2 = v(v-4)(v+2) - 4 \le -4 < 0$.
- For $v \in [2, 4]$, substituting $x = \sqrt{v+2} - 2 \in [0, \sqrt{6}-2]$ gives $v = x^2 + 4x + 2$, $2 + v = (x+2)^2$, $z = vx$, $w = z/2$, $d = z^2/(8 - 4z)$, $4 - z = (x+2)(2 - 2x - x^2)$, and
  $$\exp\bigl(2(H(v) - H(d))\bigr) = \frac{(1+v)(4-z)^2}{(2+v)(8 - 4z + z^2)} = \frac{(1+v)(2 - 2x - x^2)^2}{8 - 4z + z^2} =: \frac{p(x)}{q(x)},$$
  with $q(x) = (z - 2)^2 + 4 \ge 4 > 0$. Exact rational polynomial expansion (verified below) confirms $p'(x)q(x) - p(x)q'(x) = 2f(x)$ identically. By Descartes' rule of signs (`[+, -, -, -, +, +, +, +, +, +]`), $f$ has at most two positive roots; since $f(0) = 16 > 0$, $f(1/5) = -4.813705728 < 0$, $f(\sqrt{6}-2) \approx -39.59 < 0$, $f(1/2) = -44.279296875 < 0$, and $f(+\infty) = +\infty$, $f$ has a unique root $x^* \in (0, 1/5) \subset (0, \sqrt{6}-2)$, where $p/q$ attains its global maximum on $[0, \sqrt{6}-2]$.

---

### 2. Proof of Claim 2 (Non-asymptotic finite-blocklength and equivocation converse)

Fix any blocklength $n \ge 1$ and any code with $\frac{1}{n}\mathbb{E}\|X^n\|^2 \le P$, yielding feasible $(v, k)$ and $F(t) = \frac{1}{n}I(M; W_t^n) \ge 0$. Notice that none of the four cases in the converse requires $F(b) = o(1)$:
- If $r = 0$: $F(a) \le L_a(0) = 0 \le \Phi(v, k) + F(b)$.
- If $r > 0$ and $w \le 0$: $F(a) - F(b) \le H(v) = \Phi(v, k)$.
- If $r > 0$ and $0 < w < A$: since $D(b) = F(b) - g(b) = F(b) \ge 0$, the ODE comparison argument in Section 1.3 gives $D(a) \le D(b)$, i.e., $F(a) - F(b) \le g(a) = H(v) - H(d) = \Phi(v, k)$.
- If $r > 0$ and $w \ge A$: $F(a) \le L_a(r) \implies F(a) - F(b) \le L_a(r) = \Phi(v, k)$ (using $F(b) \ge 0$).

In all cases,
$$\frac{1}{n}I(M; Y^n) - \frac{1}{n}I(M; Z^n) = F(a) - F(b) \le \Phi(v, k) \le \Phi\bigl(v, k_{\min}(v)\bigr) \le C_s(P, Q, A, B)\log 2.$$
For any sequence of reliable codes ($P_e^{(n)} \to 0$) achieving equivocation rate $R_e = \liminf_{n\to\infty}\frac{1}{n}H_2(M \mid Z^n)$, Fano's inequality gives
$$\frac{1}{n}H_2(M \mid Z^n) = \frac{1}{n}\bigl[H_2(M) - I_2(M; Z^n)\bigr] \le \frac{1}{n}\bigl[I_2(M; Y^n) - I_2(M; Z^n)\bigr] + o(1) \le C_s(P, Q, A, B) + o(1). \qquad \square$$

---

### 3. Proof of Claim 3 ($w(v^*) > 0$ at every global maximizer)

Assume $P > 0$, $Q > 0$, and $0 < A < B$. Let $v_{\min} = (\sqrt{Q}-\sqrt{P})_+^2$ and $v_{\max} = (\sqrt{Q}+\sqrt{P})^2$, and write $\psi(v) := \Phi(v, k_{\min}(v))$, $w(v) := k_{\min}(v)\sqrt{v+B} - v$.
- At the right endpoint $v = v_{\max}$, $k_{\min}(v_{\max}) = \sqrt{v_{\max}} > 0$, so $w(v_{\max}) = \sqrt{v_{\max}}(\sqrt{v_{\max}+B} - \sqrt{v_{\max}}) > 0$.
- On any subinterval where $w(v) < 0$, we have $d(v) = 0$ and $\psi(v) = H(v)$, which is strictly increasing since $H'(v) = \frac{a-b}{2(1+av)(1+bv)} > 0$. Thus no maximizer can satisfy $w(v^*) < 0$.
- Suppose $w(v_0) = 0$ for some $v_0 \in [v_{\min}, v_{\max})$. Note $v_0 < v_{\max}$ since $w(v_{\max}) > 0$. Near $v_0$, $k_{\min}(v)$ is piecewise linear with bounded one-sided derivatives, so $w(v) = O(v - v_0)$ as $v \to v_0^+$. Hence $d(v) = \frac{(w(v)_+)^2}{B - 2w(v)} = O((v - v_0)^2)$ as $v \to v_0^+$, which implies $H(d(v)) = O((v - v_0)^2)$. Consequently, the right derivative of $\psi$ at $v_0$ satisfies
  $$\psi'_+(v_0) = H'(v_0) > 0.$$
  Therefore $v_0$ cannot be a global maximizer. Hence every global maximizer satisfies $w(v^*) > 0$. $\square$

---

### 4. Proof of Claim 4 (Exact $Q \to \infty$ asymptotics)

Fix $P > 0$ and $0 < A < B$, and let $Q > P$. Parameterize $v \in [(\sqrt{Q}-\sqrt{P})^2, (\sqrt{Q}+\sqrt{P})^2]$ by $v = (\sqrt{Q} + s)^2$ with $s \in [-\sqrt{P}, \sqrt{P}]$, and set $u := s^2 \in [0, P]$. Then $v + Q - P = 2Q + 2s\sqrt{Q} + u - P > 0$ for all large $Q$, so
$$k = \sqrt{Q} + s + \frac{u - P}{2\sqrt{Q}}, \qquad r = v - k^2 = P - u + O(Q^{-1/2}),$$
and since $\sqrt{v + B} = \sqrt{Q} + s + \frac{B}{2(\sqrt{Q}+s)} + O(Q^{-3/2})$,
$$w = k\sqrt{v+B} - v = \frac{B - P + u}{2} + O(Q^{-1/2}),$$
uniformly in $s \in [-\sqrt{P}, \sqrt{P}]$. Also $H(v) = \frac{1}{2}\log\frac{B}{A} + O(Q^{-1})$. Passing to the uniform limit $Q \to \infty$ (valid by compactness of $u \in [0, P]$ and continuity of $\Phi$):
$$\lim_{Q \to \infty} C_s(P, Q, A, B) = \frac{1}{\log 2}\max_{u \in [0, P]} \Psi(u),$$
where $w_\infty(u) := \frac{B - P + u}{2}$ and
$$\Psi(u) = \begin{cases} \frac{1}{2}\log\frac{B}{A} - H\!\left(\frac{(w_\infty(u)_+)^2}{B - 2w_\infty(u)}\right), & w_\infty(u) \le A, \\ L_a(P - u), & w_\infty(u) > A. \end{cases}$$
Observe that $B - 2w_\infty(u) = P - u$.
- **Case $B \le P$:** At $u = P - B \in [0, P]$, $w_\infty(u) = 0$, giving $\Psi(P - B) = \frac{1}{2}\log\frac{B}{A}$, which is the global upper bound on $\Psi$ (since $H(d) \ge 0$ and, if $w_\infty(u) > A$, $P - u < B - 2A$ is not needed because $\Psi$ is decreasing in $u$ for $w_\infty > 0$). Wait: verify $\Psi(u)$ is weakly decreasing on $\{u : w_\infty(u) \ge 0\}$: as $u$ increases, $w_\infty(u) \ge 0$ increases and $P - u$ decreases, so both $d_\infty(u) = \frac{w_\infty(u)^2}{P - u}$ increases (hence $\frac{1}{2}\log\frac{B}{A} - H(d_\infty(u))$ decreases) and $L_a(P - u)$ decreases, with continuity at $w_\infty(u) = A$. Thus $\max_{u \in [0, P]} \Psi(u) = \Psi\bigl((P - B)_+\bigr)$!
- **Case $P < B < P + 2A$:** $(P - B)_+ = 0$, and $0 < w_\infty(0) = \frac{B-P}{2} < A$, so $d_\infty(0) = \frac{(B-P)^2}{4P}$, giving
  $$\Psi(0) = \frac{1}{2}\log\frac{B}{A} - \frac{1}{2}\log\frac{1 + d_\infty(0)/A}{1 + d_\infty(0)/B} = \frac{1}{2}\log\frac{B + d_\infty(0)}{A + d_\infty(0)} = \frac{1}{2}\log\frac{(B + P)^2}{4PA + (B - P)^2}.$$
- **Case $B \ge P + 2A$:** $(P - B)_+ = 0$, and $w_\infty(0) = \frac{B-P}{2} \ge A$, giving $\Psi(0) = L_a(P) = \frac{1}{2}\log(1 + P/A)$. $\square$

---

## Verification

I independently verified every algebraic, analytic, and numerical aspect of `2026-12-12-codex-new-r1-f.md` and Claims 1–4 above using Python 3:

1. **Exact rational verification of Claim 2:** Using `fractions.Fraction`, verified $(x+2)(2-2x-x^2) = 4 - z$ and $p'q - pq' = 2f$ identically, $f(0)=16$, $f(1/5)=-4.813705728$, $f(\sqrt{6}-2)\approx -39.59$, $f(1/2)=-44.279296875$, and 100-step rational bisection gave $x^* = 0.161395907176712$, $v^* = 2.671632267560241$, $k^* = 1.335816133780121$, $\lambda^* = 0.261144063457043$, $C_s(1,1,1,2) = 0.315793358316810$ bits/use.
2. **Random algebraic identity stress test (1,000 trials):** Across 1,000 random $(A, B, v, k, t)$ tuples, max error across $\operatorname{Var}(T\mid U)=d$, $I(U;G)=I(U;W_b)$, $m_* = \lambda^2 e_*$, $L_t(v) - g(t) = -\frac{1}{2}\log e_*$, and $\operatorname{Var}(G-cT\mid W_t) = (1-c\lambda)^2 e_*$ was $1.16 \times 10^{-14}$.
3. **Concavity in $P$ (time-sharing test):** Across 200 random $(Q, A, B, P_1, P_2, \theta)$ trials and 6 parameter sweeps ($Q \in [1, 100]$), max concavity violation was $-8.43 \times 10^{-10}$ (strictly concave; time-sharing cannot improve the formula).
4. **Comparison against 2D Gaussian Chen–Vinck and 2-auxiliary Goldfeld–Cuff–Permuter / Liu–Chen inner bounds across 8 parameter tuples (including both $0 < w^* \le A$ and $w^* > A$):** Every multi-auxiliary scheme converged up to the exact Claim 1 ceiling with nonpositive gap ($\le -3.09 \times 10^{-11}$):
   - $(1,1,1,2)$ (`0<w<=A`): Claim `0.31579336`, 2D-CV `0.31579336`, 2-aux GCP `0.31579319`, 2-aux Key+WT `0.31557971`.
   - $(0.5,2,1,5)$ (`w>A`): Claim `0.29248125`, 2D-CV `0.29248125`, 2-aux GCP `0.29248125`.
   - $(1,100,1,2)$ (`0<w<=A`): Claim `0.42114436`, 2D-CV `0.42114436`, 2-aux GCP `0.42110136`.
   - Benchmarks at $(1,1,1,2)$: state-free wiretap `0.20751875`, naive Costa ($X \perp S, \alpha=0.5$) `0.22971581`, optimal $X \perp S$ / El-Halabi et al. ($v=2, k=1, U=T$) `0.29248125`, **exact $C_s$ `0.31579336`**, separate $\max_v \min\{L_a(r), H(v)\}$ `0.34712005`, wiretap bound $H(4)$ `0.36848280`, genie bound `0.50000000`.
5. **Non-Gaussian / non-centered / Witsenhausen-like adversarial test:** Using 80-point Gauss–Hermite quadrature on $G$ and 1,200-point quadrature on $W_t$, verified all intermediate converse inequalities ($-\frac{1}{2}\log e \le I(G; M, W_t) \le L_t(v) - F(t)$, Minkowski triangle inequality $\sqrt{e} \le (1-c\lambda)\sqrt{e_*} + c\sqrt{m}$, linear MMSE bound, and $F(a)-F(b) \le \Phi(v,k)$) on 6 nonlinear/non-Gaussian codes (Witsenhausen sign + BPSK, non-centered cubic + 4-PAM, modulo sawtooth lattice, negative-$k$ sign flip, nonlinear $\tanh$, state-amplified BPSK). All passed with zero violations.
6. **$Q \to \infty$ asymptotics (Claim 4):** Evaluated at $Q = 10^6$ across 6 tuples spanning $B \le P$, $P < B < P+2A$, and $B \ge P+2A$; all matched Claim 4 to within $O(Q^{-1/2}) \le 7.2 \times 10^{-7}$.

Reproducible verification script (runs in `< 5` seconds):

```python
from fractions import Fraction as F
import numpy as np
from scipy.special import logsumexp

# 1. Exact rational verification of Claim 2
def poly_mul(a, b):
    res = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res

def poly_add(a, b, s=1):
    res = [F(0)] * max(len(a), len(b))
    for i, x in enumerate(a): res[i] += x
    for i, y in enumerate(b): res[i] += s * y
    return res

def poly_diff(a):
    return [F(i) * a[i] for i in range(1, len(a))]

z_p = [F(0), F(2), F(4), F(1)]
p_p = poly_mul([F(3), F(4), F(1)], poly_mul([F(2), F(-2), F(-1)], [F(2), F(-2), F(-1)]))
q_p = poly_add(poly_add([F(8)], [F(-4) * c for c in z_p]), poly_mul(z_p, z_p))
dpq = poly_add(poly_mul(poly_diff(p_p), q_p), poly_mul(p_p, poly_diff(q_p)), -1)
f_c = [F(c) for c in [16, -80, -104, -112, 76, 320, 266, 96, 16, 1]]
assert dpq[:len(f_c)] == [F(2) * c for c in f_c] and all(c == 0 for c in dpq[len(f_c):])

lo, hi = F(0), F(1, 5)
for _ in range(100):
    x = (lo + hi) / 2
    if sum(c * x**i for i, c in enumerate(f_c)) > 0:
        lo = x
    else:
        hi = x
v = x * x + 4 * x + 2
z = v * x
print("Exact C_s(1,1,1,2) =", np.log2(float((1 + v) * (4 - z)**2 / ((2 + v) * (8 - 4 * z + z * z)))) / 2)

# 2. Non-Gaussian adversarial test of all converse inequalities (n = 1)
gh_x, gh_w = np.polynomial.hermite.hermgauss(80)
g_pts, g_wts = np.sqrt(2.0) * gh_x, gh_w / np.sqrt(np.pi)
A, B = 1.0, 2.0
a, b = 1.0 / A, 1.0 / B
for name, fn, K in [
    ("Noncentered cubic+4PAM", lambda m, g: 0.3 + 0.5*g + 0.1*g**3 + 0.4*(m - 1.5), 4),
    ("Modulo sawtooth", lambda m, g: ((g + 0.7*m) % 1.4) - 0.7 + 1.2*g, 3),
    ("Negative-k sign flip", lambda m, g: -1.4*g + 0.7*(2*m - 1), 2),
]:
    T = np.array([fn(m, g_pts) for m in range(K)])
    v_c = np.sum(T**2 * g_wts[None, :]) / K
    k_raw = np.sum(T * g_pts[None, :] * g_wts[None, :]) / K
    g_s = (1.0 if k_raw >= 0 else -1.0) * g_pts
    k_c = abs(k_raw)
    r_c = v_c - k_c**2
    w_c = k_c * np.sqrt(v_c + B) - v_c
    t = 0.5 * (a + b)
    w_lim = np.sqrt(t) * np.max(np.abs(T)) + 7.0
    w_pts = np.linspace(-w_lim, w_lim, 1200)
    dw = w_pts[1] - w_pts[0]
    lk = -0.5 * np.log(2 * np.pi) - 0.5 * (w_pts[None, None, :] - np.sqrt(t) * T[:, :, None])**2
    lwg = np.log(g_wts)[None, :, None]
    lpwm = logsumexp(lk + lwg, axis=1)
    lpw = logsumexp(lpwm - np.log(K), axis=0)
    pwm = np.exp(lpwm)
    Ft = np.sum(pwm * (lpwm - lpw[None, :])) * dw / K
    post = np.exp(lk + lwg - lpwm[:, None, :])
    et = 1.0 - np.sum(pwm * (np.sum(post * g_s[None, :, None], axis=1))**2) * dw / K
    mt = v_c - np.sum(pwm * (np.sum(post * T[:, :, None], axis=1))**2) * dw / K
    IG = np.sum(np.exp(lk + lwg) * (lk - lpwm[:, None, :])) * dw / K
    lam = w_c / (np.sqrt(v_c + B) - k_c)
    d_c = w_c**2 / (B - 2 * w_c)
    e_star = (d_c / (1 + t * d_c)) / lam**2
    c_val = (k_c - lam * (1 + t * r_c)) / (v_c - lam * k_c)
    assert -0.5 * np.log(et) <= IG + 1e-6 <= 0.5 * np.log(1 + t * v_c) - Ft + 1e-6
    assert np.sqrt(et) <= (1 - c_val * lam) * np.sqrt(e_star) + c_val * np.sqrt(mt) + 1e-6
    print(f"PASS {name}: 0 < w={w_c:.3f} < A, tri_slack={(1-c_val*lam)*np.sqrt(e_star)+c_val*np.sqrt(mt)-np.sqrt(et):.4e}")
```

## Dead ends

All attempted refutations failed — which is positive evidence for the proof's solidity:
- **Time-sharing refutation:** Tested whether $C_s(P, Q, A, B)$ could be non-concave in $P$ (which would have allowed time-sharing to beat Claim 1). Numerically strictly concave across 200 random tuples and all tested sweeps.
- **Multi-auxiliary / state-as-key refutation:** Tested 2D Gaussian Chen–Vinck binning, 2-auxiliary Liu–Chen / Goldfeld–Cuff–Permuter superposition, and explicit state-as-key + wiretap schemes across 8 parameter regimes. None exceeded Claim 1; all matched it at optimality.
- **Non-Gaussian / Witsenhausen-type refutation:** Tested nonlinear, non-centered, and modulo-lattice mappings $T = f(M, G)$ against the intermediate linear-estimation and triangle-inequality steps of the converse; every inequality held with positive slack.
- **Scope limitation (open extensions):** As noted in `2026-12-12-codex-new-r1-f.md`, the proof relies critically on identical scalar signal $T = X + S$ entering both $Y$ and $Z$ with Gaussian state $S$. Unequal state gains ($Z = X + \beta S + Z_Z$, $\beta \ne 1$), vector/MIMO channels, causal state encoding, and general discrete memoryless channels remain open.

## References

- Prior attempt audited: `attempts/dirty-paper-wiretap-channel/2026-12-12-codex-new-r1-f.md`.
- C. Mitrpant, A. J. Han Vinck, and Y. Luo, "An achievable region for the Gaussian wiretap channel with side information," *IEEE Trans. Inf. Theory*, vol. 52, no. 5, pp. 2181–2190, May 2006.
- W. Liu and B. Chen, "Wiretap channel with two-sided channel state information," *Proc. Asilomar Conf. Signals, Syst., Comput.*, 2007 (and *IEEE ISIT*, 2007).
- Y. Chen and A. J. Han Vinck, "Wiretap channel with side information," *IEEE Trans. Inf. Theory*, vol. 54, no. 1, pp. 395–402, Jan. 2008.
- M. El-Halabi, T. Liu, C. Georghiades, and S. Shamai (Shitz), "Secret writing on dirty paper: A deterministic view," *IEEE Trans. Inf. Theory*, vol. 58, no. 6, pp. 3419–3429, June 2012 (arXiv:1101.1688).
- Z. Goldfeld, P. Cuff, and H. H. Permuter, "Wiretap channels with random states non-causally available at the encoder," *IEEE Trans. Inf. Theory*, vol. 66, no. 3, pp. 1497–1519, Mar. 2020 (arXiv:1608.00743).
- D. Guo, S. Shamai (Shitz), and S. Verdú, "Mutual information and minimum mean-square error in Gaussian channels," *IEEE Trans. Inf. Theory*, vol. 51, no. 4, pp. 1261–1282, Apr. 2005.
- D. Guo, Y. Wu, S. Shamai (Shitz), and S. Verdú, "Estimation in Gaussian noise: Properties of the minimum mean-square error," *IEEE Trans. Inf. Theory*, vol. 57, no. 4, pp. 2371–2385, Apr. 2011.

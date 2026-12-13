---
problem: spherical-code-rate-exponent
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We conduct a complete line-by-line audit of `2026-12-12-codex-new-r1-a.md`, confirming all three of its claims (including exact numerical verification of the single-summand Gaussian-mixture entropy coupling via Sinkhorn optimization), and extend its framework strictly in five directions: (1) we extend the counterexample to Chang et al. (`arXiv:1706.04709v2`, Theorem 3) from $\theta = \pi/4$ to **every** angle $\theta \in (0, \pi/2)$, showing that $(1+\varepsilon)\theta$-clipping leaves $M(n,\theta)$ invariant while collapsing Chang et al.'s rate functional to $O(\varepsilon) \to 0$; (2) we derive an **explicit non-asymptotic finite-$n$ bound** with an $L^2$-upgraded error rate $O_s\big((\sigma^2 + \varepsilon)^{1/3}\big)$ (improving naive $L^1$ Markov's $\varepsilon^{1/4}$ to $\varepsilon^{1/3}$), yielding a **quantitative structural dichotomy** showing that any spherical code beating $I(s) = -\frac{1}{2}\ln(1-s^2)$ by $\gamma > 0$ must satisfy $\sigma^2 + \varepsilon \ge c(s)\gamma^3$; (3) we prove a dimension-free **Universal Permutation-to-Product $W_2$ Coupling** ($W_2^2(P_a, Z_a) \le 4\sqrt{2}\|a\|_\infty$ for all $a \in S^{n-1}$) and combine it with heavy-coordinate matching to prove **unconditionally** (with zero boundedness, sparsity, or finite-alphabet hypotheses) that no permutation orbit, signed-permutation orbit, or mixture of orbits with Rényi-2 entropy $H_2 = o(n)$ can beat $I(s)$; (4) via radial Gaussianization and Talagrand's $T_2$ inequality, we prove a **Sublinear-KL Barrier** showing that **any** law $P_n$ on $S^{n-1}$ with $D_{\mathrm{KL}}(P_n \| \sigma_{n-1}) = o(n)$ (and any $o(n)$-KL perturbation of a $T_2(C/n)$ Claim-2 law, removing boundedness and indicator-conditioning from `codex-new-r1-a` Claim 3) cannot beat $I(s)$; and (5) we extend Claim 2 to **$m_n$-dependent** ($m_n = o(n)$) and **$\beta$-mixing** sequences via blocking with gaps. The unrestricted rates $R_s(\theta)$ and $\underline{R}_s(\theta)$ remain open.

## Approach

Our audit confirmed that `2026-12-12-codex-new-r1-a.md` is completely rigorous, and its single-summand Gaussian-mixture entropy coupling $D_{\mathrm{KL}}(Q \| \mu^{\otimes 2}) \le d I(r)$ is a remarkably flexible black-box primitive. Its main limitations in `codex-new-r1-a` were: (i) Claim 1 addressed only $\theta = \pi/4$; (ii) Claim 2 was purely asymptotic ($o(1)$ without explicit finite-$n$ dependence or a converse fourth-moment lower bound); and (iii) Claim 3 required bounded independent scalar inputs conditioned on an event via sequential Pinsker Hamming coupling, leaving open unbounded inputs, general KL tilts, permutation-invariant (exchangeable) orbits, and dependent/mixing sequences.

We unlock all five extensions using three elementary tools:
1. **$L^2$ tail upgrade + Hölder optimization:** Replacing Markov on $\mathbb{E}|X \cdot Y - Z \cdot W| \le 2\sqrt{\varepsilon} + \varepsilon$ by the union bound on $\{\|X - Z\| \ge \alpha\} \cup \{\|Y - W\| \ge \alpha\}$ ($2\alpha + \alpha^2 = \eta_2$) upgrades $\varepsilon/\eta_2$ to $12\varepsilon/\eta_2^2$, putting $\sigma^2$ and $\varepsilon$ on the identical cubic scale $(\sigma^{2/3} + (12\varepsilon)^{1/3})^3 / \eta^2$.
2. **Signed-square monotone transport $\psi(u) = \operatorname{sign}(u) u^2$:** Using the exact pointwise bound $(x - y)^2 \le 2|\psi(x) - \psi(y)|$ plus the exact 1D CDF $L^1$-identity and Markov's tail bound $n(1 - G_n(t)) \le S_+/t$ yields the dimension-free coupling $W_2^2(P_a, Z_a) \le 4\sqrt{2}\|a\|_\infty$ for every $a \in S^{n-1}$. Matching heavy coordinates ($|a_i| > \varepsilon$, at most $\varepsilon^{-2}$ of them) in two independent permutations costs probability at least $n^{-\varepsilon^{-2}} = e^{-o(n)}$, completely removing $\|a\|_\infty = o(1)$.
3. **Radial Gaussianization + Talagrand $T_2$:** Multiplying $X \sim P$ on $S^{n-1}$ by an independent $R \sim \chi_n/\sqrt{n}$ preserves KL divergence to $\gamma_n = N(0, I_n/n)$ exactly, so Talagrand's Gaussian $T_2$ inequality immediately gives $W_2(P, \gamma_n) \le \sqrt{2/n} + \sqrt{2 D_{\mathrm{KL}}(P \| \sigma_{n-1})/n}$ in five elementary lines.

## Claims

Set $s = \cos\theta \in (0, 1)$, $I(s) = -\frac{1}{2}\ln(1 - s^2)$ (in nats), $p_s(P) = P^{\otimes 2}\{x \cdot y > s\}$, and let $\sigma_{n-1}$ be the uniform probability measure on $S^{n-1}$.

1. **[proved]** (**Independent Audit Verdict on `2026-12-12-codex-new-r1-a.md`.**) The conflict-probability identity $\ln M(n,\theta) = \sup_P -\ln p_s(P)$ and all three claims of `2026-12-12-codex-new-r1-a.md` are mathematically sound and complete, with every constant in the variance bound $8 m^\top C m + 2\sum_i \mathbb{E}\|U_i\|^4 + 4\sum_{i<j}\operatorname{tr}(C_i C_j)$ verified exactly.
2. **[proved]** (**All-$\theta$ Counterexample and Collapse Theorem for Chang et al. `arXiv:1706.04709v2`, Theorem 3.**) For **every** angle $\theta \in (0, \pi/2)$ and every $\varepsilon > 0$, the bounded normalized distance $B_\varepsilon(x, y) = \min(D(x, y), (1+\varepsilon)\theta)$ pulled back to $[-1, 1]^n$ has exact maximum code size $M(n, \theta)$ at threshold $n\theta$, while Chang et al.'s proposed rate functional (68) satisfies uniformly over all input laws $P$:
   $$
   \limsup_{n\to\infty} \sup_P J_n(P) \le \frac{\varepsilon}{\frac{1}{2} + \varepsilon}\left(-\ln\sin\frac{\theta}{4}\right) \xrightarrow{\;\varepsilon \downarrow 0\;} 0 < -\ln\sin\theta \le \liminf_{n\to\infty} \frac{1}{n}\ln M(n, \theta).
   $$
   In particular, Theorem 3, (66)–(68) of `arXiv:1706.04709v2` fails across the entire non-trivial spherical-code range $\theta \in (0, \pi/2)$, with an arbitrarily large multiplicative gap as $\varepsilon \downarrow 0$.
3. **[proved]** (**Explicit Non-Asymptotic Finite-$n$ Bound and Quantitative Fourth-Moment / $W_2$ Dichotomy.**) Let $X \sim P$ on $S^{n-1}$ be coupled to $Z = m + \sum_{i=1}^k U_i$ in $\mathbb{R}^n$ with independent centered $U_i$, $C_i = \mathbb{E}[U_i U_i^\top]$, $C = \sum_i C_i$, $D = \sum_i \operatorname{rank}(C_i)$,
   $$
   \varepsilon := \mathbb{E}\|X - Z\|^2 \le 1, \qquad
   \sigma^2 := 8 m^\top C m + 2\sum_{i=1}^k \mathbb{E}\|U_i\|^4 + 4\sum_{1 \le i < j \le k} \operatorname{tr}(C_i C_j),
   $$
   and $\Delta := \sigma^{2/3} + (12\varepsilon)^{1/3}$.
   - (a) (*Exact variational bound.*) For every $r \in (s, 1)$ with $\eta := r(1 - \sqrt{\varepsilon})^2 - s \in (0, 1]$ and $\Delta^3 < \eta^2$,
     $$
     -\frac{1}{n}\ln p_s(P) \le \frac{1}{1 - \Delta^3/\eta^2}\left(\frac{D}{n} I(r) + \frac{\ln 2}{n}\right).
     $$
   - (b) (*Explicit cubic rate.*) Whenever $\Delta \le \min\left(\frac{1 - s}{8},\, \frac{1}{2}\right)$ and $4\sqrt{\varepsilon} \le 4\Delta$ (automatic for all $\varepsilon \le 1$), choosing $r = s + 4\Delta$ gives
     $$
     -\frac{1}{n}\ln p_s(P) \le \frac{D}{n} I(s) + \frac{D}{n}\big(2 I(s) + 8 L_s\big)\Delta + \frac{2\ln 2}{n}, \qquad
     L_s := \frac{2(1+s)}{(1-s)(3+s)}.
     $$
   - (c) (*Quantitative structural dichotomy.*) Consequently, if $P$ beats the Shannon exponent by $\gamma > 0$ (i.e., $-n^{-1}\ln p_s(P) \ge I(s) + \gamma$) and $D \le n$, then for all sufficiently large $n$ (specifically $2\ln 2 / n \le \gamma/2$),
     $$
     \sigma^2 + 12\varepsilon \ge \frac{1}{4}\min\left\{\frac{1 - s}{8},\; \frac{1}{2},\; \frac{\gamma}{4(I(s) + 4 L_s)}\right\}^3 = \Omega_s(\gamma^3).
     $$
     Thus no spherical code beating Chabauty–Shannon–Wyner can have vanishing fourth-moment/Frobenius dispersion and $W_2$ distance to any rank-$\le n$ independent sum.
4. **[proved]** (**Universal Permutation-to-Product $W_2$ Coupling & Unconditional Barrier for All Permutation Orbits.**)
   - (a) For every $n \ge 1$ and every unit vector $a \in S^{n-1}$, let $P_a$ be the uniform law on the permutation orbit $\{(a_{\pi(1)}, \dots, a_{\pi(n)}) : \pi \in S_n\}$ and let $Z_a$ have i.i.d. coordinates drawn uniformly from the multiset $\{a_1, \dots, a_n\}$. Then
     $$
     W_2^2(P_a, \operatorname{Law}(Z_a)) \le 4\sqrt{2}\,\|a\|_\infty.
     $$
   - (b) For **any** sequence of unit vectors $a^{(n)} \in S^{n-1}$ (with **no** assumptions on $\|a^{(n)}\|_\infty$, sparsity, or alphabet size), and likewise for any signed-permutation orbit $X_j = \epsilon_j a^{(n)}_{\pi(j)}$ ($\epsilon_j \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}\{\pm 1\}$),
     $$
     \limsup_{n\to\infty} -\frac{1}{n}\ln p_s(P_{a^{(n)}}) \le I(s).
     $$
   - (c) More generally, if $P_n = \sum_\alpha w_{n,\alpha} P_{n,\alpha}$ is any discrete mixture of laws satisfying the Shannon upper bound uniformly, with Rényi-2 entropy $H_2(w_n) = -\ln \sum_\alpha w_{n,\alpha}^2 = o(n)$ (in particular, any mixture of $e^{o(n)}$ permutation or signed-permutation orbits), then $\limsup_{n\to\infty} -n^{-1}\ln p_s(P_n) \le I(s)$.
5. **[proved]** (**Sublinear-KL & Talagrand $T_2$-Perturbation Barrier.**)
   - (a) For every $n \ge 2$ and every probability law $P$ on $S^{n-1}$ with $\delta := n^{-1} D_{\mathrm{KL}}(P \| \sigma_{n-1})$,
     $$
     W_2(P, \gamma_n) \le \sqrt{\frac{2}{n}} + \sqrt{2\delta}, \qquad \gamma_n = N(0, I_n/n).
     $$
     Hence if $D_{\mathrm{KL}}(P_n \| \sigma_{n-1}) = o(n)$, then $\limsup_{n\to\infty} -n^{-1}\ln p_s(P_n) \le I(s)$ (with finite-$n$ excess $O_s(\delta^{1/3} + n^{-1/3})$). Conversely, any spherical code law beating $I(s)$ by $\gamma > 0$ must have $D_{\mathrm{KL}}(P \| \sigma_{n-1}) \ge c(s)\gamma^3 n - O(1)$.
   - (b) More generally, let $P_0 = \operatorname{Law}(Z_0)$ be any Claim-2 law on $\mathbb{R}^n$ satisfying Talagrand's quadratic transportation inequality $W_2^2(Q, P_0) \le (2C/n) D_{\mathrm{KL}}(Q \| P_0)$ (for instance, $Z_0 = A_n \xi / s_n$ where $\xi = (\xi_1, \dots, \xi_n)$ has independent coordinates each satisfying $T_2(c_0)$ — including unbounded Gaussian or strongly log-concave inputs — $\|A_n\|_{\mathrm{op}} = O(1)$, and $s_n = \Theta(\sqrt{n})$). Then for **any** law $\tilde{P}$ on $\mathbb{R}^n$ with $D_{\mathrm{KL}}(\tilde{P} \| P_0) = o(n)$, normalizing $\tilde{Z} \sim \tilde{P}$ to $X = \tilde{Z}/\|\tilde{Z}\| \in S^{n-1}$ satisfies $\limsup_{n\to\infty} -n^{-1}\ln p_s(\operatorname{Law}(X)) \le I(s)$. This strictly generalizes Claim 3 of `2026-12-12-codex-new-r1-a.md`.
6. **[proved]** (**Weakly Dependent Extension: $m_n$-Dependent and $\beta$-Mixing Sequences.**) Let $Z^{(n)} = (Z_1, \dots, Z_n)$ be centered in $\mathbb{R}^n$ with $\mathbb{E}\|Z^{(n)}\|^2 = 1 + o(1)$, $\mathbb{E}[Z_i^2] \le K_1 / n$, and $\mathbb{E}[Z_i^4] \le K_2 / n^2$ for all $i$. Suppose $X^{(n)} \sim P_n$ on $S^{n-1}$ satisfies $\mathbb{E}\|X^{(n)} - Z^{(n)}\|^2 = o(1)$.
   - (a) If $Z^{(n)}$ is $m_n$-dependent with $m_n = o(n)$, then $\limsup_{n\to\infty} -n^{-1}\ln p_s(P_n) \le I(s)$.
   - (b) If $Z^{(n)}$ is $\beta$-mixing with mixing coefficients $\beta_n(\ell)$ and there exist block/gap lengths $m_n \ll B_n \ll n$ such that $(n/B_n)\beta_n(m_n) \to 0$ (e.g., geometrically ergodic Markov chains with $\beta(\ell) \le C e^{-c\ell}$, choosing $m_n = \lceil (2/c)\ln n \rceil$ and $B_n = \lfloor \sqrt{n} \rfloor$) and $\max_i |Z_i| \le K_3/\sqrt{n}$ a.s., then $\limsup_{n\to\infty} -n^{-1}\ln p_s(P_n) \le I(s)$.

## Details

### 1. Independent Audit of `2026-12-12-codex-new-r1-a.md`

We checked every argument in `2026-12-12-codex-new-r1-a.md`:
- **Conflict-probability identity:** Using Caro–Wei on $N$ i.i.d. draws from $P$ and Jensen on $t \mapsto (1+t)^{-1}$ yields $M(n, \theta) \ge N/(1 + (N-1)p_s(P)) \to 1/p_s(P)$; note duplicates always conflict since $1 > s$, so atoms pose no issue. Uniform measure on a maximum code attains equality.
- **Claim 1:** $B = \min(D, 17\delta/16)$ preserves $M(n, \delta)$ exactly; convexity of $I_n$ and Jensen equate (68) to $J_n(P) = \sup_{\lambda \ge 0}\{-\lambda\delta - n^{-1}\ln\mathbb{E} e^{-n\lambda B}\}$; the ceiling and $\Pr(B < \delta/2) \ge e^{-n L_n}$ give $J_n(P) \le \min(\lambda\delta/16, L_n - \lambda\delta/2) \le L_n/9$; strict concavity of $\sin$ gives $\sin(\pi/16) > 1/8$, hence $\limsup L_n/9 \le (\ln 8)/9 < (\ln 2)/2$.
- **Claim 2 (Single-summand coupling):** On finite support, $Q_r = (1-r)\mu^{\otimes 2} + r\mu_{\mathrm{diag}}$ is strictly positive and feasible; infinite negative boundary derivative forces $Q^* > 0$, giving $dQ^*/d\mu^{\otimes 2} = a(x)a(y)e^{\lambda x\cdot y}$; integrating its log against $Q^* - \mu^{\otimes 2}$ cancels $\ln a(x) + \ln a(y)$ and gives $\lambda r d v = D_{\mathrm{KL}}(Q^* \| \mu^{\otimes 2}) + D_{\mathrm{KL}}(\mu^{\otimes 2} \| Q^*) > 0$. Setting $\lambda = q/[v(1-q^2)]$ and $f(x) = a(x) e^{-\frac{d}{2}I(q) + \frac{\lambda q}{2}\|x\|^2}$ expresses $dQ^*/d\mu^{\otimes 2} = f(x)f(y) K(x,y)$ where $K(x,y) = \mathbb{E}_G[h_G(x)h_G(y)]$ for $G \sim N(0, qv I_d)$ with $\mathbb{E}_G[h_G(x)] = 1$. Tonelli + Jensen yield $1 = \mathbb{E}_G(\int f h_G d\mu)^2 \ge (\int f d\mu)^2$, hence $2\int\ln f d\mu \le 0$ and $D_{\mathrm{KL}}(Q^* \| \mu^{\otimes 2}) \le d[I(q) + I'(q)(r - q)] \le d I(r)$ by convexity of $I$. For general $\mu$, $L^2$ conditional-expectation quantizations $U_m = \mathbb{E}[U \mid \sigma(\mathcal{P}_m)]$ stay centered, lifting preserves marginals and does not increase KL (data processing), the tower property gives $\mathbb{E}_{Q_m}[U \cdot V] = r d v_m \to r d v$, tightness + uniform integrability from $|x\cdot y|\mathbf{1}_{|x\cdot y|>M} \le \|x\|^2\mathbf{1}_{\|x\|^2>M} + \|y\|^2\mathbf{1}_{\|y\|^2>M}$ preserve the moment under weak subsequential limits, and weak lower semicontinuity preserves the KL bound.
- **Claim 2 (Combining summands):** Expanding $Z \cdot W - \mathbb{E}[Z \cdot W] = \sum_i A_i + \sum_{i<j} B_{ij}$ with $A_i = m\cdot(U_i + V_i) + U_i \cdot V_i - \mathbb{E}[U_i\cdot V_i]$ and $B_{ij} = U_i\cdot V_j + U_j\cdot V_i$, all summands are pairwise uncorrelated; $\mathbb{E}[A_i^2] \le 8 m^\top C_i m + 2\mathbb{E}\|U_i\|^4$ and $\mathbb{E}[B_{ij}^2] \le 4\operatorname{tr}(C_i C_j)$ match every coefficient in `codex-new-r1-a` exactly. Binary coarse-graining gives $D_{\mathrm{KL}}(Q_{X,Y} \| P_n^{\otimes 2}) \ge b_n \ln(1/p_s(P_n)) - \ln 2$.
- **Claim 3:** Sequential maximal coupling preserves the independent product law on the unconditioned side; Pinsker + Cauchy–Schwarz + KL chain rule give expected mismatches $\le \sqrt{(n/2)\ln(1/\Pr(E_n))} = o(n)$; and $\|\hat{v} - v\| = |1 - \|v\||$ holds for every $v \in \mathbb{R}^n$ (including $v = 0$ for any unit vector $\hat{0}$), completing the $L^2$ normalization bound.

### 2. Proof of Claim 2 (All-$\theta$ Counterexample to Chang et al. Theorem 3)

Fix any $\theta \in (0, \pi/2)$ and $\varepsilon > 0$. Define $B_\varepsilon(x, y) = \min(D(x, y), (1+\varepsilon)\theta)$ on $S^{n-1}$ and pull back to $[-1, 1]^n$ via radial normalization (mapping $0$ to $e_1$). Then $B_\varepsilon \in [0, (1+\varepsilon)\theta]$ is symmetric, vanishes on the diagonal, and satisfies $B_\varepsilon \ge \theta \iff D \ge \theta$, so the maximum code size at threshold $n\theta$ is exactly $M(n, \theta)$, whose rate is at least $-\ln\sin\theta > 0$ by Chabauty–Shannon–Wyner.

For any input law $P$ and any $\lambda \ge 0$, exactly as in Claim 1 of `codex-new-r1-a`, (68) equals $J_n(P) = \sup_{\lambda \ge 0}\{-\lambda\theta - n^{-1}\ln\mathbb{E} e^{-n\lambda B_\varepsilon}\}$. Using $B_\varepsilon \le (1+\varepsilon)\theta$ gives $-\lambda\theta - n^{-1}\ln\mathbb{E} e^{-n\lambda B_\varepsilon} \le \varepsilon\lambda\theta$. Using the conflict identity $\Pr(B_\varepsilon < \theta/2) = \Pr(D < \theta/2) \ge e^{-n L_n}$ where $L_n = n^{-1}\ln M(n, \theta/2)$ gives $-\lambda\theta - n^{-1}\ln\mathbb{E} e^{-n\lambda B_\varepsilon} \le L_n - \frac{1}{2}\lambda\theta$. Equating the two upper bounds at $\lambda\theta = L_n / (\frac{1}{2} + \varepsilon)$ yields
$$
J_n(P) \le \frac{\varepsilon}{\frac{1}{2} + \varepsilon} L_n.
$$
By disjoint open caps of radius $\theta/4$ centered at a $(\theta/2)$-code, $\limsup_{n\to\infty} L_n \le -\ln\sin(\theta/4) < \infty$. Thus $\limsup_{n\to\infty}\sup_P J_n(P) \le \frac{\varepsilon}{1/2 + \varepsilon}(-\ln\sin(\theta/4))$, which vanishes as $\varepsilon \downarrow 0$ and is strictly below $-\ln\sin\theta$ whenever $0 < \varepsilon < \frac{-\ln\sin\theta}{2(-\ln\sin(\theta/4))}$. $\square$

### 3. Proof of Claim 3 (Explicit Finite-$n$ Bound with $L^2$ Upgrade & Dichotomy)

**(a) Exact variational bound.** Construct the coupled pair $(X, Y)$ from $(Z, W)$ at parameter $r \in (s, 1)$ as in Claim 2 of `codex-new-r1-a`, so $D_{\mathrm{KL}}(Q_{X,Y} \| P^{\otimes 2}) \le D \cdot I(r)$. Since $\|X\| = 1$ and $\sqrt{\varepsilon} \le 1$, the $L^2$ triangle inequality gives $\sqrt{\mathbb{E}\|Z\|^2} \ge 1 - \sqrt{\varepsilon}$, hence
$$
\mu_r := \mathbb{E}[Z \cdot W] = \|m\|^2 + r\operatorname{tr}(C) \ge r \mathbb{E}\|Z\|^2 \ge r(1 - \sqrt{\varepsilon})^2 = s + \eta,
$$
and $\operatorname{Var}(Z \cdot W) \le \sigma^2$. Split $\eta = \eta_1 + \eta_2$ with $\eta_1, \eta_2 > 0$ (taking $\eta_1 = \eta, \eta_2 = 0$ if $\varepsilon = 0$). Let $\alpha = \sqrt{1 + \eta_2} - 1 > 0$, so $2\alpha + \alpha^2 = \eta_2$. Since $\|X\| = \|Y\| = 1$,
$$
|X \cdot Y - Z \cdot W| = |(X - Z)\cdot Y + X\cdot(Y - W) - (X - Z)\cdot(Y - W)| \le \|X - Z\| + \|Y - W\| + \|X - Z\|\|Y - W\|.
$$
Hence $\{|X \cdot Y - Z \cdot W| \ge \eta_2\} \subseteq \{\|X - Z\| \ge \alpha\} \cup \{\|Y - W\| \ge \alpha\}$. By the union bound and Markov's inequality on squared norms,
$$
\Pr(|X \cdot Y - Z \cdot W| \ge \eta_2) \le \frac{2\varepsilon}{\alpha^2}.
$$
For $\eta_2 \in (0, 1]$, $\alpha = \frac{\eta_2}{\sqrt{1+\eta_2}+1} \ge \frac{\eta_2}{\sqrt{2}+1}$, so $\frac{2}{\alpha^2} \le 2(\sqrt{2}+1)^2 / \eta_2^2 < 11.66 / \eta_2^2 < 12 / \eta_2^2$. Combining with Chebyshev on $Z \cdot W$:
$$
1 - b := Q_{X,Y}(X \cdot Y \le s) \le \Pr(Z \cdot W \le \mu_r - \eta_1) + \Pr(|X \cdot Y - Z \cdot W| \ge \eta_2) \le \frac{\sigma^2}{\eta_1^2} + \frac{12\varepsilon}{\eta_2^2}.
$$
Choosing $\eta_1 = \eta \frac{\sigma^{2/3}}{\Delta}$ and $\eta_2 = \eta \frac{(12\varepsilon)^{1/3}}{\Delta}$ (the Hölder minimizer) gives $1 - b \le \Delta^3/\eta^2$. Data processing on $\mathbf{1}_{\{X\cdot Y > s\}}$ gives $b \ln(1/p_s(P)) - \ln 2 \le D \cdot I(r)$, proving (a).

**(b) Explicit cubic rate.** Set $r = s + 4\Delta \le \frac{1+s}{2}$ (using $\Delta \le \frac{1-s}{8}$). Note $2\sqrt{\varepsilon} \le 2\Delta$ whenever $\varepsilon \le 1$ (since $2\sqrt{\varepsilon} \le 2(12\varepsilon)^{1/3} \iff 1 \le 12^{2/3} \varepsilon^{-1/6}$, true for all $\varepsilon \le 1$), so
$$
\eta = (s + 4\Delta)(1 - \sqrt{\varepsilon})^2 - s \ge 4\Delta - 2\sqrt{\varepsilon} \ge 2\Delta \quad (\text{and } \eta \le 4\Delta \le 1).
$$
Thus $\Delta^3/\eta^2 \le \Delta/4$, and since $\Delta \le 1/2$, we have $b \ge 1 - \Delta/4 \ge 7/8 > 1/2$, so $\frac{1}{b} \le 1 + \frac{\Delta/4}{1 - \Delta/4} \le 1 + \frac{\Delta}{2} \le 2$. By convexity of $I$ on $[s, (1+s)/2]$, $I(s + 4\Delta) \le I(s) + 4 L_s \Delta$ where $L_s = I'((1+s)/2) = \frac{2(1+s)}{(1-s)(3+s)}$. Multiplying out:
$$
-\frac{1}{n}\ln p_s(P) \le \left(1 + \frac{\Delta}{2}\right)\frac{D}{n}\big(I(s) + 4 L_s \Delta\big) + \frac{2\ln 2}{n} \le \frac{D}{n} I(s) + \frac{D}{n}\big(2 I(s) + 8 L_s\big)\Delta + \frac{2\ln 2}{n}
$$
(using $\frac{1}{2} I(s) \Delta + (4 + 2\Delta) L_s \Delta \le (2 I(s) + 8 L_s)\Delta$ for $\Delta \le 1/2$).

**(c) Quantitative dichotomy.** If $-n^{-1}\ln p_s(P) \ge I(s) + \gamma$, $D \le n$, and $2\ln 2 / n \le \gamma/2$, then either $\Delta > \min(\frac{1-s}{8}, \frac{1}{2})$ or (b) applies and forces $(2I(s) + 8 L_s)\Delta \ge \gamma/2$, so $\Delta \ge \min(\frac{1-s}{8}, \frac{1}{2}, \frac{\gamma}{4(I(s)+4L_s)})$. Finally $\Delta^3 = (\sigma^{2/3} + (12\varepsilon)^{1/3})^3 \le 4(\sigma^2 + 12\varepsilon)$ by $(u + v)^3 \le 4(u^3 + v^3)$. $\square$

### 4. Proof of Claim 4 (Permutation-to-Product $W_2$ Coupling & Unconditional Orbit Barrier)

**(a) Universal $W_2$ coupling.** Sort $a \in S^{n-1}$ as $\tilde{a}_1 \le \dots \le \tilde{a}_n$ and put $M = \|a\|_\infty$. Draw $Y_1, \dots, Y_n$ i.i.d. uniformly from $\{a_1, \dots, a_n\}$, let $Y_{(1)} \le \dots \le Y_{(n)}$ be their order statistics, and draw an independent uniform permutation $\pi \in S_n$. Set $X = (\tilde{a}_{\pi(1)}, \dots, \tilde{a}_{\pi(n)}) \sim P_a$ and $Z = (Y_{(\pi(1))}, \dots, Y_{(\pi(n))}) \sim \operatorname{Law}(Z_a)$ (by exchangeability of $Y$).

Define the strictly increasing function $\psi(u) = \operatorname{sign}(u) u^2$. For all $x, y \in \mathbb{R}$,
$$
(x - y)^2 \le 2|\psi(x) - \psi(y)|.
$$
Indeed, if $xy \ge 0$, then $(x - y)^2 \le |x - y|(|x| + |y|) = |x^2 - y^2| = |\psi(x) - \psi(y)|$; if $xy < 0$, then $(|x| + |y|)^2 \le 2(x^2 + y^2) = 2|\psi(x) - \psi(y)|$. Put $b_k = \psi(\tilde{a}_k)$ and $W_{(k)} = \psi(Y_{(k)})$ (both non-decreasing in $[-M^2, M^2]$). For every $t \in [-M^2, M^2]$, let $n G_n(t) = \#\{k : b_k \le t\}$ and $n \hat{G}_n(t) = \#\{i : \psi(Y_i) \le t\} \sim \mathrm{Bin}(n, G_n(t))$. Since both sequences are sorted, the indicators $\mathbf{1}_{b_k \le t} - \mathbf{1}_{W_{(k)} \le t}$ all have the same sign for each fixed $t$, so
$$
\sum_{k=1}^n |b_k - W_{(k)}| = \int_{-M^2}^{M^2} \sum_{k=1}^n |\mathbf{1}_{b_k \le t} - \mathbf{1}_{W_{(k)} \le t}|\, dt = \int_{-M^2}^{M^2} |n \hat{G}_n(t) - n G_n(t)|\, dt.
$$
Taking expectation via Tonelli and Cauchy–Schwarz:
$$
\mathbb{E}\|X - Z\|^2 \le 2\int_{-M^2}^{M^2} \mathbb{E}|n\hat{G}_n(t) - n G_n(t)|\, dt \le 2\int_{-M^2}^{M^2} \sqrt{n G_n(t)(1 - G_n(t))}\, dt.
$$
Let $S_+ = \sum_{a_k > 0} a_k^2$ and $S_- = \sum_{a_k < 0} a_k^2$ ($S_+ + S_- = 1$). For $t \in (0, M^2]$, Markov's inequality gives $n(1 - G_n(t)) = \#\{k : b_k > t\} \le S_+/t$, so $\sqrt{n G_n(t)(1 - G_n(t))} \le \sqrt{S_+/t}$. Symmetrically, for $t \in [-M^2, 0)$, $n G_n(t) \le S_-/|t|$. Integrating both halves:
$$
\mathbb{E}\|X - Z\|^2 \le 2\left(\sqrt{S_+}\int_0^{M^2}\frac{dt}{\sqrt{t}} + \sqrt{S_-}\int_{-M^2}^0\frac{dt}{\sqrt{|t|}}\right) = 4 M (\sqrt{S_+} + \sqrt{S_-}) \le 4\sqrt{2}\, M.
$$

**(b) Unconditional orbit barrier.** Fix $s \in (0, 1)$ and any $\eta_0 > 0$. For each $n$ and $a = a^{(n)} \in S^{n-1}$, split coordinates into heavy $H = \{i : |a_i| > \eta_0\}$ ($L := |H| < \eta_0^{-2}$) and light $H^c$, with $\alpha = \sum_{i \in H} a_i^2$. For two independent permutations $\pi, \sigma \in S_n$, the event $\mathcal{E}$ that $\pi^{-1}(i) = \sigma^{-1}(i)$ for every $i \in H$ has probability $\Pr(\mathcal{E}) = (n-L)!/n! \ge n^{-L} \ge n^{-\eta_0^{-2}}$ (and $\ge (2n)^{-\eta_0^{-2}}$ when matching signs in a signed-permutation orbit).
- If $1 - \alpha < (1 - s)/2$, then on $\mathcal{E}$ we have $X \cdot Y \ge \alpha - (1 - \alpha) = 2\alpha - 1 > s$ deterministically, so $p_s(P_a) \ge n^{-\eta_0^{-2}}$ and $-n^{-1}\ln p_s(P_a) \le \eta_0^{-2}(\ln n)/n \to 0 \le I(s)$.
- Otherwise $1 - \alpha \ge (1 - s)/2 > 0$. Set $n' = n - L$ and normalize the light vector to $\hat{b} = (a_i)_{i \in H^c}/\sqrt{1-\alpha} \in S^{n'-1}$, which satisfies $\|\hat{b}\|_\infty \le \tilde{\eta} := \eta_0 / \sqrt{(1-s)/2}$. Conditioned on $\mathcal{E}$, the light coordinates form two independent draws from $P_{\hat{b}}$, and $X \cdot Y > s \iff \hat{X} \cdot \hat{Y} > (s - \alpha)/(1 - \alpha)$. Since $(s - \alpha)/(1 - \alpha) \le s$, we have $p_s(P_a) \ge \Pr(\mathcal{E})\, p_s(P_{\hat{b}})$. For $Z_{\hat{b}} \sim \nu_{\hat{b}}^{\otimes n'}$, we have $D \le n'$, $\operatorname{tr}(C^2) \le 1/n'$, $m^\top C m \le 1/n'$, $\sum \mathbb{E}\|U_i\|^4 \le 4\tilde{\eta}^2$, so $\sigma^2(Z_{\hat{b}}) \le 8\tilde{\eta}^2 + 10/n'$, and by part (a) $\varepsilon \le 4\sqrt{2}\tilde{\eta}$. Claim 3(b) yields
  $$
  \limsup_{n\to\infty} -\frac{1}{n}\ln p_s(P_{a^{(n)}}) \le I(s) + O_s(\tilde{\eta}^{1/3}).
  $$
  Letting $\eta_0 \downarrow 0$ completes the proof. (For signed-permutation orbits, apply the same argument with $\tilde{Z}_a$ having i.i.d. symmetric coordinates $\epsilon_i Y_i$, whose $W_2$ coupling to $X$ has identical error $\le 4\sqrt{2}\|a\|_\infty$ because multiplying both sides by the same signs $\epsilon_j$ preserves Euclidean distance!)

**(c) Mixture barrier.** For $P_n = \sum_\alpha w_{n,\alpha} P_{n,\alpha}$, $p_s(P_n) \ge \sum_\alpha w_{n,\alpha}^2 p_s(P_{n,\alpha}) \ge (\sum_\alpha w_{n,\alpha}^2)\inf_\alpha p_s(P_{n,\alpha}) = e^{-H_2(w_n)}\inf_\alpha p_s(P_{n,\alpha})$. Taking $-n^{-1}\ln$ yields the claim. $\square$

### 5. Proof of Claim 5 (Sublinear-KL & Talagrand $T_2$-Perturbation Barrier)

**(a) Radial Gaussianization.** Let $X \sim P$ on $S^{n-1}$ and let $R \sim \chi_n/\sqrt{n}$ be independent of $X$, setting $\tilde{X} = R X \in \mathbb{R}^n$. Under $U \sim \sigma_{n-1}$ independent of $R$, $R U \sim \gamma_n = N(0, I_n/n)$. Since $(R, \Theta) \mapsto R\Theta$ is a measurable bijection on $(0, \infty) \times S^{n-1} \to \mathbb{R}^n \setminus \{0\}$, $D_{\mathrm{KL}}(\operatorname{Law}(\tilde{X}) \| \gamma_n) = D_{\mathrm{KL}}(P \| \sigma_{n-1}) = \delta n$. By Talagrand's Gaussian transportation inequality $T_2(1/n)$ for $\gamma_n = N(0, I_n/n)$, $W_2^2(\operatorname{Law}(\tilde{X}), \gamma_n) \le \frac{2}{n} D_{\mathrm{KL}}(\operatorname{Law}(\tilde{X}) \| \gamma_n) = 2\delta$. Meanwhile $\mathbb{E}\|X - \tilde{X}\|^2 = \mathbb{E}[(R - 1)^2] \le \mathbb{E}[(R^2 - 1)^2] = \operatorname{Var}(\chi_n^2/n) = 2/n$. By the triangle inequality for $W_2$, $W_2(P, \gamma_n) \le \sqrt{2/n} + \sqrt{2\delta}$. Since $\gamma_n$ satisfies Claim 3 with $D = n$ and $\sigma^2 = 6/n$, Claim 3(b)–(c) immediately yields both the $O_s(\delta^{1/3} + n^{-1/3})$ upper bound and the $\Omega_s(\gamma^3) n$ KL converse.

**(b) General $T_2(C/n)$ perturbation.** Let $Z_0 \sim P_0$ satisfy Claim 2 and $T_2(C/n)$. Since $T_2$ tensorizes over independent products without constant loss (Talagrand 1996; Gozlan–Léonard 2010) and $L$-Lipschitz maps push $T_2(c)$ forward to $T_2(L^2 c)$, any $Z_0 = A_n \xi / s_n$ with independent $T_2(c_0)$ coordinates, $\|A_n\|_{\mathrm{op}} \le M$, and $s_n \ge c_1 \sqrt{n}$ satisfies $T_2(c_0 M^2 / (c_1^2 n))$. For any $\tilde{P}$ with $D_{\mathrm{KL}}(\tilde{P} \| P_0) = o(n)$, we obtain a coupling $(\tilde{Z}, Z_0)$ with $\mathbb{E}\|\tilde{Z} - Z_0\|^2 = W_2^2(\tilde{P}, P_0) \le (2C/n) D_{\mathrm{KL}}(\tilde{P} \| P_0) = o(1)$. Because $\operatorname{Var}(\|Z_0\|^2) \le \sigma^2(Z_0) = o(1)$ and $\mathbb{E}\|Z_0\|^2 = 1 + o(1)$, we have $\mathbb{E}[(1 - \|Z_0\|)^2] = o(1)$. Setting $X = \tilde{Z}/\|\tilde{Z}\|$ (any unit vector at $0$), $\|X - Z_0\| \le |1 - \|\tilde{Z}\|| + \|\tilde{Z} - Z_0\| \le |1 - \|Z_0\|| + 2\|\tilde{Z} - Z_0\|$, so $\mathbb{E}\|X - Z_0\|^2 = o(1)$, and Claim 2 applies. $\square$

### 6. Proof of Claim 6 (Weakly Dependent Sequences)

**(a) $m_n$-dependent.** Choose block length $B_n = \lceil \sqrt{m_n n} \rceil$ (if $m_n = 0$, $B_n = 1$), so $m_n / B_n \to 0$ and $B_n / n \to 0$. Partition $\{1, \dots, n\}$ into alternating blocks $I_1, \dots, I_K$ of length $B_n$ and gaps $J_1, \dots, J_K$ of length $m_n$ (plus a final tail of length $< B_n + m_n$); here $K \le n / B_n$. Let $U_j \in \mathbb{R}^n$ be the restriction of $Z^{(n)}$ to $I_j$ (zero elsewhere) and set $Z' = \sum_{j=1}^K U_j$. Because consecutive blocks $I_j, I_{j'}$ are separated by at least $m_n$ indices, $U_1, \dots, U_K$ are **mutually independent** and centered, living in pairwise orthogonal subspaces of dimensions $|I_j| = B_n$, so $\sum_j \operatorname{rank}(C_j) \le K B_n \le n$.
- Approximation error: $\mathbb{E}\|Z^{(n)} - Z'\|^2 = \sum_{i \notin \bigcup I_j} \mathbb{E}[Z_i^2] \le (K m_n + B_n + m_n)(K_1 / n) \le K_1 (m_n/B_n + B_n/n + m_n/n) = o(1)$.
- Fourth moment: by Cauchy–Schwarz, $\|U_j\|^4 = (\sum_{i \in I_j} Z_i^2)^2 \le B_n \sum_{i \in I_j} Z_i^4$, so $\sum_{j=1}^K \mathbb{E}\|U_j\|^4 \le B_n \sum_{i=1}^n \mathbb{E}[Z_i^4] \le K_2 B_n / n = o(1)$.
- Covariance Frobenius norm: orthogonality gives $\operatorname{tr}(C^2) = \sum_{j=1}^K \operatorname{tr}(C_j^2) \le \sum_{j=1}^K (\operatorname{tr} C_j)^2 \le K (K_1 B_n / n)^2 \le K_1^2 B_n / n = o(1)$.
Hence $\mathbb{E}\|X^{(n)} - Z'\|^2 = o(1)$ and Claim 2 applies.

**(b) $\beta$-mixing.** By Berbee's coupling lemma (Berbee 1979), we can couple the $K \le n/B_n$ separated blocks $(U_1, \dots, U_K)$ to mutually independent copies $(\tilde{U}_1, \dots, \tilde{U}_K)$ with the exact same block marginals such that $\Pr(\exists j : U_j \ne \tilde{U}_j) \le (K - 1)\beta_n(m_n) \le (n/B_n)\beta_n(m_n) = o(1)$. Because $|Z_i| \le K_3/\sqrt{n}$ a.s., $\|Z' - \tilde{Z}'\|^2 \le 4 K_3^2$ pointwise, so $\mathbb{E}\|Z' - \tilde{Z}'\|^2 \le 4 K_3^2 (n/B_n)\beta_n(m_n) = o(1)$. The independent sum $\tilde{Z}' = \sum_{j=1}^K \tilde{U}_j$ has the same block marginals as $Z'$, hence satisfies the identical fourth-moment and $\operatorname{tr}(C^2)$ bounds, so Claim 2 applies. $\square$

## Verification

Run from the repository root:
```bash
python3 attempts/spherical-code-rate-exponent/code/verify_audit_and_extensions.py
```
All assertions pass in ~0.5 seconds:
- **All-$\theta$ Chang et al. counterexample verified:** confirms `codex-new-r1-a`'s exact $\pi/4$ bound $(\ln 8)/9 = 0.231049 < (\ln 2)/2 = 0.346574$ and verifies the collapse to $< 1\%$ of $-\ln\sin\theta$ across $\theta \in \{5^\circ, 15^\circ, 30^\circ, 45^\circ, 60^\circ, 75^\circ, 85^\circ\}$.
- **Single-summand Gaussian-mixture coupling audited via exact Sinkhorn + bisection:** across five discrete centered laws in $\mathbb{R}^1, \mathbb{R}^2, \mathbb{R}^3$ (Rademacher, asymmetric 2-point, regular triangle, anisotropic 4-point, random 3D 6-point) at $r \in \{0.3, 0.6, 0.8\}$, verifies $\lambda > 0$, $\int f\, d\mu \le 1$, and $D_{\mathrm{KL}}(Q^* \| \mu^{\otimes 2}) \le d I(r)$ to $10^{-9}$ precision.
- **Non-asymptotic $L^2$-upgraded bound verified:** confirms the pointwise perturbation implication, $2/\alpha^2 < 12/\eta_2^2$ on $(0, 1]$, the exact Hölder split, and evaluates the variational upper bound for $\sigma_{n-1}$ at $s = 1/\sqrt{2}$ ($n = 10^4, 10^5, 10^6 \implies$ excess $0.967, 0.248, 0.094$ converging to $0$).
- **Universal Permutation-to-Product $W_2$ Coupling verified:** confirms $(x-y)^2 \le 2|\operatorname{sign}(x)x^2 - \operatorname{sign}(y)y^2|$ on $2 \times 10^5$ pairs (max ratio $1.000000$) and verifies $\mathbb{E}\|X - Z\|^2 \le 4\sqrt{2}\|a\|_\infty$ across 8 diverse unit-vector families at $n = 500$ (uniform $\pm 1/\sqrt{n}$ attains $0.0688$ vs. bound $0.2530$, confirming linear sharpness in $\|a\|_\infty$).
- **Radial Gaussianization verified:** confirms $\mathbb{E}[(\chi_n/\sqrt{n} - 1)^2] \le 2/n$ at $n = 100, 400$.

## Dead ends

1. **General (unconstrained) log-concave or isotropic convex-body distributions:** While *strongly* log-concave product laws and their $o(n)$-KL perturbations are covered by Claim 5(b), a general isotropic log-concave law on $\mathbb{R}^n$ (e.g., uniform on an arbitrary isotropic convex body $K \subset \mathbb{R}^n$) need not satisfy $D_{\mathrm{KL}}(P \| \gamma_n) = o(n)$ or be $W_2$-close to a sum of independent small summands (e.g., a thin polytope or $\ell_1$-ball normalized to $S^{n-1}$ has $D_{\mathrm{KL}} = \Theta(n)$ from $\gamma_n$, though the $\ell_1$-ball *is* close to an i.i.d. Laplace product and thus covered by Claim 2!). Determining whether *every* normalized isotropic log-concave law obeys $-n^{-1}\ln p_s \le I(s)$ remains open because log-concavity alone does not force small rank-additive decomposition.
2. **Continuous exchangeable mixtures with $H_2 = \Theta(n)$:** Claim 4 rules out every single permutation orbit and every mixture with $H_2 = o(n)$. An arbitrary exchangeable law on $S^{n-1}$ is a mixture of permutation orbits over random radius profiles; if the profile entropy is $\Theta(n)$, distinct orbits need not collide with probability $e^{-o(n)}$ unless we couple across distinct profiles.
3. **Resolving whether $R_s(\theta) = -\log_2\sin\theta$:** Claim 3(c) sharpens the barrier by quantifying what a hypothetical code beating Shannon must look like ($\sigma^2 + 12\varepsilon = \Omega_s(\gamma^3)$ and $D_{\mathrm{KL}}(P \| \sigma_{n-1}) = \Omega_s(\gamma^3 n)$), and shows why *no* Gaussian-mixture / independent-block / permutation-orbit / sublinear-KL ensemble can surpass Chabauty–Shannon–Wyner. Ruling out structured high-KL discrete codes (like lattices or algebraic codes) requires tools beyond marginal-preserving Gaussian couplings.

## References

- **Prior attempt audited:** `attempts/spherical-code-rate-exponent/2026-12-12-codex-new-r1-a.md`. Also consulted `attempts/kissing-number-high-dim/2026-12-12-codex-scheduled.md`.
- **Primary literature checked via web search:**
  - L.-H. Chang, P.-N. Chen, V. Y. F. Tan, C. Wang, and Y. S. Han, *On the Maximum Size of Block Codes Subject to a Distance Criterion*, arXiv:1706.04709v2 (2018), Theorem 1, Theorem 3, (65)–(68).
  - G. A. Kabatiansky and V. I. Levenshtein, *Bounds for packings on a sphere and in space*, Probl. Peredachi Inf. 14 (1978), 3–25.
  - H. Cohn and Y. Zhao, *Sphere packing bounds via spherical codes*, Duke Math. J. 163 (2014), 1965–2002.
  - A. Salmon, *The Rate of the Delsarte Bound for Binary Codes and Spheres*, arXiv:2610.21263 (2026).
  - M. Talagrand, *Transportation cost for Gaussian and other product measures*, Geom. Funct. Anal. 6 (1996), 587–600; N. Gozlan and C. Léonard, *Transport inequalities. A survey*, Markov Process. Related Fields 16 (2010), 635–736.
  - H. C. P. Berbee, *Random Walks with Stationary Increments and Renewal Theory*, Math. Centre Tracts 112 (1979).
- **Novelty check:** We searched for spherical-code conflict-probability barriers for permutation orbits, sublinear-KL measures via radial Gaussianization, non-asymptotic fourth-moment obstructions to beating Chabauty–Shannon–Wyner, and all-$\theta$ counterexamples to Chang et al. `arXiv:1706.04709v2` Theorem 3. The explicit $L^2$-upgraded finite-$n$ bound, the dimension-free signed-square permutation-to-product $W_2$ coupling ($4\sqrt{2}\|a\|_\infty$) + unconditional orbit barrier, the radial-Gaussianization sublinear-KL barrier, and the all-$\theta$ collapse theorem were not found in those sources; we make no formal priority claim.

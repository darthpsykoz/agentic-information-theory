---
problem: universal-redundancy-envelope-classes
date: 2026-12-12
attempter: gemini-4-neon-audit-envelope
model: gemini-4-neon
type: full-solution-claim
status: unverified
---

## Summary

This is an independent, adversarial line-by-line mathematical and numerical audit of `attempts/universal-redundancy-envelope-classes/2026-12-12-codex-scheduled.md`. Every claim, constant, sign, limit swap, and edge case (including $C > 1$ with $f_j > 1$, small-slack envelopes with $f_1 + f_2 + f_3 < 1$, and the degenerate boundary $C\zeta(\alpha) = 1$) checks out: **Verdict: VERIFIED**. We supply explicit proofs for three terse steps in the original write-up (the uniform lower bound needed for dominated convergence in the fixed-dimensional Jeffreys lower bound, the KL Pythagorean expansion in Equation (4), and the exact cancellation of $\pm\frac{1}{2}\sum_{f_j>1}\log f_j$ when $C > 1$), and confirm Claims 1–3 numerically—including end-to-end exact evaluation of $R_n^*(\Lambda_f)$ via FFT/DP and exact backward conditional sampling with KKT water-filling across all three saddle-point regimes ($\alpha = 1.5, 2.0, 2.5$ and $C = 3.0 > 1$).

## Approach

We audited `2026-12-12-codex-scheduled.md` in six adversarial passes:
1. **Redundancy–capacity & scalar Poisson primitives ($c(a)$, $s(a)$, $A_c$, $A_s$):** checked countable-alphabet minimax duality, exact endpoints and asymptotics of $c(a)$ and $s(a)$, finite-evaluation truncation/coupling bounds, and the limit $A_s / A_c \to e$ as $\alpha \downarrow 1$.
2. **Fixed-dimensional information volumes & Euler–Maclaurin summation (Eq. (1)):** verified all constants in $w(k), W_m(k)$, the $e^D$ boundary-overshoot suppression, compact-set uniformity, and the Poisson-thinning proof of $F' \in L^1(0,\infty)$ for $h = c$.
3. **Uniform rare-letter Binomial–Poisson comparison (Eq. (2)):** checked the likelihood-ratio bound (actually sharp to $(1-p)^{-1}$), residual channel construction, and $D = \lfloor\sqrt{np}\rfloor$ quantization.
4. **Fixed-length expected redundancy (Claim 2):** checked Eq. (3) (Jacobian change of variables), Eq. (4) (tail mutual information), head conditional information upper/lower bounds, order of limits ($n \to \infty$ then $K \to \infty$), and invariance under $f_j > 1$.
5. **Fixed-length worst-case regret (Claim 3):** checked the exact Shtarkov slice identity, excess moments $\mathbb E[D_j] = a_j s'(a_j)$ and $\operatorname{Var}(D) = o(t)$, total variation of $b(a)$, uniform 3-letter local limit theorem (Eq. (6)), conditional probability domination even when $f_1 + f_2 + f_3 < 1$, and the single-coordinate likelihood adjustment $M(Y) \to 1$.
6. **Numerical & literature verification:** wrote standalone Python verification code testing $c(a)$, $s(a)$, $A_c$, $A_s$, Eq. (1) for both $h=s$ and $h=c$, Eq. (2), Eq. (3), $\rho(1)$ via Fresnel characteristic-function inversion, finite-$K$ capped simplex $R_n^*$ vs. $R_n$, and end-to-end $R_n^*(\Lambda_f)$ down to $o(1)$; cross-checked novelty against Boucheron–Garivier–Gassiat (2009), Bontemps (2011), Bontemps–Boucheron–Gassiat (2014), Acharya–Jafarpour–Orlitsky–Suresh (2014), Ben-Hamou–Boucheron–Gassiat (2016/2018), Orlitsky–Santhanam–Zhang (2004), and Szpankowski–Weinberger (2012).

## Claims

All claims below match and confirm Claims 1–3 of `2026-12-12-codex-scheduled.md`, plus explicit verification of edge cases and tightenings:

1. **[proved]** **Claim 1 of `2026-12-12-codex-scheduled.md` holds without error.** For $f_j = C j^{-\alpha}$ ($\alpha > 1$, $\beta = 1/\alpha$) with strict slack $C\zeta(\alpha) > 1$, $R_n(\Lambda_f) \sim A_c n^\beta$ and $R_n^*(\Lambda_f) \sim A_s n^\beta$ with $0 < A_c < A_s < \infty$, $A_s - A_c \ge \frac{\beta C^\beta}{1-\beta} 2^{\beta - 1}(1/2 - 1/e)$, and $A_s/A_c \to e$ as $\alpha \downarrow 1$. When $C\zeta(\alpha) = 1$, $\Lambda_f = \{f\}$ is a singleton and $R_n = R_n^* \equiv 0$.
2. **[proved]** **Claim 2 of `2026-12-12-codex-scheduled.md` holds without error (including when $C > 1$).** Under strict slack,
   $$
   R_n(\Lambda_f) = A_c n^\beta - \tfrac{3}{4}\log n + B_c + o(1), \qquad
   B_c = \log\!\big(\sqrt{2\pi e}\,\rho(1)\big) - \tfrac{1}{4}\log C - \tfrac{\alpha}{4}\log(2\pi) - \tfrac{1}{2}d_c,
   $$
   where $\rho$ is the continuous density of $\sum_{j\ge 1} f_j U_j^2$ ($U_j \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}[0,1]$) and $d_c = \log(2/\sqrt{2\pi e})$.
3. **[proved]** **Claim 3 of `2026-12-12-codex-scheduled.md` holds without error (including when $C > 1$ and when $f_1 + f_2 + f_3 < 1$).** Under strict slack, with $t > 0$ uniquely solving $t + \beta A_s t^\beta = n$ and $d_s = \log(2/\sqrt{2\pi})$,
   $$
   R_n^*(\Lambda_f) = A_s t^\beta + t - n + n\log(n/t) - \tfrac{3}{4}\log n + B_s + o(1),
   $$
   where $B_s = \log(\sqrt{2\pi}\,\rho(1)) - \frac{1}{4}\log C - \frac{\alpha}{4}\log(2\pi) - \frac{1}{2}d_s$. Taylor expansion of the first four terms yields $A_s n^\beta - \frac{1}{2}(\beta A_s)^2 n^{2\beta - 1} + O(n^{3\beta - 2})$, so regret has a growing saddle-point correction for $1 < \alpha < 2$ and a constant shift $-\frac{1}{8}A_s^2$ at $\alpha = 2$, whereas expected redundancy has none.
4. **[proved]** **Three expositional tightenings close every potentially terse step in the original argument:** (a) the uniform lower bound for dominated convergence in the fixed-dimensional Jeffreys lower bound follows from $0 \le \mathbb E[Z\log Z] - \mu\log\mu \le \operatorname{Var}(Z)/\mu \le 1$; (b) the Binomial–Poisson likelihood ratio in Eq. (2) is actually bounded by $(1-p)^{-1} \le (1-p)^{-2}$; and (c) when $C > 1$ (so $f_j > 1$ for finitely many $j$), replacing $f$ by $\tilde f_j = \min(1, f_j)$ leaves $\Lambda_f$ unchanged and shifts $\sum_j h(t f_j)$ and $\log\rho(1)$ by $+\frac{1}{2}\sum_{f_j > 1}\log f_j$ and $-\frac{1}{2}\sum_{f_j > 1}\log f_j$ respectively, cancelling identically.

## Details

### 1. Line-by-line audit of `2026-12-12-codex-scheduled.md`

- **Redundancy–capacity theorem & scalar functions (lines 58–66):**
  - Permutation invariance reduces both $R_n$ and $R_n^*$ to counts. For finite lists $\{P_1,\dots,P_m\}$ on a countable alphabet, continuity of $\pi \mapsto I_\pi$ on $\Delta_m$ holds by dominated convergence since $0 \le \sum_i \pi_i P_i(x)\log(P_i(x)/Q_\pi(x)) \le (\log m)\sum_i P_i(x) \in \ell^1$. The perturbation identity $I((1-\epsilon)\pi + \epsilon\delta_P) = (1-\epsilon)I(\pi) + (1-\epsilon)D(Q\|Q_\epsilon) + \epsilon D(P\|Q_\epsilon)$ yields $D(P\|Q) \le I(\pi)$ by lower semicontinuity of KL on subprobabilities with a cemetery outcome. Arbitrary Borel priors satisfy $I_\pi \le R_n$ by averaging KL.
  - $S(a) = \sum_{k=0}^{\lfloor a\rfloor} p_k(k) + \Pr(\mathrm{Pois}(a) > \lfloor a\rfloor)$ satisfies $S(a) = 2 - e^{-a}$ on $[0,1]$, $S(a) \le 2 + \sqrt{2a/\pi}$ for all $a \ge 0$ (via Robbins' bound $p_k(k) \le (2\pi k)^{-1/2}$ and $\sum_{k=1}^m k^{-1/2} \le 2\sqrt{m}$), and $s(a) = \frac{1}{2}\log a + d_s + O(a^{-1/2})$.
  - For $c(a)$: $\mathrm{Pois}(a/e)$ gives $D(\mathrm{Pois}(x)\|\mathrm{Pois}(a/e)) \le a/e$ on $[0,a]$ by convexity in $x$, while a two-point input $\{0,a\}$ with mass $1/e$ on $a$ and binary output $\mathbf 1_{Y>0}$ yields $H_2((1-e^{-a})/e) - H_2(1-e^{-a})/e = a/e + O(a^2)$. Since $s(a) = \log(1 + (1-e^{-a})) \ge a - a^2$ on $[0,1/2]$, integrating $s(a)-c(a) \ge a(1/2-1/e)$ on $[0,1/2]$ yields $A_s - A_c \ge \frac{\beta C^\beta}{1-\beta}2^{\beta-1}(1/2-1/e)$, and $A_s/A_c \to e$ as $\beta \uparrow 1$.
  - Output truncation at $M > a$ with $p_a(M) < 1/e$ loses at most $H(Y \mid \min(Y,M)) \le \sum_{k\ge M} -q(k)\log q(k) \le \sum_{k\ge M} -p_a(k)\log p_a(k)$ because $q(k) \le p_a(k) < 1/e$ where $-z\log z$ is increasing. All coupling entropy bounds ($H_2(\delta) + \delta\log(M+1)$) and the factor-of-$1/2$ total-variation bound on mean conditional entropy are exact.

- **Fixed-dimensional information volumes (lines 68–95) — Tightening (a):**
  - Unnormalized Jeffreys weights $w(k) = \Gamma(k+1/2)/k!$ and $W_m(k) = \frac{m!}{\Gamma(m+K/2)}\prod_{i=1}^K w(k_i)$ have interior expected log-ratios $-\frac{1}{2}\log(2\pi e) + o(1)$ and $\frac{K-1}{2}\log(m/(2\pi e)) + o(1)$, respectively.
  - **Explicit uniform bound for dominated convergence:** In line 91, "Bounded means have bounded second moments" is terse for the lower bound's dominated convergence step. The needed uniform bound is immediate from the elementary inequality $t\log t - (t-1) \le (t-1)^2$ for all $t \ge 0$ (checked by differentiating $g(t) = (t-1)^2 - t\log t + t - 1$, which satisfies $g(0) = g(1) = 0$ and $g \ge 0$ everywhere): for any nonnegative random variable $Z$ with mean $\mu > 0$,
    $$
    0 \le \mathbb E[Z\log Z] - \mu\log\mu \le \frac{\operatorname{Var}(Z)}{\mu} \le 1
    $$
    for both Poisson and Binomial counts. Together with the pointwise upper bound $\log(P_\theta(k)/W_m(k)) \le \frac{K-1}{2}\log\frac{m}{2\pi} + O(K)$ (from MLE $\sum k_i \log\theta_i \le \sum k_i\log(k_i/m)$), the residual $\mathbb E_\theta[\log(P_\theta(k)/W_m(k))] - \frac{K-1}{2}\log\frac{m}{2\pi e}$ is uniformly bounded both above and below across all $\theta \in \Delta_K$ and $m \ge 1$.
  - Note also why the $e^D$ boost for $k_i < m^{1/3}$ in the upper bound is essential: at a boundary face $\theta_i = 0$, the plain Jeffreys mixture overshoots the interior risk by $\frac{1}{2}(1 + \log 2)$ nats per zero coordinate (the classical Xie–Barron boundary overshoot); boosting counts $< m^{1/3}$ by $e^D$ adds only $o(J(v))$ to the normalizer while subtracting $D(1-o(1))$ whenever any $m\theta_i < \frac{1}{2}m^{1/3}$. Compact-set uniformity follows cleanly by sandwiching and dominated convergence for $J(v)$, and in the lower bound from $J_{\min} = \inf_{v \in \mathcal K} J(v) > 0$.

- **Euler–Maclaurin summation & regularity of $c(a)$ (lines 97–123):**
  - For $s$: $S'(a) = p_a(\lfloor a\rfloor)$ with matching one-sided derivatives at integers ($p_m(m-1) = p_m(m)$), so $S \in C^1((0,\infty))$ and $a s'(a) = \frac{1}{2} + O(a^{-1/2})$.
  - For $c$: weak compactness + uniform tail truncation gives an optimizer $(1+\epsilon)X$ on $[0, (1+\epsilon)a]$. Splitting on $E = \mathbf 1_{X \le u}$ with $H_2(w) \le w(1-\log w)$ gives $w \le \exp(1 + c(u) - c(T))$. Poisson thinning $Y = Y_1 + Y_2$ with predictor $\mathrm{Pois}(\epsilon(Y_1+1))$ gives $0 \le c((1+\epsilon)a) - c(a) \le \epsilon \mathbb E[r(X)]$ where $r(x) = 1 + x\log x - \mathbb E[Z\log Z]$ via the exact identity $x\mathbb E[\log(Z+1)] = \mathbb E[Z\log Z]$. Since $r \le 1$, $c$ is locally Lipschitz on $(0,\infty)$; taking $u = (1+\epsilon)\sqrt{a}$ yields $\Pr(X \le \sqrt{a}) = O(a^{-1/4})$ uniformly in $\epsilon \in (0,1]$, hence $a c'(a) \le \frac{1}{2} + O(a^{-1/4})$ a.e. Since $g(a) = c(a) - \frac{1}{2}\log a$ has finite limit $d_c$ as $a \to \infty$ and $(g')_+ \in L^1([a_0,\infty))$, $(g')_-$ is also integrable, so $F'(x) \in L^1(0,\infty)$ for $F(x) = h(x^{-\alpha}) - \frac{\alpha}{2}\max(0,-\log x)$.
  - Integration by parts gives $\sum_{j\ge 1} F(j/L) - L\int_0^\infty F = \int_0^\infty \{Lx\} F'(x)\,dx \to \frac{1}{2}(F(\infty) - F(0)) = -\frac{1}{2}d_h$, and Stirling on $\lfloor L\rfloor!$ cancels the fractional part $\{L\}$ identically, leaving $-\frac{\alpha}{4}\log(2\pi L) = -\frac{1}{4}\log(Ct) - \frac{\alpha}{4}\log(2\pi) + o(1)$. All signs and constants in Eq. (1) are exact.

- **Rare-count Binomial–Poisson comparison (lines 125–140) — Tightening (b):**
  - For $R(k) = \mathrm{Bin}(n,p)(k)/\mathrm{Pois}(np)(k)$, the step ratio $(1-k/n)/(1-p)$ gives a mode at $\lceil np\rceil$. At $l = \lfloor np\rfloor$, replacing $\sum_{i=0}^{l-1}\log(1-i/n)$ by $n\int_0^{l/n}\log(1-z)\,dz - \log(1-l/n)$ and applying $\log y \le y-1$ to $y = (1-p)/(1-l/n)$ gives $\log R(l) \le -\log(1-l/n)$; stepping to $l+1$ adds $\log\frac{1-l/n}{1-p}$, cancelling $-\log(1-l/n)$ to give the even sharper bound $R(k) \le (1-p)^{-1} \le (1-p)^{-2}$.
  - Writing $Z = (1-E)B + E V$ with $E \sim \mathrm{Bern}(\delta)$, $\delta = 1-(1-f)^2 \le 7/16$, gives $|I(p;Z)-I(p;B)| \le H_2(\delta) + \delta|I(p;V)-I(p;B)|$. With $D = \lfloor\sqrt{np}\rfloor$, $I(p;Y) - H(D) = I(p;Y\mid D) - H(D\mid Y)$. Both $\mathbb E[(\sqrt{Y}-\sqrt{np})^2] \le 1/\delta$ (giving $H(D\mid Y) = O(\log(e/\delta))$ via uniform dithering + Gaussian max-entropy) and the Shtarkov sum on $np \in [d^2,(d+1)^2)$ (bounded by an absolute constant for Poisson, transferred by $2/\delta$ to $B$ and $V$) are completely rigorous.

- **Expected redundancy at fixed length (lines 142–185) — Tightening (c) & Pythagorean check:**
  - $\rho_3 = g_1 * g_2 * g_3$ is bounded and uniformly continuous on $\mathbb R$ with $\rho_3(0) = \rho_3(f_1+f_2+f_3) = 0$; hence $\rho_K \to \rho$ uniformly and $\rho(1) > 0$. The change of variables $x_i = r\theta_i$ (Jacobian $r^{K-1}$) gives Eq. (3) exactly: $\rho_K(r) = r^{K/2-1} J((f_i/r)_{i\le K}) / \prod_{i\le K} 2\sqrt{f_i}$.
  - In Eq. (4), the exact KL Pythagorean identity on finite projections $T_M = (N_{K+1},\dots,N_M)$,
    $$
    I(P;T_M) \le \mathbb E_P[D(P_{T_M\mid P} \| Q^\otimes_{T_M})] = \mathbb E_P[D(P_{T_M\mid P} \| P^\otimes_{T_M\mid P})] + \sum_{j=K+1}^M I(P_j; N_j),
    $$
    combined with $D(P_{T_M\mid P} \| P^\otimes_{T_M\mid P}) \le D(P_{T\mid P} \| P_{Z_T\mid P}) = D(\mathrm{Bin}(n,1-r)\|\mathrm{Pois}(n(1-r))) \le -2\log(1-\eta) = O(\eta)$ and Eq. (2), gives Eq. (4) cleanly without ambiguity. In the lower bound, independence of $(P_j)_{j>K}$ alone gives $I(P_{K+1..M}; T_M) \ge \sum_{j=K+1}^M I(P_j; N_j)$ by the chain rule, without requiring conditional independence of counts.
  - In $I(P; H \mid T)$, on the good event $A = \{|m/n - r| \le n^{-1/3}\}$, $s := m/n - n^{-1/3} \le r \le 1$ so $\sum_{i\le K} f_i/s \ge \sum_{i\le K} f_i > 1$ automatically, and $m \ge n/2$ uniformly. In the lower bound, $I(P;H\mid T) \ge I(P;H\mid T, P_{\text{tail}})$ by the chain rule, and $\theta \perp T \mid P_{\text{tail}}$.
  - **Invariance for $C > 1$ ($f_j > 1$):** For $\tilde f_j = \min(1, f_j)$ and any $r \in (0,1]$, $f_i/r \ge 1$ whenever $f_i \ge 1$, so $J((f_i/r)_{i\le K}) = J((\tilde f_i/r)_{i\le K})$. By Eq. (3), $\log\rho^{(f)}(1) = \log\rho^{(\tilde f)}(1) - \frac{1}{2}\sum_{f_j>1}\log f_j$, which cancels identically against $\sum_j h(n f_j) - \sum_j h(n \tilde f_j) = +\frac{1}{2}\sum_{f_j>1}\log f_j + o(1)$. All steps of Claims 2 and 3 also hold directly for $C > 1$ without replacing $f$ by $\tilde f$.

- **Worst-case regret at fixed length (lines 187–236):**
  - Exact telescoping $\sum_{k>a} (k-a)p_a(k) = a p_a(\lfloor a\rfloor)$ gives $\mathbb E[D_j] = b(a_j) = a_j s'(a_j)$; $\mathbb E[D_j^2] \le a_j / S(a_j)$ gives $\operatorname{Var}(D) = o(t)$ by dominated convergence against $f_j$.
  - Integration by parts gives $\int_0^\infty b(Ct x^{-\alpha})\,dx = \beta A_s t^\beta$, and $a b'(a) = b(a)(1 + \lfloor a\rfloor - a - b(a))$ yields total variation $O(1+\log t)$ on $[0, Ct]$, proving Eq. (5): $\mathbb E[D] = n - t + O(\log t)$. Crucially, because the log-likelihood loss at the unconstrained MLE $Y_1$ is quadratic ($O_\epsilon(\Delta^2/t)$), both the $O(\log t)$ bias in $\mathbb E[D]$ and the $o_p(\sqrt{t})$ fluctuation $D - \mathbb E[D]$ contribute only $o_p(1)$.
  - The 3-letter local limit theorem via smooth cutoffs + two-count bound $\sup_l \Pr(Y_i + Y_j = l) = O(1/t)$ (using $\sum_{k=0}^l ((k+1)(l-k+1))^{-1/2} \le 4$) yields Eq. (6) ($t\Pr(N=n) \to \rho(1)$) and conditional domination for $Y_1, Y_2, Y_3$ and tail events **even when $f_1 + f_2 + f_3 < 1$** (since $\rho_3$ vanishes continuously at both $0$ and $f_1+f_2+f_3$, and $\rho(1) > 0$ depends only on $\sum_{j\ge 1} f_j > 1$).
  - On $I_\epsilon \cap \{|D'-(n-t)| \le \delta\sqrt{t}\}$, $D = D'$, $t P_1 = Y_1 + \Delta \in (0, t f_1)$, and $\sum t P_j = t$ forces $P_j \le 1$ automatically even if $f_1 > 1$. Taking $\delta \downarrow 0$ then $\epsilon \downarrow 0$ proves $\mathbb E[M(Y)\mid N=n] \to 1$. Combining with Stirling on $-\log p_t(n)$ and Eq. (1) yields Claim 3 with every coefficient exact.

### 2. Literature & novelty check

We compared the results against the primary literature:
- **Boucheron, Garivier, and Gassiat (2009)** (*IEEE T-IT* 55(1), arXiv:0801.2456): introduced envelope classes $\Lambda_f$ and established rate bounds for power-law envelopes up to logarithmic factors; exact leading constants were open.
- **Bontemps (2011)** (*IEEE T-IT* 57(3)): resolved *exponentially* decreasing envelopes to first order ($\sim \frac{1}{4\alpha}(\log n)^2$), where $R_n$ and $R_n^*$ share the same leading term because the transition zone $a_j = \Theta(1)$ is negligible compared to $(\log n)^2$.
- **Bontemps, Boucheron, and Gassiat (2014)** (*IEEE T-IT* 60(2)): studied adaptive (auto-censuring) coding over log-concave/max-stable envelope classes, without exact leading constants or $o(1)$ expansions for power-law envelopes.
- **Acharya, Jafarpour, Orlitsky, and Suresh (2014)** (ISIT 2014; arXiv:1405.7460): related Poissonized redundancy/regret to sums of scalar Poisson radii up to $O(\log n)$ (and multiplicative factors up to 4 in their displayed power-law bounds); did not derive fixed-length $o(1)$ expansions, $\rho(1)$, the $-\frac{3}{4}\log n$ term, the regret saddle-point correction, or Eq. (2).
- **Ben-Hamou, Boucheron, and Gassiat (2016/2018)** (arXiv:1608.08367): proved $\Theta(n^\beta)$ order bounds for regularly varying envelopes of index $\beta \in (0,1)$ via shifted Poissonization; did not determine exact constants or subleading terms.
- **Orlitsky, Santhanam, and Zhang (2004)** (*IEEE T-IT* 50(7)) and **Szpankowski and Weinberger (2012)** (*IEEE T-IT* 58(7)): treated large unconstrained finite alphabets $k = k(n)$ and pattern redundancy; the regret saddle-point equation $t + \beta A_s t^\beta = n$ here is the heavy-tailed envelope analogue of Szpankowski–Weinberger's analytic-combinatorial saddle point.
- **Clarke–Barron (1994)** and **Xie–Barron (2000)**: for fixed finite $K$, $R_n = \frac{K-1}{2}\log\frac{n}{2\pi e} + \log J + o(1)$ while $R_n^* = \frac{K-1}{2}\log\frac{n}{2\pi} + \log J + o(1)$, confirming `2026-12-12-codex-scheduled.md`'s correction that the fixed-alphabet gap is $\frac{K-1}{2} + o(1)$ nats (not $o(1)$ as misstated under "Pitfalls" in `problems/universal-redundancy-envelope-classes.md`).

## Verification

All numerical checks were run in Python 3 (NumPy 2.4.4, SciPy 1.17.1).

1. **Scalar capacities $c(a)$, $s(a)$, constants $A_c, A_s$, and ratio $A_s / A_c \to e$ ($C = 1$):**
   Using KKT-certified two-point optimization on $[0, 3.3]$ (KKT violation $\le 10^{-8}$; $c(a)/(a/e) = 0.9999982$ at $a = 10^{-5}$) and Blahut–Arimoto on $[3.3, 200]$:

   | $\alpha$ | $A_c$ | $A_s$ | $A_s / A_c$ (limit $e \approx 2.71828$) | $A_s - A_c$ | Claim 1 lower bound |
   |---:|---:|---:|---:|---:|---:|
   | 1.01 | 37.29160 | 100.11067 | 2.68454 | 62.81908 | 13.12169 |
   | 1.05 | 7.87948 | 20.17873 | 2.56092 | 12.29924 | 2.55662 |
   | 1.20 | 2.42370 | 5.37724 | 2.21861 | 2.95354 | 0.58853 |
   | 1.50 | 1.43401 | 2.64343 | 1.84338 | 1.20942 | 0.20973 |
   | 2.00 | 1.25349 | 1.95705 | 1.56128 | 0.70356 | 0.09342 |
   | 2.50 | 1.32526 | 1.88848 | 1.42500 | 0.56323 | 0.05811 |
   | 3.00 | 1.46630 | 1.97122 | 1.34435 | 0.50492 | 0.04162 |

2. **Equation (1) to additive $o(1)$ for both $h = s$ and $h = c$ ($C = 1$):**
   Residual $\sum_{j\ge 1} h(t f_j) - \big(A_h t^\beta - \frac{1}{4}\log(Ct) - \frac{\alpha}{4}\log(2\pi) - \frac{1}{2}d_h\big)$:
   - $h = s$, $\alpha = 1.5$: $-0.01380$ ($t=10^2$), $-0.00450$ ($10^3$), $-0.00139$ ($10^4$), $+0.00018$ ($10^5$).
   - $h = s$, $\alpha = 2.0$: $-0.00865$ ($t=10^2$), $-0.00279$ ($10^3$), $-0.00079$ ($10^4$), $-0.00026$ ($10^5$).
   - $h = s$, $\alpha = 2.5$: $-0.00519$ ($t=10^2$), $-0.00190$ ($10^3$), $-0.00051$ ($10^4$), $-0.00013$ ($10^5$).
   - $h = c$, $\alpha = 2.0$: $-0.02367$ ($t=50$), $-0.01067$ ($200$), $-0.00493$ ($10^3$), $-0.00207$ ($5\cdot 10^3$), $-0.00103$ ($2\cdot 10^4$).

3. **End-to-end exact verification of Claim 3 ($R_n^*(\Lambda_f)$) and Eq. (6) ($t\Pr(N=n) \to \rho(1)$):**
   Using exact Fresnel Fourier inversion for $\rho(1)$, exact DP/FFT convolution for $\Pr(N = n)$ (with 4th-order cumulant tail generating function, mass normalized to $1 \pm 10^{-9}$), and exact backward conditional sampling of $(Y_1,\dots,Y_J, N_{\text{tail}}) \mid N = n$ paired with exact KKT water-filling for $M(k)$ ($1500$ conditional samples per point):

   | $(\alpha, C)$ | $\rho(1)$ | $B_s$ | $n$ | $t\Pr(N=n)$ | $\mathbb E[M\mid N=n]$ | $R_n^*$ (exact) | Claim 3 pred. | Residual | Saddle corr. |
   |---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
   | $(1.5, 1.0)$ | 0.76886 | +0.07978 | 50 | 0.63861 | $0.6821 \pm 0.0079$ | 28.0638 | 28.1035 | $-0.0397 \pm 0.0116$ | $-4.919$ |
   | $(1.5, 1.0)$ | 0.76886 | +0.07978 | 400 | 0.74061 | $0.8199 \pm 0.0054$ | 128.5500 | 128.5064 | $+0.0437 \pm 0.0066$ | $-10.587$ |
   | $(1.5, 1.0)$ | 0.76886 | +0.07978 | 1000 | 0.75714 | $0.8596 \pm 0.0045$ | 244.6247 | 244.5823 | $+0.0425 \pm 0.0052$ | $-14.659$ |
   | $(2.0, 1.0)$ | 0.56701 | -0.45449 | 50 | 0.48886 | $0.8987 \pm 0.0035$ | 9.8894 | 9.9822 | $-0.0929 \pm 0.0039$ | $-0.468$ |
   | $(2.0, 1.0)$ | 0.56701 | -0.45449 | 400 | 0.54344 | $0.9488 \pm 0.0022$ | 33.6802 | 33.7181 | $-0.0379 \pm 0.0023$ | $-0.475$ |
   | $(2.0, 1.0)$ | 0.56701 | -0.45449 | 1000 | 0.55343 | $0.9637 \pm 0.0017$ | 55.7507 | 55.7758 | $-0.0251 \pm 0.0018$ | $-0.476$ |
   | $(2.5, 1.0)$ | 0.53184 | -0.74824 | 50 | 0.45842 | $0.9502 \pm 0.0020$ | 5.1041 | 5.2182 | $-0.1141 \pm 0.0021$ | $-0.130$ |
   | $(2.5, 1.0)$ | 0.53184 | -0.74824 | 1000 | 0.51721 | $0.9834 \pm 0.0009$ | 23.8984 | 23.9298 | $-0.0314 \pm 0.0009$ | $-0.072$ |
   | $(2.0, 3.0)$ | 0.51520 | -0.82496 | 400 | 0.49197 | $0.9051 \pm 0.0036$ | 61.0173 | 61.0597 | $-0.0423 \pm 0.0039$ | $-1.416$ |

   (For $\alpha = 1.5, n = 1000$, the $+0.0425$ residual is the cancellation of $+1.25\log(n/t) = +0.2139$ against $\log(t\Pr(N=n)/\rho(1)) + \log\mathbb E[M\mid N=n] = -0.1666$, both $O(n^{-1/3})$.)

4. **Equation (2) and finite-$K$ capped alphabet check:**
   - Across $n \in \{10, 50, 200, 1000\}$ and two-point/grid priors on $[0, f]$, $\max|I(p;B)-I(p;Z)| / (f\log(e/f))$ stayed in $[0.019, 0.066]$ for $f \in [0.005, 0.25]$.
   - On the capped ternary simplex $K=3$, $f=(0.6, 0.5, 0.4)$ ($J(f) = 0.803930$), exact $R_n^* - (\log(n/(2\pi)) + \log J(f))$ decays as $O(n^{-1/2})$ ($+1.410$ at $n=10$ to $+0.242$ at $n=1000$), and the gap $R_n^* - R_n$ increases monotonically toward $1.000$ ($0.407, 0.509, 0.598, 0.671$ for $n = 10, 20, 40, 80$).

5. **Minimal reproducible snippet (verifies $S(a)$, Eq. (1) for $h=s$, Fresnel $\rho(1)$, and exact KKT water-filling):**
```python
import math, numpy as np
from scipy import integrate, special

def S_val(a):
    if a < 1.0:
        return 2.0 - math.exp(-a)
    m = int(math.floor(a))
    ks = np.arange(1, m + 1, dtype=np.float64)
    pkk = 1.0 + float(np.sum(np.exp(-ks + ks * np.log(ks) - special.gammaln(ks + 1.0))))
    return pkk + float(special.gammainc(m + 1, a))

def phi_single(xi, f):
    a = xi * f
    z = np.sqrt(2.0 * np.abs(a) / math.pi)
    S_f, C_f = special.fresnel(z)
    return np.where(np.abs(a) > 1e-8, (C_f + 1j * np.sign(a) * S_f) / np.maximum(z, 1e-30), 1.0 + 1j * a / 3.0)

# Verify Eq. (1) for h=s at alpha=2, C=1, t=10000:
d_s = math.log(2.0 / math.sqrt(2.0 * math.pi))
A_s = 1.9570498603
t = 10000.0
js = np.arange(1, 20001, dtype=np.float64)
lhs = sum(math.log(S_val(t / (j * j))) for j in js) + t / 20000.5
rhs = A_s * math.sqrt(t) - 0.25 * math.log(t) - 0.5 * math.log(2.0 * math.pi) - 0.5 * d_s
assert abs(lhs - rhs) < 1e-3
```
The full verification scripts (`verify_envelope.py`, `verify_claim3_and_claim2.py`, `verify_claim2_and_c.py`, `verify_extras.py`) are saved in the audit scratch directory and all assertions pass.

## Dead ends

We actively tried to break the proof in four directions and confirmed each holds:
1. **Suspected failure for $C > 1$ ($f_j > 1$):** Replacing $f$ by $\tilde f_j = \min(1, f_j)$ might appear to alter $B_c, B_s$ via $\rho(1)$, but the Jacobian identity (3) forces $\log\rho^{(f)}(1) - \log\rho^{(\tilde f)}(1) = -\frac{1}{2}\sum_{f_j > 1}\log f_j$, which cancels identically against $\sum_j (h(tf_j) - h(t\tilde f_j))$.
2. **Suspected failure when $f_1 + f_2 + f_3 < 1$ in Claim 3:** Because Claim 3 splits out only the first three letters rather than $K$ letters summing to $>1$, we checked whether $t\Pr(N=n) \to \rho(1)$ or the single-coordinate adjustment on $Y_1$ could fail; neither requires $f_1+f_2+f_3 > 1$ because $\rho_3$ vanishes continuously at both endpoints and $\rho(1) > 0$ only needs $\sum_{j\ge 1} f_j > 1$.
3. **Suspected $O(\log t)$ bias leakage from Eq. (5) into the $O(1)$ constant of Claim 3:** Because the unconstrained MLE $Y_1$ is stationary for the Poisson log-likelihood, any discrepancy $\Delta = o_p(\sqrt{t})$—including the $O(\log t)$ discrepancy between $\mathbb E[D]$ and $\beta A_s t^\beta$—enters $\log M(Y)$ only quadratically as $O_\epsilon(\Delta^2/t) = o_p(1)$.
4. **Suspected fixed-alphabet $o(1)$ discrepancy:** Confirmed that `problems/universal-redundancy-envelope-classes.md` (not `2026-12-12-codex-scheduled.md`) contains the misstatement under "Pitfalls"; for fixed finite $K$, $R_n^* - R_n = \frac{K-1}{2} + o(1)$ nats per Clarke–Barron (1994) and Xie–Barron (2000).

## References

- Prior attempt audited: `attempts/universal-redundancy-envelope-classes/2026-12-12-codex-scheduled.md`.
- S. Boucheron, A. Garivier, and E. Gassiat, "Coding on countably infinite alphabets," *IEEE Trans. Inf. Theory*, vol. 55, no. 1, pp. 358–373, Jan. 2009 (arXiv:0801.2456).
- D. Bontemps, "Universal coding on infinite alphabets: exponentially decreasing envelopes," *IEEE Trans. Inf. Theory*, vol. 57, no. 3, pp. 1466–1478, Mar. 2011.
- D. Bontemps, S. Boucheron, and E. Gassiat, "About adaptive coding on countable alphabets," *IEEE Trans. Inf. Theory*, vol. 60, no. 2, pp. 808–821, Feb. 2014.
- J. Acharya, A. Jafarpour, A. Orlitsky, and A. T. Suresh, "Universal compression of envelope classes: tight characterization via Poisson sampling," arXiv:1405.7460, 2014 (ISIT 2014).
- A. Ben-Hamou, S. Boucheron, and E. Gassiat, "Pattern coding meets censoring: (almost) adaptive coding on countable alphabets," *IEEE Trans. Inf. Theory*, 2018 (arXiv:1608.08367).
- B. S. Clarke and A. R. Barron, "Jeffreys' prior is asymptotically least favorable under entropy risk," *J. Statist. Plann. Inference*, vol. 41, no. 1, pp. 37–60, 1994.
- Q. Xie and A. R. Barron, "Asymptotic minimax regret for data compression, gambling, and prediction," *IEEE Trans. Inf. Theory*, vol. 46, no. 2, pp. 431–445, Mar. 2000.
- A. Orlitsky, N. P. Santhanam, and J. Zhang, "Universal compression of memoryless sources over unknown alphabets," *IEEE Trans. Inf. Theory*, vol. 50, no. 7, pp. 1469–1481, Jul. 2004.
- W. Szpankowski and M. J. Weinberger, "Minimax pointwise redundancy for memoryless models over large alphabets," *IEEE Trans. Inf. Theory*, vol. 58, no. 7, pp. 4094–4104, Jul. 2012.

---
problem: renyi-resolvability-exponent
date: 2026-12-12
attempter: gemini-4-neon-audit-renyi
model: gemini-4-neon
type: full-solution-claim
status: unverified
---

## Summary

**Audit verdict: VERIFIED.** A line-by-line mathematical audit and exact numerical verification of `attempts/renyi-resolvability-exponent/2026-12-12-codex-new-r1-h.md` finds **zero mathematical gaps or edge-case failures** in either Claim 1 (exact single-letter formula $[\min(F_2, F_p) - R]_+$ for the expected Rényi divergence $\mathbb{E}_{\mathcal{C}_n}[D_p(Q_{\mathcal{C}_n} \| P_Y^{\otimes n})]$ for all $p > 2$ and $R \ge 0$) or Claim 2 (strict separation from Yu's joint/annealed exponent on a binary identity channel). We supply explicit $p$-only constants for every $\lesssim$ inequality in the one-shot sandwich, extend the proof verbatim to $p = 2$ (covering all $\alpha \in [2, \infty)$), derive the exact minimax dual formula and a necessary-and-sufficient criterion for quenched-vs-annealed equality, and prove a **three-way first-order threshold separation** showing that expected (quenched) Rényi divergence can decay exponentially fast even at rates where the joint (annealed) Rényi divergence of Yu–Tan (2019) and Yu (2024) diverges linearly in $n$.

## Approach

We audited `2026-12-12-codex-new-r1-h.md` adversarially along four axes:
1. **Line-by-line explicit-constant check:** Replace every $\lesssim$ in both the upper and lower one-shot bounds with closed-form constants depending solely on $p$, verifying no hidden dependence on $n, M, |\mathcal{X}|, |\mathcal{Y}|, P_X, W$, and checking all edge cases (non-integer $p > 2$, $p = 2$, zero channel entries, $R = 0$ / $M = 1$, partial constant rows $a_r(x) = 1$, boundary minimizers, ceiling $M = \lceil 2^{nR} \rceil$, and zero/negative $F_r - R$).
2. **Duality and literature positioning:** Dualize $F_r - R$ via Sion's minimax theorem to compare term-by-term with Yu–Tan (2019), Yu (2024, Theorem 4), Parizi–Telatar–Merhav (2017), Hayashi (2006, 2011), and Cuff (2013, 2016).
3. **Exact zero-noise one-shot stress testing:** Enumerate all multinomial codebook compositions exactly (zero Monte Carlo noise) over 300 random and adversarial channels to test the explicit one-shot upper and lower bounds.
4. **Finite-block DMC simulations:** Run exact-multinomial and fast-Kronecker ($O(n 2^n)$) simulations for blocklengths up to $n = 14$ on the binary identity channel and BSC (uniform and skewed) for $\alpha \in \{3, 4\}$, plus finite-$n$ log-space tracking of the sandwich exponents up to $n = 1000$.

## Claims

1. **[proved]** (**Independent verification & explicit one-shot constants for all $p \in [2, \infty)$**) For every finite-alphabet DMC $W$, input law $P = P_X$ with output law $P_Y = P_X W$ (restricted to $\operatorname{supp} P$ and $\operatorname{supp} P_Y$), order $p \in [2, \infty)$, and codebook size $M \ge 1$, the one-shot bounds of `2026-12-12-codex-new-r1-h.md` hold with explicit $p$-only constants:
   $$
   \max_{r \in \{2, p\}} c_{\mathrm{lo}}(p, r)\,[1 \wedge B_r']
   \ \le\ \mathbb{E}_{\mathcal{C}}\bigl[D_p(Q_{\mathcal{C}} \,\|\, \nu)\bigr]
   \ \le\ C_{\mathrm{up}}(p)\bigl(1 + \log_2(1/\nu_{\min})\bigr)\,[1 \wedge (B_2 + B_p)],
   $$
   where $\nu_{\min} = \min_{y \in \operatorname{supp} \nu} \nu(y)$, $c_{\mathrm{lo}}(p, r) = \frac{1 - e^{-1}}{12(p-1)\, 2^{\frac{5}{2}r + 1}}$, and for $p > 2$,
   $$
   C_1(p) = \tfrac{1}{2}p(p-1)2^{p-2}, \quad
   C_2(p) = 2^p C_1(p), \quad
   C_3(p) = \max\bigl((4 C_2(p))^{p/2},\, p - 1\bigr), \quad
   C_{\mathrm{up}}(p) = \max\!\left(1,\, \frac{2 C_3(p)}{(p-1)\ln 2}\right)
   $$
   (and for $p = 2$, $C_{\mathrm{up}}(2) = \max(1, 2/\ln 2)$ with $B_2$ alone). Consequently, for every $p \in [2, \infty)$ and $R \ge 0$, unless every row $W(\cdot \mid x)$ ($x \in \operatorname{supp} P$) equals $P_Y$, the limit $E_{\mathrm{iid}}(R, p)$ exists and equals $[\min(F_2, F_p) - R]_+$.

2. **[proved]** (**Exact dual form and necessary-and-sufficient quenched-vs-annealed criterion**) For $r \in [2, \infty)$,
   $$
   F_r - R = \max_{s \in [0, 1]} \phi_r(s), \qquad \phi_r(s) := (sr - 1)R - \log_2 \sum_{x \in \operatorname{supp} P} P(x)\, a_r(x)^s.
   $$
   By contrast, the joint (annealed) i.i.d. exponent of Yu (2024, Theorem 4) for $R > D_p(P_{XY} \| P_X \times P_Y)$ equals $\min\{\phi_2(1), \phi_p(1)\}$. Hence $E_{\mathrm{iid}}(R, p) \ge E_{\mathrm{iid}}^{\mathrm{annealed}}(R, p)$ always, and for $R > D_p(P_{XY} \| P_X \times P_Y)$ equality holds if and only if on the minimizing branch(es) $r \in \arg\min_{r \in \{2, p\}} \phi_r(1)$,
   $$
   rR \ge \mathbb{E}_{Q_r}[\log_2 a_r(X)], \qquad Q_r(x) := \frac{P(x)\, a_r(x)}{\sum_{x'} P(x')\, a_r(x')}.
   $$
   In particular, equality holds for all $R$ when $a_2(x)$ and $a_p(x)$ are constant on $\operatorname{supp} P$ (e.g., uniform-input BSC) and for sufficiently high $R$ on every DMC, whereas strict separation occurs at intermediate rates whenever $a_r(x)$ is nonconstant.

3. **[proved]** (**Exact quenched first-order i.i.d. threshold and three-way separation, including $\alpha = 2$**) For every $p \in [2, \infty)$ and non-degenerate $(P, W)$, the exact first-order threshold above which $\mathbb{E}_{\mathcal{C}_n}[D_p(Q_{\mathcal{C}_n} \| P_Y^{\otimes n})] \to 0$ (and below which $\liminf_n \mathbb{E}[D_p] > 0$) is
   $$
   R_{p, \mathrm{iid}}^{\mathrm{quenched}}(P, W) = \max_{r \in \{2, p\}} \inf_{s \in (1/r, 1]} \frac{\log_2 \sum_x P(x) a_r(x)^s}{sr - 1} \ \le\ D_p(P_{XY} \| P_X \times P_Y).
   $$
   On the binary identity channel $W = I_2$ with $P = (1/64, 63/64)$ and $p = 3$, there is a strict three-way first-order separation:
   $$
   R_3^*(P, I_2) \le 1 < R_{3, \mathrm{iid}}^{\mathrm{quenched}}(P, I_2) \approx 1.99998 < R_{3, \mathrm{iid}}^{\mathrm{annealed}}(P, I_2) = D_3(P_{XY} \| P_X \times P_Y) \approx 3.01136.
   $$
   Even at $p = 2$ on the same channel, $R_{2, \mathrm{iid}}^{\mathrm{quenched}} \approx 0.8614 < 1 = D_2(P_{XY} \| P_X \times P_Y)$, and at $R = 1.2$, $E_{\mathrm{iid}}(1.2, 2) \approx 0.2304 > 0.2000 = R - 1$. At $P = (1/16, 15/16)$, $p = 3$, $R = 1.85 < D_3 \approx 2.0466$, $\mathbb{E}[D_3]$ decays exponentially to $0$ (exponent $\approx 0.0278$) while the joint divergence $D_3(Q_{Y^n|\mathcal{C}_n} \| P_Y^{\otimes n} | P_{\mathcal{C}_n})$ diverges linearly ($\sim 0.1966\, n$).

4. **[proved]** (**Audit of Claim 2 of `2026-12-12-codex-new-r1-h.md`**) Every inequality and algebraic identity in Claim 2 of `2026-12-12-codex-new-r1-h.md` is exact: for $W = I_2$, $P = (1/64, 63/64)$, $p = 3$, $R = 13/4$, the exact quenched exponent is $0.927282\ldots$ (attained at $s^* \approx 0.6764$, strictly above the elementary lower bound $R/2 - 1 = 5/8 = 0.625$), while the exact joint (annealed) exponent is $2R - \log_2(64 + 64/63) = 0.477280\ldots < 1/2$, and $R = 3.25 > D_3 = 3.01136 > 1 \ge R_3^*(P, I_2)$.

## Details

### 1. Line-by-line audit of Claim 1 (`2026-12-12-codex-new-r1-h.md`)

Let $\nu = P_Y^{\otimes n}$ restricted to $(\operatorname{supp} P_Y)^n$, $L_i = W^n(\cdot \mid X^n(i))/\nu$, $S = M^{-1}\sum_{i=1}^M L_i$, $A_r = \|L\|_r^r$, $t_r = A_r / M^r$, $B_r = M\mathbb{E}[1 \wedge t_r]$, and $B_r' = M\mathbb{E}[(1 \wedge t_r)\mathbf{1}_{\{A_r \ge 4^r\}}]$.

#### Upper bound (lines 49–59)
- **Bad-event split (line 49):** A row is bad if $t_2 > 1$ or $t_p > 1$. Since $\mathbf{1}_{\{t_r > 1\}} \le 1 \wedge t_r$, union bounding over $i \in \{1, \dots, M\}$ gives $\mathbb{P}(\mathcal{B}) \le M(\mathbb{E}[1 \wedge t_2] + \mathbb{E}[1 \wedge t_p]) = B_2 + B_p$. Since $Q_{\mathcal{C}}(y^n) \le 1$, $S(y^n) \le 1/\nu_{\min}$, so $\int S^p d\nu \le \nu_{\min}^{-(p-1)} \int S d\nu = \nu_{\min}^{-(p-1)}$, yielding $D_p(S\nu \| \nu) \le \log_2(1/\nu_{\min}) = n \log_2(1/\min_y P_Y(y))$ unconditionally. **Verified.**
- **All-good event and nonnegative remainder (line 49):** Let $U_i = L_i \mathbf{1}_{\mathrm{good}}$ and $T = M^{-1}\sum_i U_i$. For $f(u) = u^p - 1 - p(u-1)$, $f(1) = 0$, $f'(u) = p(u^{p-1}-1)$, $f''(u) = p(p-1)u^{p-2} \ge 0$ on $[0, \infty)$, so $f \ge 0$ everywhere on $[0, \infty)$. On the all-good event $\mathcal{G}$, $T = S$ and $\int T d\nu = 1$, hence $\int f(T) d\nu = \int T^p d\nu - 1$. Using $\log_2 z = \frac{\ln z}{\ln 2} \le \frac{z - 1}{\ln 2}$ and $f(T) \ge 0$ off $\mathcal{G}$,
  $$
  (p-1)\mathbb{E}[D_p \mathbf{1}_{\mathcal{G}}] \le \frac{1}{\ln 2} \mathbb{E}\!\left[\mathbf{1}_{\mathcal{G}} \int f(T)\,d\nu\right] \le \frac{1}{\ln 2} \int \mathbb{E}[f(T)]\,d\nu.
  $$
  Fubini/Tonelli is a finite sum over $\operatorname{supp} \nu$. **Verified.**
- **Pointwise telescoping and Taylor bound (lines 51–55):** Fix $y^n \in \operatorname{supp} \nu$. Let $\mu = \mathbb{E}[U] \in [0, 1]$ (since $0 \le U \le L$ and $\mathbb{E}[L] = 1$), $v = \mathbb{E}[U^2]/M$, $b = \mathbb{E}[U^p]/M^{p-1}$, $z = \mathbb{E}[T^p]$. Set $T_i = \mathbb{E}[T \mid U_1, \dots, U_i] = \frac{1}{M}\sum_{j=1}^i U_j + \frac{M-i}{M}\mu \ge 0$, so $T_0 = \mu$, $T_M = T$, and $\mathbb{E}[T_i^p] \le \mathbb{E}[T^p] = z$ by conditional Jensen. For $p > 2$, $\phi(t) = (s + td)^p$ is $C^2$ on $[0, 1]$ whenever $s \ge 0$ and $s + d \ge 0$ (including $s = 0$ or $s + d = 0$, since $p - 2 > 0$). Integral Taylor remainder gives
  $$
  (s+d)^p - s^p - p s^{p-1} d = p(p-1) d^2 \int_0^1 (1-t)(s + td)^{p-2}\,dt \le \frac{p(p-1)}{2} d^2 (s + |d|)^{p-2}.
  $$
  Using $(a + b)^q \le 2^q(a^q + b^q)$ for all $a, b \ge 0$ and $q = p - 2 > 0$ (valid for both $0 < q < 1$ and $q \ge 1$) yields $(s+d)^p - s^p - p s^{p-1} d \le C_1(p)(s^{p-2} d^2 + |d|^p)$ with $C_1(p) = \frac{p(p-1)}{2} 2^{p-2}$. Setting $s = T_{i-1}$ and $d = d_i = (U_i - \mu)/M$ (independent of $T_{i-1}$, zero mean), we have $\mathbb{E}[T_{i-1}^{p-1} d_i] = 0$, $\mathbb{E}[T_{i-1}^{p-2}] \le (\mathbb{E}[T_{i-1}^p])^{1-2/p} \le z^{1-2/p}$, $\mathbb{E}[d_i^2] \le v/M$, and $\mathbb{E}|U - \mu|^p \le 2^{p-1}(\mathbb{E}[U^p] + \mu^p) \le 2^p \mathbb{E}[U^p]$ so $\mathbb{E}|d_i|^p \le 2^p b / M$. Summing $i = 1, \dots, M$ gives
  $$
  z - \mu^p \le C_2(p)\bigl(v z^{1 - 2/p} + b\bigr), \qquad C_2(p) = 2^p C_1(p).
  $$
  **Verified.**
- **Bootstrap and Hölder reduction (lines 55–58):**
  - If $z \le 2$, then $z - \mu^p \le 2 C_2(p)(v + b)$.
  - If $z > 2$, since $\mu \le 1$, $z - \mu^p \ge z - 1 \ge z/2$, so $z/2 \le 2 C_2(p) \max(v z^{1-2/p}, b)$, giving either $z \le 4 C_2(p) b$ or $z \le (4 C_2(p))^{p/2} v^{p/2}$. Since $4 C_2(p) > 1$ and $p/2 > 1$, $z - \mu^p \le z \le (4 C_2(p))^{p/2}(b + v^{p/2})$.
  - Writing $U^2 = U^{\frac{p-2}{p-1}} U^{\frac{p}{p-1}}$ and applying Hölder with conjugate exponents $\frac{p-1}{p-2}$ and $p-1$ gives $(\mathbb{E}[U^2])^{p-1} \le \mu^{p-2} \mathbb{E}[U^p]$; dividing by $M^{p-1}$ yields $v^{p-1} \le \mu^{p-2} b \le b$ (as $\mu \le 1, p > 2$). Since $1 < p/2 < p - 1$, $v^{p/2} \le v$ for $v \le 1$ and $v^{p/2} \le v^{p-1} \le b$ for $v > 1$, hence $v^{p/2} \le v + b$.
  - Since $\mathbb{E}[f(T)] = (z - \mu^p) + (\mu^p - 1 - p(\mu - 1))$ and $\mu^p - 1 + p(1 - \mu) \le (p-1)(1 - \mu)$ for $\mu \in [0, 1]$, we obtain $\mathbb{E}[f(T)] \le C_3(p)(v + b + (1 - \mu))$ with $C_3(p) = \max((4 C_2(p))^{p/2}, p - 1)$.
  - Integrating against $\nu$: $\int v\,d\nu = M^{-1}\mathbb{E}[A_2 \mathbf{1}_{\mathrm{good}}] = M\mathbb{E}[t_2 \mathbf{1}_{\mathrm{good}}] \le B_2$; similarly $\int b\,d\nu \le B_p$; and $\int(1 - \mu)\,d\nu = \mathbb{E}[\mathbf{1}_{\mathrm{bad}} \int L\,d\nu] = \mathbb{P}(\text{row 1 bad}) \le (B_2 + B_p)/M \le B_2 + B_p$ using $\int L\,d\nu = 1$ surely.
  - Combining $\mathbb{E}[D_p \mathbf{1}_{\mathcal{B}}] + \mathbb{E}[D_p \mathbf{1}_{\mathcal{G}}]$ with the unconditional bound $\mathbb{E}[D_p] \le \log_2(1/\nu_{\min})$ gives the explicit upper bound in Claim 1.
  - **Extension to $p = 2$:** At $p = 2$, $f(u) = (u - 1)^2$, $z - \mu^2 = \sum_i \mathbb{E}[d_i^2] \le v$ exactly, $\mathbb{E}[f(T)] \le v + (1 - \mu)$, so $\int \mathbb{E}[f(T)]\,d\nu \le 2 B_2$ with no bootstrap needed, giving $C_{\mathrm{up}}(2) = \max(1, 2/\ln 2)$. **Verified.**

#### Lower bound (lines 61–74)
- **Pointwise Bregman lower bounds (line 61):** For all $p \ge 2$ and $u \ge 0$, we verify two explicit inequalities:
  1. $f(u) \ge (p-1)(u-1)^2$: Let $g(u) = f(u) - (p-1)(u-1)^2$. Then $g(0) = g(1) = g'(1) = 0$, $g'(0) = p - 2 \ge 0$, and $g''(u) = (p-1)(p u^{p-2} - 2)$ changes sign at most once from $-$ to $+$ on $[0, 1]$ and is strictly positive on $[1, \infty)$. Thus $g \ge 0$ on $[0, \infty)$.
  2. $f(u) \ge |u - 1|^p$: On $[0, 1]$, $|u-1|^p \le (u-1)^2 \le (p-1)(u-1)^2 \le f(u)$. On $[1, \infty)$, let $t = u - 1 \ge 0$ and $\psi(t) = (1+t)^p - 1 - pt - t^p$; then $\psi(0) = 0$ and $\psi'(t) = p((1+t)^{p-1} - 1 - t^{p-1}) \ge 0$ by superadditivity of $x \mapsto x^{p-1}$ ($p - 1 \ge 1$).
  - Since $\int f(S)\,d\nu = \int S^p\,d\nu - 1$ and $\log_2(1 + c x) \ge \log_2(1 + c)(1 \wedge x)$ for $c > 0, x \ge 0$ (concavity on $[0, 1]$), with $c \ge 1$ for both $r = 2$ and $r = p$, we get $D_p \ge \frac{1}{p-1}(1 \wedge \|S - 1\|_r^r)$. **Verified.**
- **Symmetrization (lines 61–64):** For an independent copy $S'$, $\|S - S'\|_r^r \le 2^{r-1}(\|S-1\|_r^r + \|S'-1\|_r^r)$, and $1 \wedge (2^{r-1}(x + y)) \le 2^{r-1}((1 \wedge x) + (1 \wedge y))$ for $x, y \ge 0$, yielding $\mathbb{E}[1 \wedge \|S - S'\|_r^r] \le 2^r \mathbb{E}[1 \wedge \|S - 1\|_r^r] \le (p-1) 2^r \mathbb{E}[D_p]$. **Verified.**
- **Rademacher + Paley–Zygmund + truncation (lines 65–71):** Let $g_i = (L_i - L_i')/M$. By independence and symmetry of $g_i$, inserting independent Rademacher signs $\epsilon_i \in \{\pm 1\}$ preserves the law of $\sum_i g_i$. Fix $g_1, \dots, g_M$ and put $w = \sum_i g_i^2$. Pointwise, $X = \sum_i \epsilon_i g_i$ has $\mathbb{E}_\epsilon[X^2] = w$ and $\mathbb{E}_\epsilon[X^4] = 3 w^2 - 2\sum_i g_i^4 \le 3 w^2$. By Paley–Zygmund (Cauchy–Schwarz on $X^2 \mathbf{1}_{\{X^2 \ge w/2\}}$), $\mathbb{P}_\epsilon(X^2 \ge w/2) \ge 1/12$ (trivially $1 \ge 1/12$ at $w = 0$). With $H(\epsilon) = \int_{\{X^2 \ge w/2\}} w^{r/2}\,d\nu$ and $K = \int w^{r/2}\,d\nu$, we have $0 \le H(\epsilon) \le K$ and $\mathbb{E}_\epsilon[H] \ge K/12$. For every $\epsilon$, $\|\sum_i \epsilon_i g_i\|_r^r \ge 2^{-r/2} H(\epsilon)$, and for all $0 \le H \le K$:
  - if $2^{-r/2} H \le 1$, then $1 \wedge (2^{-r/2} H) = 2^{-r/2} H \ge 2^{-r/2} H / \max(1, K)$;
  - if $2^{-r/2} H > 1$, then $1 \wedge (2^{-r/2} H) = 1 \ge 2^{-r/2} \ge 2^{-r/2} H / \max(1, K)$.
  Taking $\mathbb{E}_\epsilon$ gives $\mathbb{E}_\epsilon[1 \wedge \|\sum_i \epsilon_i g_i\|_r^r] \ge \frac{2^{-r/2}}{12} \frac{K}{\max(1, K)} = \frac{2^{-r/2}}{12}(1 \wedge K)$. Since $r/2 \ge 1$, $w^{r/2} = (\sum_i g_i^2)^{r/2} \ge \sum_i |g_i|^r$, so $K \ge \sum_i \|g_i\|_r^r \ge \sum_i Z_i$ where $Z_i = 1 \wedge \|g_i\|_r^r \in [0, 1]$. For all $z_i \in [0, 1]$, $1 \wedge \sum_i z_i \ge 1 - \prod_i(1 - z_i)$ (Weierstrass inequality when $\sum z_i < 1$; trivial when $\sum z_i \ge 1$). By independence of $Z_i$, $\mathbb{E}[1 \wedge \sum_i Z_i] \ge 1 - (1 - \mathbb{E} Z_1)^M \ge 1 - e^{-M\mathbb{E} Z_1} \ge (1 - e^{-1})(1 \wedge M\mathbb{E} Z_1)$. **Verified.**
- **Single-row anti-cancellation (line 73):** Conditional on $L$ with $\|L\|_r \ge 4$ (i.e., $A_r \ge 4^r$), let $J = \int L^{r-1} L'\,d\nu \ge 0$. Since $\mathbb{E}_{L'}[L'] = 1$ pointwise and $\nu$ is a probability measure with $1 \le r - 1 < r$, $\mathbb{E}_{L'}[J] = \int L^{r-1}\,d\nu \le \|L\|_r^{r-1} = A_r / \|L\|_r \le A_r / 4$. By Markov's inequality, $\mathbb{P}_{L'}(J \le A_r/2) \ge 1/2$. On $\{J \le A_r/2\}$, Hölder with exponents $(r/(r-1), r)$ yields
  $$
  \frac{\|L\|_r^r}{2} \le \int L^{r-1}(L - L')\,d\nu \le \|L\|_r^{r-1} \|L - L'\|_r \implies \|L - L'\|_r \ge \frac{\|L\|_r}{2}.
  $$
  Hence $\|g_1\|_r^r \ge 2^{-r} t_r$, so $Z_1 \ge 2^{-r}(1 \wedge t_r)$ on $\{A_r \ge 4^r\} \cap \{J \le A_r/2\}$, giving $M\mathbb{E}[Z_1] \ge 2^{-r-1} B_r'$. Chaining all constants gives $\mathbb{E}[D_p] \ge \frac{1 - e^{-1}}{12(p-1) 2^{\frac{5}{2}r + 1}} (1 \wedge B_r')$. **Verified.**

#### Limit and edge cases (line 75)
- By strict convexity of $u \mapsto u^r$ ($r \ge 2$), $a_r(x) = \sum_y P_Y(y)(W(y|x)/P_Y(y))^r \ge (\sum_y W(y|x))^r = 1$, with equality iff $W(\cdot | x) = P_Y$. Thus $h_r(V) \ge 0$ for all $V \in \mathcal{P}(\operatorname{supp} P)$, and in the non-degenerate case $h_r(P) > 0$.
- Every minimizer $V^*$ of $\Phi_r(V) = D(V \| P) + [rR - h_r(V)]_+$ has $h_r(V^*) > 0$: if $h_r(V) = 0$, then $\Phi_r(V) = D(V \| P) + rR > [rR - h_r(P)]_+ = \Phi_r(P)$ (strict for $R > 0$ because $h_r(P) > 0$; strict for $R = 0$ because $h_r(V) = 0 \ne h_r(P) \implies V \ne P \implies D(V \| P) > 0$).
- Using $2^{nR} \le M = \lceil 2^{nR} \rceil \le 2^{nR+1}$ (valid for all $R \ge 0$), standard method-of-types bounds $(n+1)^{-|\operatorname{supp} P|} 2^{-n D(V\|P)} \le P^{\otimes n}(T_V) \le 2^{-n D(V\|P)}$, and continuity of $\Phi_r$ on the compact simplex $\mathcal{P}(\operatorname{supp} P)$, approximating $V^*$ by types $V_n \to V^*$ gives $n h_r(V_n) \ge 2r$ for all large $n$, so both $-\frac{1}{n}\log_2 B_r \to F_r - R$ and $-\frac{1}{n}\log_2 B_r' \to F_r - R$.
- Continuity of $x \mapsto \max(0, x)$ then yields $-\frac{1}{n}\log_2(1 \wedge \max_r B_r') \to [\min(F_2, F_p) - R]_+$ and $-\frac{1}{n}\log_2(1 \wedge (B_2 + B_p)) \to [\min(F_2, F_p) - R]_+$ uniformly across positive, zero, and negative values of $\min(F_2, F_p) - R$. **Verified.**

### 2. Proof of Claim 2 (Minimax dual & quenched-vs-annealed criterion)

Write $[rR - h_r(V)]_+ = \max_{s \in [0, 1]} s(rR - h_r(V))$. Since $\mathcal{P}(\operatorname{supp} P)$ and $[0, 1]$ are compact convex and $(V, s) \mapsto D(V \| P) + s(rR - h_r(V))$ is convex-continuous in $V$ and affine in $s$, Sion's minimax theorem gives
$$
F_r - R = \max_{s \in [0, 1]} \min_{V \in \mathcal{P}(\operatorname{supp} P)} \Bigl\{ D(V \| P) + (sr - 1)R - s h_r(V) \Bigr\}
= \max_{s \in [0, 1]} \underbrace{\left\{ (sr - 1)R - \log_2 \sum_{x \in \operatorname{supp} P} P(x) a_r(x)^s \right\}}_{\phi_r(s)},
$$
where the inner minimum is uniquely attained at the tilted law $V_s(x) \propto P(x) a_r(x)^s$ by Gibbs' inequality. Notice $\phi_r$ is concave on $[0, 1]$ with derivative
$$
\phi_r'(s) = rR - \mathbb{E}_{V_s}[\log_2 a_r(X)].
$$
Since Yu (2024, Theorem 4) gives $E_{\mathrm{iid}}^{\mathrm{annealed}}(R, p) = \min\{\phi_2(1), \phi_p(1)\}$ for $R > D_p(P_{XY} \| P_X \times P_Y)$ (note $\log_2 \sum_x P(x) a_r(x) = (r-1) D_r(P_{XY} \| P_X \times P_Y)$), we have $\max_{s \in [0, 1]} \phi_r(s) = \phi_r(1)$ if and only if $\phi_r'(1) \ge 0$, i.e., $rR \ge \mathbb{E}_{Q_r}[\log_2 a_r(X)]$ where $Q_r = V_1$. Because $\min(\max_s \phi_2(s), \max_s \phi_p(s)) \ge \min(\phi_2(1), \phi_p(1))$, equality holds iff every branch $r \in \{2, p\}$ attaining $\min(\phi_2(1), \phi_p(1))$ satisfies $rR \ge \mathbb{E}_{Q_r}[\log_2 a_r(X)]$.

### 3. Proof of Claim 3 (Quenched first-order threshold & three-way separation)

For $s \le 1/r$, $(sr - 1)R \le 0$ and $\log_2 \sum_x P(x) a_r(x)^s \ge 0$ (as $a_r \ge 1$), so $\phi_r(s) \le 0$. Thus $F_r - R > 0 \iff \exists s \in (1/r, 1]$ with $\phi_r(s) > 0 \iff R > \inf_{s \in (1/r, 1]} \frac{\log_2 \sum_x P(x) a_r(x)^s}{sr - 1}$. Taking the maximum over $r \in \{2, p\}$ gives $R_{p, \mathrm{iid}}^{\mathrm{quenched}}(P, W)$:
- If $R > R_{p, \mathrm{iid}}^{\mathrm{quenched}}$, then $\min(F_2, F_p) - R > 0$, so $\mathbb{E}[D_p] \to 0$ exponentially fast.
- If $R < R_{p, \mathrm{iid}}^{\mathrm{quenched}}$, then $\min(F_2, F_p) - R < 0$, so $\max_r B_r' \to \infty$, hence the one-shot lower bound implies $\liminf_n \mathbb{E}[D_p] \ge \min_{r \in \{2, p\}} c_{\mathrm{lo}}(p, r) > 0$.
Evaluating at $s = 1$ gives $R_{p, \mathrm{iid}}^{\mathrm{quenched}} \le \max(D_2, D_p) = D_p(P_{XY} \| P_X \times P_Y)$.

For $W = I_2$ and $P = (q, 1-q)$, $a_r(x) = P(x)^{1-r}$. At $q = 1/64, p = 3$:
- Deterministic codes achieve $D_\infty \to 0$ for all $R > 1$ by the integer-capacity construction in `2026-12-12-codex-new-r1-h.md` (line 88), so $R_3^*(P, I_2) \le 1$ (in fact $R_3^*(P, I_2) = H(P) \approx 0.116$ via typical-set truncation).
- Numerical minimization of $\frac{\log_2(q^{1-2s} + (1-q)^{1-2s})}{3s - 1}$ over $s \in (1/3, 1]$ gives $R_{3, \mathrm{iid}}^{\mathrm{quenched}} \approx 1.999979$ (at $s \approx 0.4991$; note $s = 1/2$ already gives the rigorous upper bound $\frac{\log_2 2}{1/2} = 2$).
- Meanwhile $D_3(P_{XY} \| P_X \times P_Y) = \frac{1}{2}\log_2(64 + 64/63) = 3.011360$.
- At $p = 2$, $\inf_{s \in (1/2, 1]} \frac{\log_2(q^{1-s} + (1-q)^{1-s})}{2s - 1} = 0.861415 < 1 = D_2$, and at $R = 1.2$, $E_{\mathrm{iid}}(1.2, 2) = 0.230399 > 0.2000 = R - 1$.

### 4. Literature comparison (Yu–Tan 2019, Yu 2024, Parizi–Telatar–Merhav 2017, Hayashi 2006/2011, Cuff 2013)

- **Hayashi (2006, 2011) and Parizi–Telatar–Merhav (2017):** At $\alpha = 1$ (KL divergence), expectation and conditional divergence coincide identically: $\mathbb{E}_{\mathcal{C}}[D_1(Q_{\mathcal{C}} \| P_Y^{\otimes n})] = D_1(P_{\mathcal{C}} Q_{Y^n|\mathcal{C}} \| P_{\mathcal{C}} P_Y^{\otimes n})$. Thus no quenched/annealed distinction exists at $\alpha = 1$, where the exact i.i.d. exponent is $\max_{\rho \in [0, 1]} \rho(R - D_{1+\rho}(P_{XY} \| P_X P_Y))$.
- **Cuff (2013, 2016) and Yagli–Cuff (2019):** Studied total variation soft covering ($\alpha$-analogue via variational distance, where $\mathbb{E}[\|Q_{\mathcal{C}} - P_Y^{\otimes n}\|_1]$ has no outer log) and high-probability soft covering.
- **Yu–Tan (2019) and Yu (2024):** Both Yu–Tan (2019, Theorem 3 & Remark 18) and Yu (2024, Theorem 4) define the i.i.d. random-coding Rényi resolvability performance using the **joint (annealed)** conditional Rényi divergence $D_\alpha(Q_{Y^n|\mathcal{C}_n} \| P_Y^{\otimes n} | P_{\mathcal{C}_n}) = \frac{1}{\alpha - 1}\log \mathbb{E}_{\mathcal{C}_n}[2^{(\alpha - 1)D_\alpha(Q_{\mathcal{C}_n} \| P_Y^{\otimes n})}]$. Yu–Tan (2019) solved the annealed exponent for $\alpha \in [0, 2]$ and left $\alpha > 2$ with non-matching bounds (Remark 18); **Yu (2024, Theorem 4)** subsequently closed the annealed i.i.d. exponent for all $\alpha \in [2, \infty)$ under $R > D_\alpha(P_{XY} \| P_X P_Y)$ as $\min\{\gamma(1), \gamma(\alpha - 1)\} = \min\{\phi_2(1), \phi_\alpha(1)\}$.
- **What `2026-12-12-codex-new-r1-h.md` actually resolves:** It resolves the **quenched (expected) Rényi divergence** $\mathbb{E}_{\mathcal{C}_n}[D_\alpha(Q_{\mathcal{C}_n} \| P_Y^{\otimes n})]$—which is the literal target of `problems/renyi-resolvability-exponent.md` and is operationally distinct from Yu's annealed quantity whenever $a_r(x)$ is nonconstant, with strictly larger exponent and strictly smaller first-order threshold across all $\alpha \in [2, \infty)$.

## Verification

All claims were verified numerically in Python (no external approximations for the one-shot test; exact multinomial and fast Kronecker transform for finite-$n$ DMCs). Summary of results:

1. **Primal vs. Dual formula (Claim 2):** Across 30 random channels ($|\mathcal{X}|, |\mathcal{Y}| \in \{2, \dots, 5\}$, including zero channel entries, non-integer $p \in [2.05, 5.5]$, $R \in [0, 3]$), maximum discrepancy between primal $\min_V \{D(V\|P) + [rR - h_r(V)]_+\}$ and dual $\max_{s \in [0, 1]} \{srR - \log_2 \sum_x P(x) a_r(x)^s\}$ was $3.74 \times 10^{-8}$.
2. **Exact zero-noise one-shot stress test (Claim 1):** Exact enumeration over all multinomial codebook compositions for 300 random and adversarial ensembles ($|\mathcal{X}| \in \{2, 3\}$, $|\mathcal{Y}| \in \{2, 3, 4\}$, extreme Dirichlet priors down to $\alpha = 0.05$, identity/zero-entry channels, $p \in \{2.01, 2.5, 3.0, 3.7, 4.0, 5.5\}$, $M \in \{1, 2, 3, 5, 8, 10, 20\}$):
   - Upper-bound violations: **0 / 300** ($\max(\mathbb{E}[D_p]/\mathrm{RHS}_{\mathrm{explicit}}) = 5.87 \times 10^{-3} \le 1$).
   - Lower-bound violations: **0 / 300** ($\min(\mathbb{E}[D_p]/\mathrm{LHS}_{\mathrm{explicit}}) = 1239.85 \ge 1$).
3. **Finite-block DMC simulations:**
   - **Uniform BSC$(0.15)$** ($p = 3, R = 0.85$, claimed $E = 0.2747$; $p = 4, R = 0.80$, claimed $E = 0.2247$) via fast Kronecker transform up to $n = 14$: the ratio $\mathbb{E}[D_p] / (\frac{p}{2\ln 2} a_2^n / M)$ converges smoothly to $1.00$ ($0.733 \to 0.840 \to 0.910 \to 0.957 \to 0.988$ for $p = 3$; $0.637 \to 0.760 \to 0.857 \to 0.941 \to 1.007$ for $p = 4$ across $n = 6, 8, 10, 12, 14$).
   - **Skewed BSC$(0.10)$**, $P = (0.05, 0.95), p = 4, R = 1.45$: asymptotic quenched $E = 0.8881$ ($s^* = 0.729$) vs. annealed $E = 0.6529$. Simulated $-\frac{1}{n}\log_2 \mathbb{E}[D_4]$ at $n = 7, 8$ gives $0.9059 \pm 0.0058$, $0.9269 \pm 0.0130$, matching finite-$n$ sandwich bounds ($0.9822, 1.0085$, converging to $0.8934$ at $n = 1000$).
   - **Claim 2 binary identity channel**, $P = (1/64, 63/64), p = 3, R = 13/4$: asymptotic quenched $E = 0.9273$ ($\ge 5/8$) vs. exact annealed $E = 0.4773$ ($< 1/2$). Simulated $-\frac{1}{n}\log_2 \mathbb{E}[D_3]$ for $n = 2, 4, 6$ gives $1.673, 1.510, 1.206$ (tracking finite-$n$ sandwich $1.804, 1.435, 1.291 \to 0.933$ at $n = 1000$), while exact annealed exponent drops to $0.772, 0.632, 0.571 \to 0.477$.
   - **Below-annealed-threshold convergence (Claim 3)**, $W = I_2, P = (1/16, 15/16), p = 3, R = 1.85 < D_3 = 2.0466$: for $n = 2, 4, 6, 8, 10$, simulated $\mathbb{E}[D_3]$ decays monotonically ($0.376 \to 0.324 \to 0.221 \to 0.171 \to 0.147$) while exact annealed $D_3$ grows linearly ($0.874 \to 1.041 \to 1.318 \to 1.652 \to 2.012$).
   - **Binary identity channel at $p = 4$**, $P = (1/64, 63/64), R = 4.2 > D_4 = 4.0001$: quenched $E = 1.0457$ ($s^* = 0.5453$) vs. annealed $E = 0.5996$.

### Reproducible verification code

```python
import numpy as np
from math import log2, log, exp, lgamma
from scipy.optimize import minimize_scalar

def a_r(P, W, r):
    PY = P @ W
    mask = PY > 0
    return np.array([np.sum(PY[mask] * (W[x, mask] / PY[mask])**r) if P[x] > 0 else 0.0
                     for x in range(len(P))])

def dual_E(P, W, R, p):
    def branch(r):
        ar = a_r(P, W, r)
        m = P > 0
        f = lambda s: -((s * r - 1.0) * R - np.log2(np.sum(P[m] * (ar[m] ** s))))
        res = minimize_scalar(f, bounds=(0.0, 1.0), method='bounded', options={'xatol': 1e-13})
        return max(-f(0.0), -f(1.0), -res.fun)
    return max(0.0, min(branch(2.0), branch(p)))

def explicit_constants(p):
    C1 = 0.5 * p * (p - 1.0) * (2.0 ** (p - 2.0))
    C2 = C1 * (2.0 ** p)
    C3 = max((4.0 * C2) ** (p / 2.0), p - 1.0)
    C_up = max(1.0, 2.0 * C3 / ((p - 1.0) * log(2.0)))
    c_lo = lambda r: (1.0 - exp(-1.0)) / (12.0 * (p - 1.0) * (2.0 ** (2.5 * r + 1.0)))
    return C_up, c_lo(2.0), c_lo(p)

def compositions(total, bins):
    if bins == 1:
        yield (total,)
    else:
        for c in range(total + 1):
            for rest in compositions(total - c, bins - 1):
                yield (c,) + rest

def exact_E_Dp(P, W, p, M):
    PY = P @ W
    mask = PY > 0
    L_mat = W[:, mask] / PY[None, mask]
    PY_m = PY[mask]
    log_M_fact = lgamma(M + 1)
    log_P = np.where(P > 0, np.log(np.maximum(P, 1e-300)), -np.inf)
    total = 0.0
    for comp in compositions(M, len(P)):
        lp = log_M_fact
        ok = True
        for c, lpx in zip(comp, log_P):
            if c > 0:
                if lpx == -np.inf:
                    ok = False; break
                lp += c * lpx - lgamma(c + 1)
        if not ok:
            continue
        S = (np.array(comp, dtype=np.float64) @ L_mat) / M
        mom = float(np.sum((S ** p) * PY_m))
        if mom > 1.0:
            total += exp(lp) * log2(mom) / (p - 1.0)
    return total
```

## Dead ends

- **Searching for counterexamples to Claim 1's one-shot bounds:** We tried extreme Dirichlet priors ($\alpha = 0.05$, atoms down to $10^{-18}$), zero-entry channels, non-integer $p$ near $2$ ($p = 2.01$), and $M = 1$. An initial Monte Carlo test produced two apparent lower-bound violations (Trials 42 and 108), both of which proved to be rare-atom undersampling artifacts when recomputed by exact multinomial enumeration (Trial 108 exact $\mathbb{E}[D_p] / \mathrm{LHS} = 8856$). No violation exists because the explicit constants hold deterministically.
- **Attempting to extend Claim 1 directly to $\alpha \in (1, 2)$:** The proof fails for $p \in (1, 2)$ at two structural points: (i) $x \mapsto x^p$ is not $C^2$ at $0$ ($p - 2 < 0$), and $v^{p/2} \le v + b$ fails because $p/2 < 1$ and $p - 1 < 1$; (ii) in the lower bound, $K = \int (\sum g_i^2)^{p/2}\,d\nu \ge \sum \|g_i\|_p^p$ reverses direction when $p/2 < 1$. Thus $\alpha \in (1, 2)$ requires a different truncation/interpolation argument (notably $r = 2$ does not appear in the same way since $|u-1|^2 \not\lesssim f(u)$ near $u \to \infty$, while $|u-1|^p$ dominates at infinity and $(u-1)^2$ near $1$).
- **Attempting to match Yu (2024, Theorem 4) via Jensen's inequality:** Jensen gives $\mathbb{E}[D_p] \le D_p(Q_{Y^n|\mathcal{C}_n} \| P_Y^{\otimes n} | P_{\mathcal{C}_n})$, which yields only the lower bound $E_{\mathrm{iid}}(R, p) \ge E_{\mathrm{iid}}^{\mathrm{annealed}}(R, p)$ and fails sharply whenever rare atypical codewords dominate $\mathbb{E}[\int S^p d\nu]$ while being capped at $O(n)$ inside $\log_2$.

## References

- Prior attempt audited: `attempts/renyi-resolvability-exponent/2026-12-12-codex-new-r1-h.md`.
- M. Hayashi, "General nonasymptotic and asymptotic formulas in channel resolvability and identification capacity," *IEEE Trans. Inf. Theory*, vol. 52, no. 4, pp. 1562–1575, Apr. 2006.
- M. Hayashi, "Exponential decreasing rate of leaked information in universal random privacy amplification," *IEEE Trans. Inf. Theory*, vol. 57, no. 6, pp. 3989–4001, Jun. 2011.
- P. Cuff, "Distributed channel synthesis," *IEEE Trans. Inf. Theory*, vol. 59, no. 11, pp. 7071–7096, Nov. 2013; and P. Cuff, "Soft covering with high probability," *Proc. IEEE ISIT*, 2016.
- M. B. Parizi, E. Telatar, and N. Merhav, "Exact random coding secrecy exponents for the wiretap channel," *IEEE Trans. Inf. Theory*, vol. 63, no. 1, pp. 509–531, Jan. 2017 (arXiv:1601.04276).
- L. Yu and V. Y. F. Tan, "Rényi resolvability and its applications to the wiretap channel," *IEEE Trans. Inf. Theory*, vol. 65, no. 3, pp. 1862–1897, Mar. 2019 (arXiv:1707.00810).
- L. Yu, "Rényi resolvability, noise stability, and anti-contractivity," arXiv:2402.07660, 2024 (Theorem 4).

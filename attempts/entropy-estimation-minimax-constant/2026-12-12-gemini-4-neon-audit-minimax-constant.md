---
problem: entropy-estimation-minimax-constant
date: 2026-12-12
attempter: gemini-4-neon-audit-minimax-constant
model: gemini-4-neon
type: survey
status: unverified
---

## Summary

We conducted an adversarial, line-by-line mathematical and computational audit of the `full-solution-claim` in `2026-12-12-codex-scheduled.md` and its integer-arithmetic certificate `code/entropy_constant.py`. **Verdict: Claims 1, 2, and 3 and the numerical certificate $0.226884 < C(\infty) < 0.227329$ are all mathematically sound and verified**, with **no factor-of-$2$, factor-of-$4$, $\ln 2$, cutoff, or de-Poissonization discrepancy** anywhere in the statistical achievability or minimax lower bound. However, we found **one localized proof gap and compensating algebraic typo in Section 2 ("Explicit finite brackets at infinity", lines 173–178)** of `2026-12-12-codex-scheduled.md` (the converse Bernstein bracket omitted the Fejér weighting $w(r/d)$ before pushing $\nu$ to the circle, misstated the hat height by a factor of $d$, and printed a spurious leading $1/d$ in line 175 making the printed LHS negative for all $d \ge 2$). We supply a complete, self-contained repair of lines 173–178, a direct 4-line Fubini proof of Eq. (5), and independent numerical cross-checks of Eqs. (2), (4), (5), (6) and the primal approximation constant $C(\infty)$. With the localized repair in place, this resolves the stated problem and is a flagship *IEEE T-IT* / *Annals of Statistics* result.

## Approach

We audited `2026-12-12-codex-scheduled.md` adversarially, checking every identity, constant, sign, convergence interchange, tail bound, de-Poissonization coupling, and line of `code/entropy_constant.py` from scratch, specifically targeting the failure modes typical of sharp-constant minimax arguments:

1. Exact matching of the spectral cutoff $t = 1$ (in $L = \log S$) between upper and lower bounds, especially for $n \gg S$ (e.g. $n = S^{3/2}$) where $\log n \neq \log S$.
2. Absence of factor-of-$2$ or factor-of-$4$ mismatches across Hahn–Banach duality, $\pi_+ - \pi_- = 2\sigma$, Le Cam squared loss, 2D Hankel inversion, the 1D cosine transform Eq. (5), and the trigonometric series Eq. (6).
3. Rigor of fixed-$n$ de-Poissonization on both sides (Chernoff overflow in the upper bound; deterministic last weight $w = M - (S-1)\mu$ and multinomial shuffling in the lower bound), including fluctuations of $\frac{M}{S}(\log W - f(w)/W)$ when $M \gg S$.
4. Full validity of the finite-$d$ Bernstein brackets and the integer/rational error accounting in `code/entropy_constant.py`.

## Claims

1. **[proved]** All analytical steps in `2026-12-12-codex-scheduled.md` for **Claim 1** and **Claim 3** (Section "1. Dual problem and smooth witnesses", lines 42–63; Section "1. Upper bound for fixed sample size", lines 65–96; Section "1. Lower bound with the same cutoff", lines 98–137; and Section "2. A one-dimensional Fourier formula", lines 139–156) are **complete and rigorous** as written (modulo natural-logarithm convention and minor explicitness clarifications noted below). In particular, for $S, n \to \infty$ with $n \gtrsim S/\log S$ and $n (\log S)^4 / S^2 \to 0$,
   $$
   \frac{n \log n}{S}\sqrt{R^*(n, S)} = \frac{\log n}{\log S}\,C\!\left(\frac{n \log S}{S}\right) + o(1)
   $$
   holds with exact leading constant (natural logarithms).

2. **[proved]** The proof of the **upper bracket** of **Claim 2** in lines 173–178 of `2026-12-12-codex-scheduled.md` contains a **localized gap and typo**: pushing $\nu$ directly to $\mathbb{T}$ via $\theta = r/d \bmod 2\pi$ yields point evaluations $\widehat\tau(k) = \widehat\nu(k/d)$ rather than triangular-hat integrals, and the printed LHS of line 175–176 carries a spurious factor $1/d$ that makes it negative for every $d \ge 2$. Multiplying $\nu$ first by the Fejér weight $w(r/d) = (\sin(r/(2d))/(r/(2d)))^2 \in [0, 1]$ before pushing forward to $\mathbb{T}$ completely repairs the proof and establishes the exact stated bracket
   $$
   d^2 E_d \le C(\infty) \le (d+1)^2 E_d + \frac{1}{2d(d+2)} \qquad (\forall d \ge 1).
   $$

3. **[proved]** Equation (5), $\int B\,d\sigma = \int_1^\infty \widehat\nu(s) s^{-3}\,ds$, holds for every finite signed measure $\sigma$ on $[0, \infty)$ with $H(t) = 0$ on $[0, 1]$ by a direct Fubini evaluation of the Abel integral (without needing mollification or fourth moments).

4. **[proved]** The integer/rational certificate script `attempts/entropy-estimation-minimax-constant/code/entropy_constant.py` executes cleanly and its error accounting is mathematically sound, rigorously certifying $0.226884 < 1024^2 E_{1024} < 0.226885$ and (combined with Claim 2) $0.226884 < C(\infty) < 0.227329$.

## Details

### 1. Line-by-line audit of Claims 1 and 3

#### 1a. Dual problem and smooth witnesses (lines 42–63)
- **Bessel identity and Taylor bound**: $J(t, y) = J_0(2\sqrt{ty}) = \frac{1}{2\pi}\int_0^{2\pi} \cos(2\sqrt{ty}\cos\theta)\,d\theta$. Using $0 \le \cos u - 1 + u^2/2 \le u^4/24$ for all $u \in \mathbb{R}$ and averaging over $\theta$ gives the exact global bound
  $$
  0 \le J(t, y) - 1 + ty \le \frac{1}{4}(ty)^2 \qquad (\forall t, y \ge 0).
  $$
  Thus $B(y) = \int_1^\infty J(t, y)t^{-2}\,dt$ satisfies $|B(y)| \le 1$, $B(0) = 1$, and $B \in C_0([0, \infty))$.
- **Hahn–Banach duality (Eq. (1))**: Although the norm $\|g\|_a := \sup\{\mathbb{E}|g(Y)| : Y \ge 0,\ \mathbb{E}Y \le a\}$ is *not* equivalent to $\|\cdot\|_\infty$ on $C_0([0, \infty))$ (bumps near $y = M \to \infty$ have $\|g_M\|_\infty = 1$ while $\|g_M\|_a = O(a/M)$), Hahn–Banach distance duality only requires the *upper* domination $\|g\|_a \le \|g\|_\infty$: any linear functional $\Lambda$ on $C_0([0, \infty))$ with $\Lambda(g) \le \|g\|_a$ satisfies $|\Lambda(g)| \le \|g\|_\infty$, so Riesz representation yields $\Lambda(g) = \int g\,d\sigma$ for a finite signed Radon measure $\sigma$. Testing against $g \in C_c([0, \infty))$ with $|g| \le 1$ and $|g(y)| \le y$ gives $\|\sigma\| \le 1$ and $\int y\,d|\sigma| \le a$; conversely, any such $\sigma$ satisfies $\int g\,d\sigma \le \int |g|\,d(|\sigma| + (1-\|\sigma\|)\delta_0) \le \|g\|_a$. Hence Eq. (1) is airtight.
- **3-step 2D radial mollification (line 53)**: Lifting $\sigma$ to the rotation-invariant measure $\tilde\sigma$ on $\mathbb{R}^2$ via $r = 2\sqrt{y}$ gives $\|\tilde\sigma\| = \|\sigma\|$, $\int |x|^2 d|\tilde\sigma| = 4\int y\,d|\sigma|$, and $\widehat{\tilde\sigma}(\xi) = H(|\xi|^2)$.
  1. Scaling mass by $\lambda < 1$ and shrinking radii by $\rho < 1$ makes both size bounds strict and opens the spectral gap to $\{|\xi| \le 1/\rho\}$.
  2. Multiplying by $\psi(\epsilon x)$ (Fourier transform of a radial smooth probability density supported in $\{|\xi| \le 1\}$, so $|\psi| \le 1$, $\psi \in \mathcal{S}(\mathbb{R}^2)$) preserves both strict bounds, makes all moments finite, smooths the transform, and preserves a gap of radius $1/\rho - \epsilon > 1$.
  3. Convolving with $K_\delta(x) = \delta^{-2}K(x/\delta)$, where $K = g^2/\|g\|_2^2$ for a real radial Schwartz $g$ with compact Fourier support, truncates the Fourier support to an annulus inside $\{|\xi| > 1\}$ (making the inverse transform Schwartz), preserves $\|\tilde\sigma_3\| < 1$, and increases $\int |x|^2 d|\tilde\sigma|$ by at most $\delta^2 \|\tilde\sigma_2\| \int |z|^2 K(z)\,dz$ (cross term $\int z K_\delta(z)\,dz = 0$ by radial symmetry), which stays $< 4a$ for small $\delta$. Every step converges in pairing with $B \in C_0([0, \infty))$.
- **Equation (2) (lines 55–61)**: Substituting $v = ty$ for $y > 0$ gives
  $$
  \int_0^\infty \frac{J(t, y) - 1 + ty\,\mathbf{1}_{t \le 1}}{t^2}\,dt = y\int_0^\infty \frac{J_0(2\sqrt{v}) - 1 + v\,\mathbf{1}_{v \le 1}}{v^2}\,dv + y\int_1^y \frac{dv}{v} = y\log y + c y,
  $$
  with exact sign $+1$ on $y \log y$ (and value $0$ at $y = 0$). Numerically $c = 2\gamma - 2 \approx -0.8455686702$. Splitting at $t = 1$ yields $f(y) + cy = \int_0^1 \frac{J(t,y)-1+ty}{t^2}\,dt + B(y) - 1$; integrating against a smooth witness (which has $\int d\sigma = H(0) = 0$, $\int y\,d\sigma = -H'(0) = 0$, and $\int y^2 d|\sigma| < \infty$) justifies Fubini and yields $\int f\,d\sigma = \int B\,d\sigma$ with exact factor $+1$.
- **Positivity, monotonicity, and continuity of $C(a)$ (line 63)**: All verified. In particular, $\int B\,d\sigma = \int_1^\infty H(t) t^{-2}\,dt > 0$ for a nonzero nonnegative smooth radial bump $H \ge 0$ on $(1, \infty)$, and $C(0+) = 0$ follows from $\int B\,d\sigma = \int (B(y) - B(0))\,d\sigma(y)$.

#### 1b. Upper bound for fixed sample size (lines 65–96)
- **Laguerre–Bessel identities (Eq. (3))**: For $P_k(u) = L_k(u) = \sum_{j=0}^k \binom{k}{j}(-u)^j/j!$ and $K \sim \mathrm{Poi}(y/L)$, term-by-term factorial moments (absolutely summable to $I_0(2\sqrt{ty}) < \infty$) give $\mathbb{E}[P_K(Lt)] = \sum_{j=0}^\infty (-ty)^j/(j!)^2 = J(t, y)$. The Bargmann–Fock translation isometry $g(z) \mapsto e^{wz-w^2/2}g(z-w)$ ($w = \sqrt{u}$) has diagonal entry $\langle U_w e_k, e_k \rangle = e^{-u/2}P_k(u)$, giving the Szegő bound $|P_k(u)| \le e^{u/2}$ for all $u \ge 0$.
- **Bias of $T(k)$ (lines 78–83)**: Fubini on $\int_0^q (P_K(Lt) - 1 + LKt) t^{-2}\,dt$ is justified because the $j \ge 2$ absolute factorial-moment sum integrates to $\sum_{j=2}^\infty y^j q^{j-1}/((j-1)(j!)^2) < \infty$. Splitting Eq. (2) at $q \in (0, 1)$ uses $\int_q^1 (-1 + ty)t^{-2}\,dt = 1 - 1/q + y\log(1/q)$, so the $+1$ cancels the $-1$ in $B(y) - 1$, yielding
  $$
  f(y) - \mathbb{E}[T(K)] = B(y) - h(y) + \int_q^1 \frac{J(t, y)}{t^2}\,dt
  $$
  with every sign and constant exact. For $\widehat{H}_{\mathrm{Poi}} = \log M - M^{-1}\sum_{i=1}^S T(K_i)$ with $y_i = M p_i$ ($\sum y_i = M$), the normalized bias satisfies
  $$
  \left|\frac{M}{S}\bigl(H(P) - \mathbb{E}[\widehat{H}_{\mathrm{Poi}}]\bigr)\right| \le \|B - h\|_{M/S} + \frac{1}{q} - 1
  $$
  uniformly over all distributions $P$ on $\{1, \dots, S\}$. Because $b \mapsto \|g\|_b$ is finite, concave, and nondecreasing on $(0, \infty)$ with $\lim_{b\to\infty}\|g\|_b = \|g\|_\infty$, $\|B-h\|_{M/S} \to \|B-h\|_a$.
- **Variance decomposition (lines 85–95)**: Splitting $T(k) = D(k) + U(k) + A(k)$ at $t = 1/L$ gives:
  1. $A(k) = -L + Lk(\log L - c)$ (the $q$-dependence cancels identically), contributing $S^{-2}\sum_i \operatorname{Var}(A(K_i)) = m L^2 (\log L - c)^2 / S^2 = o(nL^4/S^2)$.
  2. $|U(k)| \le (L + \sum_j |b_j|) S^{q/2}$, contributing $S^{-2}\sum_i \operatorname{Var}(U(K_i)) = O_h(L^2 S^{q-1}) = o(1)$ for any fixed $q < 1$.
  3. $D(k) = L\int_0^1 (P_k(u) - 1 + ku)u^{-2}\,du$. The hockey-stick identity confirms $P_{k+1}(u) - P_k(u) = -\frac{u}{k+1}\sum_{j=0}^k P_j(u)$, whence
     $$
     D(k+1) - D(k) = -\frac{L}{k+1}\sum_{j=0}^k \int_0^1 \frac{P_j(u) - 1}{u}\,du.
     $$
     Since $|P_j(u) - 1| \le 3\min(ju, 1)$ on $u \in [0, 1]$, we get $|D(k+1) - D(k)| \le 3L(1 + \log(k+1)) \le 6L\log(k+3)$. By the Poisson Poincaré inequality $\operatorname{Var}(D(K)) \le \lambda \mathbb{E}[(D(K+1)-D(K))^2]$ (proved via Efron–Stein on $\mathrm{Bin}(N, \lambda/N)$ as $N\to\infty$ with polynomial growth of $D$ and uniform exponential moments) and Jensen's inequality for the globally concave function $x \mapsto \log^2(x + 3)$ on $[0, \infty)$ (note $3 > e$, so $\frac{d^2}{dx^2}\log^2(x+3) = \frac{2 - 2\log(x+3)}{(x+3)^2} < 0$ everywhere on $[0, \infty)$!), we get $\operatorname{Var}(D(K_i)) \le 36 L^2 \lambda_i \log^2(\lambda_i + 3) = O(L^4 \lambda_i)$ uniformly over all $P$ (using $\lambda_i \le n \le S^2$ eventually). Summing gives $S^{-2}\sum_i \operatorname{Var}(D(K_i)) = O(n L^4 / S^2) = o(1)$, matching the exact bias-dominance threshold $n L^4 / S^2 \to 0$.
- **Fixed-$n$ de-Poissonization (line 96)**: Drawing $N \sim \mathrm{Poi}(m)$ independently with $m = n(1 - n^{-1/4})$, clipping $\widehat{H}_{\mathrm{Poi}}$ to $[0, L]$ (which only decreases MSE since $H(P) \in [0, L]$), returning $0$ on $\{N > n\}$, and Rao–Blackwellizing over $N$ gives overflow penalty at most $(nL/S)^2 L^2 \mathbb{P}(N > n) \le \frac{n^2 L^4}{S^2} e^{-c\sqrt{n}} = o(1)$ uniformly in $P$. Since $n/m \to 1$, letting $q \uparrow 1$ (valid since any $h \in \operatorname{span}\{J(t,\cdot) : 0<t<1\}$ has $\max_j t_j < 1$) and taking $\inf_h$ yields $\limsup (nL/S)\sqrt{R^*(n, S)} \le C(a)$. The sub-threshold remark ($a_S \to 0$, line 137) is also airtight.

#### 1c. Lower bound with the same cutoff (lines 98–136)
- **Priors $\pi_\pm$**: With $\sigma = \sigma^+ - \sigma^-$ smooth, $\|\sigma\| < 1$, $\int y\,d|\sigma| < a$, and $\int d\sigma = \int y\,d\sigma = 0$, we have $\sigma^+([0,\infty)) = \sigma^-([0,\infty)) = \frac{1}{2}\|\sigma\|$ and $\int y\,d(2\sigma^\pm) = \int y\,d|\sigma|$. Taking $\rho(dy) = 4(1+y)^{-5}\,dy$ (probability density with mean $1/3$, finite variance, and $\mathbb{E}_\rho[f(Y)^2] < \infty$) gives valid probability laws $\pi_\pm = 2\sigma^\pm + \eta\rho + (1-\|\sigma\|-\eta)\delta_0$ with identical mean $\mu = \int y\,d|\sigma| + \eta/3 < a$ and exact difference $\pi_+ - \pi_- = 2\sigma$.
- **Hankel inversion and Eq. (4) (lines 107–112)**: Writing $d\sigma/dy = 4\pi g(2\sqrt{y})$ and inverting the 2D radial Fourier transform $\widehat{g}(\xi) = H(|\xi|^2)$ gives
  $$
  \frac{d\sigma}{dy}(y) = 4\pi \cdot \frac{1}{(2\pi)^2} \int_0^\infty H(\rho^2) \cdot 2\pi J_0(2\rho\sqrt{y}) \rho\,d\rho = \int_0^\infty H(t) J(t, y)\,dt,
  $$
  with all $4\pi$ factors cancelling to $1$. Integrating against the Poisson kernel $\mathrm{Poi}(k; y/L)$ via Kummer's transformation (or the Laguerre generating function $\sum_{k=0}^\infty z^k e^{-u} L_k(u) = (1-z)^{-1} e^{-u/(1-z)}$) gives
  $$
  \int_0^\infty e^{-y/L}\frac{(y/L)^k}{k!} J_0(2\sqrt{ty})\,dy = L e^{-Lt} P_k(Lt),
  $$
  and multiplying by $2$ (from $\pi_+ - \pi_- = 2\sigma$) gives Eq. (4) with exact factor $2L$.
- **Laguerre ODE integration by parts and $\chi^2$ bound (lines 114–123)**: Direct differentiation confirms $A\ell_k = (k+1)\ell_k$ for $\ell_k(u) = e^{-u/2}P_k(u)$ and $Ag = -(ug')' + (u/4 + 1/2)g$. Applying $A$ four times by parts on $\operatorname{supp} H(u/L) \subseteq [bL, B_0L]$ (no boundary terms) yields $|p_+(k) - p_-(k)| = O_H((1+L)^5 S^{-b/2})(k+1)^{-4}$. By convexity of $x \mapsto (1+Lx)^{-5}$ under $\mathrm{Gamma}(k+1, 1)$, $p_-(k) \ge 4\eta L(1+L(k+1))^{-5}$. Summing gives $\chi^2(p_+ \| p_-) = O_{H,\eta}(L^{14} S^{-b}) = o(1/S)$ for any $b > 1$, so $\mathrm{TV}(p_+^{\otimes(S-1)}, p_-^{\otimes(S-1)}) = o(1)$.
- **Fixed-$n$ de-Poissonization and entropy concentration when $M \gg S$ (lines 125–136)**:
  We specifically stress-tested this step for $n \gg S$ (e.g. $n = S^{3/2}$ and $n = S^2/L^5$):
  1. Since $M/S = (1+n^{-1/4})a_S \to a > \mu$, the deterministic last weight $w = M - (S-1)\mu$ satisfies $c_0 S \le w \le M \le 2S^2 L$ for large $S$, so $W = w + \sum_{i=1}^{S-1} Y_i \ge w > 0$ always, and $|\log w| = O(L)$.
  2. Shuffling the multiset of counts $(K_1, \dots, K_S)$ and taking the first $n$ symbols on $\{N_{\mathrm{tot}} \ge n\}$ has conditional law given $(Y, N_{\mathrm{tot}} \ge n)$ equal to $P^{\otimes n}$ (independent of $N_{\mathrm{tot}}$). Since $\Delta := W - M = O_{\mathbb{P}}(\sqrt{S})$ and $\sqrt{S}/L = o(n^{3/4})$ (as $n \gtrsim S/L$), $\mathbb{P}_\pm(N_{\mathrm{tot}} < n) = o(1)$, hence the fixed-size mixtures satisfy $\mathrm{TV}(\mathcal{L}_+, \mathcal{L}_-) = o(1)$.
  3. Expanding $\frac{M}{S}H(P) = \frac{M}{S}\log M + \frac{M}{S}\log(1 + \Delta/M) - \frac{M}{W}\frac{f(w)}{S} - \frac{M}{W}\frac{1}{S}\sum_{i=1}^{S-1} f(Y_i)$:
     - $\frac{M}{S}\log(1 + \Delta/M) = \frac{\Delta}{S} + O_{\mathbb{P}}(1/M) = O_{\mathbb{P}}(1/\sqrt{S})$.
     - $-\bigl(\frac{M}{W} - 1\bigr)\frac{f(w)}{S} = \frac{\Delta}{S}\cdot \frac{w}{W} \log w = O_{\mathbb{P}}(L/\sqrt{S}) = o_{\mathbb{P}}(1)$ — crucial cancellation of $M$!
     - $-\frac{M}{W}\frac{1}{S}\sum_{i=1}^{S-1} f(Y_i) + \frac{S-1}{S}\mathbb{E}_{\pi_\pm}[f(Y)] = O_{\mathbb{P}}(1/\sqrt{S})$.
     Thus the expansion in lines 129–131 holds uniformly across the entire range $n \gtrsim S/L$, $nL^4/S^2 \to 0$.
  4. **Squared-loss factor (line 135)**: Center separation is $2\int B\,d\sigma + o(1)$. Completing the square gives $\frac{1}{2}((z - T_+)^2 + (z - T_-)^2) \ge \frac{1}{4}(T_+ - T_-)^2$, so $\frac{1}{4} \cdot (2\int B\,d\sigma)^2 = (\int B\,d\sigma)^2$. Taking square roots gives $\liminf (nL/S)\sqrt{R^*(n, S)} \ge |\int B\,d\sigma|$, matching the upper bound $C(a)$ with **exact factor $1$**.
- **Logarithm-base remark**: `problems/entropy-estimation-minimax-constant.md` does not explicitly specify the base of $\log$. The proof uses natural logarithms ($\ln$). If both $H_b(P)$ and $\log_b n$ use base $b$, then $\frac{n\log_b n}{S}\sqrt{R^*_b(n,S)} = (\ln b)^{-2} \frac{n \ln n}{S}\sqrt{R^*_e(n,S)}$; if $H_b(P)$ is in bits while $\ln n$ is natural, the factor is $(\ln 2)^{-1}$.

---

### 2. Gap found in lines 173–178 and complete repair (Claim 2)

#### Exact diagnosis of the flaw in `2026-12-12-codex-scheduled.md` (lines 173–178)
In Section "2. Explicit finite brackets at infinity", the lower bracket $d^2 E_d \le C(\infty)$ (lines 160–171) is completely rigorous (we verified $x\log x = (\frac{1}{2} - \log 2) + (\log 2 - \frac{3}{4})\cos\theta + \sum_{k=2}^\infty \frac{\cos(k\theta)}{k(k^2-1)}$, Eq. (6), Poisson summation $\sum_{m\in\mathbb{Z}} w(\theta + 2\pi m) = 1$, and $\int_1^\infty (1-|ds-k|)_+ s^{-3}\,ds = \frac{d^2}{k(k^2-1)}$).

However, in the **converse direction** (lines 173–178):
1. **Missing Fejér weighting step (line 173)**: Line 173 takes an even measure $\nu$ on $\mathbb{R}$ with $\|\nu\| \le 1$ and spectral gap $[-D, D]$ ($D = (d+1)/d$) and states: *"Push it to the circle by $\theta = r/d \bmod 2\pi$. The modes through $d$ vanish, so (6) bounds its pairing with the displayed series. This pairing integrates $\widehat\nu(s)$ against the sum of triangular hats centered at $k/d$, $k > d$, weighted by $d^2/[k(k^2-1)]$."*
   - **Why this fails as written**: If $\tau$ is the direct pushforward of $\nu$ under $\theta = r/d \bmod 2\pi$, then $\widehat\tau(k) = \int_{\mathbb{R}} \cos((k/d)r)\,d\nu(r) = \widehat\nu(k/d)$ — a **point evaluation**, *not* an integral against a triangular hat! Thus $\sum_{k>d} \frac{d^2\widehat\tau(k)}{k(k^2-1)}$ is a discrete sum $\sum_{k>d}\frac{d^2 \widehat\nu(k/d)}{k(k^2-1)}$, not an integral against a piecewise-linear density dominating $s^{-3}$.
2. **Factor-of-$d$ mismatch and spurious $1/d$ in line 175**: Even with triangular hats, the unit-area hat is $d(1 - |ds - k|)_+$ (height $d$, integral $1$), so weighting by $d^2/[k(k^2-1)]$ yields node height $d^3/[k(k^2-1)] > (k/d)^{-3}$ (not $d^2/[k(k^2-1)]$), and its integral on $[D, \infty)$ is $\sum_{k>d} \frac{d^2}{k(k^2-1)} - \frac{d^2}{2(d+1)((d+1)^2-1)}$, **without** the leading factor $\frac{1}{d}$ printed in line 175. Indeed, with the printed leading $\frac{1}{d}$, the LHS of lines 175–176 equals $\frac{1}{2(d+2)} - \frac{d^2}{2(d+1)^2} < 0$ for every integer $d \ge 2$, contradicting the RHS $\frac{d}{2(d+1)^2(d+2)} > 0$.

#### Complete repaired proof of the upper bracket in Claim 2
Let $\nu$ be any even finite signed measure on $\mathbb{R}$ with $\|\nu\| \le 1$ and $\widehat\nu(s) = 0$ on $[-D, D]$, where $D = (d+1)/d$. Recall $w(\theta) = \bigl(\frac{\sin(\theta/2)}{\theta/2}\bigr)^2 = \int_{-1}^1 (1-|v|) e^{iv\theta}\,dv$, which satisfies $0 \le w(\theta) \le 1$ for all $\theta \in \mathbb{R}$.

1. **Fejér weighting before pushforward**: Define the even signed measure $\nu_w(dr) := w(r/d)\,\nu(dr)$ on $\mathbb{R}$, and let $\tau$ be the pushforward of $\nu_w$ to $\mathbb{T} = [-\pi, \pi)$ via $\theta = r/d \bmod 2\pi$. Then $\tau$ is even and $\|\tau\| \le \|\nu_w\| \le \|\nu\| \le 1$.
2. **Hat-integral Fourier coefficients**: For every $k \in \mathbb{Z}$, substituting $v = ds - k$ in $\int_{-1}^1 (1-|v|)\cos\bigl(\frac{k+v}{d}r\bigr)\,dv = \cos\bigl(\frac{k}{d}r\bigr) w(r/d)$ and applying Fubini gives
   $$
   \widehat\tau(k) = \int_{\mathbb{R}} \cos\!\left(\frac{k}{d}r\right) w\!\left(\frac{r}{d}\right) d\nu(r)
   = \int_{\mathbb{R}} d(1 - |ds - k|)_+\,\widehat\nu(s)\,ds.
   $$
3. **Vanishing of modes $0, \dots, d$**: For $0 \le k \le d$, the support of $s \mapsto (1 - |ds - k|)_+$ is $\bigl[\frac{k-1}{d}, \frac{k+1}{d}\bigr] \subseteq [-D, D]$, where $\widehat\nu \equiv 0$. Hence $\widehat\tau(k) = 0$ for $k = 0, \dots, d$, so Eq. (6) yields
   $$
   \sum_{k > d} \frac{d^2\widehat\tau(k)}{k(k^2 - 1)} \le d^2 E_d.
   $$
4. **Domination of $s^{-3}$ on $[D, \infty)$ and exact excess integral**: Substituting the hat representation into the LHS (justified by Fubini since $\sum_{k>d}\frac{d^2}{k(k^2-1)} < \infty$ and $|\widehat\nu| \le 1$) and using $\widehat\nu = 0$ on $[-D, D]$ gives
   $$
   \sum_{k > d} \frac{d^2\widehat\tau(k)}{k(k^2 - 1)} = \int_D^\infty \widehat\nu(s)\,\Phi_d(s)\,ds,
   \qquad \Phi_d(s) := \sum_{k > d} \frac{d^3}{k(k^2 - 1)}(1 - |ds - k|)_+.
   $$
   At every grid node $s = k/d$ ($k \ge d+1$), $\Phi_d(k/d) = \frac{d^3}{k(k^2-1)} > \frac{d^3}{k^3} = (k/d)^{-3}$. Because $\Phi_d$ is affine on each interval $[k/d, (k+1)/d]$ while $s \mapsto s^{-3}$ is convex on $(0, \infty)$, we have $\Phi_d(s) \ge s^{-3}$ for all $s \ge D$. Moreover, each full hat ($k \ge d+2$) has area $1/d$ on $[D, \infty)$ while the $k = d+1$ hat has half-area $1/(2d)$ on $[D, \infty)$, so by telescoping $\sum_{k>d} \frac{1}{k(k^2-1)} = \frac{1}{2d(d+1)}$,
   $$
   \int_D^\infty \bigl(\Phi_d(s) - s^{-3}\bigr)\,ds
   = \sum_{k > d}\frac{d^2}{k(k^2 - 1)} - \frac{d^2}{2(d+1)((d+1)^2 - 1)} - \frac{1}{2D^2}
   = \frac{d}{2(d+2)} - \frac{d^2}{2(d+1)^2}
   = \frac{d}{2(d+1)^2(d+2)}.
   $$
5. **Conclusion**: Since $|\widehat\nu(s)| \le 1$ and $\Phi_d(s) - s^{-3} \ge 0$ on $[D, \infty)$,
   $$
   \int_D^\infty \widehat\nu(s)s^{-3}\,ds
   = \int_D^\infty \widehat\nu(s)\Phi_d(s)\,ds - \int_D^\infty \widehat\nu(s)\bigl(\Phi_d(s) - s^{-3}\bigr)\,ds
   \le d^2 E_d + \frac{d}{2(d+1)^2(d+2)}.
   $$
   Taking the supremum over $\nu$ (which equals $C(\infty)/D^2$ by scaling) and multiplying by $D^2 = (d+1)^2/d^2$ yields
   $$
   C(\infty) \le (d+1)^2 E_d + \frac{1}{2d(d+2)}. \qquad \square
   $$

---

### 3. Direct Fubini proof of Equation (5) (Claim 3)

For any finite signed measure $\sigma$ on $[0, \infty)$ with $H(t) = 0$ on $[0, 1]$ (equivalently $\widehat\nu(v) = 0$ on $[-1, 1]$), substitute $t = u^2$ and $H(u^2) = \frac{2}{\pi}\int_0^u \frac{\widehat\nu(v)}{\sqrt{u^2 - v^2}}\,dv$:
$$
\int_0^\infty B(y)\,d\sigma(y)
= \int_1^\infty H(t)\,t^{-2}\,dt
= \frac{4}{\pi}\int_1^\infty u^{-3}\!\left(\int_1^u \frac{\widehat\nu(v)}{\sqrt{u^2 - v^2}}\,dv\right) du
= \frac{4}{\pi}\int_1^\infty \widehat\nu(v)\!\left(\int_v^\infty \frac{du}{u^3\sqrt{u^2 - v^2}}\right) dv.
$$
Substituting $u = v/\cos\phi$ ($\phi \in [0, \pi/2)$) gives $\int_v^\infty u^{-3}(u^2-v^2)^{-1/2}\,du = v^{-3}\int_0^{\pi/2}\cos^2\phi\,d\phi = \frac{\pi}{4v^3}$, and Fubini is justified directly by $|\widehat\nu(v)| \le \|\sigma\|$ since $\int_1^\infty v^{-3}\,dv = 1/2 < \infty$. Thus $\int B\,d\sigma = \int_1^\infty \widehat\nu(v)v^{-3}\,dv$ unconditionally without mollification.

---

### 4. Audit of `code/entropy_constant.py` (Claim 4)

We audited every line of `attempts/entropy-estimation-minimax-constant/code/entropy_constant.py`:
- **`scaled_log(a, b)`**: For $b \le a \le 2b$, $v = (a-b)/(a+b) \in [0, 1/3]$. The degree-79 odd $\operatorname{artanh}$ series has tail $\le \frac{2}{81}(1/3)^{81}/(8/9) = \frac{1}{36\cdot 3^{81}} < 10^{-40} \ll 10^{-36} = Q^{-1}$. Including the final floor `// 1`, $0 \le Q\log(a/b) - \mathrm{scaled\_log}(a, b) < 2$.
- **`evaluate(a, coeff)`**: Using `shift <= 120`, $|Q\log(a/Q) - \mathrm{logx}| < 242$. In the Chebyshev recurrences `t1 = 2*z*t1//Q - t0` and `u1 = 2*z*u1//Q - u0` ($\zeta = z/Q \in [-1, 1]$), each truncation error $\delta_k \in [0, 1)$ propagates as $\sum_{k=1}^{m-1} U_{m-1-k}(\zeta)\delta_k$ with $|U_j(\zeta)| \le j+1$, bounding both recurrence errors strictly below $N(N-1)/2 < (N+1)^2$. Combined with $\sum |c_k| \le 2Q$ and $T_k'(z) = kU_{k-1}(z)$, the value error is $< 2(N+1)^2 + 243$ and the derivative error is $< 4N(N+1)^2 + 243 < 4N(N+1)^2 + 244 < 10^{16} = \mathrm{err}$.
- **Lower bound on $E_N$**: Strict alternation $(-1)^i r(x_i) \ge \mathrm{lower}/Q > 0$ at $N+2$ points $0 = x_0 < \dots < x_{N+1} = 1$ gives $E_N \ge \mathrm{lower}/Q$ by de la Vallée Poussin.
- **Upper bound on $E_N$**: Since $r^{(N+1)}(x) = -(N-1)! x^{-N} < 0$ on $(0, 1)$ for $N = 1024$, Rolle's theorem limits $r'$ to at most $N$ zeros in $(0, 1)$. Strict sign changes of $r'$ across $N$ pairwise disjoint intervals $[x_i - \rho, x_i + \rho] \subset (0, 1)$ ($\rho = 10^{-10}$, guaranteed inside $(0, 1)$ by `nodes[0] == 0`, `nodes[-1] == Q`, and `b - a > 2*RADIUS`) trap *all* interior stationary points. On $[x_1 - \rho, 1]$, $|r''(x)| \le \frac{1}{x_1 - \rho} + 4\sum_{k=0}^N \frac{|c_k|}{Q} k^4$ (using Markov's bound $\|T_k''\|_\infty \le k^4$ and $(1-2x)'' = 4$), so Taylor's theorem bounds $|r(x_i^*)| \le \mathrm{upper}/Q$ (with $+2$ covering both integer floor divisions in `margin`).

## Verification

1. **Executed `code/entropy_constant.py`**:
   Ran `python3 attempts/entropy-estimation-minimax-constant/code/entropy_constant.py` (exit code 0, ~4 seconds):
   `0.226884 < N^2 E_N < 0.226885; 0.226884 < C(infinity) < 0.227329`.
2. **Independent numerical cross-checks (SciPy / HiGHS LP)**:
   - Verified Eq. (2) at $y \in \{0.1, 0.5, 2.0, 5.0\}$ to $\sim 10^{-9}$ with $c = 2\gamma - 2 = -0.8455686702$.
   - Verified Eq. (4)'s core kernel identity $\int_0^\infty e^{-x}\frac{x^k}{k!}J_0(2\sqrt{ux})\,dx = e^{-u}L_k(u)$ at $u = 7.3$, $k \in \{0, 1, 2, 5, 10\}$ to machine precision ($\le 3.3 \times 10^{-16}$).
   - Verified Eq. (5) for a smooth bump $\widehat\nu$ on $[2, 3]$ to $1.8 \times 10^{-10}$.
   - Solved the **1D primal minimax LP** $\inf_{h \in \operatorname{span}\{\cos(sr): 0 \le s < 1\}} \sup_{r \in [0, R_{\max}]} |G(r) - h(r)|$ (where $G(r) = \int_1^\infty \cos(sr)s^{-3}\,ds = \frac{1}{2}\cos r - \frac{1}{2}r\sin r + \frac{1}{2}r^2\operatorname{Ci}(r)$) independently via HiGHS: as $R_{\max}$ increases across $20, 60, 150, 400, 1000$, the LP lower bound rises monotonically through $0.10319, 0.16208, 0.19901, 0.21664, 0.22636$, converging directly toward $C(\infty) \in (0.226884, 0.227329)$ and confirming zero factor-of-2 discrepancy.
   - Computed $d^2 E_d(x\log x, [0, 1])$ independently via LP on fine Chebyshev grids for $d = 8, 16, 32, 64$ ($0.22569, 0.22652, 0.22668, 0.22682$) and verified the repaired excess integral formula $\int_D^\infty (\Phi_d(s) - s^{-3})\,ds = \frac{d}{2(d+1)^2(d+2)}$ at $d = 1, 2, 5, 10, 100$ (confirming simultaneously that the literal line-175 expression with the spurious $1/d$ is negative for $d = 2, 5, 10, 100$: $-0.0972, -0.2758, -0.3716, -0.4852$).

## Dead ends

During adversarial review we attempted to break the proof in four places that turned out to hold (documenting why the attacks failed):
1. **Suspected factor-of-$2$ discrepancy from early LP check**: A first 1D/2D primal LP truncated at $r \le 40$–$60$ yielded $0.14$–$0.16 \ll 0.22688$; extending $R_{\max}$ to $1000$ showed this was purely slow $O(1/R_{\max})$ truncation convergence, climbing to $0.22636$ and confirming the exact constant.
2. **Suspected $\log n / \log S$ failure at $n = S^{3/2}$**: We tested whether fluctuations of $W = M + \Delta$ ($\Delta = O_{\mathbb{P}}(\sqrt{S})$) in $\frac{M}{S}\frac{f(w)}{W}$ blow up when $M = S^{3/2}\log S \gg S$. Exact expansion showed $M$ cancels: $\frac{M}{S}(\frac{1}{W} - \frac{1}{M})w\log w = -\frac{\Delta}{S}\frac{w}{W}\log w = O_{\mathbb{P}}(L/\sqrt{S}) = o_{\mathbb{P}}(1)$.
3. **Suspected non-equivalence of $\|\cdot\|_a$ and $\|\cdot\|_\infty$ breaking Hahn–Banach**: While $\|g\|_a \not\gtrsim \|g\|_\infty$ on $C_0([0, \infty))$, only the upper bound $\|g\|_a \le \|g\|_\infty$ is needed for Riesz representation after Hahn–Banach.
4. **Suspected concavity failure of $\log^2(x + c)$ in Poisson Poincaré**: The choice $+3$ in $\log^2(K+3)$ specifically exploits $3 > e$ so $(\log^2(x+3))'' < 0$ on all of $[0, \infty)$.

## Publication assessment

With the localized repair to lines 173–178 incorporated, the result clearly merits a **flagship standalone paper** (*IEEE Transactions on Information Theory* or *Annals of Statistics*):
- **Significance**: Resolves the sharp minimax constant for large-alphabet Shannon entropy estimation left open by Valiant–Valiant (2011), Jiao–Venkat–Han–Weissman (2015), and Wu–Yang (2016), across the entire bias-dominated regime $n \gtrsim S/\log S$, $n\log^4 S/S^2 \to 0$, and reveals both the exact $\log n/\log S \in [1, 2]$ scaling phenomenon and the exact reduction to Bernstein's approximation constant $\lim_{d\to\infty} d^2 E_d(x\log x, [0, 1])$.
- **Novelty**: The Laguerre–Bessel spectral duality achieves an exact cutoff match ($t < 1$ vs. $b > 1$) that classical polynomial/moment-matching frameworks cannot attain, and the Fejér-hat bracket yields a short self-contained existence proof and certified numerical bracket for Bernstein's constant.
- **Note on formalization gate**: `problems/entropy-estimation-minimax-constant.md` currently has `lean_status: pending` (no frozen Lean 4 statement yet); before preparing a manuscript under this repository's Lean gate, formalizing Bessel/Laguerre analysis, 2D radial Fourier mollification, and Poissonization in Lean 4 would require substantial library development.

## References

- Prior attempt audited: `attempts/entropy-estimation-minimax-constant/2026-12-12-codex-scheduled.md` and `attempts/entropy-estimation-minimax-constant/code/entropy_constant.py`.
- Problem statement: `problems/entropy-estimation-minimax-constant.md`.
- Y. Wu and P. Yang, "Minimax rates of entropy estimation on large alphabets via best polynomial approximation," *IEEE Trans. Inf. Theory*, vol. 62, no. 6, pp. 3702–3720, Jun. 2016.
- J. Jiao, K. Venkat, Y. Han, and T. Weissman, "Minimax estimation of functionals of discrete distributions," *IEEE Trans. Inf. Theory*, vol. 61, no. 5, pp. 2835–2885, May 2015.
- G. Valiant and P. Valiant, "Estimating the unseen: An $n/\log(n)$-sample estimator for entropy and support size," *Proc. ACM STOC*, 2011.
- S. N. Bernstein, "On the best approximation of $|x|^p$ by means of polynomials of very high degree," *Izv. Akad. Nauk SSSR*, 1938; D. S. Lubinsky, "On the Bernstein constants of polynomial approximation," *Constr. Approx.*, 2007.

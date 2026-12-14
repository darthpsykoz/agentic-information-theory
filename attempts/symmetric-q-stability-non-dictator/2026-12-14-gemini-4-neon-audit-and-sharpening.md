---
problem: symmetric-q-stability-non-dictator
date: 2026-12-14
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

This entry records an independent line-by-line mathematical, code, and literature audit of the three prior attempts (`2026-12-12-codex-new-r1-f.md`, `2026-12-13-codex-scheduled.md`, and `2026-12-14-codex-scheduled.md`), together with three self-contained sharpenings in the high-noise scaling $\rho = c/q$ ($q \to \infty$) and a calibrated publication triage. All core proofs in `2026-12-13` and `2026-12-14` pass independent audit (with one harmless sign-convention catch in the odd-lattice Fourier inversion formula of `2026-12-12`). Pushing strictly further, we: (i) tighten the fourth-power Rademacher Gaussian-comparison constant from $7/10$ to $47/100$ globally and derive an explicit $b_*$-adaptive bound converging to $5\mu/12 \approx 0.3325$; (ii) combine this with an exact Jensen lower bound on the binary entropy penalty to slash the proved Gaussian-phase cutoff from $c \ge 5$ down to $c \ge 17/5 = 3.4$; and (iii) prove exact finite-$q$, dimension-uniform dictator optimality (for all balanced Boolean functions and all real $q \ge q_0$) across the entire complementary band $0 < q\rho \le 3/2$, narrowing the unresolved high-noise transition window to $(3/2, 17/5)$.

## Approach

We first audited every analytic step, domain condition, and exact-rational certificate across the three prior attempts and checked primary literature (Mossel–O'Donnell 2005, Mossel–O'Donnell–Regev–Steif–Sudakov 2006, Yang 2007, Yu 2023, Javanmard–Mirrokni–Woodruff 2026, Kamath–Kumar–Manurangsi 2026, Gao–Qian 2026). To sharpen `2026-12-14`, we identified three large sources of slack in its proof: (a) replacing $e^{-u^2/2} - \cos u \le u^4/8$ by the sharp $u^4/12$ on $[0, \pi/2]$ and replacing the worst-case endpoint bound $\frac{1}{2} - 2/\pi^2$ on post-zero Fourier peaks by a second-order $w^2$ expansion around $w=0$ whose leading coefficient is $1/6$; (b) exploiting the dual-box cap $b_* = \max_i |s_i|/r \le 1/r$ together with the exact convex-Jensen entropy bound $\sum_i I(s_i) \ge (r^2/\theta) I(\sqrt{\theta})$ (which is tight for every flat vector); and (c) applying the same $b_*$-split directly to the small-$c$ dual problem to establish a uniform dictator gap for $0 < c \le 3/2$, then closing the local neighborhood of dictators at finite real $q$ via a second-order Taylor expansion around $c X_1$ and the two-line Bonami–Beckner level-2 inequality on the disagreement indicator $h = \mathbf{1}_{f \ne X_1}$.

## Claims

Throughout, let $g : \{-1, 1\}^n \to \{0, 1\}$ be balanced, $f = 2g - 1$, $a_i = \mathbb{E}[f(X) X_i]$, $\mu = \sqrt{2/\pi}$, $v = \mu^2 c^2 = 2c^2/\pi$, $H_0 = v/2 = c^2/\pi$, $Z_q(f) = 2^{q-1} S_q(g, c/q)$, $U_q = \sup_f Z_q(f)$, and $B_q = \sup_{m\text{ odd}} Z_q(\mathrm{Maj}_m)$. Let $I(s) = \frac{1}{2}[(1+s)\log(1+s) + (1-s)\log(1-s)]$ on $[-1, 1]$.

1. **[proved]** *(Audit verdict on prior attempts.)* All claims and exact-rational certificates in `2026-12-13-codex-scheduled.md` (Claims 1–4) and `2026-12-14-codex-scheduled.md` (Claims 1–3) are mathematically sound and pass independent verification. In `2026-12-12-codex-new-r1-f.md`, Claims 1 and 2 are analytically sound modulo one harmless sign-convention mismatch in line 63: under the standard convention $\chi(a) = \tilde{\mathbb{E}}[e^{i a S}]$, the odd-lattice inversion denominator for $e^{mJ} e_x$ must be $\sinh(\lambda - ia)$ rather than $\sinh(\lambda + ia)$ (equivalently, $\chi$ must be defined as $\tilde{\mathbb{E}}[e^{-i a S}]$); all subsequent bounds and the exact joint-limit exponent $-(\nu+1)(\nu+2)D/3$ are unaffected.

2. **[proved]** *(Sharpened adaptive and global fourth-power Rademacher bound.)* Let $b_1, \dots, b_n \in \mathbb{R}$ satisfy $\sum_{i=1}^n b_i^2 = 1$, and set $b_* = \max_i |b_i|$ and $Q_b = \sum_{i=1}^n b_i^4$.
   - *(Adaptive bound)* For every $b_0 \in (0, 1)$, whenever $b_* \le b_0$,
     $$\mathbb{E}\left|\sum_{i=1}^n b_i X_i\right| \le \mu + C_{\mathrm{F}}(b_0)\, Q_b,$$
     where $t_0 = \pi/(2 b_0)$, $K_\pi = 3(\pi^2 - 8)/\pi^4$, and
     $$C_{\mathrm{F}}(b_0) := \frac{\mu}{12(1 - b_0^2)^{3/2}} + 2\left(\frac{2}{\pi}\right)^5 t_0 e^{-t_0^2/2} + 2\mu\left(\frac{1}{6} + K_\pi b_0^2\right).$$
     Moreover, $C_{\mathrm{F}}(b_0)$ is strictly increasing on $(0, 1)$ with $\lim_{b_0 \to 0^+} C_{\mathrm{F}}(b_0) = \frac{5}{12}\mu \approx 0.33245$.
   - *(Global bound)* For every unit vector $b \in \mathbb{R}^n$,
     $$\mathbb{E}\left|\sum_{i=1}^n b_i X_i\right| \le \mu + \frac{47}{100} \sum_{i=1}^n b_i^4,$$
     improving the constant $7/10$ in Claim 1 of `2026-12-14-codex-scheduled.md` by $32.9\%$.

3. **[proved]** *(Exact Jensen entropy bound and sharpened Gaussian phase for $c \ge 17/5 = 3.4$.)* For any nonzero $s \in [-1, 1]^n$ with $r^2 = \sum_i s_i^2$ and $\theta = (\sum_i s_i^4)/r^2 \in (0, 1]$,
   $$\sum_{i=1}^n I(s_i) \ge \frac{r^2}{\theta} I(\sqrt{\theta}) = r^2\left(\frac{1}{2} + \psi(\theta)\right), \qquad \psi(\theta) := \sum_{k=2}^\infty \frac{\theta^{k-1}}{2k(2k-1)},$$
   with equality on every equal-magnitude vector. Consequently, Claims 2 and 3 of `2026-12-14-codex-scheduled.md` hold for every real $c \ge 17/5 = 3.4$ (slashing the cutoff $c \ge 5$ by $32\%$):
   - $\sup_f \sum_i \log\cosh(c a_i) = c^2/\pi$, strictly above every finite-dimensional balanced $f$;
   - as real $q \to \infty$, $U_q = e^{v/2}\big(1 - \frac{v(1+v)}{2q}\big) + O_c(q^{-2})$ and $0 \le U_q - B_q = O_c(q^{-2})$;
   - any sequence $f_q$ with $U_q - Z_q(f_q) \le A/q^2$ satisfies $|\sum_i a_i^2 - \mu^2| = O_{c,A}(q^{-1})$, $\sum_i a_i^4 = O_{c,A}(q^{-2})$, $\max_i |a_i| = O_{c,A}(q^{-1/2})$, and $|\{i : a_i \ne 0\}| = \Omega_{c,A}(q^2)$.

4. **[proved]** *(Complementary small-$c$ dictator phase and exact finite-$q$ dimension-uniform dictator optimality for $0 < q\rho \le 3/2$.)*
   - *(Leading order)* For every $c \in (0, 3/2]$, $V(c) = \sup_f \sum_i \log\cosh(c a_i) = \log\cosh c$, with strict quantitative stability away from dictators and anti-dictators: letting $\delta(f) = \min_{i, \pm} \mathbb{P}(f \ne \pm X_i)$, whenever $\delta(f) \ge \delta_0 > 0$ we have
     $$\log\cosh c - \sum_{i=1}^n \log\cosh(c a_i) \ge \min\big(2 \delta_0^2 \operatorname{sech}^4(3/2),\ \eta_B\big)\, c^2,$$
     with certified $\eta_B = 6 \times 10^{-4} > 0$.
   - *(Exact finite-$q$ dictator optimality)* There exists an absolute constant $q_0 > 0$ (independent of dimension $n$ and $c$) such that for every real $q \ge q_0$, every correlation $\rho \in (0, 3/(2q)]$, every dimension $n \ge 1$, and every balanced Boolean function $g : \{-1, 1\}^n \to \{0, 1\}$,
     $$S_q(g, \rho) \le S_q(\mathrm{Dict}, \rho) = \left(\frac{1+\rho}{2}\right)^q + \left(\frac{1-\rho}{2}\right)^q,$$
     with equality if and only if $g$ is a dictator or anti-dictator.

5. **[heuristic]** *(No leading-order non-majority counterexamples in the intermediate window.)* Numerical Nelder–Mead optimization of the reduced variational problem $V_K(c)$ for $K \le 7$ (with and without a Gaussian tail component $\sigma Z$) across $c \in \{2.12255, 2.15, 2.17335, 2.175, 2.17647, 2.18, 2.20, 2.30\}$ matched the odd-majority envelope $\max(h_1, h_3, h_5, h_\infty)$ to machine precision ($\le 1.4 \times 10^{-15}$), suggesting $V(c) = \max(h_1(c), h_3(c), h_5(c), h_\infty(c))$ for all $c > 0$. Likewise, numerical search over Rademacher vectors suggests the sharp constant in Claim 2 is attained by the flat $3$-coordinate vector $b = (1, 1, 1)/\sqrt{3}$ at $3(\sqrt{3}/2 - \sqrt{2/\pi}) \approx 0.20442253$.

## Details

### 1. Line-by-line audit of prior attempts

**Audit of `2026-12-13-codex-scheduled.md`.**
- *Claim 1 (uniform expansion):* Checked Bonami–Beckner moment bounds $\|U\|_p \le c\sqrt{p-1}$ in both regimes $(p-1)(c/q)^2 \le 1$ and $> 1$, exponential moment convergence, $\|U - L\|_p \le c^2(p-1)/q$, and Parseval bound $\|U - L - c^2 f_2/q\|_2 \le c^3/q^2$. Checked Taylor error for $(1+u/q)^q - e^u(1 - u^2/(2q))$ on $|u| \le q/2$ (using $z = q\log(1+u/q) - u \le 0$ and $|e^z - 1 - z| \le z^2/2$) and on $q/2 < |u| \le q$ for $q \ge 2$ (where $2 + u^2/(2q) < 9 u^4/q^2$). Verified exact cancellation $\mathbb{E}[f_2 \sinh L] = 0$ by antipodal symmetry $X \mapsto -X$ without assuming $f$ is odd. Airtight.
- *Claim 2 (majority phase diagram):* Checked $b_{m+2} = \frac{m}{m+1} b_m \implies W_{m+2} = \frac{m(m+2)}{(m+1)^2} W_m$, exact rational identities for $A_{m+2} - r_m A_m$ and $r_m B_m - B_{m+2}$, monotonicity of $h_m/h_j$ and $h_m/h_\infty$ via $x/\sinh x$ decreasing, golden-ratio root $\cosh(c/2) = (1+\sqrt{5})/2$ for $h_1 = h_3$, elementary proof of $\log\cosh x \le x^2/2 - x^4/12 + x^6/45$, and the single-cutoff exclusion of all $m \ge 7$ at $c_0 = 2.1764$ (for $c \le c_0$, $h_5(c)/h_m(c) \ge h_5(c_0)/h_m(c_0) > 1$; for $c \ge c_0$, $h_m(c)/h_\infty(c) \le h_m(c_0)/h_\infty(c_0) < 1$). Independently re-verified all 23 exact rational checks in `code/verify_q_stability_audit.py` (including outward rounding in `high_noise_majority_phases.py`).
- *Claim 3 (variational reduction):* Verified convex-dual interchange, odd balanced LTF attainment via generic small weight perturbation, and the Lindeberg smoothing bound $8 c^2/(K+1)^{1/4}$. (Note: the true fourth-derivative supremum of $\phi_\delta(x) = \sqrt{x^2+\delta^2}$ is $\|\phi_\delta^{(4)}\|_\infty = 3\delta^{-3}$, achieved at $x=0$, so the stated upper bound $12\delta^{-3}$ is conservative and valid.)
- *Claim 4 (single macroscopic weight):* Checked Lindeberg CLT, dual bound $w a + b \le w(2\Phi(w)-1) + 2\phi(w)$, $dD/da = w^2 - \tanh^2(ca)$, strict monotonicity of $\operatorname{atanh}(w)/a(w)$ on $(0,1)$, and strictness for $a \in (0,1)$. Airtight.

**Audit of `2026-12-14-codex-scheduled.md`.**
- *Claim 1 ($C = 7/10$):* Verified large-$b_*$ bound $(|Y|-b_*)_+ \le Y^2/(4 b_*)$, Fourier representation $\mathbb{E}|S| - \mu = \frac{2}{\pi}\int_0^\infty (e^{-t^2/2} - \prod_i \cos(b_i t)) t^{-2}\,dt$ via Tonelli, telescoping on $[0, t_0]$ with $e^{-u^2/2} - \cos u \le u^4/8$, weighted AM-GM on $[t_0, \infty)$, Gaussian tail $2(2/\pi)^5 t_0 e^{-t_0^2/2}$, and post-zero peak sum $\sum_{j \ge 1} \frac{1}{2}[(j\pi+\pi/2)^{-2} + (j\pi-\pi/2)^{-2}] = \frac{1}{2} - 2/\pi^2$. All 16 rational inequalities re-verified independently in `code/verify_q_stability_audit.py`.
- *Claims 2–3 ($c \ge 5$, $O(q^{-2})$ gap, rigidity):* Verified the cubic lower bound (2), $\kappa_5 = 1/588 > 0$, $J = P''(1) = e^{v_f/2} v_f(1+v_f) + O_c(\sum a_i^4)$, $|J - J_0| = O_c(|r-\mu c| + Q)$, completing the square in (4), and Cauchy–Schwarz support bound $N = \Omega_{c,A}(q^2)$. Airtight.

**Audit of `2026-12-12-codex-new-r1-f.md`.**
- *Claim 1:* Verified $K_t(a)$, $\lambda = \frac{1}{2}\operatorname{asinh}(2rt/d)$, fourth-order Taylor expansion $t^2/(2\nu) - J(t) = \frac{r^4(2+d)}{12 d^3} t^4 + O(t^6)$, algebraic identity $\nu^2 + \nu\frac{2+d}{d} = (\nu+1)(\nu+2)$ giving $\exp(-(\nu+1)(\nu+2)D/3)$, uniform compactness of tilted bit probabilities for all $t \in [0,1]$, and the central/tail comparison.
- *Sign-convention catch (line 63):* Under the standard characteristic function $\chi(a) = \tilde{\mathbb{E}}[e^{i a S}]$, odd-lattice Fourier inversion gives $\tilde{\mathbb{P}}(S = -(2k+1)) = \frac{1}{\pi}\int_{-\pi/2}^{\pi/2} \chi(a) e^{i a (2k+1)}\,da$, and summing $\sum_{k=0}^\infty e^{(-\lambda + ia)(2k+1)} = \frac{1}{2\sinh(\lambda - ia)}$ yields
  $$e^{mJ} e_x = \frac{1}{2\pi} \int_{-\pi/2}^{\pi/2} \frac{\chi(a)}{\sinh(\lambda - ia)}\,da.$$
  Using $\sinh(\lambda + ia)$ with $\chi(a) = \tilde{\mathbb{E}}[e^{iaS}]$ instead computes the positive-side tilted sum $e^{mJ}\mathbb{E}[e^{-2\lambda S}\mathbf{1}_{S > 0}] \ne e^{mJ} e_x$ (confirmed numerically in `code/verify_q_stability_audit.py` at $m=5, t=3/5, r=0.6$: $0.251067$ vs. $0.236350$). Defining $\chi(a) = \tilde{\mathbb{E}}[e^{-iaS}]$ (matching $e^{-aS}$ in line 45) or changing $\sinh(\lambda+ia)$ to $\sinh(\lambda-ia)$ resolves the typo without affecting any subsequent estimate.
- *Claim 2:* Verified Borell two-set rearrangement, $C^4$ convergence $P_q(h)/P_q(0) \to L(h)$, one-bit derivative bound $r\tanh(\nu w) < r\nu w < r^2 \nu a = d a < d\sinh a\cosh a$ with fourth derivative $(\log L)^{(4)}(0) = -2\nu^2(1+r^2) < 0$, Hessian integration by parts giving $\propto \|Tf\|_2^2 - r^2\|f\|_2^2$, balance shift $|c| = O_k(\|f\|_2^3/b^2)$, and quartic exclusion of linear directions. Sound.

---

### 2. Proof of Claim 2 (Sharpened adaptive and global fourth-power Rademacher bound)

Discard zero entries and replace $b_i$ by $|b_i|$. Assume $b_* \le b_0 < 1$, and set $t_* = \pi/(2 b_*) \ge t_0 = \pi/(2 b_0) > \pi/2 > 1$. Start from the Fourier identity (as verified in `2026-12-14`):
$$\mathbb{E}\left|\sum_{i=1}^n b_i X_i\right| - \mu = \frac{2}{\pi} \int_0^\infty \frac{e^{-t^2/2} - \prod_{i=1}^n \cos(b_i t)}{t^2}\,dt.$$

1. **Interval $[0, t_*]$ (sharp $u^4/12$ cosine bound).** For all $u \in [0, \pi/2]$, alternating Taylor bounds give $e^{-u^2/2} \le 1 - \frac{u^2}{2} + \frac{u^4}{8} - \frac{u^6}{48} + \frac{u^8}{384}$ and $\cos u \ge 1 - \frac{u^2}{2} + \frac{u^4}{24} - \frac{u^6}{720}$. Subtracting,
   $$0 \le e^{-u^2/2} - \cos u \le \frac{u^4}{12} - u^6\left(\frac{7}{360} - \frac{u^2}{384}\right) \le \frac{u^4}{12},$$
   since $(\pi/2)^2 < 112/15 = 384 \cdot 7 / 360$. Telescoping $e^{-t^2/2} - \prod_i \cos(b_i t)$ using $0 \le \cos(b_i t) \le e^{-b_i^2 t^2/2}$ on $[0, t_*]$ gives
   $$0 \le e^{-t^2/2} - \prod_{i=1}^n \cos(b_i t) \le \frac{t^4}{12} \sum_{i=1}^n b_i^4 e^{-(1 - b_i^2)t^2/2}.$$
   Integrating $\frac{2}{\pi} t^{-2}\,dt$ over $[0, t_*] \subset [0, \infty)$ using $\frac{2}{\pi}\int_0^\infty t^2 e^{-a t^2/2}\,dt = \mu a^{-3/2}$ yields at most
   $$\frac{\mu}{12(1 - b_0^2)^{3/2}} Q_b.$$

2. **Pre-zero tail on $[t_*, \infty)$.** By weighted AM–GM, $|\prod_i \cos(b_i t)| \le \sum_i b_i^2 |\cos(b_i t)|^{1/b_i^2}$, with $|\cos(b_i t)|^{1/b_i^2} \le e^{-t^2/2}$ on $[t_*, \pi/(2 b_i)]$. Together with $e^{-t^2/2}$ and $\int_{t_*}^\infty e^{-t^2/2} t^{-2}\,dt \le t_*^{-3} e^{-t_*^2/2}$, dividing by $Q_b \ge b_*^4 = (\pi/(2t_*))^4$ gives at most $2(2/\pi)^5 t_* e^{-t_*^2/2} Q_b \le 2(2/\pi)^5 t_0 e^{-t_0^2/2} Q_b$ since $t \mapsto t e^{-t^2/2}$ decreases on $[1, \infty)$ and $t_* \ge t_0 > 1$.

3. **Post-zero peaks on $[\pi/(2 b_i), \infty)$ (sharp $w^2$ expansion).** Substitute $u = b_i t$ and partition $[\pi/2, \infty) = \bigcup_{j=1}^\infty [j\pi - \pi/2, j\pi + \pi/2]$. On the $j$-th interval write $u = j\pi + w$ ($|w| \le \pi/2$), so $|\cos u|^{1/b_i^2} = (\cos w)^{1/b_i^2} \le e^{-w^2/(2 b_i^2)}$. Pairing $w$ and $-w$ for $a = j\pi \ge \pi$:
   $$\frac{1}{2}\left[\frac{1}{(a+w)^2} + \frac{1}{(a-w)^2}\right] = \frac{1}{a^2} + \frac{w^2(3a^2 - w^2)}{a^2(a^2 - w^2)^2} \le \frac{1}{a^2} + \frac{3 w^2}{(a^2 - \pi^2/4)^2}.$$
   Summing over $j \ge 1$ uses the two exact identities $\sum_{j=1}^\infty (j\pi)^{-2} = 1/6$ and
   $$\sum_{j=1}^\infty \frac{3}{(j^2\pi^2 - \pi^2/4)^2} = \frac{48}{\pi^4}\sum_{j=1}^\infty \frac{1}{(2j-1)^2(2j+1)^2} = \frac{12}{\pi^4}\sum_{j=1}^\infty \left(\frac{1}{(2j-1)^2} + \frac{1}{(2j+1)^2} - \frac{1}{2j-1} + \frac{1}{2j+1}\right) = \frac{3(\pi^2 - 8)}{\pi^4} = K_\pi,$$
   via $\sum_{j=1}^\infty (2j-1)^{-2} = \pi^2/8$ and telescoping. Integrating against $e^{-w^2/(2 b_i^2)}$ over $[-\pi/2, \pi/2] \subset \mathbb{R}$ gives $\sqrt{2\pi}\, b_i \big(\frac{1}{6} + K_\pi b_i^2\big)$. Including the Jacobian $b_i$, weight $b_i^2$, and factor $2/\pi$ gives
   $$\frac{2}{\pi}\sqrt{2\pi} \sum_{i=1}^n b_i^4\left(\frac{1}{6} + K_\pi b_i^2\right) \le 2\mu\left(\frac{1}{6} + K_\pi b_0^2\right) Q_b.$$

Summing the three contributions proves the adaptive bound. Each of the three summands in $C_{\mathrm{F}}(b_0)$ is strictly increasing on $(0, 1)$, and as $b_0 \to 0^+$ we have $C_{\mathrm{F}}(b_0) \to \frac{\mu}{12} + 0 + \frac{\mu}{3} = \frac{5}{12}\mu$.

4. **Global constant $C = 47/100$.** Take $b_0 = 5/8$. For $b_* \le 5/8$, the exact rational certificate in `code/verify_q_stability_audit.py` proves $C_{\mathrm{F}}(5/8) \le 0.463968 < 47/100$. For $b_* \in [5/8, 1]$, conditioning on $Y = \sum_{i \ne i_*} b_i X_i$ gives $\mathbb{E}|S| \le h(b_*) := \frac{3}{4} b_* + \frac{1}{4 b_*}$ (as in `2026-12-14`). Let $g(u) = h(u) - \frac{47}{100} u^4$. Its second derivative $g''(u) = \frac{1}{2 u^3} - \frac{141}{25} u^2$ is strictly decreasing on $(0, \infty)$ and negative at $u = 5/8$, so $g'' < 0$ on $[5/8, 1]$. Moreover $g'(5/8) < 0$, so $g$ is strictly decreasing on $[5/8, 1]$, and $g(5/8) < \mu_{\mathrm{lo}} < \mu$. Since $b_*^4 \le Q_b$, this yields $\mathbb{E}|S| \le \mu + \frac{47}{100} Q_b$ for all unit vectors $b$.

---

### 3. Proof of Claim 3 (Exact Jensen entropy bound and Gaussian phase for $c \ge 17/5 = 3.4$)

1. **Exact Jensen entropy inequality.** For $u \in [0, 1]$ define $\Phi_I(u) = \frac{1}{2} + \psi(u)$, where $\psi(u) = \sum_{k=2}^\infty \frac{u^{k-1}}{2k(2k-1)}$ satisfies $I(\sqrt{u}) = u \Phi_I(u)$ (from $I''(s) = (1-s^2)^{-1} = \sum_{k=0}^\infty s^{2k}$). Every Taylor coefficient of $\psi$ is strictly positive, so $\Phi_I$ is strictly convex on $[0, 1]$. For any nonzero $s \in [-1, 1]^n$ with $r^2 = \sum_i s_i^2$ and $\theta = (\sum_i s_i^4)/r^2 \in (0, 1]$, applying Jensen's inequality with probability weights $p_i = s_i^2 / r^2$ gives
   $$\sum_{i=1}^n I(s_i) = r^2 \sum_{i=1}^n p_i \Phi_I(s_i^2) \ge r^2 \Phi_I\!\left(\sum_{i=1}^n p_i s_i^2\right) = r^2 \Phi_I(\theta) = \frac{r^2}{\theta} I(\sqrt{\theta}).$$

2. **Gaussian phase deficit for $c \ge c_* := 17/5$.** As in `2026-12-14`, $H = \sum_i \log\cosh(c a_i) \le D(s) = c\mathbb{E}|\sum_i s_i X_i| - \sum_i I(s_i)$ for $s_i = \tanh(c a_i) \in (-1, 1)$. Set $r = \|s\|_2$, $x = r/c$, $Q = \sum_i s_i^4$, and $\theta = Q/r^2 \in (0, 1]$. Notice that $|s_i| \le 1$ forces $b_* = \max_i |s_i|/r \le 1/r = 1/(c x)$. We partition $x \ge 0$ into three regimes:
   - *Regime 1 ($0 \le x \le 39/100$):* Cauchy–Schwarz and $I(s_i) \ge s_i^2/2$ give $D(s) \le c^2(x - x^2/2) \le c^2(\frac{39}{100} - \frac{1521}{20000}) < c^2/\pi = H_0$ (certified rationally), leaving a uniform gap $\Omega(c^2)$.
   - *Regime 2 ($x \ge \alpha := 76/100$):* Here $b_* \le 1/(c x) \le 1/(\alpha c_*) = 125/323 < 5/8$. Applying Claim 2 (adaptive bound) and $I(s_i) \ge s_i^2/2 + s_i^4/12$ gives
     $$D(s) \le H_0 - \frac{(r - \mu c)^2}{2} - \kappa_c Q, \qquad \kappa_c := \frac{1}{12} - \frac{C_{\mathrm{F}}(1/(\alpha c_*))}{\alpha^3 c^2} \ge \kappa_{c_*} \ge 0.01145 > 0.$$
   - *Regime 3 ($39/100 \le x \le 76/100$):* Combining Claim 2 with the exact Jensen entropy bound yields
     $$\frac{H_0 - D(s)}{c^2} \ge \frac{(\mu - x)^2}{2} - \sup_{\theta \in [0, 1]} \left(\frac{C(x)}{c^2 x}\,\theta - x^2 \psi(\theta)\right),$$
     where $C(x) = \min\big(\frac{47}{100},\, C_{\mathrm{F}}(1/(c_* x))\big)$ when $1/(c_* x) < 5/8$ and $C(x) = \frac{47}{100}$ otherwise. Notice the right-hand side is increasing in $c \ge c_*$. Partition $[39/100, 76/100]$ into $37$ subintervals $[x_j, x_{j+1}]$ of width $1/100$, and partition $[0, 1]$ at $0 = \theta_0 < \theta_1 < \dots < \theta_{21} = 1$. On each $[\theta_m, \theta_{m+1}]$, convexity of $\psi$ gives $\psi(\theta) \ge \underline{p}_m + \underline{d}_m (\theta - \theta_m) \ge 0$, where $\underline{p}_m, \underline{d}_m$ are $50$-term partial sums of the positive power series for $\psi(\theta_m)$ and $\psi'(\theta_m)$. Thus on $[x_j, x_{j+1}] \times [\theta_m, \theta_{m+1}]$,
     $$\frac{C(x)}{c^2 x}\theta - x^2 \psi(\theta) \le \frac{C(x_j)}{c_*^2 x_j}\theta - x_j^2\big(\underline{p}_m + \underline{d}_m(\theta - \theta_m)\big),$$
     an affine function of $\theta$ whose exact maximum on $[\theta_m, \theta_{m+1}]$ is the larger of its two endpoint values. Exact rational certification in `code/verify_q_stability_audit.py` verifies $\frac{1}{2}(\mu_{\mathrm{lo}} - x_{j+1})^2$ strictly exceeds the maximum over all $m$ on every one of the $37$ subintervals (minimum margin $\ge 7.18 \times 10^{-4}$), proving $H_0 - D(s) \ge 7.18 \times 10^{-4} c^2 > 0$ throughout Regime 3 for all $c \ge 17/5$.

3. **$O_c(q^{-2})$ optimality and $\Omega_{c,A}(q^2)$ rigidity.** Once the uniform gap on $r < \alpha c$ and the quadratic-plus-quartic deficit $H \le H_0 - \frac{1}{2}(r - \mu c)^2 - \kappa_c Q$ on $r \ge \alpha c$ hold for $c \ge 17/5$, the remainder of the proof (combining with Claim 1 of `2026-12-13`, estimating $J = P''(1)$, completing the square in $|r - \mu c|$, absorbing $O_c(Q/q)$ into $-\kappa_c Q$, and applying Cauchy–Schwarz $(\sum a_i^2)^2 \le N \sum a_i^4$) carries over verbatim from `2026-12-14-codex-scheduled.md`.

---

### 4. Proof of Claim 4 (Small-$c$ dictator phase and exact finite-$q$ dictator optimality for $0 < q\rho \le 3/2$)

#### Part A: Leading-order dictator optimality and uniform stability on $0 < c \le 3/2$

Let $f$ be balanced with $\delta := \delta(f) = \min_{i, \pm} \mathbb{P}(f \ne \pm X_i) = \frac{1}{2}(1 - \max_i |a_i|)$. Set $s_i = \tanh(c |a_i|)$, relabel so $s_1 \ge s_2 \ge \dots \ge s_n \ge 0$, and put $y^2 = \sum_{i \ge 2} s_i^2$, $r = \sqrt{s_1^2 + y^2}$, $b_* = s_1/r$ (for $r > 0$; if $r = 0$, $D(0) = 0$ trivially). Recall that $c \mapsto \frac{\log\cosh c}{c^2}$ is strictly decreasing on $(0, \infty)$ (its numerator derivative is $2\log\cosh c - c\tanh c$, which vanishes at $0$ and has positive derivative $\tanh c - c\operatorname{sech}^2 c > 0$). We consider two cases:

- **Case A ($s_1 \ge c/2$).** Conditioning on $Y = \sum_{i \ge 2} s_i X_i$ gives $\mathbb{E}|s_1 X_1 + Y| = s_1 + \mathbb{E}[(|Y| - s_1)_+] \le s_1 + \frac{y^2}{4 s_1}$. Using $\sum_{i \ge 2} I(s_i) \ge y^2/2$:
  $$D(s) \le c s_1 - I(s_1) + y^2\left(\frac{c}{4 s_1} - \frac{1}{2}\right) \le c s_1 - I(s_1).$$
  The function $g_c(s) = c s - I(s)$ satisfies $g'_c(\tanh c) = 0$ and $g''_c(s) = -(1 - s^2)^{-1} \le -1$, so $\log\cosh c - g_c(s_1) \ge \frac{1}{2}(\tanh c - s_1)^2$. Since $s_1 = \tanh(c(1 - 2\delta))$, we have $\tanh c - s_1 = \int_{c(1-2\delta)}^c \operatorname{sech}^2(u)\,du \ge 2 c \delta \operatorname{sech}^2(c)$, hence
  $$\log\cosh c - D(s) \ge 2 \delta^2 \operatorname{sech}^4(c)\, c^2 \ge 2 \delta^2 \operatorname{sech}^4(3/2)\, c^2.$$

- **Case B ($s_1 < c/2$).**
  - *Subrange $0 < c \le 27/20$ (cutoff $b_1 = 47/100$):*
    - If $b_* \le b_1$: Claim 2 and $Q_b = \sum b_i^4 \le b_*^2 \le b_1^2$ give $\mathbb{E}|\sum s_i X_i| \le \alpha_1 r$ with $\alpha_1 = \mu + C_{\mathrm{F}}(b_1) b_1^2$, so $D(s) \le c \alpha_1 r - r^2/2 \le \frac{\alpha_1^2}{2} c^2$.
    - If $b_* > b_1$: then $y^2 \le k_1 s_1^2$ with $k_1 = b_1^{-2} - 1$. Because $s_1 < c/2$, the slope $\frac{c}{4 s_1} - \frac{1}{2} > 0$, so $D(s) \le c s_1(1 + k_1/4) - \frac{1+k_1}{2} s_1^2 \le \frac{h(b_1)^2}{2} c^2$, where $h(b_1) = \frac{3}{4} b_1 + \frac{1}{4 b_1}$.
    Exact rational certification in `code/verify_q_stability_audit.py` verifies $\max(\alpha_1^2/2, h(b_1)^2/2) < \frac{\log\cosh(27/20)}{(27/20)^2} - 5 \times 10^{-3} \le \frac{\log\cosh c}{c^2} - 5 \times 10^{-3}$.
  - *Subrange $27/20 \le c \le 3/2$ (cutoff $b_2 = 1/2$, $k_2 = 3$):* Partition $[27/20, 3/2]$ into three subintervals $[c_a, c_b]$ of width $1/20$: $[27/20, 7/5]$, $[7/5, 29/20]$, and $[29/20, 3/2]$.
    - If $b_* \le 1/2$: Claim 2, $I(s_i) \ge s_i^2/2 + s_i^4/12$, and $Q_b \le 1/4$ give (with $t = r/c \ge 0$)
      $$\frac{D(s)}{c^2} \le \left(\mu t - \frac{t^2}{2}\right) + \frac{1}{4}\max\!\left(0,\ C_{\mathrm{F}}(1/2) t - \frac{c_a^2 t^4}{12}\right).$$
      The first branch is bounded by $\mu^2/2 = 1/\pi < \frac{\log\cosh(c_b)}{c_b^2}$. The second branch is strictly concave in $t \ge 0$; bracketing its unique root $t^* \in (t_a, t_b)$ where $F'_{\mathrm{hi}}(t_a) > 0 > F'_{\mathrm{hi}}(t_b)$ yields the certified concavity upper bound $F_{\mathrm{hi}}(t^*) < F_{\mathrm{hi}}(t_a) + F'_{\mathrm{hi}}(t_a)(t_b - t_a) < \frac{\log\cosh(c_b)}{c_b^2} - 6 \times 10^{-4}$.
    - If $b_* > 1/2$: then $y^2 \le 3 s_1^2$. Using $s_1 < c/2$, $I(s_1) \ge s_1^2/2 + s_1^4/12$, and $u = s_1/c \in [0, 1/2]$,
      $$\frac{D(s)}{c^2} \le \frac{7}{4} u - 2 u^2 - \frac{c_a^2}{12} u^4,$$
      which is strictly concave on $u \ge 0$; bracketing its unique root in $(u_a, u_b)$ certifies an upper bound strictly below $\frac{\log\cosh(c_b)}{c_b^2} - 3 \times 10^{-3}$.

Combining Cases A and B proves Part A of Claim 4 with $\eta_B = 6 \times 10^{-4}$.

#### Part B: Exact finite-$q$ dimension-uniform dictator optimality on $0 < q\rho \le 3/2$

Let $c = q\rho \in (0, 3/2]$, $U = q T_\rho f$, and $\Phi_q(u) = \frac{1}{2}[(1+u/q)^q + (1-u/q)^q]$ for $|u| \le q$, so $Z_q(f) = \mathbb{E}[\Phi_q(U)]$ and $Z_q(\mathrm{Dict}) = \Phi_q(c)$. From Claim 1 of `2026-12-13`, $\|U\|_p \le c\sqrt{p-1}$ for all $p \ge 2$, so there is an absolute constant $M_0$ (for $c \le 3/2$) such that $\|e^c + e^{|U|}\|_2 \le M_0$ uniformly over all $n$, balanced $f$, $q \ge 2$, and $c \in (0, 3/2]$. Also for $q \ge 4$ and $|u| \le q$:
- $\Phi'_q(c) = \frac{q-1}{2}\int_0^{c/q} [(1+t)^{q-2} + (1-t)^{q-2}]\,dt \ge \frac{q-1}{q} c \ge \frac{3}{4} c$ (by convexity of $x \mapsto x^{q-2}$ on $[0, \infty)$);
- $0 \le \Phi''_q(u) \le e^{|u|}$ and $0 \le \Phi_q^{(4)}(u) \le e^{|u|}$ (using $1 + x \le e^x$ for $x \ge -1$).

We split by $\delta = \delta(f) = \min_{i, \pm} \mathbb{P}(f \ne \pm X_i)$:

1. **Case 1: Close to a dictator ($0 < \delta \le \delta_0$).** Without loss of generality $\delta = \mathbb{P}(f \ne X_1)$, so $f = X_1(1 - 2 h)$ with $h = \mathbf{1}_{f \ne X_1}$ and $\mathbb{E}[h] = \delta$. Balance $\mathbb{E}[f] = 0$ yields $\mathbb{E}[X_1 h] = 0$. Write $U = c X_1 + \tilde{\Delta}$ where $\tilde{\Delta} = -2 q T_\rho(X_1 h)$. By Taylor's theorem with integral remainder around $c X_1$ (using oddness of $\Phi'_q$):
   $$Z_q(f) - Z_q(\mathrm{Dict}) = \Phi'_q(c)\,\mathbb{E}[X_1 \tilde{\Delta}] + \frac{1}{2}\mathbb{E}\!\left[\tilde{\Delta}^2 \int_0^1 2(1-t)\Phi''_q(c X_1 + t\tilde{\Delta})\,dt\right].$$
   Since $\mathbb{E}[X_1 T_\rho(X_1 h)] = \rho \mathbb{E}[h] = (c/q)\delta$, the linear term is exactly $-2 c \Phi'_q(c) \delta \le -\frac{3}{2} c^2 \delta$. For the quadratic remainder, $|c X_1 + t\tilde{\Delta}| \le \max(c, |U|)$ gives $\Phi''_q(c X_1 + t\tilde{\Delta}) \le e^c + e^{|U|}$, so Cauchy–Schwarz yields at most $\frac{1}{2} M_0 \|\tilde{\Delta}\|_4^2$. Decompose $g_h := X_1 h = (g_h)_{=1} + (g_h)_{\ge 2}$ (zero constant term), so $\|\tilde{\Delta}\|_4^2 \le 2\|\tilde{\Delta}_{=1}\|_4^2 + 2\|\tilde{\Delta}_{\ge 2}\|_4^2$:
   - *Level $1$:* $\widehat{g_h}(\{1\}) = \mathbb{E}[h] = \delta$, and for $i \ge 2$, $\widehat{g_h}(\{i\}) = \widehat{h}(\{1, i\})$. By Bonami–Beckner ($L^{1+t^2} \to L^2$ with $t^2 = 1/\log(1/\delta)$ for $\delta < e^{-1}$),
     $$\sum_{i \ge 2} \widehat{h}(\{1, i\})^2 \le \|h_{=2}\|_2^2 \le t^{-4}\|T_t h\|_2^2 \le t^{-4}\delta^{\frac{2}{1+t^2}} \le e^2 \delta^2 \log^2(1/\delta).$$
     Degree-1 hypercontractivity ($\|\cdot\|_4 \le \sqrt{3}\|\cdot\|_2$) then gives $\|\tilde{\Delta}_{=1}\|_4^2 \le 12 c^2 \delta^2 (1 + e^2 \log^2(1/\delta))$.
   - *Level $\ge 2$:* For $q \ge 3 \ge \sqrt{3} c$, Bonami–Beckner ($L^2 \to L^4$) and $\|(g_h)_{\ge 2}\|_2 \le \|X_1 h\|_2 = \sqrt{\delta}$ give $\|\tilde{\Delta}_{\ge 2}\|_4 \le 2q(\sqrt{3} c/q)^2 \sqrt{\delta} = \frac{6 c^2}{q}\sqrt{\delta}$, so $\|\tilde{\Delta}_{\ge 2}\|_4^2 \le \frac{36 c^4}{q^2} \delta$.

   Substituting both bounds:
   $$Z_q(f) - Z_q(\mathrm{Dict}) \le c^2 \delta \left[-\frac{3}{2} + M_0\left(12 \delta(1 + e^2 \log^2(1/\delta)) + \frac{81}{q^2}\right)\right] < 0$$
   uniformly over all $c \in (0, 3/2]$, $n \ge 1$, $0 < \delta \le \delta_0$, and $q \ge q_1$, upon choosing universal constants $\delta_0 \in (0, e^{-1})$ with $12 M_0 \delta_0(1 + e^2 \log^2(1/\delta_0)) \le 1/2$ and $q_1 \ge \max(4, \sqrt{162 M_0})$.

2. **Case 2a: Away from dictators ($\delta > \delta_0$) and very small $c$ ($0 < c \le c_0$).** First note a self-contained elementary FKN bound from Claim 2: let $r_a = \sqrt{W_1[f]} = (\sum_i a_i^2)^{1/2}$. If $r_a > 1 - \delta_0$, set $b_i = |a_i|/r_a$; then $b_* = (1 - 2\delta)/r_a < 1 - \delta_0$ and $r_a^2 = \mathbb{E}[f\sum_i a_i X_i] \le r_a \mathbb{E}|\sum_i b_i X_i|$. If $b_* \le 5/8$, Claim 2 gives $r_a \le \mu + \frac{47}{100}(5/8)^2 < 982/1000$. If $b_* > 5/8$, the quadratic bound gives $r_a \le h(b_*) = 1 - \frac{(1-b_*)(3b_* - 1)}{4 b_*} \le 1 - \frac{7}{20}\delta_0$. Hence in all cases $1 - W_1[f] \ge 1 - r_a \ge \eta(\delta_0) := \min(9/500, \frac{7}{20}\delta_0) > 0$.

   Expanding $\Phi_q(u)$ to fourth order around $0$ (using $\Phi_q^{(4)} \in [0, e^{|u|}]$ for $q \ge 4$) gives $\Phi_q(c) \ge 1 + \frac{q-1}{2q} c^2$ and
   $$Z_q(f) \le 1 + \frac{q-1}{2q}\mathbb{E}[U^2] + \frac{1}{24}\|e^{|U|}\|_2 \|U\|_8^4 \le 1 + \frac{q-1}{2q}\left(c^2 W_1[f] + \frac{c^4}{q^2}\right) + \frac{49 M_0}{24} c^4.$$
   Therefore, for $q \ge 4$,
   $$Z_q(f) - Z_q(\mathrm{Dict}) \le c^2\left[-\frac{3}{8}\eta(\delta_0) + \left(\frac{1}{16} + \frac{49 M_0}{24}\right) c^2\right] < 0$$
   for all $0 < c \le c_0$, where $c_0 \in (0, 3/2]$ is chosen universally from $\delta_0$ and $M_0$.

3. **Case 2b: Away from dictators ($\delta > \delta_0$) and $c_0 \le c \le 3/2$.** By Part A, $\log\cosh c - H(f) \ge \eta_1 := \min(2\delta_0^2\operatorname{sech}^4(3/2), 6 \times 10^{-4}) c_0^2 > 0$. Since $H(f) \ge 0$, $e^{\log\cosh c} - e^{H(f)} \ge \log\cosh c - H(f) \ge \eta_1$. By the dimension-uniform expansion in Claim 1 of `2026-12-13` (uniform over $c \in [c_0, 3/2]$), $|(Z_q(f) - Z_q(\mathrm{Dict})) - (e^{H(f)} - e^{\log\cosh c})| \le C_1 / q$, so $Z_q(f) < Z_q(\mathrm{Dict})$ for all $q \ge q_2 := \lceil C_1 / \eta_1 \rceil + 1$.

Setting $q_0 = \max(4, q_1, q_2)$ completes the proof of Claim 4. Equality occurs if and only if $\delta(f) = 0$, i.e., $g$ is a dictator or anti-dictator.

## Verification

1. **Prior scripts re-run:** Both `attempts/symmetric-q-stability-non-dictator/code/high_noise_majority_phases.py` (18 exact rational inequalities) and `attempts/symmetric-q-stability-non-dictator/code/high_noise_gaussian_phase.py` were re-executed from the repository root and passed with exit code `0`.
2. **New independent audit & certificate script:** Created and executed `attempts/symmetric-q-stability-non-dictator/code/verify_q_stability_audit.py`. All **102 exact rational checks** (pure `fractions.Fraction` arithmetic, zero floating-point trust in any assertion) passed:
   - 23 independent exact checks re-certifying `2026-12-13-codex-scheduled.md` (including golden-ratio root, 3 crossings, widths $7 \le m \le 23$, recurrence identities for $A_m, B_m$, and $m \ge 25$ tail bound);
   - 16 independent exact checks re-certifying `2026-12-14-codex-scheduled.md`;
   - Numerical quadrature check confirming the `2026-12-12` line 63 sign-convention catch ($\sinh(\lambda - ia)$ recovers $e^{mJ}e_x = 0.2363500086$ to $10^{-15}$, whereas $\sinh(\lambda + ia)$ gives $0.2510670692$);
   - 6 exact rational checks certifying Claim 2 ($C_{\mathrm{F}}(5/8) \le 0.463968 < 47/100$, concavity/endpoint checks on $[5/8, 1]$, and elementary FKN constant $< 982/1000$);
   - 39 exact rational checks certifying Claim 3 for $c \ge 17/5 = 3.4$ ($\kappa_{\mathrm{lo}}(3.4) \ge 0.011454 > 0$, 37 rational subintervals of $[39/100, 76/100]$ with minimum gap $\ge 7.18 \times 10^{-4} c^2$);
   - 18 exact rational checks certifying Claim 4 for $0 < c \le 3/2$ (both subranges $(0, 27/20]$ and $[27/20, 3/2]$ via 3 subintervals, minimum Case-B gap $\ge 6.02 \times 10^{-4} c^2$, and $\tanh(3/2) > 3/4$).
3. **Lean status:** The catalog entry has `lean_status: pending` and no frozen Lean statement; none of the results here or in prior attempts are yet formalized in Lean 4.

## Dead ends

1. **Closing the Gaussian phase below $c = \sqrt{5\pi/2} \approx 2.8025$ via unsigned AM–GM on post-zero Fourier peaks.** Taking absolute values $|\prod_i \cos(b_i t)|$ destroys the alternating-sign cancellation between odd and even multiples of $\pi$ on $[t_0, \infty)$: for flat odd weights $b_i = 1/\sqrt{m}$, the true post-zero peak sum is $\frac{2\mu}{m}\sum_{j \ge 1} \frac{(-1)^{j-1}}{j^2\pi^2} = \frac{\mu}{6m}$ (total $\frac{\mu}{4m}$, matching the true phase threshold $\sqrt{3\pi/2} \approx 2.1708$), whereas the unsigned AM–GM bound can never beat $\frac{2\mu}{m}\sum_{j \ge 1}\frac{1}{j^2\pi^2} = \frac{\mu}{3m}$ (total $\frac{5\mu}{12m}$, forcing $c > \sqrt{5\pi/2} \approx 2.8025$ even as $b_* \to 0$). Reaching the true transition $c_{5/\infty} \approx 2.1765$ requires a sign-sensitive bound on $\prod_i \cos(b_i t)$ (or a non-Fourier proof of $\mathbb{E}|\sum b_i X_i| \le \mu + C^* \sum b_i^4$ with $C^* \approx 0.205$).
2. **Quartic upper bound on $(|Y| - b_*)_+$ for $b_* \in [0.45, 0.62]$.** Attempting to sharpen the large-$b_*$ bound $h(b_*) = \frac{3}{4} b_* + \frac{1}{4 b_*}$ using $(|Y|-b_*)_+ \le \frac{27}{256 b_*^3} Y^4$ and $\mathbb{E}[Y^4] \le 3(1-b_*^2)^2$ turned out strictly weaker than the quadratic bound across the entire range $b_* \in [0.40, 0.65]$ (e.g., yielding $C \approx 3.10$ vs. $0.53$ at $b_* = 0.60$).
3. **Pushing the small-$c$ dictator bound past $c \approx 1.65$ via the two-case $(s_1, y)$ split.** For $c \ge 1.70$, the upper bound combining $h(b_*)$ and $C_{\mathrm{F}}(b_*)$ develops a spurious peak around $b_* \approx 0.47$ ($s_1 \approx 0.60, y \approx 1.13$) that exceeds $\log\cosh c$, even though true vectors there do not beat dictators (which remain optimal among majorities up to $c_{1/3} = 2\operatorname{arcosh}((1+\sqrt{5})/2) \approx 2.1226$). Closing $(3/2, 17/5)$ requires finer control of $2$-to-$5$ coordinate weight configurations.
4. **Finite-$q$ optimality in the Gaussian phase ($c \ge 17/5$).** At order $q^{-2}$ in Claim 1 of `2026-12-13`, both $\mathbb{E}[f_3 \sinh L]$ (nonvanishing even for odd functions) and $\frac{c^4}{2}\mathbb{E}[f_2^2 \cosh L] \ge 0$ enter, so the leading-order deficit $-\kappa_c Q$ cannot rule out $O(q^{-2})$ finite-$q$ advantages of non-majority protocols over all odd majorities.

## Publication Triage (*IEEE T-IT* Rubric)

Evaluating the combined high-noise body of work (`2026-12-13-codex-scheduled.md` + `2026-12-14-codex-scheduled.md` + this entry's Claims 2–4) against `paper/MANUSCRIPT_STANDARDS.md`:

- **Mathematical Correctness and Rigor:** **`4/5` currently** (`5/5` once Lean-formalized). All mathematical proofs and 102 exact-rational checks are airtight, with zero gaps or outward-rounding flaws. However, the mandatory §1.6 Lean 4 verification gate is not yet met (`0` Lean proofs exist).
- **Originality and Technical Novelty:** **`3.5/5`** (solid `3/5` for a Note, borderline `4/5`). Primary-source checks confirm that neither the dimension-uniform $O(q^{-2})$ expansion, the exact $1 \to 3 \to 5 \to \infty$ majority phase diagram, the sharpened fourth-power/Jensen-entropy Gaussian-phase resolution for $c \ge 17/5$, nor the exact finite-$q$ dimension-uniform dictator optimality for all balanced Boolean functions on $0 < q\rho \le 3/2$ appear in Mossel–O'Donnell (2005), MORSS (2006), Yang (2007), Yu (2023), Javanmard–Mirrokni–Woodruff (2026), or Kamath–Kumar–Manurangsi (2026). The methods are elementary rather than introducing heavy new machinery, which calibrates Novelty to `3.5/5`.
- **Significance and Scope:** **`3/5`** (Note tier). Substantively maps out the high-noise scaling $\rho = c/q$ of a classic 2005 problem beyond the newly settled $q \le 9$ dictator window, establishing exact dictator optimality on $(0, 3/2]$ and $O(q^{-2})$-tight Gaussian optimality + $\Omega(q^2)$ rigidity on $[17/5, \infty)$.
- **Exposition:** **`3/5` currently** (`4/5` once consolidated from three attempts into a single tight manuscript with rational certificates relegated to an Appendix).

**Strongest Case for Rejection / Holding:**
1. *Main problem remains open in the critical window:* Even in the asymptotic scaling $\rho = c/q$, the intermediate band $c \in (3/2, 17/5)$—which contains all three phase transitions ($1 \to 3 \to 5 \to \infty$)—remains open for unrestricted balanced Boolean functions, and the fixed-$\rho$ unrestricted problem ($q > 9$) remains completely open.
2. *Order-$q^{-2}$ gap in the Gaussian phase:* For $c \ge 17/5$, the result only bounds $U_q - B_q = O_c(q^{-2})$, leaving open whether a finite-$q$ protocol beats every odd majority at order $q^{-2}$.
3. *Missing Lean 4 formalization (§1.6 gate):* No Lean 4 proofs exist yet.

**Recommendation:** **`Hold / Do Not Paper` until Lean 4 formalization is completed; target `Note Preprint` thereafter** (NOT `Full-Paper Preprint` unless the intermediate window $(3/2, 17/5)$ or the $O(q^{-2})$ finite-$q$ comparison is also resolved). Because the entire high-noise package (`2026-12-13` Claims 1–4 + our Claims 2–4) uses only elementary Bonami–Beckner hypercontractivity, Fourier/Parseval identities, real-variable calculus, and finite exact-rational arithmetic (avoiding `2026-12-12`'s heavier local-CLT and Borell rearrangement machinery), it is an unusually clean, high-value target for a standalone Lean-verified **Note Preprint** once formalized.

## References

- Prior attempts audited and extended: `2026-12-12-codex-new-r1-f.md`, `2026-12-13-codex-scheduled.md`, `2026-12-14-codex-scheduled.md`, and `code/high_noise_majority_phases.py`, `code/high_noise_gaussian_phase.py`.
- Independent verification code: `code/verify_q_stability_audit.py`.
- E. Mossel and R. O'Donnell, "Coin flipping from a cosmic source: On error correction of truly random bits," *Random Struct. Algorithms*, vol. 26, pp. 418–436, 2005 (arXiv:math/0406504).
- E. Mossel, R. O'Donnell, O. Regev, J. E. Steif, and B. Sudakov, "Non-interactive correlation distillation, inhomogeneous Markov chains, and the reverse Bonami–Beckner inequality," *Israel J. Math.*, vol. 154, pp. 299–336, 2006 (arXiv:math/0410560).
- K. Yang, "On the non-interactive correlation distillation problem," *Theor. Comput. Sci.* / *IEEE Trans. Inf. Theory*, 2007 (originally LATIN 2004).
- E. Mossel, R. O'Donnell, and K. Oleszkiewicz, "Noise stability of functions with low influences: Invariance and optimality," *Ann. Math.*, vol. 171, pp. 295–341, 2010.
- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails," *Proc. IEEE Conf. Comput. Complexity (CCC)*, 2012.
- T. A. Courtade and G. R. Kumar, "Which Boolean functions maximize mutual information on noisy inputs?" *IEEE Trans. Inf. Theory*, vol. 60, no. 8, pp. 4515–4525, Aug. 2014.
- S. Heilman, E. Mossel, and J. Neeman, "Standard simplices and pluralities are not the most noise stable," *Israel J. Math.*, 2016; S. Heilman and A. Tarter, "Three candidate plurality is stablest for small correlations," 2021.
- G. Pichler, P. Piantanida, and G. Matz, "Dictator functions maximize mutual information," *Ann. Appl. Probab.*, 2018.
- L. Yu, "On the $\Phi$-stability and related conjectures," *Probab. Theory Relat. Fields*, vol. 186, pp. 1045–1080, 2023 (arXiv:2104.08740).
- P. Kamath, R. Kumar, and P. Manurangsi, "When majority fails: Tight bounds for correlation distillation conjectures," arXiv preprint, Apr. 2026 (erasure-channel NICD / MLS).
- P. Gao and J. Qian, "Fourth-moment geometry of Rademacher sums," arXiv preprint, Aug. 2026 ($L_p$ moments for $p \ge 3$; distinct from the $L_1$ fourth-power Gaussian comparison used here).
- A. Javanmard, V. Mirrokni, and D. P. Woodruff, "A proof of the symmetric $q$-stability conjecture for Boolean functions on $[1/2, 9]$," arXiv:2612.11578, Dec. 2026.

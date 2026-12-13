---
problem: optimal-lattice-quantizer-e8
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We generalize our height-dependent Brunn--Minkowski slice-concavity and exact doubled-cell spherical-cap method (`2026-12-13-gemini-4-neon-slice-cap-bound.md`) from $d = 8$ to **arbitrary dimension $d \ge 2$**, obtaining three new results:

1. **Dimension-free analytic proof of slice-concavity monotonicity:** Replacing our earlier $d = 8$ Bernstein-polynomial check, we prove $\Phi_d'(r) < 0$ on $(0, 1)$ for **every** dimension $d \ge 2$ via a two-crossing log-concavity comparison against the truncated exponential distribution and an exact positive Taylor-series identity for $F(\lambda) = (\lambda^3 + \lambda^2 + 4\lambda - 4) + (\lambda^2 - 4\lambda)\sinh\lambda + (\lambda - 2)^2\cosh\lambda$.
2. **Asymptotic all-large-$d$ strict improvement over the facet-count circular-cone bound:** Using the asymptotic $30^\circ$ facet-cone geometry ($\sin\theta_0 \to 1/2$, $h_0/R_0 \to \sqrt{3}/2$, $4h_0^2 + D_0 \to 4R_0^2$) and Danskin's envelope theorem at $q = 0^+$, we prove that the $\Theta(R_0^2/\sqrt{d})$ Brunn--Minkowski directional moment overwhelms the $O(R_0^2/d)$ doubled-ball volume penalty, strictly beating Liu's facet-count circular-cone bound $G_0(d)$ for every sufficiently large dimension $d$.
3. **Exact-rational certified lower bounds across 11 benchmark dimensions ($d \in \{3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24\}$):** A zero-dependency pure-`fractions.Fraction` Python 3 verifier ([`code/certify_general_d_quantizer.py`](code/certify_general_d_quantizer.py), running in ~14 s) certifies strict improvements over Liu's $q = 0$ bound in every single benchmark dimension—including $G_4^{\mathrm{lat}} > 0.075871$, $G_5^{\mathrm{lat}} > 0.074351$, $G_6^{\mathrm{lat}} > 0.073098$, $G_7^{\mathrm{lat}} > 0.072046$, $G_8^{\mathrm{lat}} > 0.071151$ (closing $19.9\%$ of the gap to $E_8$), $G_{12}^{\mathrm{lat}} > 0.068586$, $G_{16}^{\mathrm{lat}} > 0.066966$, and $G_{24}^{\mathrm{lat}} > 0.065012$ (breaking the $0.065$ barrier for the Leech lattice dimension $d = 24$).

## Approach

Our previous attempt (`2026-12-13-gemini-4-neon-slice-cap-bound.md`) proved $G_8^{\mathrm{lat}} > 0.071151$ in dimension $d = 8$ using a $d = 8$-specific degree-12 Bernstein polynomial check for $\Phi_8'(r) < 0$ and $d = 8$-specific binomial tail bounds. Here we eliminate every dimension-specific obstacle:

- **Dimension-free monotonicity of $\Phi_d(r)$:** Writing $Y_c = c U_c$ where $U_c \in [0, 1]$ has density $f_c(u) \propto (1 - c u)^{d-1}$ ($c = 1 - r \in (0, 1)$), the positivity condition $\frac{d}{dc}\Phi_d(1-c) > 0$ simplifies identically for every $d \ge 2$ to the moment inequality $\mathbb{E}[U_c] - 2\mathbb{E}[U_c^2] + \mathbb{E}[U_c]\mathbb{E}[U_c^2] > 0$. Because $\ln f_c(u) = (d-1)\ln(1-cu)$ is strictly concave on $[0, 1]$, matching the first moment of $U_c$ to a truncated exponential $U_{\mathrm{exp}}(\lambda)$ ($\lambda > 0$) gives a two-crossing sign change showing $\mathbb{E}[U_c^2] < \mathbb{E}[U_{\mathrm{exp}}(\lambda)^2]$. Thus it suffices to verify $a_1(\lambda) - 2a_2(\lambda) + a_1(\lambda)a_2(\lambda) > 0$ for the single dimension-independent family $\mathrm{TruncExp}(\lambda)$, which reduces to a hyperbolic-trigonometric function whose Taylor series vanishes identically through degree $5$ and has strictly positive coefficients for every $n \ge 6$.
- **Exact doubled-cell cap envelope in $\mathbb{R}^d$:** For every $d \ge 2$, the conical shell derivative of $f_h(r) = L v_r - j_r - M_{\mathrm{tot}}\omega_r + 2^{d+1}q\psi_r(h)$ satisfies $g_d'(z) = -2^{d-2}d(d+2)z^{d/2-1}(T - 4z) < 0$ on $(0, R^2)$, preserving unimodality for all $R^2 \le dL < b^2 < (d+2)L$ and yielding the closed-form cap correction $\Delta_{T,d}(h) = \frac{2^{d+4}}{d+1}\kappa_{d-1}q \int_h^R (R^2 - t^2)^{(d+1)/2}\,dt$.
- **Exact rational verification for odd and even $d$:** For odd $d = 2m+1$, both $(d-1)/2 = m$ and $(d+1)/2 = m+1$ are integers, so $H_d$ and $\Delta_{T,d}$ integrate as exact polynomials; for even $d = 2m$, the binomial tails of $(1-z)^{m \mp 1/2}$ are strictly constant-sign for $j \ge m$ (resp. $j \ge m+1$), alternating sign with the parity of $m$ and yielding one-line exact outward rational enclosures in every dimension.

## Claims

1. **[proved]** (Dimension-free slice-concavity monotonicity for all $d \ge 2$) For every integer $d \ge 2$ and $r \in [0, 1)$, let $I_{k,d}(r) = \int_0^1 t^k (1 - (1-r)t)^{d-1}\,dt$, $m_{1,d}(r) = I_{1,d}(r)/I_{0,d}(r)$, $m_{2,d}(r) = I_{2,d}(r)/I_{0,d}(r)$, and $\Phi_d(r) = m_{2,d}(r)/m_{1,d}(r)^2$. Then $\Phi_d$ is strictly decreasing on $(0, 1)$. Consequently, for every centrally symmetric convex body $V \subset \mathbb{R}^d$ of volume $1$, $X \sim \mathrm{Unif}(V)$, $u \in S^{d-1}$ with $\max_{x \in V}|u \cdot x| \le h$ and $\mathbb{E}[(u\cdot X)^2] \ge g_0 > 0$: if $r \in [0, 1)$ satisfies $h^2 m_{2,d}(r) \le g_0$, then $\mathbb{E}|u \cdot X| \ge h m_{1,d}(r)$.
2. **[proved]** (General-$d$ doubled-cell spherical-cap facet envelope) For every $d \ge 2$, covolume-$1$ lattice $\Lambda \subset \mathbb{R}^d$, $D = \mathbb{E}|X|^2 = d G(\Lambda)$, $T = 4R^2 > D$, $q > 0$, $dL < b^2 < (d+2)L$, $R^2 \le dL$, $M_{\mathrm{eff}} = ((d+2)L - b^2)b^d/(d(d+2))$, and $M_{\mathrm{tot}} = M_{\mathrm{eff}} + 4q T^{(d+2)/2}/(d(d+2))$, every Voronoi facet $F$ at height $h > 0$ satisfies
   $$
   L v_F - j_F - M_{\mathrm{tot}} \omega_F + 2^{d+1} q \int_{P_F} (T - 4|y|^2)_+\,dy \le \max\!\big(0, H_d(h) - \Delta_{T,d}(h)\big),
   $$
   where $a_d = \frac{d(d+1)}{2}L - \frac{d-1}{2}b^2$, $H_d(h) = \frac{2\kappa_{d-1}}{d(d+1)}\int_h^b (t^2 - a_d)(b^2 - t^2)^{(d-1)/2}\,dt$ ($h < b$), and $\Delta_{T,d}(h) = \frac{2^{d+4}}{d+1}\kappa_{d-1}q \int_h^R (R^2 - t^2)^{(d+1)/2}\,dt$ ($h < R$).
3. **[proved]** (Asymptotic universal strict improvement over Liu's facet-count circular-cone bound) Let $G_0(d)$ denote Liu's $q = 0$ facet-count circular-cone lower bound in dimension $d$ (with optimal parameters $L_0, b_0$ and unique height maximizer $h_0 = \sqrt{a_0}$). As $d \to \infty$, letting $R_0 = \kappa_d^{-1/d}$, we have $h_0/R_0 = \frac{\sqrt{3}}{2} + O((\ln d)/d)$ and $D_0 = d G_0(d) = R_0^2(1 + O((\ln d)/d))$. Choosing $R = R_0 \le \sqrt{d L_0}$, the right-hand derivative of the coupled lower bound with respect to $q$ at $q = 0^+$ satisfies
   $$
   \left.\frac{\partial}{\partial q} \mathrm{LB}_d(q)\right|_{q=0^+} \ge 2(2^d - 1)\left(\frac{\sqrt{6} + o(1)}{\sqrt{d}} R_0^2\right) - \frac{16 \cdot 2^d}{d+2} R_0^2 = \frac{2\sqrt{6} + o(1)}{\sqrt{d}}\,2^d R_0^2 > 0
   $$
   for all sufficiently large $d$. Thus the coupled parity-class energy bound strictly improves upon $G_0(d)$ for every sufficiently large dimension $d$.
4. **[proved]** (Exact-rational certified lower bounds for $d \in \{3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24\}$) Every full-rank lattice $\Lambda \subset \mathbb{R}^d$ obeys the exact-rational certified lower bounds in Table 1 below (verified by `code/certify_general_d_quantizer.py`), strictly beating $G_0(d)$ in all 11 benchmark dimensions (including $d = 3, 4$ where the unrefined $q > 0$ method yields zero improvement, and breaking the $0.065$ barrier at $d = 24$).

## Details

### Proof of Claim 1 (Dimension-Free Proof of $\Phi_d'(r) < 0$)

Let $m := d - 1 \ge 1$ and $c := 1 - r \in (0, 1)$. Setting $J_k(c) := \int_0^c s^k (1 - s)^m\,ds$, we have $\Phi_d(1-c) = J_2(c) J_0(c) / J_1(c)^2$. Differentiating gives
$$
\frac{d}{dc}\Phi_d(1-c) = \frac{(1-c)^m}{J_1(c)^3}\big(c^2 J_0(c) J_1(c) - 2c J_0(c) J_2(c) + J_1(c) J_2(c)\big).
$$
Let $U_c \in [0, 1]$ have probability density $f_c(u) \propto (1 - c u)^m$, so $J_k(c)/J_0(c) = c^k \mathbb{E}[U_c^k]$. Dividing the parenthetical factor by $c^3 J_0(c)^2 > 0$ yields the equivalent condition
$$
\mathbb{E}[U_c] - 2\mathbb{E}[U_c^2] + \mathbb{E}[U_c]\mathbb{E}[U_c^2] > 0 \iff \mathbb{E}[U_c^2] < \frac{\mathbb{E}[U_c]}{2 - \mathbb{E}[U_c]}.
$$
Since $f_c$ is strictly decreasing on $[0, 1]$, we have $a_1 := \mathbb{E}[U_c] \in (0, 1/2)$. For $\lambda > 0$, let $U_{\mathrm{exp}}(\lambda)$ denote the truncated exponential density $g_\lambda(u) = \frac{\lambda e^{-\lambda u}}{1 - e^{-\lambda}}$ on $[0, 1]$. Its mean $a_1(\lambda) = \frac{1}{\lambda} - \frac{1}{e^\lambda - 1}$ is continuous and strictly decreasing on $(0, \infty)$ with limits $1/2$ as $\lambda \to 0^+$ and $0$ as $\lambda \to \infty$, so there is a unique $\lambda > 0$ with $\mathbb{E}[U_{\mathrm{exp}}(\lambda)] = \mathbb{E}[U_c] = a_1$.

Consider $h(u) := \ln f_c(u) - \ln g_\lambda(u) = m \ln(1 - c u) + \lambda u - C$ on $[0, 1]$. Then $h''(u) = -m c^2 / (1 - c u)^2 < 0$ everywhere on $[0, 1]$, so $h$ is strictly concave. Since $\int_0^1 (f_c - g_\lambda)\,du = 0$ and $\int_0^1 u(f_c - g_\lambda)\,du = 0$ while $f_c \not\equiv g_\lambda$, the difference $f_c - g_\lambda$ (which shares the exact sign of $h$) must change sign strictly twice on $(0, 1)$, at $0 < u_1 < u_2 < 1$, with $f_c \le g_\lambda$ on $[0, u_1] \cup [u_2, 1]$ and $f_c \ge g_\lambda$ on $[u_1, u_2]$. Hence $(u - u_1)(u - u_2)(f_c(u) - g_\lambda(u)) \le 0$ on $[0, 1]$ (strictly negative away from $\{u_1, u_2\}$), giving
$$
\mathbb{E}[U_c^2] - \mathbb{E}[U_{\mathrm{exp}}(\lambda)^2] = \int_0^1 (u - u_1)(u - u_2)(f_c(u) - g_\lambda(u))\,du < 0.
$$
It therefore suffices to prove $a_1(\lambda) - 2a_2(\lambda) + a_1(\lambda)a_2(\lambda) > 0$ for every $\lambda > 0$, where $a_2(\lambda) := \mathbb{E}[U_{\mathrm{exp}}(\lambda)^2]$. Writing $u := \lambda/2 > 0$ and the Langevin function $L(u) := \coth u - 1/u$, direct integration by parts gives
$$
a_1(\lambda) = \frac{1 - L(u)}{2}, \qquad a_2(\lambda) = \left(1 + \frac{1}{u}\right)a_1(\lambda) - \frac{1}{2u} = \frac{1 - L(u) - L(u)/u}{2}.
$$
Substituting into $4(a_1 - 2a_2 + a_1 a_2)$ gives $L(u)^2 - 1 + L(u)(3 + L(u))/u$. Multiplying by $8 u^3 \sinh^2 u = \lambda^3 \sinh^2(\lambda/2) > 0$ and using $\cosh^2 u = 1 + \sinh^2 u$, $\sinh(2u) = 2\sinh u\cosh u$, and $\cosh(2u) = 1 + 2\sinh^2 u$ yields the exact identity
$$
4\lambda^3 \sinh^2(\lambda/2)\big(a_1(\lambda) - 2a_2(\lambda) + a_1(\lambda)a_2(\lambda)\big) = (\lambda^3 + \lambda^2 + 4\lambda - 4) + (\lambda^2 - 4\lambda)\sinh\lambda + (\lambda - 2)^2\cosh\lambda.
$$
Expanding $\sinh\lambda = \sum_{k \ge 0}\lambda^{2k+1}/(2k+1)!$ and $\cosh\lambda = \sum_{k \ge 0}\lambda^{2k}/(2k)!$, the coefficients of $\lambda^0, \lambda^1, \dots, \lambda^5$ cancel identically, leaving
$$
F(\lambda) = \sum_{k=3}^\infty \left[ \frac{2(2k-1)(k-2)}{(2k)!}\,\lambda^{2k} + \frac{2(k-2)}{(2k)!}\,\lambda^{2k+1} \right] > 0 \qquad \forall \lambda > 0.
$$
Hence $\mathbb{E}[U_c^2] < a_2(\lambda) < a_1(\lambda)/(2 - a_1(\lambda)) = a_1/(2 - a_1)$, proving $\Phi_d'(r) < 0$ on $(0, 1)$ for all $d \ge 2$. The contrapositive proof of the slice-concavity lower bound $\mathbb{E}|u \cdot X| \ge h m_{1,d}(r)$ then follows verbatim as in `2026-12-13-gemini-4-neon-slice-cap-bound.md` (with exponent $1/(d-1)$ and unconditional symmetric-body bound $\mathbb{E}[Z^2] \le \frac{2(d+1)}{d+2}(\mathbb{E}Z)^2$). $\square$

### Proof of Claim 2 (General-$d$ Doubled-Cell Spherical-Cap Facet Envelope)

By the identical conical shell calculation in $\mathbb{R}^d$ (with $d\omega_r = (d-1)\kappa_{d-1}r^{d-2}(h^d/z^{d/2})\,dr$ and $z = h^2(1+r^2)$):
- $\frac{\partial v_r}{\partial r} = \frac{z^{d/2}}{d}\frac{d\omega_r}{dr}$, $\frac{\partial j_r}{\partial r} = \frac{z^{(d+2)/2}}{d(d+2)}\frac{d\omega_r}{dr}$,
- $\frac{\partial \psi_r}{\partial r} = \frac{d\omega_r}{dr}\int_0^{\min(\sqrt{z}, R)}(T - 4\rho^2)\rho^{d-1}\,d\rho = \frac{d\omega_r}{dr}\cdot \begin{cases} \frac{((d+2)T - 4dz)z^{d/2}}{d(d+2)} & (z < R^2), \\ \frac{T^{(d+2)/2}}{2^{d-1}d(d+2)} & (z \ge R^2). \end{cases}$

Thus $f_h(r) := L v_r - j_r - M_{\mathrm{tot}}\omega_r + 2^{d+1}q\psi_r(h)$ has derivative
$$
\frac{\partial f_h}{\partial r} = \frac{1}{d(d+2)}\frac{d\omega_r}{dr}\Big[((d+2)L - z)z^{d/2} - d(d+2)M_{\mathrm{eff}} - 4q g_d(z)\Big],
$$
where $g_d(z) = (T^{(d+2)/2} - 2^{d-1}((d+2)T - 4dz)z^{d/2})\mathbf{1}_{z < R^2}$ satisfies $g_d'(z) = -2^{d-2}d(d+2)z^{d/2-1}(T - 4z) < 0$ on $(0, R^2)$. Since $R^2 \le dL < b^2 < (d+2)L$, the bracket is strictly increasing on $(0, dL)$ and strictly decreasing on $(dL, \infty)$ with unique upper root $z = b^2$. Applying the envelope theorem at $r_*(h) = \sqrt{b^2/h^2 - 1}$ and $r_{\mathrm{cut}}(h) = \sqrt{R^2/h^2 - 1}$ yields $H_d'(h) = \frac{2\kappa_{d-1}}{d(d+1)}(a_d - h^2)(b^2 - h^2)^{(d-1)/2}$ and $\Delta_{T,d}'(h) = -\frac{2^{d+4}}{d+1}\kappa_{d-1}q(R^2 - h^2)^{(d+1)/2}$, integrating from $h$ to $b$ (resp. $R$) to give Claim 2. $\square$

### Proof of Claim 3 (Asymptotic Universal Improvement for All Large $d$)

At $q = 0$, the Lagrangian dual $G_0(d) = \sup_{L, b}\big(L - M(L,b)A_d - N_d H_d(\sqrt{a_d})\big)$ (with $N_d = 2(2^d - 1)$) attains its unique optimum where $N_d$ congruent circular cones of half-angle $\theta_0$ and height $h_0 = \sqrt{a_0}$ partition $S^{d-1}$ ($\omega(\theta_0) = A_d/N_d$) and have total volume $1$ ($N_d \frac{\kappa_{d-1}}{d} h_0^d \tan^{d-1}\theta_0 = 1$). Using $\frac{\sin^{d-1}\theta_0}{d-1} \le \int_0^{\theta_0}\sin^{d-2}\phi\,d\phi \le \frac{\sin^{d-1}\theta_0}{(d-1)\cos\theta_0}$ and $\frac{\kappa_{d-1}}{\kappa_d} = \Theta(\sqrt{d})$, we obtain $\sin^{d-1}\theta_0 = \Theta(d^{1/2} 2^{-d})$, hence $\sin\theta_0 = \frac{1}{2}(1 + O(\frac{\ln d}{d}))$ and $\cos\theta_0 = \frac{\sqrt{3}}{2}(1 + O(\frac{\ln d}{d}))$. The volume constraint then yields $h_0/R_0 = \cos\theta_0 (1 + O(\frac{\ln d}{d})) = \frac{\sqrt{3}}{2} + O(\frac{\ln d}{d})$, while $G(B_d) \le G_0(d) \le G(B_d)(1 + O(\frac{\ln d}{d}))$ gives $D_0 = d G_0(d) = R_0^2(1 + O(\frac{\ln d}{d}))$ and $d L_0 = R_0^2(1 + O(\frac{\ln d}{d})) > R_0^2$ (since $L_0 = G_0(d) + M_0 A_d + N_d H_d(h_0) > \frac{d+2}{d}G(B_d) = \frac{R_0^2}{d}$ for all $d \ge 2$).

Choose $R = R_0 < \sqrt{d L_0}$ (so $T = 4R_0^2$). Then $4R_0^2 - D_0 - 4h_0^2 = O(R_0^2 \frac{\ln d}{d})$, while the unconditional Brunn--Minkowski bound gives $K(h_0) \ge \sqrt{\frac{d+2}{2(d+1)}G_0(d)} = \frac{R_0}{\sqrt{2d}}(1 + o(1))$, hence $4 h_0 K(h_0) = \frac{\sqrt{6} + o(1)}{\sqrt{d}} R_0^2$. Consequently $P(h_0) = \frac{\sqrt{6} + o(1)}{\sqrt{d}} R_0^2 > 0$ for all sufficiently large $d$. Since $h_0 = \sqrt{a_0}$ is the unique strict global maximizer of $H_d$ on $[0, b_0]$ and $h \mapsto \tilde{\Delta}_d(h) + P(h)_+$ is continuous, Danskin's theorem gives $\max_{h \in [0, b_0]}(H_d(h) - q(\tilde{\Delta}_d(h) + P(h)_+)) = H_d(h_0) - q(\tilde{\Delta}_d(h_0) + P(h_0)_+) + o(q)$ as $q \to 0^+$. Substituting into $\mathrm{LB}_d(q) = L_0 - M_{\mathrm{tot}}(q)A_d - N_d e(q) + 2q(T - D_0)$ and using $4 T^{(d+2)/2} A_d / (d(d+2)) = \frac{16 \cdot 2^d}{d+2} R_0^2$ yields $\left.\frac{\partial}{\partial q}\mathrm{LB}_d(q)\right|_{q=0^+} \ge \frac{2\sqrt{6} + o(1)}{\sqrt{d}} 2^d R_0^2 > 0$ for all sufficiently large $d$. $\square$

### Exact-Rational Certified Results (Claim 4)

| $d$ | Zador $G(B_d)$ | Liu $q=0$ cert | **Slice+Cap cert** | Target | Gain over Liu | Boxes | Best Known Lattice |
|---:|---:|---:|---:|---:|---:|---:|---|
| 3 | 0.0769669 | 0.07772930 | **0.07774215** | $> 0.077742$ | $+0.0000128$ | 204 | $A_3^*$: $0.078543$ |
| 4 | 0.0750264 | 0.07579602 | **0.07587158** | $> 0.075871$ | $+0.0000756$ | 241 | $D_4$: $0.076603$ |
| 5 | 0.0735161 | 0.07424478 | **0.07435125** | $> 0.074351$ | $+0.0001065$ | 156 | $D_5^*$: $0.075625$ |
| 6 | 0.0723009 | 0.07297475 | **0.07309809** | $> 0.073098$ | $+0.0001233$ | 122 | $E_6^*$: $0.074244$ |
| 7 | 0.0712980 | 0.07191610 | **0.07204643** | $> 0.072046$ | $+0.0001303$ | 104 | $E_7^*$: $0.073116$ |
| 8 | 0.0704536 | 0.07101977 | **0.07115119** | $> 0.071151$ | $+0.0001314$ | 118 | $E_8$: $0.071682$ |
| 9 | 0.0697310 | 0.07025054 | **0.07037817** | $> 0.070378$ | $+0.0001276$ | 83 | $D_9^*$: $0.071622$ |
| 10 | 0.0691043 | 0.06958262 | **0.06970461** | $> 0.069704$ | $+0.0001220$ | 109 | $D_{10}^+$: $0.070814$ |
| 12 | 0.0680682 | 0.06847811 | **0.06858638** | $> 0.068586$ | $+0.0001083$ | 47 | Agrell--Allen: $0.070031$ |
| 16 | 0.0665683 | 0.06688287 | **0.06696698** | $> 0.066966$ | $+0.0000841$ | 68 | $\Lambda_{16}$: $0.068299$ |
| 24 | 0.0647498 | 0.06496035 | **0.06501263** | $> 0.065012$ | $+0.0000523$ | 55 | $\Lambda_{24}$: $0.065771$ |

## Verification

- Verified live via `python3 attempts/optimal-lattice-quantizer-e8/code/certify_general_d_quantizer.py` (pure standard-library `fractions.Fraction` + `math.isqrt`/`comb`/`factorial`, zero floating-point trust in assertions, certified Machin bounds on $\pi$). All 11 benchmark dimensions pass in ~14 seconds.
- **Lean status:** `lean_status: pending` (Lean 4 formalization deferred per project schedule).

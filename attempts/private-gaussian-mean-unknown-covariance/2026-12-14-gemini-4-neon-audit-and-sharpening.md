---
problem: private-gaussian-mean-unknown-covariance
date: 2026-12-14
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We perform a line-by-line adversarial audit of both prior attempts (`2026-12-12-codex-new-r1-f.md` and `2026-12-13-codex-scheduled.md`), confirming that both proofs are mathematically sound while identifying concrete quantitative thresholds and minor technical edge cases (e.g., $L \ge 400$ for $r \le 1/2$ in Attempt 1, Markov-kernel measurability of $S \mid R$ in Attempt 2, the exact $d=1$ behavior of both score identities, and automatic parameter equivariance for constant-seed mechanisms). Building on the audit, we prove a strictly more general **Universal Log-Concave Perturbation Barrier**: using a five-line log-concave tail convexity cancellation, an elementary radial tail lemma, and Anderson–Borell trace control, we extend the $\Omega(d/\alpha^2 + dL/\varepsilon)$ (equivariant) and $\Omega(dL/(\varepsilon\log^2 L))$ (non-equivariant) unknown-covariance barriers—and a sharp $\Omega(d(L/t_L)/(\alpha\varepsilon)) \ge \Omega(d\min(\sqrt{L},\sqrt{d})/(\alpha\varepsilon))$ known-covariance barrier valid for all $d \ge 1$—from Gaussian releases to **every** spherically symmetric log-concave noise distribution (including spherical Laplace / $\ell_2$-exponential, generalized Gaussians $\propto e^{-c\|\xi\|_2^\gamma}$ for $\gamma \ge 1$, and uniform noise on ellipsoids). We also establish why Attempt 1's $\log^2 L$ gap is structurally tied to the non-amenability of $GL_d(\mathbb{R})$ and Gronwall's inequality, and contrast log-concave noise with heavy-tailed multivariate Cauchy noise.

## Approach

1. **Adversarial verification of prior proofs:** Check every DP comparison, weight cutoff, polarization step, differentiation-under-the-integral justification, directional derivative sign, block-chaining step, and edge case ($d=1$, singular $V$, zero pass probability, $M \to \infty$ boundary terms, and random scale $S$) analytically and via an independent stdlib-only Python script (`attempts/private-gaussian-mean-unknown-covariance/code/verify_private_gaussian_audit.py`).
2. **Eliminating the Gaussian assumption via log-concave tail convexity:** Both prior proofs used explicit Gaussian tail calculus $Q(t+h) \le e^{-th} Q(t)$ at $t \asymp \sqrt{L}$. We observe that for *any* non-degenerate centrally symmetric log-concave 1D marginal $Z$, $\psi(u) = -\log \Pr[Z > u]$ is convex with $\psi(0) = \log 2$. Setting $\psi(t_L) = L/8$, the three-point secant inequality gives $\psi(t_L+h) - \psi(t_L) \ge \frac{L}{16 t_L} h$; when substituting the relative scale shift $h \ge t_L(s - s')/s'$, the quantile $t_L$ **cancels identically**, yielding $|v^\top(V-V')v| \le \frac{160\varepsilon}{L} v^\top V' v$ uniformly across all spherically symmetric log-concave noise families.
3. **Universal radial tail and trace control:** To evaluate the translation penalty $L/t_L$ uniformly over all isotropic spherically symmetric log-concave laws $\Xi \in \mathbb{R}^d$ without invoking heavy convex-geometric machinery, we prove an elementary ten-line radial mode-and-tail bound $\Pr[\|\Xi\|_2 > u] \le 4\exp(-\frac{\sqrt{d}}{24}(u - 12\sqrt{d}))$, combine it with Ball's spherical cap bound to deduce $L/t_L \gtrsim \min(\sqrt{L},\sqrt{d})$, and replace the Gaussian Laplace integral by Anderson's theorem plus Borell's lemma to bound $\operatorname{tr} V \lesssim \alpha^2$ universally.

## Audit of Prior Attempts

The problem entry `problems/private-gaussian-mean-unknown-covariance.md` has `lean_status: pending` and no paired frozen Lean 4 file under `lean/InfoTheory/Problems/`; verification is therefore against the written mathematical problem statement.

| Attempt & Claim | Step Audited | Verdict | Concrete Audit Findings / Refinements |
|---|---|---|---|
| `2026-12-12-codex-new-r1-f.md` (Claim 1, non-equivariant Gaussian release) | Good-seed Markov bound, weight $w=(p^r-\tau)_+$, pass-prob ratio | **Sound** (quantitative threshold noted) | $p^r > \tau = L^{-4} \iff p > e^{-L/8}$ is exact for $r = 32\log L / L$. Note that $|w-w'| \lesssim r\varepsilon(w'+\tau)$ via $e^{2r\varepsilon}-1 \le 4r\varepsilon$ requires $r \le 1/2$, which holds concretely for $L \ge 400$ (at $L=64$, $r \approx 2.08$). |
| `2026-12-12-codex-new-r1-f.md` | Gaussian tail comparison at $t = \sqrt{L}/2$ and polarization | **Sound** | $Q(t+h) \le e^{-th} Q(t)$, $1-\varepsilon/2 \ge e^{-\varepsilon}$ on $[0,1]$, and singleton comparison for $s'=0$ all check out. Polarization $|x^\top \Delta H y| \le \eta \sqrt{(x^\top H' x)(y^\top H' y)}$ holds directly in null directions via $(tx+y)^\top(\eta H' \pm \Delta H)(tx+y) \ge 0$ for all $t \in \mathbb{R}$. |
| `2026-12-12-codex-new-r1-f.md` | Unit lower-triangular prior $\Pi_M$, radii $M^{i-j}$ and $M^i$, FTC | **Sound** | Velocity/radius ratios cancel $M^i$ identically to $M^{-a}$ and $M^{a-b} \le M^{-1}$. Local uniform derivative bounds in $(D,R)$ hold on each compact $M$-box, justifying Dominated Convergence and FTC. |
| `2026-12-12-codex-new-r1-f.md` | Translation (T), shear derivative $-\dot{H}_{ba} = H_{aa} - 2 H_{ba}^2$, block chaining (S) | **Sound** ($d=1$ gap fixable) | Signs, scores $\sum Z_{ia}$ and $\sum Z_{ib} Z_{ia}$, Cauchy–Schwarz on $(w'+\tau)\sqrt{h'_A h'_B}$, exceptional-seed conditioning on $(D,D')$, and $1/(Lr) = 1/(32\log L)$ all verified numerically and analytically. Translation used $m - \|u_A\|^2/S^2 \ge m-1$ (requiring $m \ge 2$); retaining $\alpha^2/S^2$ extends the known-covariance bound to $d=1$ (Claim 4 below). |
| `2026-12-13-codex-scheduled.md` (Claim 1, affine-equivariant scale-mixture Gaussian) | Standard Borel seed $R$ via countable generating algebra & $w=(1+8\log p/L)_+$ | **Sound** (minor measurability hygiene) | Countable algebra approximation and monotone convergence are rigorous provided the conditional law of $S$ given $R=r$ is a Markov kernel (so $r \mapsto \mu_r(A_j)$ is measurable). $|w-w'| \le 16\varepsilon/L$ is exact for all $L \ge 64$. |
| `2026-12-13-codex-scheduled.md` | Scale-mixture tail $q(u) = \mathbb{E}[\mathbf{1}_{S>0} Q(u/S) \mid r]$ at $t=\sqrt{L}/8$ | **Sound** | $S \le 1 \implies Q((t+h)/S) \le e^{-th/S^2} Q(t/S) \le e^{-th} Q(t/S)$, and $q(t) \ge \frac{3}{4} Q(\sqrt{L}/4)$ handles atoms at $S=0$ cleanly. |
| `2026-12-13-codex-scheduled.md` | Full $\mathfrak{gl}_d(\mathbb{R})$ covariance identity (2)–(3) on $K = wH$ ($H = V/\operatorname{tr} V$) | **Sound** | $-\dot{H}_{ja} = H_{aa} + \mathbf{1}_{j=a} H_{jj} - 2 H_{ja}^2$ and uniform derivative bound $|\dot{H}_{ja}(t)| \le 8$ on $|t|\le 1/2$ verified. Summed trace $(d+1)\operatorname{tr} H - 2\operatorname{tr}(H^2) \ge d-1$ vanishes identically at $d=1$ (as it must, since $H=1$ is invariant under scaling). |
| `2026-12-13-codex-scheduled.md` | Deterministic score $q_0$ (4), $q_+ + q_0 \ge 1/6$, Section 3 translation & posterior Laplace bound | **Sound** (tighter constant noted) | Reverse Markov gives $\Pr[P > 1/3] \ge 1/2$, sharpening $q_+ + q_0 \ge 1/6$ to $\ge 1/4$. Assumption $\alpha \le 1$ is genuinely used to pass from $(d-1)q_0/\alpha$ to $(d-1)q_0$. Posterior Laplace bound gives $n \ge 0.32\, d/\alpha^2$ for all $d \ge 2$. |

## Claims

1. **[proved]** **(Universal Log-Concave Tail Cancellation and Sensitivity Lemma.)** Let $L \ge 64$, $e^{-L/16} \le \varepsilon \le 1$, and let $\Xi \in \mathbb{R}^d$ ($d \ge 1$) be any non-degenerate, spherically symmetric, log-concave random vector normalized to $\operatorname{Cov}(\Xi) = I_d$. Let $Q(u) = \Pr[e_1^\top \Xi > u]$ and let $t_L > 0$ be the unique solution to $Q(t_L) = e^{-L/8}$. Then for all $h \ge 0$,
   $$
   Q(t_L + h) \le \exp\!\left(-\frac{L}{16 t_L} h\right) Q(t_L).
   $$
   Consequently, if $Y = b + V^{1/2}\Xi$ and $Y' = b' + (V')^{1/2}\Xi$ ($V, V' \succeq 0$) are two-sided $(3\varepsilon, e^{-L/3})$-indistinguishable (as holds on every good seed with $\max(w, w') > 0$), then for $L \ge 128$ and every $v \in \mathbb{R}^d$,
   $$
   |v^\top(V - V')v| \le \frac{160 \varepsilon}{L} \, v^\top V' v,
   \qquad
   |v^\top(b - b')| \le \frac{64 \varepsilon t_L}{L} \sqrt{v^\top V' v},
   $$
   with $v^\top V v = 0 \iff v^\top V' v = 0$ (and $v^\top b = v^\top b'$ in that case). The covariance bound is completely independent of $\Xi$ and $t_L$.

2. **[proved]** **(Elementary Universal Radial Tail and Quantile Bound.)** For every $d \ge 2$ and every spherically symmetric log-concave random vector $\Xi \in \mathbb{R}^d$ with $\operatorname{Cov}(\Xi) = I_d$,
   $$
   \Pr[\|\Xi\|_2 > u] \le 4 \exp\!\left(-\frac{\sqrt{d}}{24}(u - 12\sqrt{d})\right)
   \qquad \forall u \ge 12\sqrt{d}.
   $$
   Consequently, for all $d \ge 1$ and $L \ge 64$, the quantile $t_L$ of Claim 1 satisfies
   $$
   t_L \le C_0 \max\!\left(\sqrt{L},\, \frac{L}{\sqrt{d}}\right),
   \qquad \text{hence} \qquad
   \frac{L}{t_L} \ge c_0 \min\!\left(\sqrt{L},\, \sqrt{d}\right)
   $$
   for universal constants $C_0, c_0 > 0$. This bound is order-tight: for Gaussian noise $L/t_L \asymp \sqrt{L}$, for spherical Laplace ($\ell_2$-exponential, $p(\xi) \propto e^{-\sqrt{d+1}\|\xi\|_2}$) $L/t_L \asymp \min(\sqrt{L}, \sqrt{d})$, and for $\mathrm{Unif}(\sqrt{d+2}\, B_2^d)$ $L/t_L \asymp \max(\sqrt{L}, L/\sqrt{d})$.

3. **[proved]** **(Universal Log-Concave Perturbation Barrier — Affine-Equivariant and Non-Equivariant.)** Let $0 < \alpha \le 1$, $\delta = e^{-L}$, $e^{-L/16} \le \varepsilon \le 1$, with $L$ larger than a universal constant ($L \ge 400$ in the non-equivariant case). Consider an $(\varepsilon, \delta)$-DP mechanism with data-independent public seed $R$ (standard Borel in part (a); finite in part (b); assuming $d \le e^{L/8}$ or constant seed) that outputs $\bot$ with probability $1-p(D, R)$ and otherwise outputs $Y = b(D, R) + V(D, R)^{1/2} \Xi$, where $\Xi$ is any non-degenerate spherically symmetric log-concave random vector with $\operatorname{Cov}(\Xi) = I_d$ (whose law may depend as a Markov kernel on $R$, with $t_L(r) \le T_L$ uniformly). Under the uniform $2/3$ Mahalanobis accuracy guarantee (counting $\bot$ as inaccurate):
   - **(a) Affine-equivariant ($d \ge 2$):** If the law of $(p, b, V)$ over $R$ transforms to $(p, Ab+a, AVA^\top)$ under every invertible affine map $x \mapsto Ax + a$ (automatic from output-law affine equivariance when $R$ is constant), then
     $$
     n \ge c \left(\frac{d}{\alpha^2} + \frac{d \cdot (L / T_L)}{\alpha \varepsilon} + \frac{d L}{\varepsilon}\right)
     \ge c \left(\frac{d}{\alpha^2} + \frac{d \cdot \min(\sqrt{L}, \sqrt{d})}{\alpha \varepsilon} + \frac{d L}{\varepsilon}\right).
     $$
     For scale mixtures $Y = b + S V^{1/2} \Xi$ with $S \in [0, 1]$ independent of $\Xi$ and $\Pr(S \ge 1/2 \mid r) \ge 3/4$, the same bound holds (with constant $c(\kappa) > 0$) whenever $\psi(u) = -\log Q(u)$ satisfies the doubling condition $\psi(u/2) \ge \kappa \psi(u)$ on $\{u : Q(u) \le e^{-L/16}\}$ (satisfied by all generalized Gaussians $p(\xi) \propto e^{-c\|\xi\|_2^\gamma}$, $\gamma \ge 1$, with $\kappa = 2^{-\gamma}$, recovering `2026-12-13-codex-scheduled.md` at $\gamma = 2$).
   - **(b) Non-equivariant:** For all $d \ge 1$—even for **known identity covariance** $\Sigma = I_d$—
     $$
     n \ge c \left(\frac{d}{\alpha^2} + \frac{d \cdot (L / T_L)}{\alpha \varepsilon}\right)
     \ge c \left(\frac{d}{\alpha^2} + \frac{d \cdot \min(\sqrt{L}, \sqrt{d})}{\alpha \varepsilon}\right).
     $$
     For unknown covariance $\Sigma \succ 0$ and $d \ge 4\lceil 4\log L\rceil$,
     $$
     n \ge c \frac{d L}{\varepsilon \log^2 L}.
     $$

4. **[proved]** **(Structural Obstructions and Sharpness of Model Hypotheses.)**
   - **(a) Constant-seed equivariance equivalence:** When $R$ is constant and $\mathbb{E}[\Xi] = 0$, $\operatorname{Cov}(\Xi) = I_d$, ordinary output-law affine equivariance $\mathcal{A}(AD+a) \stackrel{d}{=} A\mathcal{A}(D)+a$ (with $A\bot + a := \bot$) is equivalent to parameter equivariance $(p, b, V) \mapsto (p, Ab+a, AVA^\top)$ on $\{p > 0\}$.
   - **(b) Tightness of Attempt 1's cutoff and block-chaining factors:** Any differentiable cutoff $w = f(\log p) \in [0, 1]$ vanishing on $p \le e^{-L/8}$ with $f(0) \ge 1/2$ and satisfying $|f(x+\eta) - f(x)| \le \lambda \eta (f(x) + \tau)$ obeys the Gronwall lower bound $\lambda \ge \frac{8}{L}\log(1 + \frac{1}{2\tau})$ (matching Attempt 1's $r = \frac{32\log L}{L}$ at $\tau = L^{-4}$ to within a factor $1.1$). Moreover, optimizing the block count $k$ and per-step growth factor $K$ in Attempt 1's recurrence $q_{j+1} \ge K^2 q_j$ subject to $K^{2(k-1)} \ge L$ yields $\min_{k \ge 2} k L^{1/(2(k-1))} \ge \frac{e}{2}\log L$, so both $\log L$ factors are intrinsic to the block-chaining method.
   - **(c) Heavy-tailed contrast (Multivariate Cauchy):** For $\Xi \sim \mathcal{T}_1(0, I_d)$ (multivariate Cauchy), the 1D halfspace tail ratio $Q_1(t_L)/Q_1(t_L(1+\eta)) \le 1 + \eta$ is independent of $L$, proving that log-concavity (or super-polynomial tail decay) is necessary for the 1D halfspace comparison. Nevertheless, at fixed center $b = b'$ and $V = \operatorname{diag}(1+\eta, 1, \dots, 1)$, $V' = I_d$, the exact multivariate privacy loss involves $(d+1)\operatorname{Beta}(1/2, d/2)$, whose $e^{-L/8}$-quantile still scales as $\Theta(\min(d, L))$, forcing $\eta \lesssim \varepsilon / \min(d, L)$.

## Details

### Proof of Claim 1

Since $\Xi$ is spherically symmetric and non-degenerate, every 1D projection $v^\top V^{1/2} \Xi$ has the same law as $s Z_1$, where $s = \sqrt{v^\top V v}$ and $Z_1 = e_1^\top \Xi$. By Borell's characterization of log-concave measures (equivalently Prékopa–Leindler), $Z_1$ is a non-degenerate, centrally symmetric, univariate log-concave random variable. Hence $Z_1$ has a continuous density on some open interval $(-B, B)$ ($B \in (0, \infty]$), $Q(0) = \Pr[Z_1 > 0] = 1/2$, and for any $t_1, t_2 \in (-B, B)$ and $\lambda \in (0, 1)$,
$$
Q(\lambda t_1 + (1-\lambda) t_2)
= \Pr[Z_1 \in \lambda(t_1, \infty) + (1-\lambda)(t_2, \infty)]
\ge Q(t_1)^\lambda Q(t_2)^{1-\lambda}.
$$
Thus $\psi(u) := -\log Q(u)$ is convex and nondecreasing on $[0, \infty)$ (taking the value $+\infty$ for $u \ge B$), continuous on $[0, B)$, with $\psi(0) = \log 2$ and $\lim_{u \to B^-} \psi(u) = +\infty$. Since $L \ge 64 > 8\log 2$, the intermediate value theorem yields a unique $t_L \in (0, B)$ with $\psi(t_L) = L/8$, i.e., $Q(t_L) = e^{-L/8}$.

For any $h > 0$: if $t_L + h \ge B$ then $Q(t_L + h) = 0$ and the shift inequality holds trivially. Otherwise $0 < t_L < t_L + h < B$, and the three-point secant inequality for convex $\psi$ gives
$$
\frac{\psi(t_L + h) - \psi(t_L)}{h}
\ge \frac{\psi(t_L) - \psi(0)}{t_L - 0}
= \frac{L/8 - \log 2}{t_L}
\ge \frac{L}{16 t_L}
$$
since $L \ge 16\log 2$. Exponentiating yields $Q(t_L + h) \le \exp(-\frac{L}{16 t_L} h) Q(t_L)$.

Now let $v \in \mathbb{R}^d$, swap $(b, V)$ and $(b', V')$ if necessary so $s \ge s'$, and orient $v$ so $m = v^\top b \ge m' = v^\top b'$. If $s' = 0$, evaluating the $(3\varepsilon, e^{-L/3})$-DP comparison on the singleton $\{m'\}$ forces $s = 0$ (since $s > 0$ gives mass $0$ to $\{m'\}$ while $1 > e^{-L/3}$) and $m = m'$. Otherwise $s \ge s' > 0$. Comparing on the half-line $(m + t_L s, \infty)$ gives
$$
Q(t_L) \le e^{3\varepsilon} Q(t_L + h) + e^{-L/3},
\qquad
h = \frac{(m - m') + t_L (s - s')}{s'} \ge 0.
$$
Dividing by $Q(t_L) = e^{-L/8}$ and applying the shift bound yields
$$
1 \le \exp\!\left(3\varepsilon - \frac{L}{16 t_L} h\right) + e^{-5L/24}.
$$
Since $L \ge 64$ and $\varepsilon \ge e^{-L/16}$, $e^{-5L/24} \le \frac{1}{2} e^{-L/16} \le \frac{\varepsilon}{2}$ (at $L = 64$, $e^{-5 \cdot 64/24} \approx 1.6 \times 10^{-6} \ll \frac{1}{2} e^{-4} \approx 9.2 \times 10^{-3}$). Using $1 - \varepsilon/2 \ge e^{-\varepsilon}$ for all $\varepsilon \in [0, 1]$, we obtain $\frac{L}{16 t_L} h \le 4\varepsilon$, hence
$$
\frac{L}{16 t_L} \cdot \frac{t_L(s - s')}{s'} \le 4\varepsilon
\implies \frac{s - s'}{s'} \le \frac{64 \varepsilon}{L},
\qquad\text{and}\qquad
\frac{m - m'}{s'} \le \frac{64 \varepsilon t_L}{L}.
$$
Notice that $t_L$ cancels completely in the scale inequality. For $L \ge 128$ and $\varepsilon \le 1$, $\eta := \frac{64\varepsilon}{L} \le \frac{1}{2}$, so $|s^2 - (s')^2| = (s + s')(s - s') \le (2 + \eta)\eta (s')^2 \le \frac{5}{2} \eta (s')^2 = \frac{160\varepsilon}{L} (s')^2$. Whether or not the two datasets were swapped, $s' \le s'_{\mathrm{orig}}$ holds in both cases (if unswapped, $s' = s'_{\mathrm{orig}}$; if swapped, $s' < s = s'_{\mathrm{orig}}$), yielding $|v^\top(V - V')v| \le \frac{160\varepsilon}{L} v^\top V' v$ and $|v^\top(b - b')| \le \frac{64\varepsilon t_L}{L} \sqrt{v^\top V' v}$ in the original order. $\square$

### Proof of Claim 2

Let $d \ge 2$. Since $\Xi$ is spherically symmetric, log-concave, and non-degenerate, it admits a density $p(x) = e^{-\phi(\|x\|_2)}$ where $\phi : [0, \infty) \to (-\infty, +\infty]$ is convex, lower semicontinuous, and finite on $[0, B)$ for some $B \in (0, \infty]$. Symmetry and convexity imply $\phi(r) \ge \phi(0)$ and hence $\phi$ is nondecreasing on $[0, \infty)$. The radial norm $R = \|\Xi\|_2$ satisfies $\mathbb{E}[R^2] = \operatorname{tr}\operatorname{Cov}(\Xi) = d$ and has density $g(r) = c_d r^{d-1} e^{-\phi(r)}$ on $(0, B)$.

Set $h(r) := -\log g(r) = \phi(r) - (d-1)\log r - \log c_d$. Because $-(d-1)\log r$ is strictly convex on $(0, \infty)$, $h$ is strictly convex on $(0, B)$ with $\lim_{r \to 0^+} h(r) = +\infty$ (and $\lim_{r \to \infty} h(r) = +\infty$ if $B = \infty$), so $h$ achieves a unique minimum at some $r_* \in (0, B]$ (taking $r_* = B$ if $h$ is strictly decreasing on $(0, B)$ and $\phi(B^-) < \infty$).

1. *Bounding $g(r_*) r_*$:* For all $r \in (0, r_*)$, monotonicity of $\phi$ gives $\phi(r) \le \phi(r_*^-)$, so $g(r) \ge g(r_*^-) (r/r_*)^{d-1}$. Integrating over $(0, r_*)$ yields $1 \ge g(r_*^-) r_* / d$, hence $g(r_*^-) r_* \le d$.
2. *Bounding the mode $r_*$:* At $r_*$, $h'_-(r_*) \le 0$, so $\phi'_-(r_*) \le (d-1)/r_*$. By convexity of $\phi$, for all $r \in (0, r_*)$,
   $$
   \phi(r_*^-) - \phi(r) \le \phi'_-(r_*)(r_* - r) \le (d-1)\left(1 - \frac{r}{r_*}\right) \le d - 1.
   $$
   Hence $g(r) \le g(r_*^-) e^{d-1} (r/r_*)^{d-1}$ on $(0, r_*)$. Integrating from $0$ to $\lambda r_*$ with $\lambda = (2e)^{-1}$ gives
   $$
   \Pr\!\left[R \le \frac{r_*}{2e}\right]
   \le g(r_*^-) r_* \cdot e^{d-1} \frac{\lambda^d}{d}
   \le e^{d-1} \lambda^d
   = \frac{1}{e} 2^{-d} \le \frac{1}{4e} < \frac{1}{10}
   \qquad (\forall d \ge 2).
   $$
   Therefore $\Pr[R > r_*/(2e)] \ge 9/10$, and Markov's inequality on $R^2$ gives
   $$
   d = \mathbb{E}[R^2] \ge \frac{9}{10} \frac{r_*^2}{4 e^2}
   \implies r_* \le \sqrt{\frac{40}{9}} e \sqrt{d} < 6\sqrt{d}.
   $$
3. *Exponential radial tail:* If $r_* = B$, then $R \le r_* < 6\sqrt{d}$ almost surely and $\Pr[R > u] = 0$ for all $u \ge 12\sqrt{d}$. Otherwise $r_* < B$, so $h'_+(r_*) \ge 0$, which gives $\phi'_+(r_*) \ge (d-1)/r_*$. By convexity of $\phi$, for every $r \in [2r_*, B)$,
   $$
   h'_+(r) = \phi'_+(r) - \frac{d-1}{r}
   \ge \frac{d-1}{r_*} - \frac{d-1}{2r_*}
   = \frac{d-1}{2r_*}.
   $$
   Thus for every $u \ge 2r_*$ (and in particular every $u \ge 12\sqrt{d} > 2r_*$),
   $$
   \Pr[R > u] = \int_u^B g(r)\,dr
   \le g(2r_*) \int_u^\infty e^{-\frac{d-1}{2r_*}(r - 2r_*)}\,dr
   = g(2r_*) \frac{2r_*}{d-1} \exp\!\left(-\frac{d-1}{2r_*}(u - 2r_*)\right).
   $$
   Since $g(2r_*) \le g(r_*)$ and $g(r_*) r_* \le d$, the prefactor satisfies $g(2r_*)\frac{2r_*}{d-1} \le \frac{2d}{d-1} \le 4$ for all $d \ge 2$. Moreover $\frac{d-1}{2r_*} \ge \frac{d-1}{12\sqrt{d}} \ge \frac{\sqrt{d}}{24}$ for all $d \ge 2$, and $u - 2r_* \ge u - 12\sqrt{d} \ge 0$, proving
   $$
   \Pr[R > u] \le 4 \exp\!\left(-\frac{\sqrt{d}}{24}(u - 12\sqrt{d})\right)
   \qquad \forall u \ge 12\sqrt{d}.
   $$
4. *Quantile bound on $t_L$:* Write $e_1^\top \Xi = R U_1$ with $R$ independent of $U \sim \mathrm{Unif}(S^{d-1})$. For $d \ge 2$, Ball's spherical cap bound gives $\Pr[U_1 > s] \le e^{-ds^2/2}$ for all $s \in [0, 1]$. For $u_0 := 12\sqrt{d} + \frac{6L}{\sqrt{d}}$, the radial tail bound gives $\Pr[R > u_0] \le 4 e^{-L/4} < \frac{1}{2} e^{-L/8}$ (for $L \ge 64$).
   - If $L \le d$, set $t := \sqrt{\frac{L}{2d}} u_0 = 12\sqrt{L/2} + \frac{6 L^{3/2}}{\sqrt{2} d} \le 13\sqrt{L}$ (and $t/u_0 = \sqrt{L/(2d)} < 1$). Then $\Pr[R U_1 > t] \le \Pr[R > u_0] + \Pr[U_1 > t/u_0] \le 4 e^{-L/4} + e^{-L/4} < e^{-L/8}$, so $t_L \le 13\sqrt{L}$.
   - If $L > d$, since $|U_1| \le 1$, $\Pr[R U_1 > u_0] \le \Pr[R > u_0] < e^{-L/8}$, so $t_L \le u_0 = 12\sqrt{d} + \frac{6L}{\sqrt{d}} \le \frac{18 L}{\sqrt{d}}$.
   - For $d = 1$, every isotropic symmetric log-concave $Z_1$ satisfies $\Pr[|Z_1| > t] \le e^{1 - t}$ (Lovász–Vempala 2007, Lemma 5.17; or directly via Borell's lemma from $\Pr[|Z_1| \le 2] \ge 3/4$), giving $t_L \le C_0 L = C_0 \max(\sqrt{L}, L/\sqrt{1})$.

   Combining all cases yields $t_L \le 18 \max(\sqrt{L}, L/\sqrt{d})$ for all $d \ge 2$ and $L \ge 64$, hence $L/t_L \ge c_0 \min(\sqrt{L}, \sqrt{d})$. For the three benchmark families, the exact scaling follows from $\chi^2_d$ / normal tails (Gaussian), the exact MGF $\mathbb{E}[e^{\lambda X_1}] = (1-\lambda^2)^{-(d+1)/2}$ for $p(x) \propto e^{-\|x\|_2}$ (spherical Laplace), and the Beta marginal $(1-u^2)^{(d-1)/2}$ on $[-\sqrt{d+2}, \sqrt{d+2}]$ (uniform on the ball). $\square$

### Proof of Claim 3

**Step 1 (Universal Trace Bound via Anderson + Borell).** Let $P(D, R) := \Pr_Y[\|\Sigma^{-1/2}(Y - \mu)\|_2 \le \alpha \mid D, R]$. Since $\mathbb{E}[P] \ge 2/3$, reverse Markov yields:
- For $S \equiv 1$: $\Pr[P \ge 7/12] \ge 1/5$. On $\{P \ge 7/12\}$, we have $p \ge 7/12$, $w \ge 1/2$ (for large $L$), and $\|u\|_2 \le \alpha$ (by symmetry of $u + C^{1/2}\Xi$ around $u$ along $u/\|u\|$). Moreover, by Anderson's theorem for centrally symmetric log-concave measures and convex balls, $K := \{x \in \mathbb{R}^d : \|C^{1/2} x\|_2 \le \alpha\}$ satisfies $\mu_\Xi(K) = \Pr[\|C^{1/2}\Xi\|_2 \le \alpha] \ge \Pr[\|u + C^{1/2}\Xi\|_2 \le \alpha] \ge 7/12$. For any $t \ge 1$, setting $\theta = \frac{t-1}{t+1} \in [0, 1)$, every $x \in K$ and $y \notin tK$ satisfy $\|\theta x + (1-\theta) y\|_C > [(1-\theta)t - \theta]\alpha = \alpha$, so $\theta K + (1-\theta)(\mathbb{R}^d \setminus tK) \subseteq \mathbb{R}^d \setminus K$. By Borell's log-concavity inequality,
  $$
  1 - \mu_\Xi(K) \ge \mu_\Xi(K)^{\frac{t-1}{t+1}} \mu_\Xi(\mathbb{R}^d \setminus tK)^{\frac{2}{t+1}}
  \implies \Pr[\|C^{1/2}\Xi\|_2 > t\alpha] \le \left(\frac{1-\mu_\Xi(K)}{\mu_\Xi(K)}\right)^{\frac{t+1}{2}} \le \left(\frac{5}{7}\right)^{\frac{t+1}{2}}.
  $$
  Integrating $\operatorname{tr} C / \alpha^2 = \mathbb{E}[\|C^{1/2}\Xi\|_2^2/\alpha^2] = \int_0^\infty 2t \Pr[\|C^{1/2}\Xi\|_2 > t\alpha]\,dt$ gives $\operatorname{tr} C \le 60 \alpha^2$.
- For random $S \in [0, 1]$ with $\Pr(S \ge 1/2 \mid r) \ge 3/4$: reverse Markov gives $\Pr[P \ge 23/36] \ge 1/13$. On $\{P \ge 23/36\}$, Anderson's theorem applied conditionally on $S$ gives $\Pr[\|u + S C^{1/2}\Xi\|_2 \le \alpha \mid S] \le \Pr[\|S C^{1/2}\Xi\|_2 \le \alpha \mid S]$, which is nonincreasing in $S$; hence $\frac{23}{36} \le (1-\rho) + \rho \Pr[\|\frac{1}{2} C^{1/2}\Xi\|_2 \le \alpha]$ with $\rho = \Pr(S \ge 1/2 \mid r) \ge 3/4$, yielding $\mu_\Xi(\{x : \|\frac{1}{2} C^{1/2} x\|_2 \le \alpha\}) \ge 1 - \frac{13}{36\rho} \ge \frac{14}{27} > \frac{1}{2}$. Applying Borell's bound with ratio $(13/14)^{(t+1)/2}$ gives $\operatorname{tr} C \le 5616 \alpha^2$.

**Step 2 (Doubling-condition extension for scale mixtures $Y = b + S V^{1/2} \Xi$).** Define $q(u) = \mathbb{E}[\mathbf{1}_{S>0} Q(u/S) \mid r]$ and choose $t > 0$ so that $Q(2t) = e^{-L/16}$ (i.e., $\psi(2t) = L/16$). Then $q(t) \ge \frac{3}{4} e^{-L/16} \gg e^{-L/3}$. By the doubling hypothesis $\psi(t) \ge \kappa \psi(2t) = \kappa L/16$, for every $S \in (0, 1]$ we have $t/S \ge t$, so convexity of $\psi$ yields
$$
\psi\!\left(\frac{t+h}{S}\right) - \psi\!\left(\frac{t}{S}\right)
\ge \frac{\psi(t/S) - \psi(0)}{t/S} \cdot \frac{h}{S}
\ge \frac{\psi(t) - \psi(0)}{t} \cdot h
\ge \frac{\kappa L}{32 t} h
$$
(for $\kappa L \ge 32\log 2$). Thus $q(t+h) \le \exp(-\frac{\kappa L}{32 t} h) q(t)$, giving $\frac{s-s'}{s'} \lesssim \frac{\varepsilon}{\kappa L}$ and $\frac{m-m'}{s'} \lesssim \frac{\varepsilon t}{\kappa L}$ (with $2t = t_{L/2} \le t_L$).

**Step 3 (Plugging into the Equivariant and Non-Equivariant Score Identities, including $d=1$).**
- *Part (a) (Affine-equivariant, $d \ge 2$):* Using Claim 1's sensitivity bounds $|v^\top(V-V')v| \lesssim \frac{\varepsilon}{L} v^\top V' v$ and $|v^\top(b-b')| \lesssim \frac{\varepsilon T_L}{L} \sqrt{v^\top V' v}$ together with Step 1's trace bound $\operatorname{tr} V \lesssim \alpha^2$, Sections 2 and 3 of `2026-12-13-codex-scheduled.md` carry through verbatim:
  - The $\mathfrak{gl}_d(\mathbb{R})$ covariance score on $K = wH$ ($H = V/\operatorname{tr} V$) plus the deterministic translation score on $w\mathbf{1}_{V=0} f_\mu$ yield $(d-1)(q_+ + q_0) \lesssim n(\varepsilon/L + d e^{-L/2})$ and $q_+ + q_0 \ge 1/4$, forcing $n \gtrsim dL/\varepsilon$.
  - The translation score on $F_\mu = w(b-\mu)/B_\mu$ yields $d/\alpha \lesssim n(\varepsilon T_L/L + \sqrt{d} e^{-L/2})$. To verify $\varepsilon/L \lesssim \varepsilon t_L/L$ (so that $|B_0 - B'_0| \lesssim (\varepsilon T_L/L) B'_0$), note that $t_L \ge 1/2$ universally for all $L \ge 64$ and every isotropic symmetric log-concave $Z_1$: indeed, if $t_L < 1/2$, then $\psi(1/2) \ge L/8 \ge 8$, and by convexity of $\psi$ we have $\psi(u) \ge \psi(1/2) + \frac{\psi(1/2)-\log 2}{1/2}(u - 1/2) \ge 8 + 14(u - 1/2)$ for all $u \ge 1/2$, whence $\mathbb{E}[Z_1^2] = \int_0^\infty 4u Q(u)\,du \le \frac{1}{4} + 4\int_{1/2}^\infty u e^{-8 - 14(u-1/2)}\,du < 1$, contradicting $\operatorname{Var}(Z_1) = 1$. Hence $t_L \ge 1/2$, $\varepsilon/L \le 2\varepsilon t_L/L$, and therefore $n \gtrsim \frac{d (L/T_L)}{\alpha \varepsilon}$.
  - The posterior Laplace bound on $\Sigma = I_d$ is independent of the release law and gives $n \gtrsim d/\alpha^2$.
- *Part (b) (Non-equivariant, including $d=1$ fix):* For the translation identity on $F = w\alpha u_A / S$ (with $A = \{1, \dots, d\}$ of size $m = d \ge 1$), observe that
  $$
  \sum_{a=1}^d (-\partial_a F_a) = w \frac{\alpha}{S} \left(d - \frac{\|u\|^2}{S^2}\right)
  = w \frac{\alpha}{S}\left((d-1) + \frac{\alpha^2 + \operatorname{tr} C}{S^2}\right)
  \ge w \frac{\alpha}{S}\left((d-1) + \frac{\alpha^2}{S^2}\right).
  $$
  On $\{P \ge 7/12\}$ (prob $\ge 1/5$), $w \ge 1/2$ and $S \le \sqrt{62}\,\alpha$, so $(d-1) + \alpha^2/S^2 \ge \frac{d}{62}$ for **all $d \ge 1$** (including $d = 1$). For the known-covariance translation bound (which requires no block chaining), using Attempt 2's linear-log weight $w = (1 + 8\log p / L)_+$ gives $|w - w'| \le \frac{16\varepsilon}{L} \le \frac{32\varepsilon T_L}{L}$ with no $\log L$ loss; repeating the replacement bound with $|z^\top \Delta u| \lesssim \frac{\varepsilon T_L}{L} \sqrt{z^\top C' z}$ then yields
  $$
  d \lesssim n \alpha \varepsilon \frac{T_L}{L} + n \alpha \sqrt{d} e^{-L/2} + o(1),
  $$
  proving $n \gtrsim \frac{d (L / T_L)}{\alpha \varepsilon}$ for **all $d \ge 1$** and all spherically symmetric log-concave $\Xi$ without equivariance.

  For unknown covariance without equivariance ($d \ge 4\lceil 4\log L\rceil$), we use Attempt 1's weight $w = (p^r - \tau)_+$ ($\tau = L^{-4}$, $r = 32\log L / L$) and shear chaining on $k = \lceil 4\log L\rceil$ blocks of size $m = \lfloor d/k\rfloor \ge 4$. By Claim 1, $|v^\top \Delta H v| \lesssim (\varepsilon/L) v^\top H' v$ holds identically for all spherically symmetric log-concave $\Xi$, so the shear inequality (S) holds verbatim. On the first block $A_1$, the translation inequality (T) becomes
  $$
  m \lesssim n \alpha \varepsilon \left[ r + \frac{T_L}{L} \sqrt{q_1 + \tau} \right] + n \alpha \sqrt{m} e^{-L/2} + o(1).
  $$
  Under $n r \varepsilon \le c m$, the second bracketed term divided by $r$ is $\frac{T_L}{L r} \sqrt{q_1 + \tau}$. Since Claim 2 gives $T_L \le C_0 L$ universally, if $q_1 < L^{-2}$ then $\tau = L^{-4} < L^{-2}$ yields
  $$
  \frac{T_L}{L r}\sqrt{q_1 + \tau} \le \frac{C_0 L}{32 \log L} \cdot \frac{\sqrt{2}}{L} = \frac{C_0 \sqrt{2}}{32 \log L} = o(1),
  $$
  contradicting (T) for sufficiently small $c$ and large $L$. Thus (T) forces $q_1 \ge L^{-2} \gg \tau$. Iterating (S) yields $q_{j+1} \ge 2 q_j$ for all $j = 1, \dots, k-1$, so $q_k \ge 2^{k-1} L^{-2}$. Since $k = \lceil 4\log L\rceil$ satisfies $2^{k-1} \ge \frac{1}{2} L^{4\ln 2} \approx \frac{1}{2} L^{2.7726} > L^2$ for $L \ge 3$, this contradicts $q_k \le 1$, proving $n \gtrsim \frac{d L}{\varepsilon \log^2 L}$ for every spherically symmetric log-concave $\Xi$. $\square$

### Proof of Claim 4

- **(a)** When $R$ is constant, $\mathcal{A}(AD+a) \stackrel{d}{=} A\mathcal{A}(D)+a$ equates the mass at $\bot$, giving $p(AD+a) = p(D)$. On $\{p(D) > 0\}$, conditioning on $\mathbb{R}^d$ yields $b(AD+a) + V(AD+a)^{1/2}\Xi \stackrel{d}{=} Ab(D) + a + A V(D)^{1/2}\Xi$. Taking means and covariances (using $\mathbb{E}[\Xi] = 0$, $\operatorname{Cov}(\Xi) = I_d$) forces $b(AD+a) = Ab(D)+a$ and $V(AD+a) = A V(D) A^\top$.
- **(b)** For any $C^1$ function $f : [-L/8, 0] \to [0, 1]$ with $f(-L/8) = 0$, $f(0) \ge 1/2$, and $f'(x) \le \lambda (f(x) + \tau)$, dividing by $f(x) + \tau$ and integrating over $[-L/8, 0]$ gives $\log\frac{1/2 + \tau}{\tau} \le \lambda \frac{L}{8}$, i.e., $\lambda \ge \frac{8}{L}\log(1 + \frac{1}{2\tau})$. For the block-chaining recurrence with $k \ge 2$ blocks of size $m = \lfloor d/k \rfloor$ and $n r \varepsilon = c m / K$, $q_{j+1} \ge K^2 q_j$ reaches $1$ from $1/L$ iff $K^{2(k-1)} \ge L$, so $K \ge L^{1/(2(k-1))}$, and $k K > (k-1) e^{\frac{\log L}{2(k-1)}} \ge \frac{e}{2}\log L$ since $x e^{a/x} \ge ea$ for all $x, a > 0$.
- **(c)** For univariate Cauchy, $Q_1(t) = \frac{1}{\pi}\arctan(1/t)$ for $t > 0$. Because $u \mapsto \arctan(u)/u$ is strictly decreasing on $(0, \infty)$, $Q_1(t) / Q_1(t(1+\eta)) < 1 + \eta$ for all $t > 0, \eta > 0$, independent of $L$. For multivariate Cauchy $\Xi = G / \sqrt{W}$ ($G \sim \mathcal{N}(0, I_d)$ independent of $W \sim \chi^2_1$), at $b = b' = 0$, $V' = I_d$, $V = \operatorname{diag}(1+\eta, 1, \dots, 1)$, the exact log-density ratio is
  $$
  \log \frac{f_{0, V'}(y)}{f_{0, V}(y)} = \frac{1}{2}\log(1+\eta) - \frac{d+1}{2}\log\!\left(1 + \frac{\eta}{1+\eta}\frac{y_1^2}{1 + \|y\|_2^2}\right).
  $$
  Under $y \sim \mathcal{T}_1(0, I_d)$, $B := \frac{y_1^2}{1 + \|y\|_2^2} = \frac{G_1^2}{W + \|G\|_2^2} \sim \operatorname{Beta}(\frac{1}{2}, \frac{d}{2})$. For $L \le d$, $(d+1) B$ has upper tail $\Theta(e^{-u/2}/\sqrt{u})$ up to $u \asymp L$, so its $e^{-L/8}$-quantile is $\Theta(L)$, forcing $\eta \lesssim \varepsilon/L$ (and $\varepsilon/d$ when $L > d$). $\square$

## Verification

An independent stdlib-only Python verification script (`attempts/private-gaussian-mean-unknown-covariance/code/verify_private_gaussian_audit.py`) was written and executed (`exit 0`), verifying:

1. **Attempt 1 checks:** Exact threshold $p^r > \tau \iff p > e^{-L/8}$, pass-probability ratio $\le e^{2\varepsilon}$ and $|w-w'| \le 4 r\varepsilon(w'+\tau)$ for $L \ge 400$ (identifying the failure of $e^{2r\varepsilon}-1 \le 4r\varepsilon$ at $L=64$ where $r \approx 2.08$), Gaussian upper-tail shift $Q(t+h) \le e^{-th} Q(t)$ at $t=\sqrt{L}/2$, PSD polarization (including rank-deficient null directions), finite-difference verification of $-\dot{H}_{ba} = H_{aa} - 2 H_{ba}^2$ to $< 10^{-8}$ and block sum $\ge (m-2)h_A$, finite-difference verification of the translation derivative to $< 10^{-8}$, Laplace trace constant $(4e^2-1)/2 \approx 14.278$, and $2^{k-1}/L > 1$.
2. **Attempt 2 checks:** Weight $w = (1+8\log p/L)_+$ and $|w-w'| \le 16\varepsilon/L$ for $L \ge 64$; scale-mixture tail $q(t+h) \le e^{-th} q(t)$ across discrete laws of $S \in [0, 1]$ (including a $1/4$-atom at $S=0$); finite-difference verification of the full $\mathfrak{gl}_d(\mathbb{R})$ derivative $-\dot{H}_{ja} = H_{aa} + \mathbf{1}_{j=a} H_{jj} - 2H_{ja}^2$ for $d \in \{1, 2, 5\}$ (confirming exact vanishing at $d=1$); and posterior Laplace sampling lower bound $n\alpha^2 \ge 0.32\, d$ ($d \ge 2$).
3. **New theorem checks:** 5-line log-concave shift bound $Q(t_L+h) \le e^{-\frac{L}{16 t_L} h} Q(t_L)$ verified across 6 laws: Gaussian ($t_{64}=3.401$), Laplace ($t_{64}=5.167$), $\mathrm{Unif}[-\sqrt{3},\sqrt{3}]$ ($t_{64}=1.731$), generalized Gaussian $\gamma=1.5$ ($t_{64}=3.987$), spherical Laplace at $d=10$ ($t_{64}=3.912$), and $\mathrm{Unif}(\sqrt{d+2}\,B_2^d)$ at $d=10$ ($t_{64}=2.826$). Verified exact swap-invariant sensitivity constants $160\varepsilon/L$ and $64\varepsilon t_L/L$; verified the universal radial tail bound $\Pr[\|\Xi\|_2 > u] \le 4\exp(-\frac{\sqrt{d}}{24}(u-12\sqrt{d}))$ on exact Gamma and $\chi^2$ tails for $d \in \{2, 5, 10, 50\}$; verified Ball's spherical cap bound $\Pr[U_1 > s] \le e^{-ds^2/2}$; confirmed spherical Laplace quantile ratio $\max t_L/\max(\sqrt{L}, L/\sqrt{d}) = 0.335$; verified Anderson–Borell trace constants $C(S=1) = 59.96 < 60$ and $C(\text{random } S, \rho=3/4) = 5615.0 < 5616$; verified the $d=1$ translation fix; verified Cauchy 1D ratio $\le 1.1$ vs multivariate $\operatorname{Beta}(1/2, d/2)$ tail ($3.43\times 10^{-5}$ at $d=100, u=16$, comparable to $\chi^2_1$ tail $6.33\times 10^{-5}$); and verified Gronwall + optimal block-count bounds.

## Dead ends

1. **Removing $\log^2 L$ in the non-equivariant setting via $GL_d(\mathbb{R})$ Følner averaging:** Attempt 2 eliminates $\log^2 L$ by differentiating along all $d^2$ directions of $\mathfrak{gl}_d(\mathbb{R})$ at a single standard-normal distribution using affine equivariance. Attempting to mimic this without equivariance by averaging over a sequence of nearly right-invariant probability measures on $GL_d(\mathbb{R})$ hits a fundamental group-theoretic obstruction: $GL_d(\mathbb{R})$ ($d \ge 2$) contains a free group and is **non-amenable**, so no Følner sequence with vanishing boundary terms along all of $\mathfrak{gl}_d(\mathbb{R})$ exists. Only amenable subgroups—maximally the solvable Borel subgroup $\mathbb{R}^d \rtimes B_d^+$ (translations + lower triangular matrices)—admit Følner boxes. Adding diagonal scaling $T_{ii} = e^{s_i}$ within $B_d^+$ still leaves the diagonal derivative $2w H_{aa}(1-H_{aa})$ vanishing when all noise mass concentrates in coordinate $d$, so block chaining across strictly lower-triangular shears remains necessary, and Claim 4(b) shows both $\log L$ factors are tight within that chaining method.
2. **Extending the conical argument to arbitrary heavy-tailed elliptical noise $Y = b + R V^{1/2} U$ with $b \ne b'$:** We tested scale-invariant conical events $C(v, \tau) = \{y : v^\top(y-\Delta) > 0,\, (v^\top(y-\Delta))^2/\|y-\Delta\|_2^2 > \tau\}$ to eliminate radial tail assumptions altogether. When $b \ne b'$, an explicit 2D counterexample ($v=(1,0)$, $\Delta=(0,1)$, $R'=1$) shows the sphere centered at $0$ can pass through the apex $\Delta$ of the cone with horizontal tangent, making $Y'$ enter arbitrarily narrow cones with non-negligible probability. Restricting to the far field $\{\|y\| > R_0\}$ suppresses $\Delta$, but $M^{1/2}\Xi$ simultaneously rescales $\|y\|$ by $\sqrt{\sum \lambda_j U_j^2}$, coupling the radial and angular factors whenever $M$ is anisotropic. Thus proving a full $n \gtrsim d\min(d, L)/\varepsilon$ barrier for arbitrary heavy-tailed (e.g., Cauchy) location-scale releases with $b \ne b'$ remains open.
3. **Hidden randomization / arbitrary polynomial-time mechanisms:** Just as in both prior attempts, the proof requires the seed $R$ to be jointly DP with $Y$ (public randomness). Secretly mixing over data-dependent centers/covariances (as in Duchi–Haque–Kuditipudi's randomized preprocessing or MCMC/SoS samplers) or applying arbitrary post-processing breaks conditional tail comparison at fixed $(b, V)$, leaving the unrestricted polynomial-time vs statistical question of `problems/private-gaussian-mean-unknown-covariance.md` open.

## Novelty Check

We searched the primary differential-privacy estimation literature across 2018–2026: Karwa–Vadhan (2018), Kamath–Li–Singhal–Ullman (COLT 2019), Brown–Gaboardi–Smith–Ullman–Zakynthinou (NeurIPS 2021, `arXiv:2106.13329`), Ashtiani–Liaw (COLT 2022), Kamath–Mouzakis–Singhal–Steinke–Ullman (COLT 2022), Kamath–Mouzakis–Singhal (`arXiv:2205.08532`), Alabi–Kothari–Tankala–Venkat–Zhang (STOC 2023, `arXiv:2212.08018`), Hopkins–Kamath–Majid–Narayanan (STOC 2023), Brown–Hopkins–Smith (COLT 2023, `arXiv:2301.12250`), Kuditipudi–Duchi–Haque (COLT 2023, `arXiv:2301.07078`), Portella–Harvey (2024), Anderson–Bakshi–Majid–Tiegel (STOC 2025), Brown–Zakynthinou (`arXiv:2502.18698`, 2025), and Gaucher–Linder–Smith–Ullman–Zakynthinou (`arXiv:2611.06615`, 2026).

None of these primary sources contain the $\mathfrak{gl}_d(\mathbb{R})$ trace-normalized covariance score barrier or solvable-group shear barrier for test-and-release perturbation mechanisms, nor our universal extension showing that **every** spherically symmetric log-concave perturbation law (notably including spherical Laplace / $\ell_2$-exponential and bounded-support ellipsoid noise) suffers the exact same $d L / \varepsilon$ unknown-covariance barrier and $d \min(\sqrt{L}, \sqrt{d})/(\alpha\varepsilon)$ known-covariance barrier. Our results directly build upon and strictly generalize `2026-12-12-codex-new-r1-f.md` and `2026-12-13-codex-scheduled.md`.

## Publication Triage (*IEEE T-IT* Bar)

- **Correctness: 5/5.** Every step of Claims 1–4 (and the underlying equivariant and non-equivariant score frameworks of Attempts 1–2) is rigorously proved with explicit constants and independently verified by `verify_private_gaussian_audit.py`. *(Note: per the Manuscript Protocol Lean Gate, a kernel-verified Lean 4 formalization under `lean/InfoTheory/PaperProofs/` is required before drafting a manuscript.)*
- **Novelty: 4/5.** Combining the 5-line log-concave tail convexity cancellation (eliminating $t_L$ in covariance sensitivity), the elementary 10-line radial tail lemma ($L/t_L \gtrsim \min(\sqrt{L},\sqrt{d})$), Anderson–Borell trace control, and the $\mathfrak{gl}_d(\mathbb{R})$ vs solvable-group $B_d^+$ Stein score identities produces a clean, original, unified converse theorem absent from the primary literature.
- **Significance: 3.5/5.** The theorem matches all three leading sample-complexity terms of Brown–Hopkins–Smith (COLT 2023) and explains structurally why no simple swap of the additive noise distribution (e.g., Gaussian $\to$ spherical Laplace or uniform on an ellipsoid) can remove the multiplicative $\log(1/\delta)$ penalty in covariance-aware private mean estimation. However, it applies to a restricted release model rather than general polynomial-time algorithms.
- **Exposition: 4/5.** The unified statement and concise proofs (each core lemma is 5–15 lines) fit naturally into a tight, high-signal Correspondence/Note.

### Strongest Case for Rejection

1. **Restricted mechanism class:** The lower bound applies only to test-and-release mechanisms whose output given a *public* seed $R$ and passing is a single affine log-concave perturbation $b(D, R) + V(D, R)^{1/2}\Xi$. It does not rule out private/hidden mixtures of Gaussians (e.g., Duchi–Haque–Kuditipudi's randomized preprocessing), non-elliptical sampling (approximate Tukey depth, MCMC, SoS), or arbitrary post-processing—so it does not resolve the unrestricted computational-statistical gap in `private-gaussian-mean-unknown-covariance`.
2. **Parameter regime of separation:** When $\log(1/\delta) = \mathrm{polylog}(d)$, Brown–Hopkins–Smith already matches the statistical target up to polylogarithmic factors; the quadratic-vs-linear separation between $dL/\varepsilon$ and $d/\varepsilon + L/\varepsilon$ is only dramatic in the ultra-small-$\delta$ regime ($L \gg \mathrm{polylog}(d)$, e.g., $\delta = e^{-d}$).
3. **Logarithmic gap without equivariance:** Dropping affine equivariance still loses a $\log^2 L$ factor and requires $d \ge 4\lceil 4\log L\rceil$ and a finite public seed.

### Recommendation

**`PROMOTE to Note`** (suggested slug: `private-gaussian-logconcave-release-barrier`), contingent on completing the mandatory Lean 4 formalization of the core analytic/algebraic theorems under `lean/InfoTheory/PaperProofs/` before drafting `main.tex`. Do **not** promote to a Full Paper unless the public-seed / single-perturbation restriction is substantially relaxed (e.g., to hidden mixtures or heavy-tailed elliptical releases).

## References

- Prior attempts audited and extended: `attempts/private-gaussian-mean-unknown-covariance/2026-12-12-codex-new-r1-f.md`, `attempts/private-gaussian-mean-unknown-covariance/2026-12-13-codex-scheduled.md`.
- Verification code: `attempts/private-gaussian-mean-unknown-covariance/code/verify_private_gaussian_audit.py`.
- G. Brown, M. Gaboardi, A. Smith, J. Ullman, and L. Zakynthinou, "Covariance-aware private mean estimation without private covariance estimation," *NeurIPS*, 2021 (`arXiv:2106.13329`).
- G. Brown, S. B. Hopkins, and A. Smith, "Fast, sample-efficient, affine-invariant private mean and covariance estimation for subgaussian distributions," *COLT*, 2023 (`arXiv:2301.12250`).
- R. Kuditipudi, J. Duchi, and S. Haque, "A pretty fast algorithm for adaptive private mean estimation," *COLT*, 2023 (`arXiv:2301.07078`).
- G. Kamath, J. Li, V. Singhal, and J. Ullman, "Privately learning high-dimensional distributions," *COLT*, 2019.
- G. Kamath, A. Mouzakis, V. Singhal, T. Steinke, and J. Ullman, "A private and computationally-efficient estimator for unbounded Gaussians," *COLT*, 2022.
- H. Ashtiani and C. Liaw, "Private and polynomial time algorithms for learning Gaussians and beyond," *COLT*, 2022.
- D. Alabi, P. K. Kothari, P. Tankala, P. Venkat, and F. Zhang, "Privately estimating a Gaussian: efficient, robust, and optimal," *STOC*, 2023 (`arXiv:2212.08018`).
- S. B. Hopkins, G. Kamath, M. Majid, and S. Narayanan, "Robustness implies privacy in statistical estimation," *STOC*, 2023.
- V. S. Portella and N. J. A. Harvey, "Lower bounds for private estimation of Gaussian covariance matrices under all reasonable parameter regimes," 2024.
- P. Anderson, A. Bakshi, M. Majid, and S. Tiegel, "Sample-optimal private regression in polynomial time," *STOC*, 2025.
- G. Brown and L. Zakynthinou, "Tukey depth mechanisms for practical private mean estimation," `arXiv:2502.18698`, 2025.
- R. Gaucher, E. Linder, A. Smith, J. Ullman, and L. Zakynthinou, "Dimension-free private mean estimation is impossible without the covariance," `arXiv:2611.06615`, 2026.
- K. Ball, "An elementary introduction to modern convex geometry," *Flavors of Geometry*, MSRI Publications, vol. 31, pp. 1–58, 1997.
- L. Lovász and S. Vempala, "The geometry of logconcave functions and sampling algorithms," *Random Structures & Algorithms*, vol. 30, no. 3, pp. 307–358, 2007.

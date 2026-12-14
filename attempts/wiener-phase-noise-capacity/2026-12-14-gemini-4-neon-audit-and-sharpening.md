---
problem: wiener-phase-noise-capacity
date: 2026-12-14
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

This entry performs a clean-context line-by-line audit of all three prior attempts on `wiener-phase-noise-capacity` (`2026-12-12-codex-new-r1-e.md`, `2026-12-12-claude-opus-5-5-explicit-gap.md`, and `2026-12-13-codex-scheduled.md`), verifies every analytic step and numerical script independently, and sharpens both the lower and upper bounds via a new **Toric Bayes–Fisher / Riccati–De Bruijn** multi-letter lower bound on the $(n-1)$-torus $\mathbb{T}^{n-1}$ and a tightened duality converse. All three prior proofs are mathematically sound (with three minor code/citation/tightness catches documented below). Combining the new infinite-memory Gaussian lower bound with the sharpened elementary upper bound lowers the certified uniform constant gap across all $(P, \sigma_W^2) \in (0, \infty)^2$ from $0.976$ bits ($0.676$ nats) to **strictly below $0.900$ bits** ($\le 0.6238$ nats; $\le 0.845$ bits for $\sigma_W^2 \le 1.7$, and vanishing as $O(\sqrt{P\sigma_W^2}) \to 0$ in the low-drift limit $P\sigma_W^2 \to 0$), certified in 36-digit two-sided outward-rounded stdlib interval arithmetic in `code/verify_wiener_phase_audit.py`. Exact finite-SNR capacity and the bandwidth-constrained oversampled pre-log remain open.

## Approach

1. **Adversarial audit.** Re-derive every converse, achievability, phase-comparison, I-MMSE, score-projection, Laplace-endpoint, and directed-rounding step across all three prior attempts, and re-run both existing Python scripts alongside a fresh two-sided interval-arithmetic verifier (`code/verify_wiener_phase_audit.py`).
2. **Eliminate the 1-step lookback floor via a Toric Riccati–De Bruijn flow.** Attempts 2 and 3 both bound i.i.d. $\mathcal{CN}(0, P)$ inputs by conditioning on only one past symbol, which hits an irreducible $\frac{1}{2}$-nat ($0.721$-bit) gap as $P\sigma_W^2 \to 0$. Instead, we track the full $n$-symbol conditional entropy $h(Y^n \mid X^n)$ along the isotropic heat flow on the angular-difference torus $\mathbb{T}^{n-1}$ as the phase-noise variance increases from $0$ to $t = \sigma_W^2$. At $t = 0$, unitary combining reduces the initial cost to $J(\sum_{k=1}^n S_k)/n \to 0$. Along $v \in (0, t]$, an **exact Bayes–Fisher additive update identity on the circle $\mathbb{T}$** coupled with circular Stam's inequality yields a forward/backward scalar Riccati recursion with fixed point $F^*(P, v) = P + \sqrt{P^2 + 2P/v}$. Integrating gives a one-line closed-form lower bound $\ln(1+P) - \Phi_{\mathrm{Ric}}(Pt)$ with gap $O(\sqrt{Pt}) \to 0$, an unaveraged-endpoint sharpening $\Psi(Pt)$ within $0.041$ bits of the exact infinite-memory Gaussian rate at high SNR, and a wrapped-Gaussian heat-split bound valid for all $t > 0$.
3. **Sharpen the duality converse across moderate and large drift.** We establish the exact $t = \infty$ score identity $J'(s) \ge (1+2s)/(4s^2+3s+1)$, give a 3-line proof that $J(s) \ge \frac{1}{2}\ell_0(s) + \frac{\gamma}{2}$, push the 2-derivative threshold from $t_0 = 1.7$ to $t_0 = 2.2$ where $K_{2.2}(s) \ge \frac{1}{2}\ell_0(s) + \frac{\gamma}{2}$ holds for all $s \ge 0$ (dropping the large-drift upper constant from $0.184$ to $\frac{1}{2}\ln(2\pi/e) - \frac{\gamma}{2} \approx 0.13033$), tighten $\mathrm{erfcx}(x) \le (1 + \frac{2}{\sqrt{\pi}}x)^{-1}$ to its sharp constant, use direct $t$-dependent $K_t$ bounds on $[1.7, 2.2]$, and introduce a two-component mixture output density that achieves zero asymptotic gap against Lapidoth's high-SNR capacity for every $t > 0$.

## Audit Summary of Prior Attempts

No paired Lean 4 statement exists (`lean_status: pending`; verified by repository grep). All three attempts address the exact mathematical model in `problems/wiener-phase-noise-capacity.md`: $Y_k = X_k e^{j\Theta_k} + Z_k$, $Z_k \stackrel{\text{i.i.d.}}{\sim} \mathcal{CN}(0,1)$, $\Theta_k = \Theta_{k-1} + W_k \pmod{2\pi}$, $\Theta_0 \sim \mathrm{Unif}[0, 2\pi)$, $W_k \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, t)$ with $t = \sigma_W^2 > 0$, $\frac{1}{n}\sum_{k=1}^n \mathbb{E}|X_k|^2 \le P$.

| Attempt | Claimed result | Audit verdict | Specific catches / limitations |
|---|---|---|---|
| `2026-12-12-codex-new-r1-e.md` | Uniform gap $D_4/(4\ln 2) < 1$ bit via 4-symbol block genie $G_4$; effective computability of $G_m$ for all $m \ge 1$. | **Sound (Claims 1–2 verified).** | Sliding-window power averaging, symmetrization, phase comparison, Gaussian replacement, block joining, and Gaussian-smoothing Lipschitz bound ($2\sqrt{m}\,\delta$) are all completely rigorous. Confirmed $D_4/(4\ln 2) = 0.981884$ bits ($0.978654$ bits with $\mathrm{Ein}(1)$). **Limitation:** $G_4$ is an 8-real-dimensional law supremum; Turing-computable in principle, not explicit or evaluated. |
| `2026-12-12-claude-opus-5-5-explicit-gap.md` + `.py` | Explicit Gamma-duality upper bound $U$ and 1-step Gaussian lookback $L_1$; proved gap $< 1$ bit for $P < 1$; Monte Carlo max gap $0.733$ bits; high-SNR correction of problem file. | **Sound as labeled (Claims 1–4, 6–7 verified; Claim 5 honestly tagged `[heuristic]`).** | Re-ran `--kcheck`: exact match. Three minor catches: (1) **Citation error** on line 168: `arXiv:1503.08644` (*IEEE Trans. Commun.*, 2015) is by Khanzadi–Krishnan–Söder–Eriksson (not Durisi); (2) **Numerical nit** in `_wgrid` (line 34): truncating wrapped-Gaussian image sum to $|k| \le 6$ at $\sigma_W^2 = 100$ introduces relative density asymmetry $3.45 \times 10^{-5}$ (vs. exact $< 10^{-21}$); (3) **Edge-case note** in Claim 2: finiteness of $\sup_{s\ge 0}$ at $c = 0, \alpha \ge \frac{1}{2}$ requires $\sigma_W^2 > 0$ (at $\sigma_W^2 = 0$, $c = 0$ requires $\alpha \ge 1$). |
| `2026-12-13-codex-scheduled.md` + `.py` | Elementary scalar closed-form $(U, L)$ with uniform gap $\le 0.676$ nats ($< 0.976$ bits) for all $P, t > 0$, certified by stdlib script. | **Sound (Claim 1 verified; script re-run passed).** | Every analytic step (circular heat equation on angular difference, 4-term polynomial MMSE bound $s J'(s) \le 0.565$, 2-derivative joint-density score projection for $K_t'(s)$, Laplace endpoint principle, concavity of $f(b) = b\exp(e^b E_1(b))$, Möbius-perspective reduction $s = t/A_t$ to $t \in \{0, 25/52, 1.7\}$) is rigorous. Two minor catches: (1) **Directed-rounding nit** in `.py` line 138: at $q = 25/52$, `b` rounds *up* above exact $D_{25/52}$ by $+3.08 \times 10^{-33}$ (wrong sign for a lower bound), accidentally rescued by `down(b/2)` to $-8.46 \times 10^{-33}$; (2) **Conservative slip** on `.md` line 297: substituting $e^{-v} \ge (2-v)/(2+v)$ with $v = 2/P$ into $1 - (1-e^{-v})/v$ yields $\frac{1}{P+1} = y$, strictly stronger than the stated $\frac{1}{P+2} = \frac{y}{1+y}$. |

## Claims

All logarithms below are natural (nats) unless noted; bits are obtained by dividing by $\ln 2$. Write $t = \sigma_W^2 > 0$, $B = \ln(1+P)$, $Z \sim \mathcal{CN}(0, 1)$, $V_s = |\sqrt{s} + Z|^2$, $\ell_b(s) = \mathbb{E}[\ln(V_s + b)]$, $J(s) = I(A; \sqrt{s}A + Z)$ for $A \sim \mathrm{Unif}(S^1)$, $K_t(s) = I(e^{iW}; \sqrt{s}e^{iW} + Z)$ for $W \sim \mathcal{N}(0, t)$, and $g_v$ for the wrapped-Gaussian density on $\mathbb{T} = \mathbb{R}/(2\pi\mathbb{Z})$ of $W_v \bmod 2\pi$ with $W_v \sim \mathcal{N}(0, v)$. Let $I_{\mathrm{Gauss}}(P, t) := \lim_{n\to\infty} \frac{1}{n} I(X^n; Y^n)$ for $X_k \stackrel{\text{i.i.d.}}{\sim} \mathcal{CN}(0, P)$.

1. **[proved]** (**Exact Bayes–Fisher update identity on $\mathbb{T}$.**) Let $\Theta, E \in \mathbb{T}$ be independent with smooth strictly positive densities $p, q$ and translation Fisher informations $F(\Theta), F(E)$. For $Y = \Theta + E \pmod{2\pi}$,
   $$\mathbb{E}_Y\big[F(\Theta \mid Y)\big] = F(\Theta) + F(E).$$
2. **[proved]** (**Toric Riccati–De Bruijn multi-letter lower bounds.**) For every $P > 0$ and $t > 0$, i.i.d. $\mathcal{CN}(0, P)$ inputs satisfy:
   - *(a) One-line closed-form bound:*
     $$C(P, t)\ln 2 \ge I_{\mathrm{Gauss}}(P, t) \ge \ln(1+P) - \Phi_{\mathrm{Ric}}(Pt), \qquad \Phi_{\mathrm{Ric}}(r) := \frac{1}{2}\ln\Big(1 + r + \sqrt{r^2 + 2r}\Big).$$
     Moreover $\Phi_{\mathrm{Ric}}(r) \le \sqrt{r/2}$ for all $r \ge 0$, so the gap to coherent capacity $\ln(1+P)$ vanishes as $O(\sqrt{Pt}) \to 0$ when $Pt \to 0$.
   - *(b) Unaveraged-endpoint sharpening:*
     $$C(P, t)\ln 2 \ge I_{\mathrm{Gauss}}(P, t) \ge \ln(1+P) - \Psi(Pt),$$
     where
     $$\Psi(r) := \frac{1}{2}\mathbb{E}_{X_1, X_2 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Exp}(1)}\left[\int_0^r \frac{du}{u + \big(2X_1 + \sqrt{1 + 2/u} - 1\big)^{-1} + \big(2X_2 + \sqrt{1 + 2/u} - 1\big)^{-1}}\right].$$
     Here $\Psi(r) \le \Phi_{\mathrm{Ric}}(r)$ for all $r > 0$, and $r \mapsto \Psi(r) - \frac{1}{2}\ln r$ is strictly decreasing on $(0, \infty)$.
   - *(c) Wrapped-Gaussian heat-split extension:* For every $t_0 \in (0, t]$,
     $$I_{\mathrm{Gauss}}(P, t) \ge \ln(1+P) - \Big(\Psi(P t_0) + h(W_t \bmod 2\pi) - h(W_{t_0} \bmod 2\pi)\Big),$$
     and likewise with $\Phi_{\mathrm{Ric}}(P t_0)$ in place of $\Psi(P t_0)$. Consequently, as $P \to \infty$ at any fixed $t > 0$, choosing $t_0 = P^{-1/2}$ bounds $I_{\mathrm{Gauss}}(P, t)$ within $\frac{1}{2}\ln(2\pi/e) \approx 0.4189$ nats ($0.6044$ bits) of Lapidoth's exact high-SNR capacity using closed-form $\Phi_{\mathrm{Ric}}$, and within $\frac{1}{2}\ln(\pi/e) + c_\Psi$ (numerically $\approx 0.158$ nats $= 0.229$ bits, certified $\le 0.169$ nats $= 0.243$ bits) using $\Psi$.
3. **[proved]** (**Sharpened score and duality converse.**)
   - *(a) Exact $t = \infty$ score identity and 3-line $J$-bound:* For all $s \ge 0$,
     $$J'(s) \ge \frac{1 + 2s}{4s^2 + 3s + 1} > \frac{1}{1 + 2s}, \qquad J(s) \ge \frac{1}{2}\ln(1 + 2s) \ge \frac{1}{2}\ell_0(s) + \frac{\gamma}{2}.$$
   - *(b) Sharp $\mathrm{erfcx}$ inequality:* For all $x \ge 0$, $\mathrm{erfcx}(x) \le \big(1 + \frac{2}{\sqrt{\pi}} x\big)^{-1}$.
   - *(c) Tighter large-drift converse:* For all $t \ge 2.2$ and $s \ge 0$, $K_t(s) \ge \frac{1}{2}\ell_0(s) + \frac{\gamma}{2}$, yielding
     $$C(P, t)\ln 2 \le \frac{1}{2}\ln(1+P) + \frac{1}{2}\ln\frac{2\pi}{e} - \frac{\gamma}{2} \approx \frac{1}{2}\ln(1+P) + 0.130331.$$
   - *(d) Uniform wrapped-Gaussian comparison:* For all $s \ge 0$ and $t > 0$,
     $$K_t(s) \ge J(s) - D_{\mathrm{KL}}(g_t \,\|\, \mathrm{Unif}(\mathbb{T})) = J(s) - \big(\ln(2\pi) - h(W_t \bmod 2\pi)\big).$$
4. **[proved]** (**Certified uniform constant gap strictly below $0.900$ bits.**) Define $u = \min(t, 2.2)$, $a(u) = 0.382 + \frac{1}{2u}$, $b(u) = \max\big(a(u) - 1,\, (a(u) - 0.571)/2.25\big)$, $k = 2/\sqrt{\pi}$, $c_0 = \frac{1}{2}\ln(2\pi/e)$, and for $u \in [1.7, 2.2]$ set
   $$c_3(u) := c_0 - \min\left(\frac{\gamma}{2},\ -\frac{1}{2}\ln\frac{1 + 1/u}{2} + \frac{1}{2}\int_0^{u/(1+u)} w_u(z)\,dz\right), \quad w_u(z) := \frac{(1-z)^2}{2(1-z)^2 + z(1-z^2) - z^2/u},$$
   with $c_3(u) := c_0 - \frac{\gamma}{2}$ for $t \ge 2.2$ and $c_3(u) := +\infty$ for $t < 1.7$. Set
   $$U_{\mathrm{sharp}}(P, t) := \min\left\{\ B,\quad B + c_0 + \frac{1}{2}\ln a(u) - \ln\big(\sqrt{1+P} + k\sqrt{b(u)/2}\big),\quad \frac{B}{2} + c_3(u)\ \right\},$$
   and $L_{\mathrm{sharp}}(P, t) := \max\big(0,\, U_{\mathrm{sharp}}(P, t) - 0.6238\big)$. Then for all $P > 0$ and $t > 0$,
   $$\frac{L_{\mathrm{sharp}}(P, t)}{\ln 2} \le \frac{I_{\mathrm{Gauss}}(P, t)}{\ln 2} \le C(P, t) \le \frac{U_{\mathrm{sharp}}(P, t)}{\ln 2},$$
   with uniform gap at most $0.623763$ nats ($\le 0.89990$ bits $< 0.900$ bits) certified across all $(P, t) \in (0, \infty)^2$ (and $\le 0.58566$ nats $= 0.8449$ bits for all $t \le 1.7$, $\le 0.61375$ nats $= 0.8855$ bits for all $t \ge 2.2$).
5. **[proved]** (**Asymptotically exact two-component mixture duality at high SNR.**) For any $P > 0$, $t > 0$, and $s_* \ge 0$, applying output duality to the one-step genie $G_1$ with the mixture density $q(v) = (1-\epsilon)\frac{v^{-1/2} e^{-v/[2(1+P)]}}{\sqrt{2\pi(1+P)}} + \epsilon e^{-v}$ and optimizing $\epsilon \in (0, 1)$ gives
   $$C(P, t)\ln 2 \le D_{\mathrm{KL}}(g_t \,\|\, \mathrm{Unif}(\mathbb{T})) + \ln\big(e^{A(P, s_*)} + e^{B(P, s_*)}\big),$$
   where $A(P, s_*) = \frac{1}{2}\ln(2\pi(1+P)) - \frac{1}{2} + \sup_{s \ge s_*}\big(\frac{1}{2}\ell_0(s) - J(s)\big)$ and $B(P, s_*) = \frac{P}{2(1+P)} + \sup_{0 \le s \le s_*}\big(s - J(s) - \frac{s}{2(1+P)}\big)$. Choosing $s_* = s_*(P) \to \infty$ slowly (e.g., $s_* = \frac{1}{4}\ln(1+P)$) as $P \to \infty$ matches Lapidoth's exact high-SNR asymptote $\frac{1}{2}\ln(P/2) + \ln(2\pi) - h(W_t \bmod 2\pi) + o(1)$ with zero gap for every fixed $t > 0$.

## Details

### 1. Proof of Claim 1 (Exact Bayes–Fisher update identity on $\mathbb{T}$)

Let $\Theta, E$ be independent on $\mathbb{T}$ with smooth strictly positive densities $p, q$ and scores $\rho_p = p'/p$, $\rho_q = q'/q$. By periodicity of $p, q$ on $\mathbb{T}$, $\mathbb{E}[\rho_p(\Theta)] = \int_{\mathbb{T}} p'(\theta)\,d\theta = 0$ and $\mathbb{E}[\rho_q(E)] = \int_{\mathbb{T}} q'(e)\,de = 0$. For $Y = \Theta + E \pmod{2\pi}$, the posterior density is $p(\theta \mid y) = p(\theta) q(y - \theta) / r(y)$ where $r(y) = (p * q)(y) > 0$. Differentiating $\ln p(\theta \mid y)$ with respect to $\theta$ cancels $\ln r(y)$ and gives
$$\partial_\theta \ln p(\theta \mid y) = \rho_p(\theta) - \rho_q(y - \theta).$$
Squaring and integrating against the joint density $p(\theta) q(y - \theta)$ over $(\theta, y) \in \mathbb{T}^2$, then substituting $e = y - \theta \pmod{2\pi}$, yields
$$\mathbb{E}_Y\big[F(\Theta \mid Y)\big] = \int_{\mathbb{T}}\int_{\mathbb{T}} \big(\rho_p(\theta) - \rho_q(e)\big)^2 p(\theta) q(e)\,d\theta\,de = \mathbb{E}[\rho_p(\Theta)^2] - 2\,\mathbb{E}[\rho_p(\Theta)]\,\mathbb{E}[\rho_q(E)] + \mathbb{E}[\rho_q(E)^2] = F(\Theta) + F(E).$$
The identical argument applies to $Y = E - \Theta \pmod{2\pi}$ with $\partial_e \ln p(e \mid y) = \rho_q(e) + \rho_p(e - y)$. $\square$

### 2. Proof of Claim 2 (Toric Riccati–De Bruijn multi-letter lower bounds)

Take $X_1, \dots, X_n \stackrel{\text{i.i.d.}}{\sim} \mathcal{CN}(0, P)$ with $S_k = |X_k|^2 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Exp}(1/P)$. Conditional on any phase path, $Y_1, \dots, Y_n$ are i.i.d. $\mathcal{CN}(0, 1+P)$, so $h(Y^n) = n\ln(\pi e(1+P))$ and
$$I(X^n; Y^n) = n\ln(1+P) - \big(h(Y^n \mid X^n) - n\ln(\pi e)\big).$$
Fix $s^n \in (0, \infty)^n$. Derotating $Y_k$ by $\arg X_k$ gives $D_k = \sqrt{s_k} e^{i\Theta_k} + Z_k = R_k e^{i\Phi_k}$. Put $\tilde Z_k = e^{-i\Theta_k} Z_k \stackrel{\text{i.i.d.}}{\sim} \mathcal{CN}(0, 1)$ independent of $\Theta^n$, and write $\sqrt{s_k} + \tilde Z_k = R_k e^{iE_k}$. Then $(R_1, E_1), \dots, (R_n, E_n)$ are mutually independent and independent of $(\Theta_1, W_1, \dots, W_{n-1})$, with joint law independent of $t$, and $\Phi_k = \Theta_k + E_k \pmod{2\pi}$.

**Step 2.1 (Polar reduction and isotropic torus heat equation).** Set $\Delta_k = \Phi_{k+1} - \Phi_k = W_k + E_{k+1} - E_k \pmod{2\pi}$ for $k = 1, \dots, n-1$. Because $\Theta_1 \sim \mathrm{Unif}(\mathbb{T})$ is independent of $(R^n, E^n, W^{n-1})$, $\Phi_1 = \Theta_1 + E_1 \pmod{2\pi}$ is uniform and independent of $(R^n, \boldsymbol{\Delta})$. Passing to polar coordinates and the measure-preserving map $(\Phi_1, \dots, \Phi_n) \mapsto (\Phi_1, \Delta_1, \dots, \Delta_{n-1})$ on $\mathbb{T}^n$, the terms $h(R^n)$, $\mathbb{E}[\sum_k \ln R_k]$, and $h(\Phi_1) = \ln(2\pi)$ are independent of $t$. Thus
$$h_t(D^n) - h_0(D^n) = \mathbb{E}_{R^n}\Big[h(\boldsymbol{\Delta}^{(t)} \mid R^n) - h(\boldsymbol{\Delta}^{(0)} \mid R^n)\Big].$$
At $t = 0$, all $D_k$ observe the same uniform phasor $e^{i\Theta_1}$, so unitary combining gives $h_0(D^n) - n\ln(\pi e) = J(s_1 + \dots + s_n) \le \ln(1 + s_1 + \dots + s_n)$.

For fixed $s^n, r^n \in (0, \infty)^n$, conditional on $R^n = r^n$, the errors $E_k$ are independent with smooth strictly positive von Mises densities $q_k(e) \propto \exp(2\sqrt{s_k} r_k \cos e)$ on $\mathbb{T}$, so $\boldsymbol{\Delta}^{(0)}$ has a smooth strictly positive density $p_0 \in C^\infty(\mathbb{T}^{n-1})$. Convolving with the isotropic wrapped Gaussian $\prod_{k=1}^{n-1} g_v(\delta_k)$ yields $p_v \in C^\infty(\mathbb{T}^{n-1})$ satisfying $\partial_v p_v = \frac{1}{2}\sum_{k=1}^{n-1} \partial_{\delta_k}^2 p_v$ for all $v \ge 0$. Differentiating $h(\boldsymbol{\Delta}^{(v)} \mid R^n = r^n)$ and integrating by parts on compact $\mathbb{T}^{n-1}$ (no boundary terms), then applying Tonelli's theorem (integrands are nonnegative), gives
$$\mathbb{E}_{R^n}\Big[h(\boldsymbol{\Delta}^{(t)} \mid R^n) - h(\boldsymbol{\Delta}^{(0)} \mid R^n)\Big] = \frac{1}{2}\int_0^t \sum_{k=1}^{n-1} \mathbb{E}_{R^n}\big[F_k(\boldsymbol{\Delta}^{(v)} \mid R^n)\big]\,dv,$$
where $F_k(\boldsymbol{\Delta}^{(v)} \mid R^n = r^n) = \mathbb{E}_{\boldsymbol{\Delta}_{-k}^{(v)}}[F(\Delta_k^{(v)} \mid \boldsymbol{\Delta}_{-k}^{(v)}, R^n = r^n)]$.

**Step 2.2 (Cut independence and 3-term circular Stam).** Fix $k \in \{1, \dots, n-1\}$. Partition the independent variables into three mutually independent groups: left $\mathcal{L}_k = (E_1^k, W_1^{k-1})$, middle $W_k$, and right $\mathcal{R}_k = (E_{k+1}^n, W_{k+1}^{n-1})$. Since $(\boldsymbol{\Delta}_{<k}, E_k)$ depends only on $\mathcal{L}_k$ and $(\boldsymbol{\Delta}_{>k}, E_{k+1})$ depends only on $\mathcal{R}_k$, conditional on $\boldsymbol{\Delta}_{-k} = (\boldsymbol{\Delta}_{<k}, \boldsymbol{\Delta}_{>k})$ the three summands $(-E_k)$, $W_k$, $E_{k+1}$ in $\Delta_k = W_k + E_{k+1} - E_k \pmod{2\pi}$ are mutually independent with smooth strictly positive conditional densities on $\mathbb{T}$. By the 3-term circular Stam inequality (for any $\alpha_1 + \alpha_2 + \alpha_3 = 1$, $\rho_S(S) = \mathbb{E}[\sum_j \alpha_j \rho_j(U_j) \mid S]$ by periodic integration by parts, so $F(S) \le \sum_j \alpha_j^2 F_j$; minimizing over $\alpha_j$ yields $F(S) \le (\sum_j F_j^{-1})^{-1}$),
$$F(\Delta_k^{(v)} \mid \boldsymbol{\Delta}_{-k}^{(v)}, R^n) \le \frac{1}{F(W_v)^{-1} + L_k^{-1} + B_{k+1}^{-1}},$$
where $L_k := F(E_k \mid \boldsymbol{\Delta}_{<k}, R^k)$ and $B_{k+1} := F(E_{k+1} \mid \boldsymbol{\Delta}_{>k}, R_{k+1}^n)$.

**Step 2.3 (Forward/backward Riccati recursion).** Recall from `2026-12-13-codex-scheduled.md` that the score of $q_k$ is $-2\sqrt{s_k} r_k \sin e$, and since $R_k \sin E_k = \mathrm{Im}(\sqrt{s_k} + \tilde Z_k) \sim \mathcal{N}(0, \frac{1}{2})$, we have $\mathbb{E}_{R_k}[F(E_k \mid R_k, S_k = s_k)] = 4 s_k \cdot \frac{1}{2} = 2 s_k$. At $k = 1$, $\mathbb{E}[L_1 \mid S_1 = s_1] = 2 s_1$. For $k \ge 2$, write $\Delta_{k-1} = E_k - X \pmod{2\pi}$ where $X := E_{k-1} - W_{k-1} \pmod{2\pi}$ is independent of $E_k$ given $\boldsymbol{\Delta}_{<k-1}$. By circular Stam and $F(W_v) \le 1/v$ (conditional expectation of the unwrapped Gaussian score $-W/v$),
$$F(X \mid \boldsymbol{\Delta}_{<k-1}, R^{k-1}) \le \frac{L_{k-1}}{1 + v L_{k-1}}.$$
Applying Claim 1 to $\Delta_{k-1} = E_k - X \pmod{2\pi}$ gives
$$\mathbb{E}_{\Delta_{k-1} \mid \boldsymbol{\Delta}_{<k-1}, R^k, S^k}[L_k] = F(E_k \mid R_k) + F(X \mid \boldsymbol{\Delta}_{<k-1}, R^{k-1}) \le F(E_k \mid R_k) + \frac{L_{k-1}}{1 + v L_{k-1}}.$$
Taking total expectation over $(S^k, R^k, \boldsymbol{\Delta}_{<k-1})$ and using concavity of $x \mapsto x/(1+vx)$ yields $\tilde F_k(v) := \mathbb{E}[L_k] \le 2P + \tilde F_{k-1}(v)/(1 + v \tilde F_{k-1}(v))$ with $\tilde F_1(v) = 2P$. The positive fixed point of $x = 2P + x/(1+vx)$ is $F^*(P, v) = P + \sqrt{P^2 + 2P/v} \ge 2P$; by monotonicity and induction, $\tilde F_k(v) \le F^*(P, v)$ for all $k \ge 1$. By time-reversal symmetry, $\tilde B_{k+1}(v) := \mathbb{E}[B_{k+1}] = \tilde F_{n-k}(v) \le F^*(P, v)$.

**Step 2.4 (Proof of (a), (b), and (c)).** Observe that $(x, y) \mapsto (v + x^{-1} + y^{-1})^{-1} = \inf_{\alpha + \beta + \gamma = 1}(\alpha^2/v + \beta^2 x + \gamma^2 y)$ is jointly concave and coordinatewise increasing on $(0, \infty)^2$.

- *Part (a):* Applying $F(W_v)^{-1} \ge v$ and Jensen over $(S^n, R^n, \boldsymbol{\Delta}_{-k})$ yields
  $$\mathbb{E}[F_k(\boldsymbol{\Delta}^{(v)} \mid R^n)] \le \frac{1}{v + 2/F^*(P, v)} = \frac{1}{\sqrt{v^2 + 2v/P}},$$
  using $2/F^*(P, v) = \frac{v}{P}(\sqrt{P^2 + 2P/v} - P)$. Integrating over $v \in [0, t]$ via $u = Pv$ gives
  $$\frac{1}{2}\int_0^t \frac{dv}{\sqrt{v^2 + 2v/P}} = \frac{1}{2}\int_0^{Pt} \frac{du}{\sqrt{u^2 + 2u}} = \frac{1}{2}\ln\Big(1 + Pt + \sqrt{(Pt)^2 + 2Pt}\Big) = \Phi_{\mathrm{Ric}}(Pt).$$
  Since $\frac{1}{n}\mathbb{E}[J(\sum_{k=1}^n S_k)] \le \frac{1}{n}\ln(1 + nP) \to 0$ as $n \to \infty$, dividing $I(X^n; Y^n)$ by $n$ and letting $n \to \infty$ gives $I_{\mathrm{Gauss}}(P, t) \ge \ln(1+P) - \Phi_{\mathrm{Ric}}(Pt)$. Moreover $\Phi_{\mathrm{Ric}}'(r) = \frac{1}{2\sqrt{r^2+2r}} \le \frac{1}{2\sqrt{2r}}$, so $\Phi_{\mathrm{Ric}}(r) \le \sqrt{r/2}$.

- *Part (b):* Keep $(S_k, S_{k+1}) = (s_1, s_2)$ fixed before applying Jensen. Because $S_k$ is independent of $(S^{k-1}, R^{k-1}, \boldsymbol{\Delta}_{<k-1})$, conditioning our Bayes–Fisher inequality on $S_k = s_1$ gives
  $$\mathbb{E}[L_k \mid S_k = s_1] \le 2 s_1 + \frac{\tilde F_{k-1}(v)}{1 + v \tilde F_{k-1}(v)} \le 2 s_1 + \frac{F^*(P, v)}{1 + v F^*(P, v)} = 2 s_1 + \alpha(P, v),$$
  where $\alpha(P, v) := F^*(P, v) - 2P = \sqrt{P^2 + 2P/v} - P$ (and at $k = 1$, $2 s_1 \le 2 s_1 + \alpha(P, v)$). Symmetrically $\mathbb{E}[B_{k+1} \mid S_{k+1} = s_2] \le 2 s_2 + \alpha(P, v)$, and $(S_k, S_{k+1}) = (P X_1, P X_2)$ are independent. Applying Jensen conditional on $(S_k, S_{k+1})$ and substituting $u = Pv$ gives
  $$\frac{1}{2}\int_0^t \mathbb{E}[F_k(\boldsymbol{\Delta}^{(v)} \mid R^n)]\,dv \le \Psi(Pt).$$
  Taking $n \to \infty$ gives $I_{\mathrm{Gauss}}(P, t) \ge \ln(1+P) - \Psi(Pt)$. Applying Jensen over $(X_1, X_2)$ recovers $\Psi(r) \le \Phi_{\mathrm{Ric}}(r)$, and $\frac{d}{dr}(\Psi(r) - \frac{1}{2}\ln r) = \frac{1}{2}\mathbb{E}\big[(r + c(r, X_1, X_2))^{-1} - r^{-1}\big] < 0$ for all $r > 0$.

- *Part (c):* For any $v \in (t_0, t]$, dropping $L_k^{-1} + B_{k+1}^{-1} > 0$ gives $\mathbb{E}[F_k(\boldsymbol{\Delta}^{(v)} \mid R^n)] \le F(W_v)$. By de Bruijn's identity on $\mathbb{T}$ applied to the wrapped-Gaussian heat kernel $g_v$,
  $$\frac{1}{2}\int_{t_0}^t F(W_v)\,dv = h(W_t \bmod 2\pi) - h(W_{t_0} \bmod 2\pi).$$
  Splitting $\int_0^t = \int_0^{t_0} + \int_{t_0}^t$ and letting $n \to \infty$ proves (c). For fixed $t > 0$ and $P \to \infty$, taking $t_0 = P^{-1/2} \to 0$ (so $Pt_0 = P^{1/2} \to \infty$) gives $h(W_{t_0} \bmod 2\pi) = \frac{1}{2}\ln(2\pi e t_0) + o(1)$ and $\Phi_{\mathrm{Ric}}(Pt_0) = \frac{1}{2}\ln(2 P t_0) + o(1)$, cancelling $\frac{1}{2}\ln t_0$ to yield
  $$I_{\mathrm{Gauss}}(P, t) \ge \frac{1}{2}\ln P - h(W_t \bmod 2\pi) + \frac{1}{2}\ln(\pi e) + o(1) = \Big(\frac{1}{2}\ln\frac{P}{2} + \ln(2\pi) - h(W_t \bmod 2\pi)\Big) - \frac{1}{2}\ln\frac{2\pi}{e} + o(1),$$
  and with $\Psi$ the constant improves from $\frac{1}{2}\ln(2\pi/e)$ to $\frac{1}{2}\ln(\pi/e) + \lim_{r\to\infty}(\Psi(r) - \frac{1}{2}\ln r)$ (with certified upper bound $\frac{1}{2}\ln(\pi/e) + 0.0962 \le 0.1686$ nats $= 0.243$ bits). $\square$

### 3. Proof of Claim 3 (Sharpened score and duality converse)

- **Part (a).** Setting $W \sim \mathrm{Unif}(\mathbb{T})$ ($1/t = 0$, $F = 2s$, $z = 1/(1+2s)$) in the 2-derivative score projection of `2026-12-13-codex-scheduled.md` (where boundary terms vanish by periodicity of $p(\theta, y)$ on $\mathbb{T}$) gives
  $$J'(s) \ge \frac{1}{1+2s} + \frac{1}{(1+2s)^2}\left(2 + \frac{2s}{(2s)^2} + \frac{1}{2s(1+2s)}\right)^{-1} = \frac{1}{1+2s} + \frac{s}{(1+2s)(4s^2 + 3s + 1)} = \frac{1 + 2s}{4s^2 + 3s + 1}.$$
  Since $(1+2s)^2 > 4s^2 + 3s + 1$, $J'(s) > 1/(1+2s)$ for $s > 0$, whence $J(s) \ge \frac{1}{2}\ln(1+2s)$. By the Laplace endpoint principle (`2026-12-13-codex-scheduled.md`) with $a = \frac{1}{2} > b = 0$, $s \mapsto \ell_0(s) - \ln(s + \frac{1}{2})$ achieves its supremum on $[0, \infty)$ at an endpoint: $\max(-\gamma - \ln\frac{1}{2},\, 0) = \ln 2 - \gamma$. Thus $\ln(1+2s) - \ell_0(s) = \ln 2 - (\ell_0(s) - \ln(s+\frac{1}{2})) \ge \gamma$, giving $J(s) \ge \frac{1}{2}\ell_0(s) + \frac{\gamma}{2}$ for all $s \ge 0$.

- **Part (b).** Let $k = 2/\sqrt{\pi}$ and $\phi(x) = e^{-x^2}\big((1+kx)^{-1} - \mathrm{erfcx}(x)\big) = \frac{e^{-x^2}}{1+kx} - \mathrm{erfc}(x)$. Then $\phi(0) = 0$, $\lim_{x\to\infty}\phi(x) = 0$, and $\phi'(x) = \frac{e^{-x^2}}{(1+kx)^2} q(x)$ where
  $$q(x) = \frac{2}{\sqrt{\pi}}(1+kx)^2 - k - 2x(1+kx) = \left(\frac{4k}{\sqrt{\pi}} - 2\right)x + 2k\left(\frac{k}{\sqrt{\pi}} - 1\right)x^2 = 2x\left[\left(\frac{4}{\pi} - 1\right) - \frac{2}{\sqrt{\pi}}\left(1 - \frac{2}{\pi}\right)x\right].$$
  Since $4/\pi - 1 > 0$ and $1 - 2/\pi > 0$, $q(x)$ is positive on $(0, x^*)$ and negative on $(x^*, \infty)$ for a unique $x^* > 0$. Thus $\phi$ increases from $0$ to $\phi(x^*)$ and decreases to $0$, proving $\phi(x) \ge 0$ for all $x \ge 0$.

- **Part (c).** For any $t > 0$ with $d = (1 + 1/t)/2$ and $z_0 = t/(1+t)$, integrating the 2-derivative score bound $K_t'(s) \ge z + z^2 w_t(z)$ (with $dz/ds = -2z^2$ and $w_t(z) \le 1/2$ since $1 - z/t - z^2 > 0$ on $(0, z_0]$) gives
  $$K_t(s) \ge \frac{1}{2}\ln\left(1 + \frac{s}{d}\right) + \frac{1}{2}\int_0^{z_0} w_t(z)\,dz - \frac{1}{8(s+d)}.$$
  Subtracting $\frac{1}{2}\ell_0(s) = \frac{1}{2}(\ln s + E_1(s))$ on $[1.5, \infty)$ using $\ln(1 + d/s) \ge d/(s+d)$ and $E_1(s) \le e^{-s}/s$ gives
  $$K_t(s) - \frac{1}{2}\ell_0(s) \ge -\frac{1}{2}\ln d + \frac{1}{2}\int_0^{z_0} w_t(z)\,dz + \frac{d/2 - 1/8}{s+d} - \frac{e^{-s}}{2s}.$$
  In `code/verify_wiener_phase_audit.py` (Step B3), we certify that for all $t \in [1.7, 2.2]$, the last two terms sum to $> 0$ on $[1.5, \infty)$, the endpoint principle on $[0, 1.5]$ gives margin $> \gamma/2$, and at $t = 2.2$ ($d = 8/11$) we have $-\frac{1}{2}\ln(8/11) + \frac{1}{2}\int_0^{11/16} w_{2.2}(z)\,dz > \gamma/2$. Since $K_t(s)$ is nondecreasing in $t$, $K_t(s) \ge \frac{1}{2}\ell_0(s) + \frac{\gamma}{2}$ for all $t \ge 2.2$ and $s \ge 0$. Applying $b = 0$ output duality $q(v) \propto v^{-1/2} e^{-v/[2(1+P)]}$ gives $C(P, t)\ln 2 \le \frac{B}{2} + c_0 - \frac{\gamma}{2}$.

- **Part (d).** In polar coordinates, $Y_t = \sqrt{s} e^{iW_t} + Z$ and $Y_\infty = \sqrt{s} A + Z$ ($A$ uniform) share the same radius law $R$; conditional on $R = r$, their angles have laws $g_t * q_r$ and $\mathrm{Unif}(\mathbb{T})$. Hence
  $$J(s) - K_t(s) = \mathbb{E}_R\Big[\ln(2\pi) - h(W_t + E \mid R)\Big] = \mathbb{E}_R\Big[D_{\mathrm{KL}}\big(g_t * q_R \,\|\, \mathrm{Unif}(\mathbb{T})\big)\Big] \le D_{\mathrm{KL}}\big(g_t \,\|\, \mathrm{Unif}(\mathbb{T})\big)$$
  by the data-processing inequality for KL divergence under circular convolution with $q_R$. $\square$

### 4. Proof of Claim 4 (Certified uniform gap $< 0.900$ bits)

**Converse ($C \ln 2 \le U_{\mathrm{sharp}}$).**
- $C\ln 2 \le B$ is the coherent bound.
- For $u = \min(t, 2.2)$, `code/verify_wiener_phase_audit.py` (Step B1) certifies $w_{2.2}(z) \ge 71/250 = 0.284$ on $[0, 11/16]$, which gives $K_t(s) \ge K_u(s) \ge \frac{1}{2}\ln(1 + s/a(u))$ with $a(u) = d(u) - 0.118 = 0.382 + \frac{1}{2u}$ (since $2\cdot 0.118\, d \le 0.284(d - 0.118)$ for all $d \ge 8/11$). Step B2 certifies the tangent to the concave geometric mean $f(b) = b\exp(e^b E_1(b))$ at $b_0 = 0.015$: $f(0.015) < 2.25(0.015) + 0.571 < a(2.2)$ and $f'(0.015) < 2.25$. By the Laplace endpoint principle, $\ell_{b(u)}(s) \le \ln(s + a(u))$ for $b(u) = \max(a(u) - 1, (a(u) - 0.571)/2.25)$, so $K_t(s) \ge \frac{1}{2}[\ell_{b(u)}(s) - \ln a(u)]$. Output duality with $q(v) \propto (v + b(u))^{-1/2} e^{-v/[2(1+P)]}$ and Claim 3(b) yields the second entry of $U_{\mathrm{sharp}}$.
- The third entry $\frac{B}{2} + c_3(u)$ follows from Claim 3(c) and the monotonicity of $K_t$ in $t$.

**Achievability and gap certification ($U_{\mathrm{sharp}} - I_{\mathrm{Gauss}} \le 0.6238$ nats $< 0.900$ bits).**
By Claim 2(b) and the memoryless lower bound $I_{\mathrm{Gauss}}(P, t) \ge B - \mathbb{E}[J(PX)]$ ($X \sim \mathrm{Exp}(1)$),
$$U_{\mathrm{sharp}}(P, t) - I_{\mathrm{Gauss}}(P, t) \le \min\Big(U_{\mathrm{sharp}}(P, t) - B + \Psi(Pt),\quad U_{\mathrm{sharp}}(P, t) - B + \mathbb{E}[J(PX)]\Big).$$
1. *Rigorous upper bound on $\Psi(r)$:* For each $u > 0$, $(x_1, x_2) \mapsto \big(u + (2x_1 + \alpha(u))^{-1} + (2x_2 + \alpha(u))^{-1}\big)^{-1}$ is jointly concave on $[0, \infty)^2$, so conditional Jensen on a 31-bin rectangular partition of $\mathrm{Exp}(1) \times \mathrm{Exp}(1)$ gives a valid pointwise upper bound $\sum_{i,j} p_i p_j (u + c_{ij}(u))^{-1}$. Because $\alpha(u) = \sqrt{1+2/u} - 1$ decreases with $u$, $c_{ij}(u)$ increases with $u$, so on every step $[u_a, u_b]$ the exact integral satisfies $\frac{1}{2}\int_{u_a}^{u_b} \frac{du}{u + c_{ij}(u)} \le \frac{1}{2}\ln\frac{u_b + c_{ij}(u_a)}{u_a + c_{ij}(u_a)}$. On $[0, u_0]$ ($u_0 = 10^{-3}$) we use $\Psi(u_0) \le \Phi_{\mathrm{Ric}}(u_0)$, and for $r \ge R \approx 809.7$ we use that $\Psi(r) - \frac{1}{2}\ln r$ is strictly decreasing. Step B5 certifies $\Psi(R) - \frac{1}{2}\ln R \le 0.096193$.
2. *Rigorous upper bound on $\mathbb{E}[J(PX)] - \frac{B}{2}$:* Since $0.412 / 2.4 = 103/600 > 3 - 2\sqrt{2} = \max_{s\ge 0} \frac{s}{(1+s)(1+2s)}$ and $c_0 > 0.412$, we have $J(s) \le \min(\ln(1+s), c_0 + \frac{1}{2}\ln(1+2s)) \le c_0 + \frac{1}{2}\ln(1+2s) - 0.412(1 - s/2.4)_+$ for all $s \ge 0$. Using $\mathbb{E}[(1 - PX/s_0)_+] = 1 - \frac{1-e^{-v}}{v} \ge \frac{v}{2+v}$ ($v = s_0/P$), five tangent lines to the concave function $T(y) = c_0 + \frac{1}{2}(\ln y + e^{y/h} E_1(y/h))$ ($y = 1/(1+P)$, $h = 2(1-y)$) certify $\mathbb{E}[J(PX)] - \frac{B}{2} \le 0.483410$ (Step B4). For bounded $P$-intervals $[P_{\mathrm{lo}}, P_{\mathrm{hi}}]$ we also use conditional Jensen on the concave function $s \mapsto \min(\ln(1+s), c_0 + \frac{1}{2}\ln(1+2s))$, noting that for each fixed bin mean $m > 0$ both $\ln\frac{1+Pm}{\sqrt{1+P}}$ and $\frac{1+2Pm}{1+P}$ attain their maxima on $[P_{\mathrm{lo}}, P_{\mathrm{hi}}]$ at an endpoint.
3. *Three drift regimes:*
   - $t \in (0, 1.7]$: using $U_{\mathrm{sharp}} \le \min(B, U_2)$, the Möbius-perspective concavity in $t/A_t$ (`2026-12-13-codex-scheduled.md`) reduces the maximum over $t \in [0, 1.7]$ to the three endpoints $\{0, t_{\mathrm{mid}}, 1.7\}$; Step B6-A certifies max $\le 0.585660$ nats ($0.84493$ bits) and tail $r \ge R$ $\le 0.584752$ nats ($0.84362$ bits).
   - $t \in [1.7, 2.2]$: partitioned into 25 subintervals $[t_j, t_{j+1}]$ of width $0.02$; on each subinterval $K_t \ge K_{t_j}$ validates $c_3(t) \le c_3(t_j)$, certified by exact rational integration of $w_{t_j}(z)$ (Step B3). Step B6-B certifies max $\le 0.623763$ nats ($0.89990$ bits) and tail $r \ge R$ $\le 0.615538$ nats ($0.88803$ bits).
   - $t \ge 2.2$: $U_3 - (B - \mathbb{E}[J(PX)]) \le (c_0 - \frac{\gamma}{2}) + 0.483410 \le 0.613746$ nats ($0.88545$ bits) (Step B4).

The global maximum over $(0, \infty)^2$ is certified $\le 0.623763$ nats $\le 0.89990$ bits $< 0.900$ bits. $\square$

### 5. Proof of Claim 5 (Asymptotically exact two-component mixture duality)

Applying Claim 3(d) to the one-step genie $G_1(P)$ gives $C(P, t)\ln 2 \le D_{\mathrm{KL}}(g_t \,\|\, \mathrm{Unif}(\mathbb{T})) + \sup_{\mathbb{E}[S] \le P} [h(Y) - \ln(\pi e) - \mathbb{E}J(S)]$. For the auxiliary planar density $q_Y(y) = q(|y|^2)/\pi$ with $q(v) = (1-\epsilon) q_1(v) + \epsilon q_2(v)$, $q_1(v) = \frac{v^{-1/2} e^{-v/[2(1+P)]}}{\sqrt{2\pi(1+P)}}$, $q_2(v) = e^{-v}$, we have $-\ln q(v) \le \min(-\ln(1-\epsilon) - \ln q_1(v),\, -\ln\epsilon + v)$. Adding $\frac{1}{2(1+P)}(P - S)$ (zero or positive in expectation):
- For $s \ge s_*$, using the $q_1$ branch gives $\mathbb{E}[-\ln q(V_s)] - 1 - J(s) + \frac{P-s}{2(1+P)} \le -\ln(1-\epsilon) + A(P, s_*)$, since $\frac{1+s}{2(1+P)} + \frac{P-s}{2(1+P)} = \frac{1}{2}$.
- For $0 \le s \le s_*$, using the $q_2$ branch gives $\mathbb{E}[-\ln q(V_s)] - 1 - J(s) + \frac{P-s}{2(1+P)} \le -\ln\epsilon + B(P, s_*)$.

Choosing $\epsilon = e^{B}/(e^A + e^B)$ equates both branches to $\ln(e^A + e^B)$. As $P \to \infty$ with $s_* = \frac{1}{4}\ln(1+P)$, $\sup_{s \ge s_*}(\frac{1}{2}\ell_0(s) - J(s)) \to -\frac{1}{2}\ln(4\pi/e)$, so $A(P, s_*) = \frac{1}{2}\ln\frac{1+P}{2} + o(1)$, while $B(P, s_*) \le \frac{1}{2} + s_* = \frac{1}{4}\ln(1+P) + \frac{1}{2}$. Hence $e^{B - A} = O(P^{-1/4}) \to 0$, so $\ln(e^A + e^B) = A + o(1) = \frac{1}{2}\ln(P/2) + o(1)$, matching Lapidoth's exact high-SNR asymptote for every $t > 0$. $\square$

## Verification

All checks were run from the repository root with Python 3 (stdlib only for the new verifier):

1. **Re-run of prior scripts:**
   - `python3 attempts/wiener-phase-noise-capacity/2026-12-13-codex-scheduled.py`: exited `0` (`285 intervals, max 0.662846..., tail 0.645481...`).
   - `python3 attempts/wiener-phase-noise-capacity/2026-12-12-claude-opus-5-5-explicit-gap.py --kcheck`: exited `0`, reproducing all three polar quadrature vs. MC checks to `< 0.004` nats.
2. **Independent stdlib-only two-sided interval verifier:**
   ```sh
   python3 attempts/wiener-phase-noise-capacity/code/verify_wiener_phase_audit.py
   ```
   Exited `0` in `17.98s` (no third-party packages; 36-digit `ROUND_FLOOR`/`ROUND_CEILING` intervals with 2-ulp transcendental padding; exact `Fraction` polynomial positivity):
   - `[A1]` Attempt 1: $D_4/(4\ln 2) \in [0.981884, 0.981884]$ bits; with $\mathrm{Ein}(1)$: $[0.978654, 0.978654]$ bits; $m = 3$: $> 1.2512$ bits.
   - `[A2]` Attempt 2 `_wgrid` truncation $|k| \le 6$ at $\sigma_W^2 = 100$: relative density asymmetry $3.446 \times 10^{-5}$ (exact $< 10^{-21}$).
   - `[A3]` Attempt 3 MMSE polynomials verified ($\int_0^{17/27} w_{1.7} \ge 0.251334 > 0.241$); directed-rounding nit confirmed at $t = 25/52$ (`b - b_exact = +3.08e-33`, rescued by `down(b/2)` to `-8.46e-33`).
   - `[B1]–[B5]` Certified $w_{2.2}(z) \ge 0.284$, tangent at $b_0 = 0.015$, direct $c_3(t)$ on 26 grid points ($c_3(2.2) \le 0.130336$), $\mathbb{E}[J(PX)] - B/2 \le 0.483410$, and $\Psi(R) - \frac{1}{2}\ln R \le 0.096193$ at $R = 809.69$ (688 nodes).
   - `[B6]` Certified global uniform gap:
     - $t \in (0, 1.7]$: $\le 0.585660$ nats ($\le 0.84493$ bits), tail $\le 0.584752$ nats ($\le 0.84362$ bits).
     - $t \in [1.7, 2.2]$: $\le 0.623763$ nats ($\le 0.89990$ bits), tail $\le 0.615538$ nats ($\le 0.88803$ bits).
     - $t \ge 2.2$: $\le 0.613746$ nats ($\le 0.88545$ bits).
     - **Global uniform gap over $(0, \infty)^2$:** $\le 0.623763$ nats $\le \mathbf{0.89990\text{ bits}} < 0.900\text{ bits}$.
   - `[C1]–[C3]` Verified $\Phi_{\mathrm{Ric}}(r) \le \sqrt{r/2}$, exact high-SNR Gaussian rate gap $\frac{1}{2}\ln(2\pi/e) - \frac{\gamma}{2} = 0.13033$ nats ($0.18803$ bits), and closed-form $\Phi_{\mathrm{Ric}}$ + wrapped-split high-SNR gap $0.41894$ nats ($0.60440$ bits).

## Dead ends

1. **Direct $\ell$-step angular linear prediction on $\mathbb{T}$.** Attempting to generalize Attempt 3's 1-step angular difference $\Phi_2 - \Phi_1$ to a weighted average $\Phi_{\ell+1} - \sum_{i=1}^\ell w_i \Phi_i$ fails because non-integer linear combinations are not well-defined modulo $2\pi$. Moving to the full difference vector $\boldsymbol{\Delta} \in \mathbb{T}^{n-1}$ and running the isotropic torus heat flow with the exact Bayes–Fisher update identity bypasses this obstruction completely.
2. **Closed-form $\Phi_{\mathrm{Ric}}(Pt)$ alone across all $(P, t)$ without $\Psi(Pt)$.** Replacing $S_k$ by its mean $P$ inside the Riccati fixed point loses $\frac{\gamma}{2} = 0.2886$ nats at high $Pt$, pushing the intermediate-drift gap around $t \approx 1.26$ to $1.05$ bits when paired with $U_{\mathrm{sharp}}$. Keeping $(S_k, S_{k+1})$ unaveraged in $\Psi(Pt)$ recovers $0.26$ nats (leaving only $0.028$ nats above the exact infinite-memory Gaussian rate) while preserving joint concavity and monotonicity for interval certification.
3. **Single-component Gamma duality at large $t$ to beat $0.885$ bits.** For any $b \ge 0$ with $\alpha = 1/2$, the $s = 0$ value $K_t(0) - \frac{1}{2}\ell_0(0) = \gamma/2$ caps the constant of $\frac{B}{2} + c_3$ at $c_0 - \gamma/2 = 0.13033$ nats, leaving a $0.613$-nat ($0.885$-bit) gap against $B - \mathbb{E}[J(PX)]$ around $P \sim 5$–$50$. Claim 5's two-component mixture closes this gap to $0.188$ bits as $P \to \infty$, while closing it at moderate $P \in [3, 50]$ requires a lower-order Gamma shape $\alpha \in (0.35, 0.48)$ with a rigorous lower bound on $J(s)$ near $s \in [0.5, 10]$ (not just $\frac{1}{2}\ln(1+2s)$).
4. **Exact finite-SNR capacity and oversampled pre-log.** Neither the one-step genie (which drops multi-symbol amplitude–phase memory in the converse) nor i.i.d. Gaussian inputs (which are strictly suboptimal by $0.188$ bits even at high SNR because half-normal amplitudes beat Rayleigh amplitudes) can yield exact $C(P, \sigma_W^2)$. The continuous-time bandwidth-constrained oversampled pre-log remains untouched by symbol-spaced arguments.

## Novelty Check

- **Primary literature checked:** Lapidoth (IEEE ITW 2002, high-SNR formula $\frac{1}{2}\log(\mathrm{SNR}/2) + \log(2\pi) - h(\Theta) + o(1)$); Lapidoth & Moser (*IEEE Trans. Inf. Theory*, 2003, duality & $\mathbb{E}\ln V_s$); Guo, Shamai & Verdú (*IEEE Trans. Inf. Theory*, 2005, vector I-MMSE); Durisi et al. (ITA 2013, one-step genie); Barletta, Magarini, Pecorino & Spalvieri (*IEEE Trans. Inf. Theory*, 2014, Markov phase-noise rate bounds); Khanzadi, Krishnan, Söder & Eriksson (*IEEE Trans. Commun.*, 2015, arXiv:1503.08644, numerical Gamma-duality upper bounds at fixed $\sigma_W^2 \in \{10^{-3}, 10^{-2}\}$); Ghozlan & Kramer (*IEEE Trans. Inf. Theory*, 2017, oversampled Wiener models); Barletta & Rini (arXiv:1701.04982 / ISIT 2017, uniform constant gap $6.65$ bits; arXiv:2001.07485, quoting $7.36$ bits for the symbol-spaced constant gap); Farsi et al. (arXiv:2405.05709, correlated MIMO phase noise); plus December 2026 web searches for recent discrete-time Wiener phase-noise constant-gap bounds.
- **What is new here:**
  1. The **exact Bayes–Fisher update identity on $\mathbb{T}$** coupled with the **isotropic torus heat flow on $\mathbb{T}^{n-1}$** and forward/backward Riccati recursion (Claim 1 & Claim 2), producing the first closed-form multi-letter lower bound $\ln(1+P) - \Phi_{\mathrm{Ric}}(Pt)$ whose gap vanishes as $O(\sqrt{Pt}) \to 0$ and the unaveraged bound $\Psi(Pt)$ within $0.041$ bits of the exact infinite-memory Gaussian rate at high SNR.
  2. The explicit **$< 0.900$-bit certified uniform constant gap** across all $(P, \sigma_W^2) \in (0, \infty)^2$ (Claim 4), improving `2026-12-13-codex-scheduled.md` ($0.976$ bits) by $0.076$ bits and Barletta–Rini ($6.65$/$7.36$ bits) by more than $7\times$, together with the exact $t = \infty$ score identity $J'(s) \ge (1+2s)/(4s^2+3s+1)$, 3-line proof of $J(s) \ge \frac{1}{2}\ell_0(s) + \frac{\gamma}{2}$, and asymptotically exact two-component mixture duality (Claim 5).

## Publication Triage

### *IEEE Transactions on Information Theory* 4-Axis Assessment

| Axis | Score | Justification |
|---|---|---|
| **Correctness** | **5/5** *(analytic + interval-certified; Lean pending)* | Every analytic step across Attempts 1, 3, and this work has been line-by-line audited with zero gaps, and all finite inequalities are independently certified in 36-digit two-sided outward-rounded stdlib interval arithmetic and exact `Fraction` polynomial certificates (`code/verify_wiener_phase_audit.py`, exit `0`). *Mandatory pre-paper gate:* `lean_status` is currently `pending`, so Lean 4 formalization of the analytic theorems must be completed before drafting a manuscript under `paper/`. |
| **Novelty** | **4/5** | Combines genuinely new information-theoretic tools: (i) the Toric Bayes–Fisher / Riccati–De Bruijn multi-letter lower bound on $\mathbb{T}^{n-1}$ (giving vanishing low-drift gap and near-exact high-SNR Gaussian rate), (ii) the 2-derivative unwrapped score projection + Laplace endpoint principle + two-component mixture duality matching Lapidoth at high SNR, and (iii) Attempt 1's parameter-uniform $O((\ln m)/m)$ block-genie approximation theorem. |
| **Significance** | **4/5** | Slashes the best published uniform constant gap for the classical discrete-time Wiener phase-noise channel (Barletta–Rini 2017/2020: $6.65$–$7.36$ bits) by over $7\times$ to $< 0.900$ bits via explicit elementary bounds, eliminates the low-drift lookback floor, and unifies finite-SNR and Lapidoth high-SNR regimes. Kept at 4/5 (not 5/5) because exact finite-SNR capacity and the oversampled pre-log remain open. |
| **Exposition** | **4/5** | Cleanly structured around three modular theorems (Toric Riccati–De Bruijn lower bound, sharpened score-duality converse with certified $< 0.900$-bit uniform gap, and parameter-uniform block-genie approximation), with routine interval enclosures cleanly separable into an appendix and reproducible stdlib script. |

### Strongest Case for Rejection

A hostile *IEEE T-IT* referee would raise three serious objections:
1. **Still a constant-gap result, not exact capacity or oversampled pre-log.** The paper does not compute the exact finite-SNR capacity $C(P, \sigma_W^2)$, does not characterize the capacity-achieving input process (known to be non-Gaussian with memory), and does not address the major continuous-time / oversampled pre-log open problem (Ghozlan–Kramer 2017; Barletta–Rini 2020).
2. **Computer-assisted finite enclosure for the sub-0.9-bit constant.** While the closed-form lower bound $\ln(1+P) - \Phi_{\mathrm{Ric}}(Pt)$ and the large-drift upper bound $\frac{B}{2} + c_0 - \frac{\gamma}{2}$ are purely analytic, tightening the global uniform gap below $0.900$ bits relies on a finite interval-arithmetic verification over $688$ $r$-nodes and $25$ $t$-subintervals (and polynomial positivity checks for $w_t$). A purist referee might ask whether the $< 1$-bit elementary gap can be proved completely by hand without interval arithmetic.
3. **Overlap of standard high-level templates.** Output duality, the one-step genie, I-MMSE, and i.i.d. Gaussian achievability are classic ingredients in the phase-noise literature (Lapidoth–Moser 2003, Durisi et al. 2013, Khanzadi et al. 2015, Barletta–Rini 2017); the paper must foreground clearly why the Toric Bayes–Fisher / Riccati–De Bruijn flow on $\mathbb{T}^{n-1}$, the 2-derivative score projection, and the $O((\ln m)/m)$ block-genie replacement theorem are genuine methodological advances rather than parameter tuning.

### Verdict

**`PROMOTE to Full Paper`** (suggested slug: `wiener-phase-noise-sub-bit-gap`), **contingent on clearing the mandatory Lean 4 formalization gate first** (per `paper/MANUSCRIPT_STANDARDS.md` §1.6, since `lean_status` is currently `pending`). The combined result — uniting the Toric Bayes–Fisher / Riccati–De Bruijn multi-letter lower bound (vanishing gap as $P\sigma_W^2 \to 0$), the certified $< 0.900$-bit elementary uniform constant gap (a $> 7\times$ improvement over Barletta–Rini's $6.65$/$7.36$ bits), the asymptotically exact two-component mixture converse, and the parameter-uniform $O((\ln m)/m)$ block-genie approximation theorem — clears the *IEEE T-IT* Full Paper bar on all four axes once formalized.

## References

- Prior attempts audited: `2026-12-12-codex-new-r1-e.md`, `2026-12-12-claude-opus-5-5-explicit-gap.md` (`2026-12-12-claude-opus-5-5-explicit-gap.py`), `2026-12-13-codex-scheduled.md` (`2026-12-13-codex-scheduled.py`).
- Verification script: `code/verify_wiener_phase_audit.py`.
- A. Lapidoth, "On phase noise channels at high SNR," *Proc. IEEE Inf. Theory Workshop (ITW)*, 2002.
- A. Lapidoth and S. M. Moser, "Capacity bounds via duality with applications to multiple-antenna systems on flat-fading channels," *IEEE Trans. Inf. Theory*, vol. 49, no. 10, pp. 2426–2467, Oct. 2003.
- D. Guo, S. Shamai (Shitz), and S. Verdú, "Mutual information and minimum mean-square error in Gaussian channels," *IEEE Trans. Inf. Theory*, vol. 51, no. 4, pp. 1261–1282, Apr. 2005.
- G. Durisi, A. Tarable, C. Camarda, and G. Montorsi, "On the capacity of MIMO Wiener phase-noise channels," *Proc. Inf. Theory Appl. Workshop (ITA)*, 2013.
- L. Barletta, M. Magarini, S. Pecorino, and A. Spalvieri, "Upper and lower bounds to the information rate transferred through first-order Markov channels with free-running continuous state," *IEEE Trans. Inf. Theory*, vol. 60, no. 7, pp. 3834–3844, Jul. 2014.
- M. R. Khanzadi, R. Krishnan, J. Söder, and T. Eriksson, "On the capacity of the Wiener phase-noise channel: Bounds and capacity-achieving distributions," *IEEE Trans. Commun.*, vol. 63, no. 11, pp. 4166–4177, Nov. 2015 (arXiv:1503.08644).
- H. Ghozlan and G. Kramer, "Models and information rates for Wiener phase noise channels," *IEEE Trans. Inf. Theory*, vol. 63, no. 4, pp. 2376–2393, Apr. 2017 (arXiv:1503.03130).
- L. Barletta and S. Rini, "Capacity of discrete-time Wiener phase noise channels to within a constant gap," arXiv:1701.04982, 2017 (and *Proc. IEEE ISIT*, 2017).
- L. Barletta and S. Rini, "On the capacity of the oversampled Wiener phase noise channel," arXiv:2001.07485, 2020.
- A. Farsi, L. Barletta, and G. Kramer, "On the capacity of correlated phase-noise channels," arXiv:2405.05709, 2024.

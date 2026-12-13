---
problem: randomized-communication-direct-product
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audit `2026-12-12-codex-new-r1-e.md` (verifying both Claim 1 and Claim 2 in full, including every step of the finite-$k$ per-input seed-resampling converse, active-slot scheduled-bit pairing, separator submodularity identity, random-ordering color-hashing achievability, simplex-compactness rounding, and output-convention equivalence) and establish three new extensions directly from its variational formula $E_f(r) = \sup_\mu \inf_V \max\{L, U - r\}$:

1. **Exact Fenchel–Legendre dual, unconstrained scalar reformulation of SDPC, and single-letter collapse at $\lambda = 1/2$ (Claim 1):** We prove directly via slot-split time-sharing that the achievable $(L, U)$-region is convex for every $\mu$, apply Sion's minimax theorem to prove $E_f(r) = \sup_{\lambda \in [0,1]} (\Phi_f(\lambda) - \lambda r)$, show that the Strong Direct Product Conjecture is equivalent to the *unconstrained* scalar lower bound $\Phi_f(\min(1, \gamma/R)) \ge \eta$, prove exact single-letter collapse at $\lambda = 1/2$, and establish the exact conservation identity $I(X,Y;V) + I(X;Y \mid V) - I(X;Y) = (L-h) + (U-h)$ together with the per-step correlation-creation bound $I(X;Y \mid V) - I(X;Y) \le L - h$.
2. **Exact closed-form evaluations on canonical total Boolean functions (Claim 2):** We evaluate $E_{\mathrm{XOR}_2}^{\mathrm{both}}(r) = (1 - r/2)_+$ and $E_{\mathrm{AND}_2}^{\mathrm{Bob}}(r) = (1 - r)_+$ exactly for all $r \ge 0$; prove the exact golden-ratio identity $\Phi_{\mathrm{AND}_2}^{\mathrm{both}}(1/2) = \log_2 \phi \approx 0.6942419$, giving $E_{\mathrm{AND}_2}^{\mathrm{both}}(r) \ge \max\{1 - r, \log_2\phi - r/2, 0\}$ (in particular $E_{\mathrm{AND}_2}^{\mathrm{both}}(1) \ge \log_2\phi - 1/2 \approx 0.19424 > 0$ and $r_0^{\mathrm{both}}(\mathrm{AND}_2) \ge 2\log_2\phi \approx 1.38848$); and prove the tight randomized-hashing upper bound $E_{\mathrm{EQ}_n}^{\mathrm{Bob}}(r) \le \log_2(1 + 2^{-r})$ for all integers $r \ge 0$.
3. **Spectral-dyadic strong direct product theorem reaching the exact optimal threshold $2\log_2(1/\sigma_\mu(f))$ (Claim 3):** Combining the correlation-creation bound, a zero-constant KL-tail lemma, and a dyadic level-set decomposition of the likelihood-ratio product $\alpha_v(x)\beta_v(y)$, we prove an explicit non-asymptotic lower bound on $E_f^{\mathrm{Bob}}(r)$ for every total Boolean $f$ and every product distribution $\mu = \mu_X \times \mu_Y$ with weighted spectral norm $\sigma_\mu(f) := \|M_f\|_{L^2(\mu_X)\to L^2(\mu_Y)}$. For Inner Product $\mathrm{IP}_n$ ($\sigma = 2^{-n/2}$), this gives an explicit two-sided bracket on $E_{\mathrm{IP}_n}^{\mathrm{Bob}}(\alpha n)$ all the way up to the exact optimal communication threshold $\alpha \uparrow 1$ ($r = (1-\varepsilon)n$), improving by a factor of $2$ over naive $\log_2(1/\mathrm{disc}) = n/2$ thresholds.

All identities, inequalities, and evaluations are independently verified by `code/verify_direct_product_audit.py`.

## Independent Audit of `2026-12-12-codex-new-r1-e.md`

We checked every mathematical step of both claims in `2026-12-12-codex-new-r1-e.md` (with binary logarithms and finite nonempty alphabets $\mathcal{X}, \mathcal{Y}$):

1. **Claim 1 — Converse (`[verified]`):**
   - *Per-input seed conditioning:* Grouping identical deterministic protocol trees of depth $\le C$ makes the public seed $S$ finite. Conditioning $S$ on success *at each individual input $(x^k, y^k)$* preserves the exact i.i.d. input marginal $\mu^{\otimes k}$ while ensuring deterministic correctness $O = F^k$ on the support, and by the golden formula $I(S; X^k, Y^k) = \mathbb{E}[D(P_{S\mid X^k,Y^k}\|P_S^{\mathrm{orig}})] - D(P_S\|P_S^{\mathrm{orig}}) \le \log(1/p)$.
   - *Scheduled-bit active-slot pairing:* Splitting each protocol step $t \in \{1,\dots,C\}$ into an Alice slot $2t-1$ and a Bob slot $2t$ with deterministic dummy `0` padding gives $H(M_{2t-1}\mid X^k, P_{2t-1}) = 0$ (hence $a_{2t-1} \ge b_{2t-1}$) and $H(M_{2t}\mid Y^k, P_{2t}) = 0$ (hence $b_{2t} \ge a_{2t}$). Because the active-speaker indicators $A_t, B_t \in \{0,1\}$ are $P_{2t-1}$-measurable with $A_t + B_t \le 1$, each pair contributes $k|a_{2t-1}-b_{2t-1}| + k|a_{2t}-b_{2t}| \le \Pr(A_t=1) + \Pr(B_t=1) \le 1$, so summing over all $2C$ slots gives $\sum_{u=1}^{2C} k|a_u - b_u| \le C$ exactly (without losing a factor of $2$).
   - *Seed assignment and separator submodularity:* Assigning $S$ to whichever sender charges *more* ($\max(a_2, b_2)$) retains the identical interior telescoping sum $\sum_{i=1}^{k-1} H(W\mid D_i) - \sum_{i=1}^k H(W\mid B_i)$ and a single boundary term $\max\{H(S\mid Y^k), H(S\mid X^k)\} \le H(S)$. Defining $U_r := \bigcup_{i=1}^r B_i = (X_{\le r}, Y_{\ge 1})$ gives $U_r \cap B_{r+1} = (X_{\le r}, Y_{\ge r+1}) = D_r$ and $U_r \cup B_{r+1} = U_{r+1}$ for $1 \le r \le k-1$; entropy submodularity yields $\sum_{i=1}^k H(W, B_i) \ge H(W, X^k, Y^k) + \sum_{i=1}^{k-1} H(W, D_i)$, and subtracting the exact independent-pair identity $\sum_{i=1}^k H(B_i) - \sum_{i=1}^{k-1} H(D_i) = H(X^k, Y^k)$ yields $k(h + \max(a_2, b_2) + \sum_{u=1}^{2C}\min(a_u, b_u)) \le H(S) - H(W\mid X^k, Y^k) = I(S; X^k, Y^k) \le \log(1/p)$. Because $S$ already carries $\max(a_2, b_2)$, this simultaneously bounds $L \le k^{-1}\log(1/p)$ and $U - C/k \le k^{-1}\log(1/p)$ at every finite $k \ge 1$ and $C \ge 0$ (and repeats with identical $V$ for both parties in `Both-local`).
2. **Claim 1 — Achievability (`[verified]`):**
   - For fixed joint type $T_{XYV}$, allocating $0 \le r_t \le |a_t - b_t|$ with $\sum_t r_t = \min(r, \sum_t |a_t - b_t|)$ and $\ell_t = \lfloor k r_t \rfloor$ keeps total communication $\sum_t \ell_t \le \lfloor kr \rfloor$ deterministically even on off-type guesses.
   - For each $g \in G \subseteq A \cap B$, the events $E_g = \{g \text{ is }\pi\text{-first in } A \cup \{w \in B : c(w) = c(g)\}\}$ are pairwise disjoint; conditioning on $c$ and applying Jensen to $u \mapsto 1/u$ gives $\Pr(\bigcup_{g\in G} E_g) \ge |G|/(|A| + 2^{-\ell_t}|B\setminus A|) \ge |G|/(|A| + 2^{-\ell_t}|B|)$, including at $\ell_t = 0$.
   - Standard conditional type-class bounds give $-\frac{1}{k}\log \frac{|G|}{|A|+2^{-\ell_t}|B|} \le \max(b_t, a_t - r_t) + O(\log(k+1)/k) = \max(a_t, b_t) - r_t + O(\log(k+1)/k)$ (when Alice sends, $a_t \ge b_t$ and $r_t \le a_t - b_t$).
   - Simplex compactness gives a finite uniform covering list of kernels $\{K_{\mu_j}\}_{j=1}^N$ with bounded alphabets and lengths; exact-marginal cell-wise count rounding changes each joint probability by at most $1/k$ (TV distance $\le |\mathcal{X}||\mathcal{Y}||\mathcal{V}_j|/k \to 0$ uniformly), and uniform public-coin guessing of $T_{XY}$ adds at most $|\mathcal{X}||\mathcal{Y}|\log(k+1)/k \to 0$.
3. **Claim 2 — Equivalence & output conventions (`[verified]`):**
   - Necessity ($r = c'R/2 \implies E_f(r) \ge c \implies \sup_\mu \inf_{L \le c/2} U \ge (c'/2)R$) and sufficiency (choosing $\mu$ with $\inf_{L \le \delta} U > \frac{3}{4}\alpha R$ at $r = \frac{1}{2}\alpha R$ gives $E_f(r) \ge \min(\delta, \alpha/4) > 0$ using $R \ge 1$, then invoking finite-$k$ monotonicity $E_f(C/k) \ge E_f(r)$) are completely rigorous.
   - Output-convention equivalence across `Both-local`, `Announced`, and `Bob-only` is exact: for nonconstant $f$, $R_{1/3}^{\mathrm{both}}(f) \ge 1$ and $R_{1/3}^{\mathrm{both}}(f) \le R_{1/3}^{\mathrm{ann}}(f) \le R_{1/3}^{\mathrm{both}}(f) + 1 \le 2 R_{1/3}^{\mathrm{both}}(f)$, while for bounded positive $R$ fixing one input so the other varies $f$ gives $p_k(C) \le 2^{C-k}$.

No gaps or errors were found in `2026-12-12-codex-new-r1-e.md`.

## Approach

To push beyond the general variational characterization, we exploit the geometry of the $(L, U)$ functional:
1. By introducing an independent slot-splitting coin $V_0 = Q \perp (X, Y)$, we convexify the achievable $(L, U)$-region directly in the single-copy domain and dualize $\max\{L, U - r\}$ via Sion's minimax theorem into a single-parameter functional $\Phi_f(\lambda)$ for $\lambda \in [0, 1]$.
2. At $\lambda = 1/2$, the weights $(1-\lambda)\min(a_t, b_t) + \lambda\max(a_t, b_t) = \frac{1}{2}(a_t + b_t)$ telescope via the chain rule into a *single-variable* (non-interactive!) functional $\frac{1}{2}(I(X; V\mid Y) + I(Y; V\mid X))$, enabling exact closed-form evaluations on $\mathrm{XOR}_2$ and $\mathrm{AND}_2$.
3. For arbitrary multi-step sequences $V = (V_1, \dots, V_m)$ under product distributions $\mu = \mu_X \times \mu_Y$, the per-step correlation-creation identity $I(X; Y\mid V_{\le t}) - I(X; Y\mid V_{<t}) \le \min(a_t, b_t)$ controls $I(X; Y\mid V) \le L - h$, reducing prediction under $P_{XY\mid v}$ via Pinsker to prediction under the product law $P_{X\mid v} \times P_{Y\mid v}$. Decomposing the likelihood ratios $\alpha_v(x) = P_{X\mid v}(x)/\mu_X(x)$ and $\beta_v(y) = P_{Y\mid v}(y)/\mu_Y(y)$ into dyadic level sets yields a spectral bound scaling as $2^{T/2}\sigma_\mu(f)$ (rather than $2^T \sigma_\mu(f)$), while the tail $\alpha_v(X)\beta_v(Y) > 2^{T-1}$ is controlled by $I(X;V) + I(Y;V) = (U-h) + (L-h) - 2I(X;Y\mid V)$ via a zero-constant KL-tail lemma.

## Claims

All conventions follow `2026-12-12-codex-new-r1-e.md`: binary logarithms, $f: \mathcal{X} \times \mathcal{Y} \to \{0,1\}$ total Boolean, $a_t = I(X; V_t \mid Y, V_{<t})$, $b_t = I(Y; V_t \mid X, V_{<t})$, $L = h + \sum_t \min(a_t, b_t)$, $U = h + \sum_t \max(a_t, b_t)$. Define for $\lambda \in [0, 1]$:
$$
\Phi_f(\lambda) := \sup_\mu \inf_{V \mid X, Y} \Big\{ h + \sum_{t=1}^m \big((1-\lambda)\min(a_t, b_t) + \lambda\max(a_t, b_t)\big) \Big\}.
$$

1. **[proved] (Fenchel–Legendre Duality, Unconstrained SDPC Equivalence, and Conservation Identities)**
   For every total Boolean function $f$ (under either `Bob-only` or `Both-local`):
   - **(a) Convexity & Fenchel dual:** For every $\mu$, $\mathcal{R}_\mu := \mathrm{cl}\{(L(\mu, V), U(\mu, V)) : V\text{ finite}\} + \mathbb{R}_{\ge 0}^2$ is convex. Consequently,
     $$E_f(r) = \sup_{\lambda \in [0, 1]} \big(\Phi_f(\lambda) - \lambda r\big) \qquad \forall r \ge 0,$$
     $r \mapsto E_f(r)$ is convex, nonincreasing, and $1$-Lipschitz on $[0,\infty)$, with $E_f(0) = 1$ whenever $f$ is nonconstant (for `Both-local`, or depends on $x$ for `Bob-only`), and exact zero-exponent threshold $r_0(f) := \inf\{r \ge 0 : E_f(r) = 0\} = \sup_{\lambda \in (0, 1]} \Phi_f(\lambda)/\lambda$.
   - **(b) Unconstrained scalar equivalence of SDPC:** The Strong Direct Product Conjecture holds if and only if there exist absolute constants $\gamma, \eta > 0$ such that for all total Boolean $f$ with $R = R_{1/3}(f) \ge 1$,
     $$\Phi_f\left(\min\Big(1, \frac{\gamma}{R}\Big)\right) \ge \eta.$$
   - **(c) Single-letter collapse at $\lambda = 1/2$:** $\Phi_f(1/2)$ collapses to a single auxiliary random variable (no interactive sequence needed):
     $$\Phi_f(1/2) = \sup_\mu \inf_{V \mid X, Y\text{ (single RV)}} \Big\{ h + \frac{1}{2}\big(I(X; V \mid Y) + I(Y; V \mid X)\big) \Big\},$$
     and for `Both-local` satisfies $\Phi_f^{\mathrm{both}}(1/2) \le \sup_\mu \frac{1}{2}(H(F \mid Y) + H(F \mid X))$ (attained by $V = F$).
   - **(d) Exact conservation and correlation-creation bounds:** For every $\mu$ and every finite sequence $V = (V_1, \dots, V_m)$,
     $$I(X, Y; V) + I(X; Y \mid V) - I(X; Y) = (L - h) + (U - h),$$
     $$I(X; Y \mid V) - I(X; Y) \le \sum_{t=1}^m \min(a_t, b_t) = L - h.$$

2. **[proved] (Exact Closed-Form Evaluations on $\mathrm{XOR}_2$, $\mathrm{AND}_2$, and $\mathrm{EQ}_n$)**
   - **(a) $\mathrm{XOR}_2$ ($f(x,y) = x \oplus y$):** $E_{\mathrm{XOR}_2}^{\mathrm{Bob}}(r) = (1 - r)_+$ and $\Phi_{\mathrm{XOR}_2}^{\mathrm{both}}(1/2) = 1$, whence
     $$E_{\mathrm{XOR}_2}^{\mathrm{both}}(r) = \left(1 - \frac{r}{2}\right)_+ \qquad \forall r \ge 0.$$
   - **(b) $\mathrm{AND}_2$ ($f(x,y) = x \wedge y$):** $E_{\mathrm{AND}_2}^{\mathrm{Bob}}(r) = (1 - r)_+$ for all $r \ge 0$. Under `Both-local`, with $\phi = \frac{1+\sqrt{5}}{2}$,
     $$\Phi_{\mathrm{AND}_2}^{\mathrm{both}}(1/2) = \log_2 \phi \approx 0.6942419,$$
     attained uniquely at $\mu^*(0,0) = 0$, $\mu^*(0,1) = \mu^*(1,0) = \frac{5-\sqrt{5}}{10}$, $\mu^*(1,1) = \frac{1}{\sqrt{5}}$. Consequently,
     $$E_{\mathrm{AND}_2}^{\mathrm{both}}(r) \ge \max\left\{1 - r,\ \log_2\phi - \frac{r}{2},\ 0\right\} \qquad \forall r \ge 0,$$
     giving $E_{\mathrm{AND}_2}^{\mathrm{both}}(1) \ge \log_2\phi - \frac{1}{2} \approx 0.19424 > 0$ and $r_0^{\mathrm{both}}(\mathrm{AND}_2) \ge 2\log_2\phi \approx 1.38848$.
   - **(c) $\mathrm{EQ}_n$ ($f(x,y) = \mathbf{1}[x=y]$ on $\{0,1\}^n$):** For every integer $r \ge 0$, balanced randomized inner-product hashing yields
     $$E_{\mathrm{EQ}_n}^{\mathrm{Bob}}(r) \le \log_2(1 + 2^{-r}).$$

3. **[proved] (Spectral-Dyadic Strong Direct Product Theorem with Optimal Threshold $2\log_2(1/\sigma_\mu(f))$)**
   Let $f: \mathcal{X} \times \mathcal{Y} \to \{0,1\}$ be any total Boolean function and let $\mu = \mu_X \times \mu_Y$ be any product distribution with weighted spectral norm
   $$\sigma := \sigma_\mu(f) := \sup_{\|u\|_{L^2(\mu_X)} \le 1,\, \|w\|_{L^2(\mu_Y)} \le 1} \Big|\mathbb{E}_{\mu_X \times \mu_Y}\big[u(X)\, (-1)^{f(X,Y)}\, w(Y)\big]\Big|.$$
   Then for every finite auxiliary sequence $V = (V_1, \dots, V_m)$ (with $d := I(X; Y \mid V) \in [0, L - h]$ and `Bob-only` $h = H(F \mid Y, V)$) and every integer $T > 1 + 1/\ln 2$,
   $$1 - 2 H_2^{-1}(h) - \sqrt{2 \ln 2 \cdot d} \ \le\ (2 + \sqrt{2})\, \sigma\, 2^{T/2} + \frac{U + L - 2h - 2d}{T - 1 - 1/\ln 2},$$
   where $H_2^{-1}: [0,1] \to [0, 1/2]$ is the inverse binary entropy function. In particular, for Inner Product $\mathrm{IP}_n(x, y) = \bigoplus_{i=1}^n x_i y_i$ (where $\sigma_{U_n \times U_n}(\mathrm{IP}_n) = 2^{-n/2}$), setting $T = n - 2\lceil\log_2((2+\sqrt{2})/\varepsilon)\rceil$ yields a non-asymptotic strong direct product theorem at every finite $k \ge 1$ and every rate $r = \alpha n$ up to the exact optimal threshold $\alpha \uparrow 1$:
   $$\left(\frac{\sqrt{2\ln 2 + 4(1 - \alpha)} - \sqrt{2\ln 2}}{2}\right)^2 - O\left(\frac{\log n}{n}\right) \ \le\ E_{\mathrm{IP}_n}^{\mathrm{Bob}}(\alpha n) \ \le\ 1 - \alpha \qquad \forall \alpha \in [0, 1).$$

## Details

### Proof of Claim 1

**(a) Slot-split convexity and Fenchel–Legendre dual.**
Fix $\mu \in \Delta(\mathcal{X} \times \mathcal{Y})$, two finite sequences $V^{(1)} = (V_1^{(1)}, \dots, V_{m_1}^{(1)})$ and $V^{(2)} = (V_1^{(2)}, \dots, V_{m_2}^{(2)})$ achieving $(L_1, U_1)$ and $(L_2, U_2)$, and $\lambda \in [0, 1]$. Define a sequence $V$ of length $1 + m_1 + m_2$:
- $V_0 = Q \sim \mathrm{Bern}(\lambda)$ independent of $(X, Y)$ (so $a_0 = b_0 = 0$);
- for $t = 1, \dots, m_1$, set $V_t = V_t^{(1)}$ if $Q = 1$ and $V_t = \bot$ (constant) if $Q = 0$;
- for $s = 1, \dots, m_2$, set $V_{m_1 + s} = V_s^{(2)}$ if $Q = 0$ and $V_{m_1 + s} = \bot$ if $Q = 1$.

Then for $1 \le t \le m_1$, $a_t = \lambda a_t^{(1)}$ and $b_t = \lambda b_t^{(1)}$, while for $1 \le s \le m_2$, $a_{m_1+s} = (1-\lambda) a_s^{(2)}$ and $b_{m_1+s} = (1-\lambda) b_s^{(2)}$. Likewise $H(F \mid Y, V) = \lambda H(F \mid Y, V^{(1)}) + (1-\lambda) H(F \mid Y, V^{(2)})$ (and the same for $X$), so $h \le \lambda h_1 + (1-\lambda) h_2$ (with equality for `Bob-only` and by subadditivity of $\max$ for `Both-local`). Hence $L \le \lambda L_1 + (1-\lambda) L_2$ and $U \le \lambda U_1 + (1-\lambda) U_2$, proving that $\mathcal{R}_\mu$ is convex.

Now apply Sion's minimax theorem on the compact convex interval $[0, 1]$ and the convex set $\mathcal{R}_\mu$:
$$\inf_{(x,y) \in \mathcal{R}_\mu} \max\{x, y - r\} = \inf_{(x,y) \in \mathcal{R}_\mu} \max_{\lambda \in [0,1]} \big((1-\lambda) x + \lambda(y - r)\big) = \max_{\lambda \in [0, 1]} \inf_{(x,y) \in \mathcal{R}_\mu} \big((1-\lambda) x + \lambda(y - r)\big).$$
Taking $\sup_\mu$ on both sides and commuting the two suprema $\sup_\mu$ and $\sup_{\lambda \in [0,1]}$ gives $E_f(r) = \sup_{\lambda \in [0,1]}(\Phi_f(\lambda) - \lambda r)$. As a pointwise supremum of affine functions $\lambda \mapsto \Phi_f(\lambda) - \lambda r$ with slopes in $[-1, 0]$, $E_f(r)$ is convex, nonincreasing, and $1$-Lipschitz. At $r = 0$, $E_f(0) = \Phi_f(1) = \sup_\mu \inf_V U$. Taking $V = \emptyset$ gives $U \le H(F \mid Y) \le 1$ (and $\le 1$ for `Both-local`), while for any nonconstant $f$ (depending on $x$ under `Bob-only`), choosing $y_0$ and $x_0, x_1$ with $f(x_0, y_0) \ne f(x_1, y_0)$ and $\mu = \frac{1}{2}\delta_{(x_0, y_0)} + \frac{1}{2}\delta_{(x_1, y_0)}$ gives $U \ge H(F \mid Y, V) + \sum_t a_t = H(F \mid V) + I(X; V) \ge H(F \mid V) + I(F; V) = H(F) = 1$, so $E_f(0) = 1$. Finally, $E_f(r) = 0 \iff \forall \lambda \in (0, 1],\, \Phi_f(\lambda) \le \lambda r \iff r \ge \sup_{\lambda \in (0,1]} \Phi_f(\lambda)/\lambda$.

**(b) Unconstrained scalar equivalence of SDPC.**
- ($\Rightarrow$) Suppose SDPC holds with constants $c, c' > 0$. For $R \ge 1$, taking $r = c'R/2$ gives $E_f(r) \ge c$ (as in Claim 2 of `2026-12-12-codex-new-r1-e.md`). By part (a), there exists $\lambda \in [0, 1]$ with $\Phi_f(\lambda) - \lambda r \ge c/2$. Since $\Phi_f(\lambda) \le \Phi_f(1) \le 1$, we must have $\lambda r < 1$, i.e., $\lambda < \frac{2}{c' R}$. Since $\Phi_f$ is nondecreasing in $\lambda$, setting $\gamma = 2/c'$ and $\eta = c/2$ gives $\Phi_f(\min(1, \gamma/R)) \ge \Phi_f(\lambda) \ge \eta$.
- ($\Leftarrow$) Suppose $\Phi_f(\min(1, \gamma/R)) \ge \eta > 0$ for all total Boolean $f$ with $R \ge 1$. Set $c' = \min\big(\frac{\eta}{2\gamma}, \frac{1}{2\gamma}\big)$ and $r = c' R$. If $R \ge \gamma$, choosing $\lambda = \gamma/R \in (0, 1]$ gives $E_f(r) \ge \Phi_f(\gamma/R) - \frac{\gamma}{R} c' R \ge \eta - \frac{\eta}{2} = \frac{\eta}{2}$. If $1 \le R < \gamma$, choosing $\lambda = 1$ gives $E_f(r) \ge \Phi_f(1) - c' R \ge 1 - \frac{1}{2} = \frac{1}{2}$. In both cases $E_f(c' R) \ge \min(\eta/2, 1/2) > 0$, which implies SDPC by Claim 1's finite-$k$ converse.

**(c) Single-letter collapse at $\lambda = 1/2$.**
At $\lambda = 1/2$, $(1-\lambda)\min(a_t, b_t) + \lambda\max(a_t, b_t) = \frac{1}{2}(a_t + b_t)$, so by the chain rule $\sum_{t=1}^m \frac{1}{2}(a_t + b_t) = \frac{1}{2}(I(X; V \mid Y) + I(Y; V \mid X))$, which depends only on the joint law of $(X, Y, V)$ as a single random variable $V = (V_1, \dots, V_m)$. Setting $V = F = f(X, Y)$ gives $h = 0$, $I(X; F \mid Y) = H(F \mid Y)$, and $I(Y; F \mid X) = H(F \mid X)$, proving $\Phi_f^{\mathrm{both}}(1/2) \le \sup_\mu \frac{1}{2}(H(F \mid Y) + H(F \mid X))$.

**(d) Exact conservation and correlation-creation bounds.**
For every $t \in \{1, \dots, m\}$, expanding $I(X; Y, V_t \mid V_{<t})$ in two orders gives
$$I(X; Y \mid V_{\le t}) - I(X; Y \mid V_{<t}) = I(X; V_t \mid Y, V_{<t}) - I(X; V_t \mid V_{<t}) \le a_t,$$
and by symmetry in $(X, Y)$,
$$I(X; Y \mid V_{\le t}) - I(X; Y \mid V_{<t}) = I(Y; V_t \mid X, V_{<t}) - I(Y; V_t \mid V_{<t}) \le b_t.$$
Hence $I(X; Y \mid V_{\le t}) - I(X; Y \mid V_{<t}) \le \min(a_t, b_t)$. Summing over $t = 1, \dots, m$ yields $I(X; Y \mid V) - I(X; Y) \le \sum_{t=1}^m \min(a_t, b_t) = L - h$.
For the conservation identity, expand entropies directly:
\begin{align*}
I(X, Y; V) + I(X; Y \mid V) - I(X; Y)
&= \big(H(X,Y) - H(X,Y\mid V)\big) + \big(H(X\mid V) + H(Y\mid V) - H(X,Y\mid V)\big) \\
&\quad - \big(H(X) + H(Y) - H(X,Y)\big) \\
&= H(X\mid Y) + H(Y\mid X) - H(X\mid Y, V) - H(Y\mid X, V) \\
&= I(X; V\mid Y) + I(Y; V\mid X) = \sum_{t=1}^m (a_t + b_t) = (L - h) + (U - h).
\end{align*}

### Proof of Claim 2

**(a) $\mathrm{XOR}_2$.**
For `Bob-only`, Alice sending $X$ gives $E_{\mathrm{XOR}_2}^{\mathrm{Bob}}(1) = 0$; convexity with $E(0) = 1$ and $1$-Lipschitzness gives $E_{\mathrm{XOR}_2}^{\mathrm{Bob}}(r) = (1 - r)_+$.
For `Both-local`, taking $\mu$ uniform on $\{0,1\}^2$, $F = X \oplus Y$ is a bijection of $X$ given $Y$ and of $Y$ given $X$. Hence for every single RV $V$, $I(X; V \mid Y) \ge I(F; V \mid Y) = 1 - H(F \mid Y, V)$ and $I(Y; V \mid X) \ge I(F; V \mid X) = 1 - H(F \mid X, V)$. Therefore
$$h + \frac{1}{2}\big(I(X; V \mid Y) + I(Y; V \mid X)\big) \ge h + 1 - \frac{1}{2}\big(H(F \mid Y, V) + H(F \mid X, V)\big) \ge 1.$$
Thus $\Phi_{\mathrm{XOR}_2}^{\mathrm{both}}(1/2) = 1$, so $E_{\mathrm{XOR}_2}^{\mathrm{both}}(r) \ge (1 - r/2)_+$. Conversely, Alice sending $X$ and Bob sending $Y$ achieves $E_{\mathrm{XOR}_2}^{\mathrm{both}}(2) = 0$, so convexity between $(0,1)$ and $(2,0)$ gives $E_{\mathrm{XOR}_2}^{\mathrm{both}}(r) = (1 - r/2)_+$ identically.

**(b) $\mathrm{AND}_2$.**
For `Bob-only`, Alice sending $X$ gives $E_{\mathrm{AND}_2}^{\mathrm{Bob}}(1) = 0$, while $E(0) = 1$ and $1$-Lipschitzness give $E_{\mathrm{AND}_2}^{\mathrm{Bob}}(r) = (1 - r)_+$.
For `Both-local`, write $a = \mu(0,1), b = \mu(1,0), c = \mu(1,1), d = \mu(0,0)$. By Claim 1(c),
$$\Phi_{\mathrm{AND}_2}^{\mathrm{both}}(1/2) \le \max_{\mu} \frac{1}{2}\big(H(F \mid Y) + H(F \mid X)\big) = \max_{a+b+c+d=1} \frac{1}{2}\left[(a+c) H_2\!\left(\frac{a}{a+c}\right) + (b+c) H_2\!\left(\frac{b}{b+c}\right)\right].$$
Setting $d = 0$ strictly increases the objective (by homogeneity of degree $1$ in $(a,b,c)$). For fixed $c \in (0, 1)$, the function $a \mapsto (a+c)H_2(\frac{a}{a+c}) = -a\log_2 a - c\log_2 c + (a+c)\log_2(a+c)$ has second derivative $\frac{1}{\ln 2}\big(-\frac{1}{a} + \frac{1}{a+c}\big) < 0$, so it is strictly concave in $a$; hence the unique maximizer has $a = b = p, c = 1 - 2p$. Substituting $q = \frac{p}{1-p} \in (0, 1)$ gives $g(q) := \frac{H_2(q)}{1 + q}$. Setting $g'(q) = 0$ yields $\frac{(1-q)^2}{q} = 1$, whose unique root in $(0,1)$ is $q^* = \frac{3 - \sqrt{5}}{2} = \phi^{-2}$, where $1 - q^* = \phi^{-1}$ and
$$g(\phi^{-2}) = \frac{2\phi^{-2}\log_2\phi + \phi^{-1}\log_2\phi}{1 + \phi^{-2}} = \frac{(1 + \phi^{-2})\log_2\phi}{1 + \phi^{-2}} = \log_2 \phi.$$
This corresponds to $p^* = \frac{q^*}{1+q^*} = \frac{5-\sqrt{5}}{10}$ and $c^* = 1 - 2p^* = \frac{1}{\sqrt{5}}$.
Conversely, at $\mu^*$ we have $\mu^*(0,0) = 0$, so $F = X \wedge Y$ satisfies $I(X; V \mid Y) \ge I(F; V \mid Y) = H(F \mid Y) - H(F \mid Y, V)$ and $I(Y; V \mid X) \ge I(F; V \mid X) = H(F \mid X) - H(F \mid X, V)$ for every single RV $V$. Averaging as in part (a) gives $h + \frac{1}{2}(I(X; V \mid Y) + I(Y; V \mid X)) \ge \frac{1}{2}(H(F \mid Y) + H(F \mid X)) = \log_2\phi$. Hence $\Phi_{\mathrm{AND}_2}^{\mathrm{both}}(1/2) = \log_2\phi$ exactly. Applying Claim 1(a) at $\lambda = 1$ and $\lambda = 1/2$ gives $E_{\mathrm{AND}_2}^{\mathrm{both}}(r) \ge \max\{1 - r, \log_2\phi - r/2, 0\}$.

**(c) $\mathrm{EQ}_n$.**
Fix an integer $r \ge 0$. On a single copy of $\mathrm{EQ}_n$, Alice and Bob use public randomness to sample $r$ i.i.d. uniform vectors $u_1, \dots, u_r \in \{0,1\}^n$. Alice sends $h(x) = (\langle u_1, x\rangle, \dots, \langle u_r, x\rangle) \in \{0,1\}^r$ ($r$ bits). If $h(x) \ne h(y)$, Bob outputs `0`; if $h(x) = h(y)$, Bob outputs `1` with probability $q = \frac{1}{1 + 2^{-r}}$ and `0` with probability $1 - q$. When $x = y$, $h(x) = h(y)$ always, so Bob succeeds with probability $q$. When $x \ne y$, $h(x) \ne h(y)$ with probability $1 - 2^{-r}$, so Bob succeeds with probability $(1 - 2^{-r}) + 2^{-r}(1 - q) = 1 - 2^{-r} q = q$. Running this independently across $k$ copies uses $kr$ bits and achieves worst-case success probability $q^k = (1 + 2^{-r})^{-k}$, giving $E_{\mathrm{EQ}_n}^{\mathrm{Bob}}(r) \le \log_2(1 + 2^{-r})$.

### Proof of Claim 3

**Step 1 (Zero-constant KL-tail lemma).**
Let $P \ll Q$ be probability distributions on a finite set $\Omega$, let $t > 1/\ln 2$, and set $E := \{\omega \in \Omega : \log_2(P(\omega)/Q(\omega)) > t\}$. Put $p := P(E)$ and $q := Q(E)$. On $E$, $Q(\omega) \le 2^{-t} P(\omega)$, so $q \le 2^{-t} p$. By the data-processing inequality for KL divergence applied to $\mathbf{1}_E$:
$$D(P \| Q) \ge p \log_2\frac{p}{q} + (1 - p)\log_2\frac{1 - p}{1 - q} \ge t p + (1 - p)\log_2(1 - p).$$
Because $g(p) := (1-p)\ln(1-p) + p$ satisfies $g(0) = 0$ and $g'(p) = -\ln(1-p) \ge 0$ on $[0, 1)$, we have $(1-p)\log_2(1-p) \ge -p/\ln 2$ for all $p \in [0, 1]$. Therefore
$$D(P \| Q) \ge \left(t - \frac{1}{\ln 2}\right) p \implies \Pr_P\!\left[\log_2\frac{P}{Q} > t\right] \le \frac{D(P \| Q)}{t - 1/\ln 2}.$$

**Step 2 (Bayes prediction, Pinsker decoupling, and product-law KL).**
Let $\mu = \mu_X \times \mu_Y$ be a product distribution ($I(X; Y) = 0$) and let $V = (V_1, \dots, V_m)$ be any finite auxiliary sequence. Let $\hat{f}(y, v) \in \{0, 1\}$ be the Bayes-optimal predictor of $F = f(X, Y)$ from $(Y, V)$ under $P_{XYV}$, with error probability $\varepsilon := \Pr(F \ne \hat{f}(Y, V)) \in [0, 1/2]$. By concavity of $H_2$, $H_2(\varepsilon) \le \mathbb{E}_{Y, V}[H_2(\Pr(F \ne \hat{f}(Y, V) \mid Y, V))] = H(F \mid Y, V) = h$, so $\varepsilon \le H_2^{-1}(h)$ and
$$\mathbb{E}_V\!\left[\big|\mathbb{E}_{P_{XY\mid V}}\big[(-1)^{f(X,Y) \oplus \hat{f}(Y,V)}\big]\big|\right] \ge 1 - 2\varepsilon \ge 1 - 2 H_2^{-1}(h).$$
By Pinsker's inequality and Jensen's inequality (with $d := I(X; Y \mid V) \le L - h$ from Claim 1(d)),
$$\mathbb{E}_V\!\left[2\,\|P_{XY\mid V} - P_{X\mid V} \times P_{Y\mid V}\|_{\mathrm{TV}}\right] \le \mathbb{E}_V\!\left[\sqrt{2\ln 2 \cdot D(P_{XY\mid V} \| P_{X\mid V}\times P_{Y\mid V})}\right] \le \sqrt{2\ln 2 \cdot d}.$$
Since $(-1)^{f(x,y) \oplus \hat{f}(y,v)} \in \{-1, +1\}$, replacing $P_{XY\mid V}$ by $P_{X\mid V} \times P_{Y\mid V}$ gives
$$\mathbb{E}_V\!\left[\big|\mathbb{E}_{P_{X\mid V}\times P_{Y\mid V}}\big[(-1)^{f(X,Y) \oplus \hat{f}(Y,V)}\big]\big|\right] \ge 1 - 2 H_2^{-1}(h) - \sqrt{2\ln 2 \cdot d}.$$

**Step 3 (Dyadic level-set spectral bound).**
Fix any $v$ with $P_V(v) > 0$, and define $\alpha_v(x) := P_{X\mid v}(x)/\mu_X(x)$ and $\beta_v(y) := P_{Y\mid v}(y)/\mu_Y(y)$. Partition $\mathrm{supp}(P_{X\mid v})$ into $A_j := \{x : 2^{j-1} < \alpha_v(x) \le 2^j\}$ ($j \in \mathbb{Z}$) with $p_j := P_{X\mid v}(A_j)$, and $\mathrm{supp}(P_{Y\mid v})$ into $B_\ell := \{y : 2^{\ell-1} < \beta_v(y) \le 2^\ell\}$ ($\ell \in \mathbb{Z}$) with $q_\ell := P_{Y\mid v}(B_\ell)$. Setting $u_j(x) := \alpha_v(x)\mathbf{1}_{x \in A_j}$ and $w_\ell(y) := \beta_v(y)(-1)^{\hat{f}(y,v)}\mathbf{1}_{y \in B_\ell}$, we have
$$\|u_j\|_{L^2(\mu_X)}^2 = \sum_{x \in A_j} P_{X\mid v}(x)\alpha_v(x) \le 2^j p_j, \qquad \|w_\ell\|_{L^2(\mu_Y)}^2 \le 2^\ell q_\ell.$$
By definition of $\sigma = \|M_f\|_{L^2(\mu_X) \to L^2(\mu_Y)}$, each block satisfies
$$\left|\sum_{x \in A_j, y \in B_\ell} P_{X\mid v}(x) P_{Y\mid v}(y) (-1)^{f(x,y) \oplus \hat{f}(y,v)}\right| \le \sigma \cdot 2^{(j+\ell)/2}\sqrt{p_j q_\ell}.$$
Fix an integer $T > 1 + 1/\ln 2$ and split into $j + \ell \le T$ and $j + \ell \ge T + 1$:
- For $j + \ell \le T$, grouping by $s = j + \ell$ and applying Cauchy–Schwarz ($\sum_j \sqrt{p_j q_{s-j}} \le \sqrt{\sum_j p_j}\sqrt{\sum_j q_{s-j}} = 1$) gives
  $$\sum_{j+\ell \le T} \sigma\, 2^{(j+\ell)/2}\sqrt{p_j q_\ell} \le \sigma \sum_{s = -\infty}^T 2^{s/2} = \frac{\sigma\, 2^{T/2}}{1 - 2^{-1/2}} = (2 + \sqrt{2})\, \sigma\, 2^{T/2}.$$
- For $j + \ell \ge T + 1$, every $(x, y) \in A_j \times B_\ell$ satisfies $\alpha_v(x)\beta_v(y) > 2^{j-1} 2^{\ell-1} = 2^{j+\ell-2} \ge 2^{T-1}$, so the triangle inequality bounds this sum by $\sum_{j+\ell \ge T+1} p_j q_\ell \le \Pr_{P_{X\mid v}\times P_{Y\mid v}}[\log_2(\alpha_v(X)\beta_v(Y)) > T - 1]$.

**Step 4 (Averaging over $V$ and exact conservation).**
Define $P_{\mathrm{prod}}(x,y,v) := P_V(v) P_{X\mid v}(x) P_{Y\mid v}(y)$ and $Q_{\mathrm{prod}}(x,y,v) := P_V(v)\mu_X(x)\mu_Y(y)$. Then $P_{\mathrm{prod}}/Q_{\mathrm{prod}} = \alpha_v(x)\beta_v(y)$ and $D(P_{\mathrm{prod}} \| Q_{\mathrm{prod}}) = I(X; V) + I(Y; V)$. Applying Step 1 at $t = T - 1 > 1/\ln 2$ gives
$$\mathbb{E}_V\!\left[\Pr_{P_{X\mid V}\times P_{Y\mid V}}\big[\log_2(\alpha_V(X)\beta_V(Y)) > T - 1\big]\right] \le \frac{I(X; V) + I(Y; V)}{T - 1 - 1/\ln 2}.$$
Finally, since $I(X; Y) = 0$, the exact conservation identity of Claim 1(d) gives
$$I(X; V) + I(Y; V) = \big(I(X; V\mid Y) - I(X; Y\mid V)\big) + \big(I(Y; V\mid X) - I(X; Y\mid V)\big) = (U - h) + (L - h) - 2d,$$
yielding the claimed inequality.

**Corollary for $\mathrm{IP}_n$.**
For $\mathrm{IP}_n$ under uniform $\mu = U_n \times U_n$, the $\pm 1$ matrix $M_{\mathrm{IP}_n}$ satisfies $M^\top M = 2^n I_{2^n}$, so $\sigma = 2^{n/2}/2^n = 2^{-n/2}$. For any $\alpha \in [0, 1)$, let $e := E_{\mathrm{IP}_n}^{\mathrm{Bob}}(\alpha n)$, choose $\varepsilon = 1/n$ and $T = n - 2\lceil\log_2((2+\sqrt{2})n)\rceil$, and evaluate on any near-optimal $V$ with $L \le e + \delta$ and $U \le \alpha n + e + \delta$. Since $h \le e + \delta$, $d \le e + \delta$, $2 H_2^{-1}(h) \le h$, and $U + L - 2h - 2d \le \alpha n + 2(e + \delta)$, letting $\delta \downarrow 0$ yields
$$1 - e - \sqrt{2\ln 2 \cdot e} \le \frac{\alpha n + 2e}{n - O(\log n)} + \frac{1}{n} = \alpha + O\!\left(\frac{\log n}{n}\right).$$
Solving the quadratic $\sqrt{e}^2 + \sqrt{2\ln 2}\,\sqrt{e} \ge 1 - \alpha - O(\frac{\log n}{n})$ gives the stated lower bound (and using the sharper $2 H_2^{-1}(e)$ gives strictly larger numerical constants, e.g., $E_{\mathrm{IP}_n}^{\mathrm{Bob}}(0.5 n) \ge 0.15048 - O(\frac{\log n}{n})$). Time-sharing between $E(0) = 1$ and $E(n) = 0$ gives the upper bound $E_{\mathrm{IP}_n}^{\mathrm{Bob}}(\alpha n) \le 1 - \alpha$.

## Verification

- Ran `python3 attempts/randomized-communication-direct-product/code/verify_direct_product_audit.py` (exit code 0, runtime `< 2 s`):
  1. Independently verified the separator identity $\sum_{i=1}^k H(B_i) - \sum_{i=1}^{k-1} H(D_i) = H(X^k, Y^k)$, conditional submodularity, and the exact finite-$k$ converse ($k = 2$ copies of $\mathrm{XOR}_2$, $C = 1$: $L = 0.5000$, $U = 1.0000$, $\max(L, U - 0.5) = 0.5000 \le 0.5$).
  2. Exhaustively enumerated all colorings on a finite universe to verify $\Pr(\bigcup_{g\in G} E_g) \ge |G|/(|A| + 2^{-\ell}|B\setminus A|) \ge |G|/(|A| + 2^{-\ell}|B|)$ at $\ell \in \{0, 1, 2\}$.
  3. Verified the exact conservation identity and per-step correlation-creation bound across $50$ random 3-step auxiliary sequences.
  4. Verified $\Phi_{\mathrm{XOR}_2}^{\mathrm{both}}(1/2) = 1$, $\Phi_{\mathrm{AND}_2}^{\mathrm{both}}(1/2) = \log_2\phi \approx 0.6942419$ (across $5000$ random distributions $\mu$ and $500$ random $V$ at $\mu^*$), and the exact $\mathrm{EQ}_n$ balanced-hash bound.
  5. Verified the zero-constant KL-tail lemma across $500$ random pairs $(P, Q)$ and the Spectral-Dyadic SDP inequality directly on $\mathrm{IP}_3$ and $\mathrm{IP}_4$ across $25$ random 2-step sequences each.
- **Novelty check:** Checked `2026-12-12-codex-new-r1-e.md`, Suruga (`arXiv:2611.01339`), Lee–Shraibman–Špalek (2008, direct product for discrepancy), Jain–Pereszlényi–Yao (2012), Braverman–Garg–Pankratov–Weinstein (2013, exact internal information complexity of $\mathrm{AND}_2$), and Rao–Yehudayoff (2020). While strong direct product theorems for $\mathrm{IP}_n$ and discrepancy-bounded functions are classically known, the Fenchel-dual scalar reformulation $\Phi_f(\min(1, \gamma/R)) \ge \eta$, the exact $\lambda = 1/2$ single-letter collapse $\Phi_{\mathrm{AND}_2}^{\mathrm{both}}(1/2) = \log_2\phi$, and the 1-page dyadic-spectral proof directly inside Claim 1's variational functional achieving the exact optimal rate threshold $2\log_2(1/\sigma_\mu(f)) = n$ appear new in this form.

## Dead ends

1. **Swapping $\sup_\mu$ and $\inf_V$ in $E_f(r)$:** Although the $(L, U)$-region is convex in $V$ for fixed $\mu$ (Claim 1(a)), the objective $\max\{L(\mu, K), U(\mu, K) - r\}$ is neither concave nor quasiconcave in $\mu$ for a fixed conditional kernel $K(v \mid x, y)$, so Sion's minimax theorem cannot swap $\sup_\mu$ and $\inf_V$ directly (unlike the $\sup_{\lambda \in [0,1]}$ swap).
2. **Extending Claim 3 to non-product distributions $\mu$ (the exact SDPC obstruction):** Claim 3 requires $I(X; Y) = 0$ in two places: (i) $I(X; Y \mid V) \le L - h$ (for non-product $\mu$, $I(X; Y \mid V) \le I(X; Y) + L - h$ does not vanish as $L \to 0$), and (ii) $D(P_{X\mid v}\times P_{Y\mid v} \| \mu_X\times \mu_Y) = D(P_{X\mid v}\|\mu_X) + D(P_{Y\mid v}\|\mu_Y)$. For total Boolean functions whose hard distributions are non-product (e.g., Disjointness $\mathrm{DISJ}_n$, where product distributions give only $O(\sqrt{n})$ complexity while non-product distributions give $\Omega(n)$), the spectral-dyadic bound on product laws cannot match $R_{1/3}(f)$. Closing SDPC via Claim 1(b) requires controlling $\Phi_f(\gamma/R)$ on non-product $\mu$ without incurring input-length continuity losses.

## References

- `attempts/randomized-communication-direct-product/2026-12-12-codex-new-r1-e.md` (audited in full).
- D. Suruga, "The Exact Communication Threshold for Parallel Repetition," `arXiv:2611.01339`, 2026.
- T. Lee, A. Shraibman, and R. Špalek, "A Direct Product Theorem for Discrepancy," *Proc. IEEE Conf. Computational Complexity (CCC)*, pp. 71–80, 2008.
- M. Braverman, A. Garg, D. Pankratov, and O. Weinstein, "From Information to Exact Communication," *Proc. ACM STOC*, pp. 151–160, 2013.
- R. Jain, A. Pereszlényi, and P. Yao, "A Direct Product Theorem for the Two-Party Bounded-Round Public-Coin Communication Complexity," *Proc. IEEE FOCS*, 2012.
- A. Rao and A. Yehudayoff, *Communication Complexity*, Cambridge Univ. Press, 2020.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

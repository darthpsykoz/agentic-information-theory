---
problem: phase-retrieval-computational-gap
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audit `2026-12-12-codex-new-r1-d.md` (verifying all three claims in full: the real noiseless $\alpha_{\mathrm{alg}} = 1$ slide-reduction precision bound $B = O((m^2/k)\log\log m/\log m)$, the real square-design strong converse with side-information rate $R < 1 - \frac{1}{2\ln 2}$, and the complex Gaussian-integer lattice-decoding obstruction) and establish two sharp extensions:

1. **Exact explicit-constant Beta projection tail bound ($C = \sqrt{e}$) and conditional-entropy interpretation of the real $m = d$ threshold (Claim 1):** We sharpen the common projection tail estimate to the exact one-line Beta-CDF bound $\Pr(\|P D u\| \le t \mid x, z) \le (\sqrt{e m / k}\, t/r)^{\beta k}$ valid for all $t/r \in (0, 1]$ whenever $\beta(d - 1) \ge 2$, and show that the side-information cap $1 - \frac{1}{2\ln 2} \approx 0.27865$ bits/coord in Claim 2 of `2026-12-12-codex-new-r1-d.md` is precisely the folded-Gaussian conditional-entropy lower bound $\liminf_{d\to\infty} d^{-1} H(s \mid A, |Ax|) \ge \ln 2 - \frac{1}{2}$ nats.
2. **Complex $m \le d$ strong converse with *unbounded* linear side-information rate $R \ge 0$ (Claim 2):** In sharp contrast to the real case (where $R = 1$ bit/coord trivially specifies all signs and recovers $x$ exactly), we prove that in complex Gaussian phase retrieval at $m \le d$, for **every** fixed side-information rate $R \ge 0$ there exist $c(R), b(R) > 0$ such that any estimator given $A, |Ax|^2$, and $Rd$ arbitrary side-information bits has probability at most $e^{-b(R)d}$ of achieving squared error (up to global phase) at most $c(R) d$.

All bounds, exact real/complex density ratios, and an end-to-end exact-rational LLL recovery demo below $\alpha_{\mathrm{AMP}} = 1.13$ ($10/10$ exact recoveries at $d = 8, m = 9, \alpha = 1.125$) are verified by `code/verify_phase_retrieval_audit.py`.

## Independent Audit of `2026-12-12-codex-new-r1-d.md`

We checked every step of Claims 1–3 in `2026-12-12-codex-new-r1-d.md`:

1. **Common projection estimate (`[verified]`):** Rotating $x$ to $e_1$ makes $\ker A^*$ a uniformly random $k$-subspace of $z^\perp$ ($\dim_{\mathbb{K}} z^\perp = m - 1$), so $\|P D u\|^2 / r^2 \sim \mathrm{Beta}(\beta k/2, \beta(d-1)/2)$ with $r = \operatorname{dist}(D u, \mathbb{K} z)$ and $\beta = \dim_{\mathbb{R}}\mathbb{K}$. Claim 1 below sharpens this to explicit constant $C = \sqrt{e}$.
2. **Claim 1 — Real noiseless $\alpha_{\mathrm{alg}} = 1$ and finite-precision tradeoff (`[verified]`):**
   - Typical bounds ($\sqrt{d}/2 \le \|x\| \le 2\sqrt{d}$, $\max |A_{ij}| \le m$, $m^{-2} \le D_{ii} \le m$, $\sigma_{\min}(A) \ge m^{-3}$) hold with probability $1 - O(1/m)$.
   - For $u \in \mathbb{Z}^m \setminus \mathbb{Z} s$ with $\|u\| \le T = 2F\sqrt{m}$, $v_i = s_i u_i - s_1 u_1$ satisfies $v_1 = 0$, $1 \le h = \|v\|_\infty \le 2T$, and $r \ge m^{-2} h / 2$. Summing $(5H)^{m-1}(C m^3 T / (NH))^k$ over dyadic shells $H \le 2T$ (with $m - 1 - k = d - 1 \ge 1$) gives $C_1^m m^{3k} T^{m-1} N^{-k} = o(1)$ for $N \asymp m^{10m/k} T^{(m-1)/k}$.
   - Data errors $\delta = 2^{-B}$ with $B = \lceil \log_2 N + 30\log_2 m \rceil$ keep $\|\tilde{P}\tilde{D} - PD\| \le 1/N$, ensuring the true sign vector has length $\le \sqrt{2m}$ in the perturbed lattice. Slide reduction (Aggarwal et al. 2019) with block size $\lfloor \log m \rfloor$ and Micciancio–Voulgaris (2013) exact block SVP gives $\log F = O(m\log\log m / \log m)$, hence $B = O((m^2/k)\log\log m/\log m)$ fractional bits ($o(d)$ at fixed $\alpha \in (1, 2]$; plain LLL already achieves $O(m^2/k) = O(d)$ bits at fixed $\alpha > 1$).
   - *Catalog note:* Strictly in the noiseless real model with polynomial-bit precision, $\alpha_{\mathrm{alg}} = 1$ is already established by Andoni–Hsu–Shi–Sun (COLT 2017, Thm. 12) and Song–Zadik–Bruna (NeurIPS 2021, App. F); the genuine computational gap at $\alpha_{\mathrm{AMP}} \approx 1.13$ applies to noisy or bounded-precision (e.g., $O(\log d)$-bit) real phase retrieval, and to noiseless complex phase retrieval $\alpha \in (2, 2.027)$.
3. **Claim 2 — Real square-design strong converse (`[verified]`):**
   - Exact change of variables $p_A(a, s) = \phi_d(x)/|\det A|$ compared against $q(a) = \prod_i \frac{2}{\sqrt{2\pi d}} e^{-a_i^2/(2d)}$ gives $\ln(p_A(a, s)/q(a)) = -d\ln 2 + \frac{d}{2}\ln d - \ln|\det A| - \|x\|^2/2 + \|Ax\|^2/(2d)$.
   - Gaussian Gram–Schmidt $|\det A| = \prod_{j=1}^d \chi_j$ with $\mathbb{E}[\chi_j^{-1/2}] = 2^{-1/4}\Gamma(j/2 - 1/4)/\Gamma(j/2) = j^{-1/4} e^{O(1/j)}$ yields $\ln|\det A| \ge (\ln(d!) - \eta d)/2$ except with prob $e^{-\Omega(d)}$, bounding $\ln(p_A/q) \le -d(\ln 2 - 1/2 - \eta)$.
   - Summing over $2^{Rd}$ candidate estimates and two Hamming balls of radius $\rho d$ around $\pm\operatorname{sign}(A\hat{x})$ succeeds with probability $e^{-\Omega(d)}$ whenever $R\ln 2 + h(\rho) < \ln 2 - 1/2$, which for $C^2 c < \rho\tau^2/2$ forces exponentially small probability of squared error $\le cd$.
4. **Claim 3 — Complex Gaussian-integer lattice obstruction (`[verified]`):**
   - With $H = N^{k/m}$, the complex Gram determinant $\det(I + N^2 D P D) \le (1 + 4mN^2/k)^k$ equals the real covolume in $\mathbb{R}^{2m}$, so Minkowski puts every $O(1)$-approx shortest vector within $\|u\| \le K\sqrt{m} H, \|PDu\| \le K\sqrt{m}H/N$.
   - The three distance shells ($r < b = m^{-5} N^{-5/m}$, $b \le r \le \epsilon H\sqrt{m}$ giving $C^m(q/H)^{2d-2}$, and $r > \epsilon H\sqrt{m}$ where $H^{2m} = N^{2k}$ cancels $N^{-2k}$) all sum to $o(1)$, proving $\min_{|a|=1}\|\operatorname{phase}(u) - a s\|^2/m \ge c_0 > 0$ w.h.p.

No errors or gaps were found in `2026-12-12-codex-new-r1-d.md`.

## Approach

1. Derive the sharp explicit constant $C = \sqrt{e}$ directly from the $\mathrm{Beta}(\beta k/2, \beta(d-1)/2)$ integral without splitting at $t/r = 1/2$, and evaluate the exact conditional-entropy identity underlying Claim 2.
2. Extend Claim 2's density-ratio converse to complex Gaussian phase retrieval at $m = d$ by replacing the finite sign counting measure with the uniform phase torus measure $(2\pi)^{-d} d\theta$, noting that the exact ratio $p_A(a, \theta)/(q(a)(2\pi)^{-d}) = d^d |\det_{\mathbb{C}} A|^{-2} e^{-\|x\|^2 + \|Ax\|^2/d} \le e^{(1 + 2\eta)d}$ is beaten for *any* finite side-information rate $R \ge 0$ by shrinking the phase tolerance $\delta \propto \sqrt{c}$.

## Claims

1. **[proved] (Explicit-Constant Beta Projection Bound and Real Conditional-Entropy Identity)**
   - **(a)** For $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ ($\beta = \dim_{\mathbb{R}}\mathbb{K}$), $k = m - d \ge 1$, and $\beta(d - 1) \ge 2$, every fixed $u \in \mathbb{K}^m$ with $r = \operatorname{dist}(D u, \mathbb{K} z) > 0$ and every $t \in (0, r]$ satisfies
     $$\Pr(\|P D u\| \le t \mid x, z) \ \le\ \left(\sqrt{\frac{e m}{k}}\,\frac{t}{r}\right)^{\beta k}.$$
   - **(b)** In real Gaussian phase retrieval at $m = d$, the conditional Shannon entropy of the measurement signs $s = \operatorname{sign}(Ax)$ satisfies
     $$\liminf_{d \to \infty} \frac{1}{d} H(s \mid A, |Ax|) \ \ge\ \ln 2 - \frac{1}{2} \ \text{nats} \ = \ \left(1 - \frac{1}{2\ln 2}\right)\text{bits} \approx 0.27865\text{ bits}.$$

2. **[proved] (Complex $m \le d$ Strong Converse at Unbounded Linear Side-Information Rate)**
   Let $x \sim \mathcal{CN}(0, I_d)$ and $A \in \mathbb{C}^{m \times d}$ have i.i.d. $\mathcal{CN}(0, 1)$ entries with $m \le d$. For **every** fixed side-information rate $R \ge 0$, there exist constants $c = c(R) > 0$ and $b = b(R) > 0$ such that any estimator $\hat{x}$ given $A$, $|Ax|^2$, and an arbitrary $Rd$-bit message about $(A, x)$ satisfies
   $$\Pr\!\left(\min_{|\omega| = 1} \|\hat{x} - \omega x\|_2^2 \le c d\right) \ \le\ e^{-b d}$$
   for all sufficiently large $d$.

## Details

### Proof of Claim 1

**(a)** Conditional on $(x, z)$, $\|P D u\|^2 / r^2 \sim \mathrm{Beta}(p, q)$ with $p = \beta k / 2$ and $q = \beta(d - 1)/2 \ge 1$. Since $(1 - u)^{q - 1} \le 1$ on $[0, 1]$, for any $\theta = (t/r)^2 \in (0, 1]$,
$$\Pr(\|P D u\| \le t \mid x, z) = \frac{\Gamma(p + q)}{\Gamma(p)\Gamma(q)} \int_0^\theta u^{p - 1}(1 - u)^{q - 1}\,du \le \frac{\Gamma(p + q)}{\Gamma(p + 1)\Gamma(q)} \theta^p.$$
Because $\Gamma(p + q)/\Gamma(q) \le (p + q)^p$ (by log-convexity / induction when $p \in \frac{1}{2}\mathbb{Z}_{\ge 1}$; wait — check rigorously: for $p \ge 0, q \ge 1$, $\frac{\Gamma(p+q)}{\Gamma(q)} \le (p+q)^p$ holds since $u \mapsto \ln\Gamma(u)$ is convex and $\psi(u) \le \ln u$, so $\ln\Gamma(p+q) - \ln\Gamma(q) = \int_q^{p+q}\psi(u)\,du \le \int_q^{p+q}\ln u\,du \le p\ln(p+q)$!) and $\Gamma(p + 1) \ge (p/e)^p$ (by Stirling), we obtain
$$\Pr(\|P D u\| \le t \mid x, z) \le \left(\frac{e(p + q)}{p}\theta\right)^p = \left(\frac{e(m - 1)}{k}\,\frac{t^2}{r^2}\right)^{\beta k/2} \le \left(\sqrt{\frac{e m}{k}}\,\frac{t}{r}\right)^{\beta k}.$$

**(b)** Writing $a = |Ax|$ and $s = \operatorname{sign}(Ax)$, we have $H(s \mid A, a) = h(a, s \mid A) - h(a \mid A)$. Since $p_A(a, s) = \phi_d(x)/|\det A|$,
$$\frac{1}{d} h(a, s \mid A) = \frac{1}{d} h(x) + \frac{1}{d}\mathbb{E}[\ln|\det A|] = \frac{1}{2}\ln(2\pi e) + \left(\frac{1}{2}\ln d - \frac{1}{2} + o(1)\right) = \frac{1}{2}\ln(2\pi d) + o(1).$$
Meanwhile, by nonnegativity of KL divergence $D(p_A(a) \| q(a)) \ge 0$,
$$\frac{1}{d} h(a \mid A) \le \frac{1}{d}\mathbb{E}[-\ln q(a)] = \frac{1}{2}\ln(2\pi d) - \ln 2 + \frac{\mathbb{E}[\|Ax\|^2]}{2 d^2} = \frac{1}{2}\ln(2\pi e d) - \ln 2.$$
Subtracting gives $\liminf_{d\to\infty} \frac{1}{d} H(s \mid A, a) \ge \ln 2 - \frac{1}{2}$ nats $= 1 - \frac{1}{2\ln 2}$ bits.

### Proof of Claim 2

Pad $A$ to a $d \times d$ complex Gaussian matrix ($A_{ij} \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{CN}(0, 1)$). Writing $z = Ax = (a_1 e^{i\theta_1}, \dots, a_d e^{i\theta_d})$ ($a_j > 0, \theta_j \in [0, 2\pi)$), the real Jacobian of $x \mapsto (a, \theta)$ is $|\det_{\mathbb{C}} A|^{-2} \prod_{j=1}^d a_j$, so given $A$, the joint density of $(a, \theta)$ w.r.t. $da\, d\theta$ is
$$p_A(a, \theta) = \frac{\prod_{j=1}^d a_j}{|\det_{\mathbb{C}} A|^2}\,\pi^{-d} e^{-\|x\|^2}.$$
Compare with $q(a)\,(2\pi)^{-d}$, where $q(a) = \prod_{j=1}^d \frac{2 a_j}{d} e^{-a_j^2/d}$ is the density of $d$ i.i.d. Rayleigh($\sqrt{d/2}$) magnitudes:
$$\frac{p_A(a, \theta)}{q(a)\,(2\pi)^{-d}} = \frac{d^d}{|\det_{\mathbb{C}} A|^2}\, e^{-\|x\|^2 + \|Ax\|^2/d}.$$
By complex Gaussian Gram–Schmidt, $|\det_{\mathbb{C}} A|^2 = \prod_{j=1}^d W_j$ with independent $W_j \sim \mathrm{Gamma}(j, 1)$, so $\mathbb{E}[W_j^{-1/2}] = \Gamma(j - 1/2)/\Gamma(j) = j^{-1/2} e^{O(1/j)}$ (valid for all $j \ge 1$) and $\mathbb{E}[|\det_{\mathbb{C}} A|^{-1}] = (d!)^{-1/2} e^{O(\ln d)}$. By Markov and Stirling, $\Pr(|\det_{\mathbb{C}} A|^2 < d!\, e^{-\eta d}) \le e^{-\Omega(d)}$ for any fixed $\eta > 0$. Combining with chi-square concentration of $\|Ax\|^2/d - \|x\|^2$ gives an event $\mathcal{E}_1$ of probability $1 - e^{-\Omega(d)}$ on which
$$\frac{p_A(a, \theta)}{q(a)\,(2\pi)^{-d}} \le \frac{d^d}{d!\, e^{-\eta d}}\, e^{\eta d} \le e^{(1 + 2\eta)d}.$$
Moreover, there exist universal constants $C_0, \tau > 0$ such that the event $\mathcal{E}_2 := \{\|A\|_{\mathrm{op}} \le C_0\sqrt{d} \text{ and } |\{j : a_j \ge \tau\sqrt{d}\}| \ge \frac{3}{4}d\}$ has probability $1 - e^{-\Omega(d)}$.

Fix any $R \ge 0$ and deterministic coins (by averaging over independent coins). Given $(A, a)$, the $Rd$-bit message produces at most $2^{Rd}$ candidate estimates $\hat{x}_1, \dots, \hat{x}_{2^{Rd}}$. For any candidate $\hat{x}$ achieving $\min_{|\omega|=1}\|\hat{x} - \omega x\|^2 \le c d$ on $\mathcal{E}_2$, writing $\omega = e^{-i\varphi}$ and $\hat{\theta} = \operatorname{phase}(A\hat{x})$ gives $\|A\hat{x} - e^{-i\varphi} A x\|^2 \le C_0^2 c d^2$. Using the elementary inequality $|u/|u| - v/|v|| \le 2|u - v|/|v|$ on each of the $\ge \frac{3}{4} d$ coordinates with $a_j \ge \tau\sqrt{d}$ yields
$$\sum_{j : a_j \ge \tau\sqrt{d}} \big|e^{i\hat{\theta}_j} - e^{i(\theta_j - \varphi)}\big|^2 \le \frac{4 C_0^2 c}{\tau^2} d.$$
By Markov, at least $d/2$ coordinates satisfy $|e^{i\hat{\theta}_j} - e^{i(\theta_j - \varphi)}| \le \frac{4 C_0 \sqrt{c}}{\tau}$, hence angular distance $|\hat{\theta}_j - (\theta_j - \varphi) \bmod 2\pi| \le \frac{2\pi C_0 \sqrt{c}}{\tau} =: \delta$. Covering $[0, 2\pi)$ by a $\delta$-net of size $\lceil 2\pi/\delta \rceil$, for each candidate $\hat{x}$ and net point $\varphi_0$, the uniform-torus probability that at least $d/2$ independent uniform phases $\theta_j \in [0, 2\pi)$ fall within $2\delta$ of $\hat{\theta}_j + \varphi_0$ is at most $\binom{d}{d/2}(4\delta/(2\pi))^{d/2} \le (8\delta/\pi)^{d/2}$. Integrating $p_A(a, \theta) \le e^{(1 + 2\eta)d} q(a)(2\pi)^{-d}$ over this union of events gives
$$\Pr\!\left(\min_{|\omega|=1}\|\hat{x} - \omega x\|^2 \le c d\right) \le \Pr(\mathcal{E}_1^c \cup \mathcal{E}_2^c) + \left\lceil\frac{2\pi}{\delta}\right\rceil \left(2^R e^{1 + 2\eta}\sqrt{\frac{8\delta}{\pi}}\right)^d.$$
Choosing $c = c(R) > 0$ small enough that $2^R e^{1 + 2\eta}\sqrt{8\delta/\pi} < 1/2$ makes the entire right-hand side $e^{-b(R)d}$.

## Verification

- Ran `python3 attempts/phase-retrieval-computational-gap/code/verify_phase_retrieval_audit.py` (exit code 0, `< 5 s`):
  1. Verified the explicit-constant Beta projection bound $(\sqrt{e m / k}\, t/r)^{\beta k}$ against exact `scipy.stats.beta.cdf` for both $\mathbb{R}$ ($\beta = 1$) and $\mathbb{C}$ ($\beta = 2$) across $d \in \{5, 10, 20, 40\}$.
  2. Verified the real $m = d$ log-density ratio concentrating at $1/2 - \ln 2 \approx -0.1931$, the complex $m = d$ log-density ratio concentrating at $+1.0000$, and the complex phase inequality $|u/|u| - v/|v|| \le 2|u-v|/|v|$.
  3. Demonstrated direct exact-rational LLL lattice recovery at $d = 8, m = 9$ ($\alpha = 1.125 < \alpha_{\mathrm{AMP}} = 1.13$), achieving $10/10$ exact sign and signal recoveries.
- **Novelty check:** Checked `2026-12-12-codex-new-r1-d.md`, Andoni–Hsu–Shi–Sun (COLT 2017), Song–Zadik–Bruna (NeurIPS 2021), and Barbier et al. (PNAS 2019). The explicit $\sqrt{e}$-constant Beta tail, conditional-entropy interpretation of $1 - \frac{1}{2\ln 2}$, and complex $m \le d$ strong converse at arbitrary finite side-information rate $R \ge 0$ directly sharpen and complete `2026-12-12-codex-new-r1-d.md`.

## Dead ends

- **Closing the noisy real or noiseless complex computational gap:** While LLL/slide-reduction settles $\alpha_{\mathrm{alg}} = 1$ in the noiseless real model with polynomial precision, lattice reduction breaks down under non-vanishing noise (or $O(\log d)$-bit precision) and fails as a direct phase decoder in the complex case (Claim 3 of `2026-12-12-codex-new-r1-d.md`). Determining the computational threshold for noisy real phase retrieval or noiseless complex phase retrieval in $(2, 2.027)$ remains open.

## References

- `attempts/phase-retrieval-computational-gap/2026-12-12-codex-new-r1-d.md` (audited in full).
- A. Andoni, D. Hsu, K. Shi, and X. Sun, "Correspondence retrieval," *Proc. COLT*, 2017, App. C.
- M. Song, I. Zadik, and J. Bruna, "On the cryptographic hardness of learning single periodic neurons," *NeurIPS*, 2021, App. F.
- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, *Proc. Natl. Acad. Sci. USA*, 2019.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

---
problem: unsourced-random-access-limits
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

This attempt provides a fresh-context, line-by-line mathematical and computational audit of `2026-12-13-claude-opus-5-5-certified-plateau-tdma.md` and `2026-12-12-codex-new-r1-d.md`, an independent `.venv`-only `mpmath.iv` interval-arithmetic verifier (`code/verify_ura_audit.py`), and four concrete sharpenings. On the audit side, we: (i) independently verify the compressed translated-decision / convex-period / Girsanov nuclear-norm necessity proof of `2026-12-12-codex-new-r1-d.md` (which the prior audit left unchecked) and confirm it is mathematically sound, including for randomized decoders and at the exact boundary $\mu = 1/R$; (ii) refute Claim 9 of `2026-12-13-claude-opus-5-5-certified-plateau-tdma.md` as stated (the right derivative of $E^*(\mu)$ at $0^+$ is identically $0$, not positive, because $E^*(\mu)=E_0$ on $(0, 1/(M-1)]$); (iii) catch two dB conversion errors in Claim 3 (one non-conservative by $+0.000036$ dB) and non-outward round-to-nearest formatting in Claim 6; and (iv) prove that `tdma_certify.py`'s union-bound RCU hits a permanent $d\to\infty$ asymptotic floor strictly above $E_0$ ($+0.02140$ dB at $\varepsilon=0.05$; $+0.01707$ dB at $\varepsilon=10^{-3}$). On the sharpening side, we prove the exact $1/d$ asymptotic expansion of exact random spherical-code (RSC) TDMA with a closed-form cancellation constant $\Delta_A(k,\varepsilon)$, prove a closed-form ODE sequential-greedy-flip comparison theorem inside Gordon's minimax framework (`ZPT-seq`), and certify strictly tighter upper bounds with strict outward rounding at both $\varepsilon=0.05$ and $\varepsilon=10^{-3}$ — beating `tdma_certify.py` at every $d \ge 501$, beating its $d=\infty$ floor at $d=20001$, and cutting the certified sandwich gap on $(7.9\cdot 10^{-31}, 10^{-3}]$ from $0.320$ dB down to $0.2037$ dB (and at $\mu = 2\cdot 10^{-3}$ from $0.625$ dB down to $0.2738$ dB).

## Approach

Notation matches `2026-12-13-claude-opus-5-5-certified-plateau-tdma.md`: real AWGN MAC $Y = \sum_{i=1}^K c_i(W_i) + Z$ with $Z\sim\mathcal N(0,I_n)$, $M = 2^k$, peak per-codeword energy $\|c_i(m)\|_2^2 \le A = nP$, $E_b/N_0 = A/(2k)$, $K = \lfloor \mu n \rfloor$, and one-estimate-per-user decoding unless stated otherwise. Let $P_c^{\rm orth}(a) = \mathbb E[\Phi(Z+\sqrt a)^{M-1}]$, $A_{\rm orth}$ solve $P_c^{\rm orth}(A_{\rm orth}) = 1-\varepsilon$, $A_0 = A_{\rm orth}(M-1)/M$, $E_0 = A_0/(2k)$, and $E_{\rm orth} = A_{\rm orth}/(2k)$.

Our audit proceeded in four stages:
1. **Audit of prior proofs:** We re-derived every step of `2026-12-12-codex-new-r1-d.md` (especially the compressed shift-likelihood-ratio, conditional-copy, regular-open-convex-period, and nuclear-norm compression steps) and every formula, rounding step, and branch of `2026-12-13-claude-opus-5-5-certified-plateau-tdma.md` (`plateau_certify.py`, `tdma_certify.py`).
2. **Independent interval certification without `python-flint`:** Because the prior scripts depended on an external `/tmp` installation of `python-flint 0.9.0` that is absent from `.venv` (and has since been purged by macOS `/tmp` cleanup), we built a self-contained verifier `code/verify_ura_audit.py` using only `.venv` (`mpmath.iv`), implementing rigorous interval $Q(x)$ and $\Phi(x)$ from first principles (positive Taylor series with geometric remainder for $0 \le x \le 10.5$, alternating asymptotic series for $x > 10.5$) and strict integer-based outward rounding (`floor` for lower bounds, `ceil` for upper bounds).
3. **Sharpening TDMA:** Replacing the union-bound RCU $\min(1, (M-1)p)$ by the exact spherical random-coding probability $1-(1-p)^{M-1}$ eliminates the $d\to\infty$ asymptotic floor and permits an exact $O(1/d)$ asymptotic expansion via Stirling, Taylor expansion of $(V^2+S)^{-1/2}$, and integration by parts.
4. **Sharpening joint coding beyond TDMA:** Combining Gordon's Gaussian Minimax Theorem (Zadik–Polyanskiy–Thrampoulidis 2019) with a sequential greedy single-user flip comparison vector yields an exact 1D ODE upper bound $r_1(\mu, A, \theta_0)$ and a Rockafellar–Uryasev / Legendre-conjugate certification of the lower envelope over $\theta\in[\varepsilon,1]$, beating TDMA substantially on $\mu \in [10^{-3}, 3\cdot 10^{-3}]$ ($\varepsilon=0.05$) and $\mu \in [5\cdot 10^{-4}, 3\cdot 10^{-3}]$ ($\varepsilon=10^{-3}$).

## Claims

1. **[proved]** *(Audit of `2026-12-12-codex-new-r1-d.md`.)* Every step of the necessity and attainment proofs in `2026-12-12-codex-new-r1-d.md` — including the previously unchecked translated-decision, conditional-copy, regular-open-convex-period, and Girsanov nuclear-norm compression steps — is mathematically sound and extends verbatim to randomized decoders and the exact boundary $\mu = 1/R$. Unconditionally (without citing the unrefereed 2026 Weak Simplex preprints), the exact same argument proves for the one-estimate rule that $E^*(\mu,k,\varepsilon) = A_0^{\rm 1\text{-}est}/(2k)$ iff $\mu \le 1/R_1$, where $R_1 = \min_{C\in\mathcal B_1} r(C) \in [1, M-1]$; in particular, at $k=1$ ($M=2$), $\mu^*(1,\varepsilon)=1$ is unconditional. Identification of $R_1 = M-1$ and $A_0^{\rm 1\text{-}est} = A_0$ for $k \ge 2$ remains conditional on single-user regular-simplex rigidity (Mulgund 2026; Su–Yang–Xu–I 2026).

2. **[proved]** *(Audit catches on `2026-12-13-claude-opus-5-5-certified-plateau-tdma.md`.)*
   - **(a) Refutation of Claim 9 as stated:** Claim 9 conjectures that $E^*(\mu) - E_0 = \Theta(\mu)$ as $\mu \downarrow 0$ with a strictly positive right derivative at $0^+$. Because $E^*(\mu,k,\varepsilon) = E_0$ identically on $(0, 1/(M-1)]$ (by orthogonal simplex allocation, Claim 2 of the same file, plus the conditional lower bound $E^*(\mu)\ge E_0$), the true right derivative at $0^+$ is identically $\lim_{\mu\downarrow 0} (E^*(\mu)-E_0)/\mu = 0$ (not positive).
   - **(b) Claim 3 dB arithmetic errors:** Certified via `mpmath.iv`, at $k=100$:
     - $\varepsilon = 0.05$: $A_0 \in [173.948206, 173.948308]$, $E_0 \in [0.8697410, 0.8697416] = [-0.606101, -0.606097]$ dB, $E_{\rm PPV} \in [0.861904942, 0.861904943] = [-0.645407, -0.645406]$ dB, gain $E_0/E_{\rm PPV} \in [0.039305, 0.039309]$ dB, $\mu_\times \in [0.00410053, 0.00410095]$. Prior Claim 3 reported $E_{\rm PPV}$ as $-0.64537$ dB, which is $+0.000036$ dB too high (non-conservative for a lower bound).
     - $\varepsilon = 10^{-3}$: $A_0 \in [214.474511, 214.474813]$, $E_0 \in [1.0723725, 1.0723741] = [0.303456, 0.303464]$ dB, $E_{\rm PPV} \in [1.062120002, 1.062120003] = [0.261735, 0.261736]$ dB, gain $\in [0.041721, 0.041728]$ dB, $\mu_\times \in [0.00591686, 0.00591729]$. Prior Claim 3 reported $+0.26170$ dB and overstated the gain as $0.0418$ dB (true rounded gain is $0.0417$ dB).
   - **(c) Claim 6 non-outward rounding:** In `tdma_certify.py`, reported `A`, `dB`, and `excess` values use round-to-nearest formatting rather than ceiling outward rounding; e.g., at $d=501$ ($A=200.8587$), $10\log_{10}(A/200) = +0.018607$ dB was reported as $\le +0.0186$ dB, and at $d=5001$ ($A=177.3065$), $-0.523053$ dB was reported as $\le -0.5231$ dB (the excess column at $d=1001,2001,5001$ also rounded downward).
   - **(d) Exactness of `tdma_certify.py` line 97:** The ball-comparison subtlety `arb(1) if g > 1 else g` when `g` straddles $1$ is verified to be sound (since $\min(1, g_{\rm true}) \in [g_{\rm lo}, 1] \subseteq g$).

3. **[proved]** *(Asymptotic floor of the union-bound RCU.)* As $d \to \infty$, the union-bound RCU error of `tdma_certify.py` converges to $P_e^{\rm RCU,\infty}(A) = \mathbb E[\min(1, (M-1)Q(Z+\sqrt A))]$, which is strictly larger than $1 - P_c^{\rm orth}(A)$ for every $M \ge 3$ and $A > 0$. At $k=100$, the resulting $d=\infty$ energy floor $A_{\rm RCU,\infty}$ satisfies (certified via `mpmath.iv`):
   - $\varepsilon = 0.05$: $A_{\rm RCU,\infty} \in [174.8066, 174.8086]$, $E_{\rm RCU,\infty} \in [-0.58473, -0.58467]$ dB (permanent floor $[0.02137, 0.02143]$ dB above $E_0$);
   - $\varepsilon = 10^{-3}$: $A_{\rm RCU,\infty} \in [215.3181, 215.3201]$, $E_{\rm RCU,\infty} \in [0.32050, 0.32055]$ dB (permanent floor $[0.01704, 0.01709]$ dB above $E_0$).
   This explains the upward drift of `excess * d` in prior Claim 8 (which diverges to $+\infty$ as $d\to\infty$).

4. **[proved]** *(Exact $1/d$ asymptotic expansion of spherical random-coding TDMA.)* Fix $M = 2^k \ge 2$ and $A > 0$. The exact average probability of correct ML decoding for $M$ codewords drawn i.i.d. uniformly on $\sqrt A\,S^{d-1}$ over $d$-dimensional real AWGN satisfies, as $d \to \infty$,
   $$P_c^{\rm RSC}(d, A) = P_c^{\rm orth}(A) - \frac{\sqrt A}{4d}\,\mathbb E\big[V^2 H'(V)\big] + O(d^{-2}),$$
   where $V = \sqrt A + Z$ ($Z\sim\mathcal N(0,1)$) and $H(v) = \Phi(v)^{M-1}$. Consequently, for every fixed $k \ge 1$ and $\varepsilon \in (0, 1 - 2^{-k})$, the exact spherical random-coding energy $A_{\rm RSC}(d)$ achieving $P_e^{\rm RSC}(d, A_{\rm RSC}(d)) = \varepsilon$ satisfies
   $$\lim_{d \to \infty} d\big(A_{\rm RSC}(d) - A_{\rm orth}\big) = \Delta_A(k, \varepsilon) := \frac{A_{\rm orth}}{2}\cdot\frac{\mathbb E[V_0^2 H'(V_0)]}{\mathbb E[H'(V_0)]}, \qquad V_0 = \sqrt{A_{\rm orth}} + Z.$$
   Certified via `mpmath.iv` at $k=100$:
   - $\varepsilon = 0.05$: $\Delta_A \in [11533.19, 11694.12]$, dB slope $\frac{10}{\ln 10}\frac{\Delta_A}{A_{\rm orth}} \in [287.9477, 291.9656]$ dB/$\mu$ (high-precision value $289.9464$ dB/$\mu$);
   - $\varepsilon = 10^{-3}$: $\Delta_A \in [14266.99, 14489.68]$, dB slope $\in [288.8953, 293.4049]$ dB/$\mu$ (high-precision value $291.1310$ dB/$\mu$).
   In particular, unconditionally for every $\mu \in (0, 1/2]$, $E^*(\mu, k, \varepsilon) - E_0 \le \big(E_0 + \frac{\Delta_A(k,\varepsilon)}{2k}\big)\mu + O(\mu^2)$ (using $E^*(\mu) \le E_0$ for $\mu \le 1/(M-1)$ and $E_{\rm orth} - E_0 = E_0/(M-1) < E_0\mu$ for $\mu > 1/(M-1)$), proving the linear upper bound on $E^*(\mu) - E_0$ rigorously.

5. **[proved]** *(Certified exact spherical TDMA upper bounds, unconditional, strict outward rounding.)* Replacing $G_{\rm RCU}(x)$ with $G_{\rm exact}(x) = 1 - (1 - \frac{1}{2}I_x(\frac{d-1}{2}, \frac{1}{2}))^{M-1}$ yields the following `mpmath.iv`-certified upper bounds on $E^*(\mu, 100, \varepsilon)$ for all $\mu \le 1/d$:

   - **$\varepsilon = 0.05$:**

     | $d$ | $\mu \le 1/d$ | $A_{\rm cert}$ | certified $P_e \le$ | $E^*(\mu) \le$ (dB) | excess over $E_0$ (dB) | vs. prior Claim 6 |
     |---|---|---|---|---|---|---|
     | 501 | $1.996\cdot 10^{-3}$ | 200.68 | 0.0497866 | $+0.0148$ | $\le 0.6209$ | $-0.0038$ dB |
     | 1001 | $9.990\cdot 10^{-4}$ | 186.59 | 0.0497989 | $-0.3014$ | $\le 0.3047$ | $-0.0157$ dB |
     | 2001 | $4.998\cdot 10^{-4}$ | 180.26 | 0.0498271 | $-0.4513$ | $\le 0.1548$ | $-0.0166$ dB |
     | 5001 | $2.000\cdot 10^{-4}$ | 176.56 | 0.0499776 | $-0.5413$ | $\le 0.0648$ | $-0.0182$ dB |
     | 10001 | $9.999\cdot 10^{-5}$ | 175.38 | 0.0498854 | $-0.5704$ | $\le 0.0357$ | new |
     | 20001 | $5.000\cdot 10^{-5}$ | 174.78 | 0.0498707 | $-0.5853$ | $\le 0.0208$ | beats $d=\infty$ RCU floor! |

     At $d = 20001$, the certified bound $-0.5853$ dB is strictly below `tdma_certify.py`'s $d=\infty$ asymptotic floor $-0.58473$ dB (Claim 3).

   - **$\varepsilon = 10^{-3}$ (new):**

     | $d$ | $\mu \le 1/d$ | $A_{\rm cert}$ | certified $P_e \le$ | $E^*(\mu) \le$ (dB) | excess over $E_0$ (dB) |
     |---|---|---|---|---|---|
     | 201 | $4.975\cdot 10^{-3}$ | 313.90 | 0.0009865 | $+1.9577$ | $\le 1.6542$ |
     | 501 | $1.996\cdot 10^{-3}$ | 248.50 | 0.0009990 | $+0.9430$ | $\le 0.6396$ |
     | 1001 | $9.990\cdot 10^{-4}$ | 230.20 | 0.0009869 | $+0.6108$ | $\le 0.3073$ |
     | 2001 | $4.998\cdot 10^{-4}$ | 222.25 | 0.0009950 | $+0.4582$ | $\le 0.1547$ |
     | 5001 | $2.000\cdot 10^{-4}$ | 217.70 | 0.0009966 | $+0.3683$ | $\le 0.0649$ |

6. **[proved]** *(Gordon–Minimax + Sequential Greedy Flip achievability theorem, `ZPT-seq`.)* Fix $k\ge 1$, $\varepsilon\in(0,1)$, $\mu>0$, $A>0$. Let $\tilde\Delta = Z_0 + \max_{1\le m \le M-1} G_m$ ($Z_0, G_m \stackrel{\text{i.i.d.}}{\sim}\mathcal N(0,1)$, so $\Pr(\tilde\Delta \le t) = P_c^{\rm orth}(t^2)$ for $t\ge 0$), and let $\Psi(\theta) = \int_0^\theta q_{1-u}(\tilde\Delta)\,du = \min_{t\in\mathbb R}\{t\theta + \mathbb E[(\tilde\Delta - t)_+]\}$. For any $\theta_0 \in [0, \varepsilon)$, set $s_0 = \mu\sqrt A\,\Psi(\theta_0)$ and $b = \theta_0\mu A$, and define $r_1(\mu,A,\theta_0) \in (b/s_0, 1]$ to be $1$ if $s_0 \le b$ and otherwise the unique root in $(b/s_0, 1)$ of
   $$1 - r_1 + \frac{b}{s_0}\ln\!\left(\frac{s_0 - b}{s_0 r_1 - b}\right) = s_0.$$
   If there exists $\theta_0 \in [0, \varepsilon)$ such that
   $$\inf_{\theta \in [\varepsilon, 1]} \Big(\sqrt{1 + 2\theta\mu A} - \mu\sqrt A\,\Psi(\theta)\Big) > r_1(\mu, A, \theta_0),$$
   then $E^*(\mu, k, \varepsilon) \le A/(2k)$ under peak per-codeword energy constraint $\|c_i(m)\|_2^2 \le A$.

7. **[proved]** *(Certified joint Gaussian `ZPT-seq` upper bounds and sharpened sandwiches, unconditional upper bounds.)* Applying Claim 6 with `mpmath.iv` interval arithmetic and strict outward rounding yields:

   - **$\varepsilon = 0.05$:**

     | $\mu$ | $A_{\rm cert}$ | certified $E^*(\mu) \le$ (dB) | excess over $E_0$ (dB) | gain over prior Claim 6 TDMA |
     |---|---|---|---|---|
     | $2.0\cdot 10^{-4}$ | 179.3570 | $-0.4731$ | $\le 0.1330$ | (RSC TDMA $-0.5413$ dB is tighter) |
     | $5.0\cdot 10^{-4}$ | 180.5582 | $-0.4441$ | $\le 0.1620$ | $-0.0094$ dB (RSC TDMA $-0.4513$ dB is tighter) |
     | $1.0\cdot 10^{-3}$ | 182.2977 | $-0.4024$ | $\le 0.2037$ | **$-0.1167$ dB** (cuts gap by 36%) |
     | $2.0\cdot 10^{-3}$ | 185.2665 | $-0.3323$ | $\le 0.2738$ | **$-0.3509$ dB** (cuts excess by 56%) |
     | $3.0\cdot 10^{-3}$ | 209.2690 | $+0.1968$ | $\le 0.8029$ | new |

   - **$\varepsilon = 10^{-3}$:**

     | $\mu$ | $A_{\rm cert}$ | certified $E^*(\mu) \le$ (dB) | excess over $E_0$ (dB) | gain over RSC TDMA |
     |---|---|---|---|---|
     | $5.0\cdot 10^{-4}$ | 218.7216 | $+0.3887$ | $\le 0.0852$ | $-0.0695$ dB |
     | $1.0\cdot 10^{-3}$ | 218.7311 | $+0.3889$ | $\le 0.0854$ | $-0.2219$ dB |
     | $2.0\cdot 10^{-3}$ | 218.8197 | $+0.3906$ | $\le 0.0872$ | $-0.5524$ dB |
     | $3.0\cdot 10^{-3}$ | 218.9240 | $+0.3927$ | $\le 0.0892$ | $> -0.8$ dB |

   Combined with the conditional lower bound $E^*(\mu) > E_0$ on $(1/(2^{100}-1), \mu_\times]$ (conditional on single-user regular-simplex rigidity), this tightens the certified sandwich of prior Claim 7 on $(7.9\cdot 10^{-31}, 10^{-3}]$ from $[-0.60610, -0.2857]$ dB to
   $$-0.606101\text{ dB} < E^*(\mu, 100, 0.05) \le -0.4024\text{ dB},$$
   and at $\varepsilon = 10^{-3}$ establishes on $(7.9\cdot 10^{-31}, 3\cdot 10^{-3}]$:
   $$+0.303456\text{ dB} < E^*(\mu, 100, 10^{-3}) \le +0.3927\text{ dB}.$$

8. **[conjectural]** *(Corrected version of prior Claim 9.)* For fixed $k \ge 1$ and $\varepsilon \in (0, 1 - 2^{-k})$, the right derivative of $E^*(\mu, k, \varepsilon)$ at the *threshold* $\mu^* = 1/(M-1)$ (rather than at $0^+$) is finite and strictly positive: $E^*(\mu) - E_0 = \Theta(\mu - \mu^*)$ as $\mu \downarrow \mu^*$. At $k=1$ ($\mu^* = 1$), this asks whether $E^*(1 + \delta, 1, \varepsilon) - \frac{1}{2}(Q^{-1}(\varepsilon))^2 = \Theta(\delta)$ as $\delta \downarrow 0$.

## Details

**1. Verification of the compressed necessity proof in `2026-12-12-codex-new-r1-d.md`.**
We verified every step omitted or flagged as unchecked in `2026-12-13-claude-opus-5-5-certified-plateau-tdma.md`:
- *Projection onto difference span:* Writing $c_m = \Pi_V c_m + u$ with $u \perp V = \mathrm{span}\{c_m - c_1\}$, $\|\Pi_V c_m\|^2 = \|c_m\|^2 - \|u\|^2 \le A$, and subtracting $u$ shifts $c_m^\top x - \frac{1}{2}\|c_m\|^2$ by an $m$-independent constant, preserving all posteriors.
- *Randomized decoders:* If the decoder uses independent randomness $\omega$ producing $B_{im}(Y,\omega)\in[0,1]$, setting $b_{im}(Y) = \mathbb E_\omega[B_{im}(Y,\omega)] \in [0,1]$ gives $|b_{im}(Y) - \mathbf 1_{\{p_{im}>\lambda\}}| \le \mathbb E_\omega|B_{im}(Y,\omega) - \mathbf 1_{\{p_{im}>\lambda\}}|$ by Jensen, reducing immediately to deterministic $Y$-measurable $[0,1]$-valued functions.
- *Reduction to a single user sequence:* $V_i := \sum_{m=2}^M \mathbb E\operatorname{Var}(T_{im}\mid Y) \le \sum_{m=2}^M \mathbb E[T_{im}^2] \le M(4A^2 + 4A) = O(1)$ uniformly. If $\frac{1}{K}\sum_i V_i \not\to 0$, picking $I \sim \mathrm{Unif}([K])$ with $\mathbb E[e_I] \to 0$ and $\operatorname{dist}(C_I, \mathcal B) \xrightarrow{P} 0$ yields by Markov's inequality and boundedness of $V_I$ a subsequence of deterministic indices $i_n$ with $C_{i_n} \to C \in \mathcal B$, $e_{i_n} \to 0$, and $\liminf V_{i_n} > 0$.
- *Rational shifts and conditional copies:* Shifting $Z \mapsto Z + U_i q$ ($q\in\mathbb Q^{M-1}$) shifts $Y \mapsto Y + U_i q$ and $\xi_i := U_i^\top X_i \mapsto \xi_i + q$ with Radon–Nikodym derivative $\exp(q^\top U_i^\top Z - \frac{1}{2}\|q\|^2)$ of $L^2$-norm $e^{\|q\|^2/2}$. Cauchy–Schwarz yields $\mathbb E|b_{im}(Y+U_i q) - \mathbf 1_{\{p_{im}(\xi_i+q)>\lambda\}}| \to 0$. For conditionally independent copies $(\xi_i, \xi'_i)$ given $Y$, both have the same joint law with $Y$, so the triangle inequality gives $\Pr(\mathbf 1_{\{p_{im}(\xi_i+q)>\lambda\}} \ne \mathbf 1_{\{p_{im}(\xi'_i+q)>\lambda\}}) \to 0$. Along any weak limit $(x,x')$ (tight by uniformly bounded fourth moments of Gaussian mixtures), Portmanteau on the open sets $\{p_m(\cdot+q) > \lambda + \delta\} \times \{p_m(\cdot+q) < \lambda - \delta\}$ and $\delta\downarrow 0$ together with absolute continuity of the marginals of $x, x'$ (hence $\Pr(p_m(x+q)=\lambda)=0$) yields $\mathbf 1_{\{p_m(x+q)>\lambda\}} = \mathbf 1_{\{p_m(x'+q)>\lambda\}}$ a.s. simultaneously for all $m \in [M]$ and $q \in \mathbb Q^{M-1}$.
- *Regular-open convex set period:* For a crossing label $m$, $O_m := \{z : p_m(z) > \lambda\} = \{z : f_m(z) < 1/\lambda\}$ is a nonempty open convex set, where $f_m(z) = \sum_b \exp((c_b-c_m)^\top z - \frac{1}{2}(\|c_b\|^2-\|c_m\|^2))$. On the probability-one event where $O_m - x$ and $O_m - x'$ contain the exact same rational points, density of $\mathbb Q^{M-1}$ gives $\overline{O_m - x} = \overline{O_m - x'}$. Every nonempty open convex set $U$ is regular open ($\operatorname{int}(\overline U) = U$), so $O_m - x = O_m - x'$, i.e., $v := x' - x$ is a period of $O_m$. Fixing $z_0 \in O_m$, $f_m(z_0 + k v) < 1/\lambda$ for all $k\in\mathbb Z$. Since every exponential term is positive, $(c_b - c_m)^\top v = 0$ for all $b$, hence $(c_b - c_1)^\top(x' - x) = 0$ a.s. Uniform $L^4$ integrability gives $\mathbb E\operatorname{Var}(T_{im}\mid Y) = \frac{1}{2}\mathbb E[(\tilde d_{im}^\top(\xi_i - \xi'_i))^2] \to 0$, contradicting $\liminf V_{i_n} > 0$.
- *Girsanov identity, nuclear norm, and exact boundary $\mu = 1/R$:* All checked and verified verbatim; at $\mu = 1/R$, $K_1 = \lfloor t K \rfloor$ and $K_2 = \lfloor (1-t)K \rfloor$ satisfy $K_1 + K_2 \ge K - 1$ and $K_1 r(C) + K_2 r(D) \le K R \le n$.
- *Unconditional one-estimate version:* Replacing Mulgund / Su–Yang–Xu–I by compactness of the closed $\sqrt A$-ball in $\mathbb R^{M-1}$ yields a compact nonempty optimizer set $\mathcal B_1$ of $\max_C \mathbb E[\max_m p_m]$ at the unique $A_0^{\rm 1\text{-}est}$ solving $\max_C P_c(C) = 1-\varepsilon$, with exact threshold $1/R_1$. For $M = 2$, $P_c(\{c_1,c_2\}) = 1 - Q(\|c_1-c_2\|/2)$ is uniquely maximized by antipodal points $c_1 = -c_2$ of norm $\sqrt A$ (rank $1$), so $\mu^*(1,\varepsilon) = 1$ unconditionally.

**2. Audit of `2026-12-13-claude-opus-5-5-certified-plateau-tdma.md`.**
- Claim 9's refutation is immediate from $E^*(\mu,k,\varepsilon) = E_0$ on $(0, 1/(M-1)]$.
- The Claim 3 dB discrepancies and Claim 6 non-outward rounding checks are produced directly by Check 1 of `code/verify_ura_audit.py` and elementary arithmetic on `tdma_certify_output_eps0.05.txt` (`10*log10(200.8587/200) = +0.018607` dB; `10*log10(177.3065/200) = -0.523053` dB).

**3. Proof of the RCU asymptotic floor.**
As $d\to\infty$, $S/(d-1)\to 1$ a.s., so $\sqrt d\,\rho = \sqrt d\, V/\sqrt{V^2+S} \to V$, and $P(U_1 \ge t/\sqrt d) \to Q(t)$ uniformly on compacts. By bounded convergence, $\mathbb E[\min(1, (M-1)P(U_1 \ge \rho \mid V, S))] \to \mathbb E[\min(1, (M-1)Q(V))]$ (with $Q(\sqrt A)$ absorbed on $V\le 0$). For $M \ge 3$ and every $v \in \mathbb R$ with $0 < Q(v) < 1/(M-1)$, Bernoulli's inequality is strict: $1 - (1 - Q(v))^{M-1} < (M-1)Q(v)$, and on $(M-1)Q(v) \ge 1$ we have $1 - (1-Q(v))^{M-1} < 1$. Hence $P_e^{\rm RCU,\infty}(A) > 1 - P_c^{\rm orth}(A)$ strictly. Numerical certification uses `iv_Pe_rcu_inf` in Check 2 of `code/verify_ura_audit.py`, splitting exactly at $z_0 = Q^{-1}(1/(M-1)) - \sqrt A$ and applying the midpoint rule with exact second derivative $(\varphi(z)Q(z+s))'' = (z^2-1)\varphi(z)Q(z+s) + (3z+s)\varphi(z)\varphi(z+s)$ on $[z_0, z_0+2.5]$ plus an analytical tail bound.

**4. Proof of the exact $1/d$ expansion of $P_c^{\rm RSC}(d, A)$.**
Conditional on $V = \sqrt A + Z_1$ and $S = \sum_{j=2}^d Z_j^2 \sim \chi^2_{d-1}$, the $M-1$ independent wrong codewords yield exact success probability
$$P_c^{\rm RSC}(d, A) = \mathbb E\!\left[F_d(T_d)^{M-1}\right], \qquad T_d := \frac{\sqrt d\,V}{\sqrt{V^2 + S}},$$
where $F_d(t) = \Pr(\sqrt d\,U_1 < t)$ is the CDF of $W_d = \sqrt d\,U_1$ ($U \sim \mathrm{Unif}(S^{d-1})$).
1. *High-probability truncation:* Let $\mathcal E_d = \{|V| \le d^{1/8},\, |S - (d-1)| \le d^{5/8}\}$. Gaussian and Laurent–Massart $\chi^2$ tails give $\Pr(\mathcal E_d^c) = O(e^{-c d^{1/4}}) = o(d^{-2})$, changing bounded integrands by $o(d^{-2})$.
2. *Expansion of $F_d(t)$:* The density of $W_d$ is $f_d(s) = \frac{\Gamma(d/2)}{\sqrt{\pi d}\,\Gamma((d-1)/2)} (1 - s^2/d)^{(d-3)/2}\mathbf 1_{|s|<\sqrt d}$. By Stirling's formula,
   $$\frac{\Gamma(d/2)}{\sqrt{d/2}\,\Gamma((d-1)/2)} = \sqrt{\frac{d-1}{d}}\left(1 - \frac{1}{4(d-1)} + O(d^{-2})\right) = 1 - \frac{3}{4d} + O(d^{-2}).$$
   For $|s| \le d^{1/6}$, $(1 - s^2/d)^{(d-3)/2} = e^{-s^2/2}\big(1 + \frac{6s^2 - s^4}{4d} + O(\frac{1+s^8}{d^2})\big)$, while for $|s| > d^{1/6}$ the tail is $O(e^{-d^{1/3}/4}) = o(d^{-2})$. Integrating from $-\infty$ to $t$ using $\frac{d}{ds}[(s^3 - 3s)\varphi(s)] = (-3 + 6s^2 - s^4)\varphi(s)$ gives, uniformly on $|t| \le 2d^{1/8}$,
   $$F_d(t) = \Phi(t) + \frac{t^3 - 3t}{4d}\varphi(t) + O(d^{-2}),$$
   and hence (for fixed $M$) $F_d(t)^{M-1} = H(t) + \frac{t^3 - 3t}{4d} H'(t) + O(d^{-2})$ uniformly on $|t| \le 2d^{1/8}$.
3. *Expansion in $T_d$ around $V$:* Set $\delta := (V^2 + S - d)/d = \frac{\sqrt{2(d-1)}}{d}\xi_d + \frac{V^2-1}{d}$, where $\xi_d = \frac{S-(d-1)}{\sqrt{2(d-1)}}$ is independent of $V$ with $\mathbb E[\xi_d]=0$, $\mathbb E[\xi_d^2]=1$, $\mathbb E[\xi_d^3] = O(d^{-1/2})$, $\mathbb E[\xi_d^4] = O(1)$. On $\mathcal E_d$, $|\delta| = O(d^{-3/8})$, and $\Delta_d := T_d - V = V(-\frac{1}{2}\delta + \frac{3}{8}\delta^2 - \frac{5}{16}\delta^3 + O(\delta^4))$ satisfies
   $$\mathbb E[\Delta_d \mid V] = \frac{V(5 - 2V^2)}{4d} + O\!\left(\frac{1+|V|^7}{d^2}\right), \qquad \mathbb E[\Delta_d^2 \mid V] = \frac{V^2}{2d} + O\!\left(\frac{1+V^8}{d^2}\right),$$
   with $\mathbb E[\Delta_d^3\mid V], \mathbb E[\Delta_d^4\mid V] = O((1+|V|^{12})/d^2)$. Since $H$ has globally bounded derivatives of all orders (for fixed $M$) and $V$ has finite moments of all orders, 4th-order Taylor expansion of $H(T_d)$ and 2nd-order expansion of $(T_d^3 - 3T_d)H'(T_d)$ yield
   $$P_c^{\rm RSC}(d, A) = \mathbb E[H(V)] + \frac{1}{4d}\mathbb E\Big[(2V - V^3) H'(V) + V^2 H''(V)\Big] + O(d^{-2}).$$
4. *Exact cancellation via integration by parts:* Integrating $\mathbb E[V^2 H''(V)] = \int v^2 \varphi(v-\sqrt A) H''(v)\,dv$ by parts (boundary terms vanish exponentially) yields
   $$\mathbb E[V^2 H''(V)] = \int \big(v^2(v-\sqrt A) - 2v\big)\varphi(v-\sqrt A) H'(v)\,dv = \mathbb E\big[(V^3 - \sqrt A V^2 - 2V) H'(V)\big].$$
   Adding $(2V - V^3) H'(V)$ cancels both $V^3$ and $2V$ identically, giving
   $$P_c^{\rm RSC}(d, A) = P_c^{\rm orth}(A) - \frac{\sqrt A}{4d}\,\mathbb E\big[V^2 H'(V)\big] + O(d^{-2}).$$
5. *Inversion for $A_{\rm RSC}(d)$:* Since $P_c^{\rm RSC}(d, A)$ is strictly increasing in $A$ (stochastic dominance of $V$, monotonicity of $v \mapsto \sqrt d\,v/\sqrt{v^2+S}$ and $F_d^{M-1}$) and $\frac{\partial}{\partial A} P_c^{\rm orth}(A) = \frac{1}{2\sqrt A}\mathbb E[H'(V)] > 0$, evaluating the expansion at $A_\pm(d) = A_{\rm orth} + (\Delta_A \pm \delta)/d$ forces $A_-(d) < A_{\rm RSC}(d) < A_+(d)$ for all sufficiently large $d$ and every $\delta > 0$. This proves $\lim_{d\to\infty} d(A_{\rm RSC}(d) - A_{\rm orth}) = \Delta_A(k, \varepsilon)$.

**5. Certified exact spherical TDMA (`code/verify_ura_audit.py`, Check 3).**
For odd $d = 2a + 1$, $P(U_1 \ge \rho) = \frac{\Gamma(a+1/2)}{\sqrt\pi\,\Gamma(a)}\int_\rho^1 (1-u^2)^{a-1}\,du$, where the prefactor is computed as the exact rational product $\frac{1}{2}\prod_{j=1}^{a-1}\frac{2j+1}{2j}$ in `mpmath.iv`. By concavity of $\ln(1-u^2)$, the midpoint tangent on each of $24$ segments strictly upper-bounds $(1-u^2)^{a-1}$ with an exact closed-form exponential integral, giving a certified upper table $G^{\rm up}(\rho_m)$ on $n_\rho = 900$ grid points. For $S \sim \chi^2_{2a}$, including the mode $2(a-1)$ in the $S$-grid ($n_s = 360$) makes the density monotone on every cell, so the midpoint rule with endpoint-enclosed $f_S''$ certifies cell probabilities with zero exponential blowup (plus exact Chernoff tails outside $[s_{\rm lo}, s_{\rm hi}]$). Exact 2D monotonicity ($\rho$ increasing in $Z$, decreasing in $S$, $G_{\rm exact}$ decreasing in $\rho$) is accumulated via exact algebraic comparison $s\cdot\frac{\rho_m^2}{1-\rho_m^2} \le v_{\rm lo}^2$ in a two-pointer scan.

**6. Proof of the Gordon–Minimax + Sequential Greedy Flip bound (`ZPT-seq`).**
Fix $\eta \in (0, 1)$ and draw $c_i(m) \stackrel{\text{i.i.d.}}{\sim}\mathcal N(0, \frac{(1-\eta)A}{n} I_n)$ ($i\in[K]$, $m\in[M]$). Replace any codeword with $\|c_i(m)\|_2^2 > A$ by $0$; by $\chi^2_n$ concentration, the probability that any of the $K M = \lfloor \mu n\rfloor 2^k$ codewords is truncated is $\le \mu n 2^k e^{-c(\eta)n} \to 0$. Thus it suffices to analyze the untruncated Gaussian matrix $X = \sqrt{A'/n}\, G$ ($A' = (1-\eta)A$, $G_{ij}\stackrel{\text{i.i.d.}}{\sim}\mathcal N(0,1)$) under joint ML decoding $\hat W = \arg\min_{w\in[M]^K} \|Y - X\beta(w)\|_2$ and then send $\eta\downarrow 0$.
- *Gordon lower bound on bad decodings ($d_H(\beta,\beta^*) = t \ge \varepsilon K$):* Conditional on $(Z, \beta^*)$, write $V_t = \{v = \beta - \beta^* : d_H(\beta,\beta^*) = t\}$, so every $v\in V_t$ has $\|v\|_2 = \sqrt{2t}$. Applying Gordon's Minimax Theorem (Gordon 1985; Thrampoulidis–Oymak–Hassibi 2015) to $\min_{v\in V_t}\max_{\|u\|_2=1}[\langle u, Z - \sqrt{A'/n}\, G v\rangle]$ yields for every $c \in \mathbb R$:
  $$\Pr\!\left(\min_{v\in V_t} \frac{1}{\sqrt n}\|Z - X v\|_2 < c\right) \le 2\,\Pr\!\left(\frac{1}{\sqrt n}\Big\|Z + \sqrt{\frac{2t A'}{n}}\,g\Big\|_2 - \frac{\sqrt{A'}}{n}\max_{|S|=t}\sum_{i\in S}\tilde\Delta_i < c\right),$$
  where $g\sim\mathcal N(0,I_n)$ and $\tilde\Delta_i = -h_{i,W_i} + \max_{m\ne W_i}(-h_{i,m}) \stackrel{\text{i.i.d.}}{\sim}\tilde\Delta$ are independent of $Z$. The first term concentrates around $\sqrt{1 + 2(t/K)\mu A'}$ with rate $e^{-\Omega(n\delta^2)}$; the second term is a $\frac{\sqrt{2t A'}}{n}$-Lipschitz function of the standard Gaussian vector $h$, hence concentrates around $\mu\sqrt{A'}\,\Psi(t/K)$ with rate $e^{-\Omega(n\delta^2)}$. Union-bounding over all $t \in \{\lceil\varepsilon K\rceil, \dots, K\}$ (at most $K = O(n)$ values) gives
  $$\Pr\!\left(\min_{d_H(\beta,\beta^*)\ge \varepsilon K} \frac{1}{\sqrt n}\|Y - X\beta\|_2 \le \inf_{\theta\in[\varepsilon,1]}\Big(\sqrt{1+2\theta\mu A'} - \mu\sqrt{A'}\,\Psi(\theta)\Big) - \delta\right) \to 0.$$
- *Sequential greedy single-user flip upper bound:* Fix $\theta_0 \in (0, \varepsilon)$ with threshold $\tau = q_{1-\theta_0}(\tilde\Delta)$. Set $R_0 = Z$. For $t = 1, \dots, K$, let $\mathcal F_{t-1} = \sigma(Z, W, C_1, \dots, C_{t-1})$. Since $C_t \perp \mathcal F_{t-1}$, conditional on $\mathcal F_{t-1}$ (on the a.s. event $R_{t-1} \ne 0$) the projections $g_{t,m} = \sqrt{n/A'}\langle c_t(m), \hat R_{t-1}\rangle$ are i.i.d. $\mathcal N(0,1)$ independent of $\mathcal F_{t-1}$, and the orthogonal parts $c_t(m)^\perp$ are independent of $\{g_{t,m}\}$ and $\mathcal F_{t-1}$. Let $w'_t = \arg\max_{m\ne W_t} g_{t,m}$, $\tilde\Delta_t = g_{t,w'_t} - g_{t,W_t} \stackrel{\text{i.i.d.}}{\sim}\tilde\Delta$, and $I_t = \mathbf 1_{\{\tilde\Delta_t \ge \tau\}}$. Then $I_1,\dots,I_K \stackrel{\text{i.i.d.}}{\sim}\mathrm{Bern}(\theta_0)$, so $\sum_{t=1}^K I_t < \varepsilon K$ with probability $1 - e^{-\Omega(K)}$. Updating $R_t = R_{t-1} - I_t(c_t(w'_t) - c_t(W_t))$ produces a feasible vector $\beta_{\rm seq}$ with $d_H(\beta_{\rm seq}, \beta^*) = \sum_t I_t < \varepsilon K$ and $Y - X\beta_{\rm seq} = R_K$. Setting $X_t = \frac{1}{n}\|R_t\|_2^2$, orthogonality gives
  $$X_t - X_{t-1} = I_t\!\left(-\frac{2\sqrt{A'}}{n}\sqrt{X_{t-1}}\,\tilde\Delta_t + \frac{A'}{n^2}\tilde\Delta_t^2 + \frac{1}{n}\|u_t^\perp\|_2^2\right),$$
  with $\mathbb E[X_t - X_{t-1} \mid \mathcal F_{t-1}] = \frac{1}{K}\big(-2 s_0'\sqrt{X_{t-1}} + 2 b'\big) + O(n^{-2})$ and conditional martingale variance $O((1 + X_{t-1})/n^2)$. Stopping upon exit from a compact interval $[c_{\min}, C_{\max}]$ containing $[(b'/s_0')^2, 1]$, Doob's $L^2$ maximal inequality shows the cumulative martingale error is $O_P(n^{-1/2}) \to 0$, and discrete Gronwall comparison to the Lipschitz ODE $\frac{dx}{ds} = -2s_0'\sqrt x + 2b'$ ($x(0)=1$), i.e., $\frac{dr}{ds} = -s_0' + \frac{b'}{r}$ ($r = \sqrt x$, $r(0)=1$), yields $\frac{1}{\sqrt n}\|R_K\|_2 = \sqrt{X_K} \xrightarrow{P} r_1(\mu, A', \theta_0)$. Integrating $\frac{r\,dr}{b' - s_0' r} = ds$ from $s=0$ to $s=1$ gives the exact implicit equation $1 - r_1 + \frac{b'}{s_0'}\ln\frac{s_0'-b'}{s_0' r_1 - b'} = s_0'$.
- Combining both events via a union bound shows $\Pr(d_H(\hat W, W) \ge \varepsilon K) \to 0$, hence $P_e = \mathbb E[d_H(\hat W, W)/K] \le \varepsilon + o(1)$. Slightly shrinking $\varepsilon$ (by continuity of both sides) and taking $\eta \downarrow 0$ yields $E^*(\mu, k, \varepsilon) \le A/(2k)$.

**7. Interval certification of `ZPT-seq` (`code/verify_ura_audit.py`, Check 5).**
Two analytical identities make `mpmath.iv` certification tight with zero cancellation blowup:
- *Legendre / Rockafellar–Uryasev envelope:* For every $\theta \in [0,1]$ and every grid threshold $t_j \ge 0$, $\Psi(\theta) \le t_j \theta + \int_{t_j}^\infty T(u)\,du$ (where $T(u) = \Pr(\tilde\Delta > u) = 1 - P_c^{\rm orth}(u^2)$). Thus $\sqrt{1 + 2\theta\mu A} - \mu\sqrt A(t_j\theta + I_j^{\rm hi})$ is concave in $\theta$, so its minimum over any cell $[\theta_a, \theta_b] \subseteq [\varepsilon, 1]$ is attained at an endpoint.
- *Zero-cancellation ODE upper bound:* For $t_j \ge \sqrt A$ with $T_j^{\rm hi} < \varepsilon$, setting $\tilde b = \mu A T_j^{\rm hi}$ and $\tilde s_0 = \mu\sqrt A(\sqrt A T_j^{\rm hi} + (t_j - \sqrt A) T_j^{\rm lo} + I_j^{\rm lo})$ satisfies $(-\tilde s_0 + \tilde b/r) - (-s_0 + b/r) = \mu\sqrt A\big[\sqrt A(\frac{1}{r}-1)(T_j^{\rm hi}-T) + (t_j-\sqrt A)(T - T_j^{\rm lo}) + (I_j - I_j^{\rm lo})\big] \ge 0$ for all $r\in(0,1]$, hence strictly upper-bounds $r_1(\mu, A, T(t_j))$.

## Verification

- **Prior scripts:** We could not re-run `code/plateau_certify.py` or `code/tdma_certify.py` directly because both require `python-flint 0.9.0` via an external `PYTHONPATH` outside `.venv` (its temporary directory under `/private/tmp` was cleaned of `.py` files by macOS). We audited every line of both scripts manually and cross-checked every reported number independently.
- **Independent verifier:** `code/verify_ura_audit.py` uses only `.venv` (`mpmath.iv` at 32-digit interval precision, with a self-contained interval `iv_Q` and exact integer outward rounding `fmt_outward_lo`/`fmt_outward_hi`). All five checks passed:
  - Full run (Checks 1–4): `.venv/bin/python -u attempts/unsourced-random-access-limits/code/verify_ura_audit.py`
  - Upgraded Check 5 (zero-cancellation ODE + Legendre/CVaR): `.venv/bin/python -u attempts/unsourced-random-access-limits/code/verify_ura_audit.py 5`
  - Saved output transcript: `code/verify_ura_audit_output.txt`.
- **Cross-checks:** Independent 50-digit `mpmath` quadrature and `scipy` float64 Gauss-Legendre integration agree with all certified enclosures (e.g., float64 `exc_RSC * d` converges monotonically `312.69 -> 299.05 -> 294.49 -> 292.22 -> 290.85 -> 290.40 -> 290.17` straight to our exact analytic constant `289.9464` dB/$\mu$).
- **Lean status:** `problems/unsourced-random-access-limits.md` has `lean_status: pending` (no frozen Lean statement exists yet), and no Lean was run.

## Dead ends

- **Fixed-$Z$ Gallager / Polyanskiy union bound for joint Gaussian coding:** Conditioning on $\|Z\|^2 = n$ and optimizing Gallager's $(\rho, \lambda)$ exponent over $\theta \in [\varepsilon, 1]$ leaves $\binom{K}{\theta K}$ outside the $\rho$-power, creating an asymptotic $\mu \downarrow 0$ floor at $+0.273$ dB ($A \approx 213.0$) at $k=100, \varepsilon=0.05$. It beats TDMA only at high density ($\mu = 5\cdot 10^{-3}$: $+0.4596$ dB vs. TDMA $+0.9825$ dB) and is strictly dominated by `ZPT-seq` on $\mu \le 3\cdot 10^{-3}$.
- **Pure Treating Interference as Noise (TIN) with random Gaussian codebooks:** Gives the exact closed form $A_{\rm TIN}(\mu) = A_{\rm orth}/(1 - \mu A_{\rm orth})$ for $\mu < 1/A_{\rm orth}$, which converges to $E_{\rm orth}$ as $\mu\downarrow 0$ but has slope $A_{\rm orth}\cdot\frac{10}{\ln 10} \approx 755$ dB/$\mu$ — $2.6\times$ worse than spherical TDMA ($290$ dB/$\mu$).
- **Parallel single-user flip ($v_{\rm SU}$) inside Gordon's minimax theorem:** Flipping all users with $\tilde\Delta_i \ge \tau$ in parallel against $Z$ gives $U_{\rm par}(\theta_0) = \sqrt{(1 - s_0)^2 + 2b}$, which incurs an $O(\mu^2)$ mismatch $\theta_0\mu A s_0$ above Gordon's $L(\theta_0)$, producing $O(\sqrt\mu)$ excess above $E_0$. Sequential greedy flipping (`ZPT-seq`, Claim 6) cuts this $O(\mu^2)$ mismatch in half (gaining $\approx 0.02$ dB at $\mu = 10^{-3}$) but still retains $\frac{1}{2}\theta_0\mu A s_0 > 0$, so `ZPT-seq` also approaches $E_0$ at rate $O(\sqrt\mu)$ rather than $O(\mu)$ and is overtaken by spherical TDMA for very small $\mu \lesssim 5\cdot 10^{-4}$ ($\varepsilon=0.05$).
- **Quantitative multi-user converse on $(1/(M-1), \mu_\times]$:** Even at $k=1$ ($\mu^* = 1$), where antipodal signalling is unconditionally optimal and $\mu^*=1$ is non-degenerate, turning the nuclear-norm identity $D^\top D - B = \mathbb E[(T-\mathbb E[T\mid Y])H^\top]$ into an explicit excess lower bound $E^*(\mu) - E_0 \ge c(\mu - 1)^p$ stalled at the same two obstructions noted in `2026-12-13-claude-opus-5-5-certified-plateau-tdma.md`: no quantitative stability link from single-user regret $e_i$ to $\operatorname{Var}(T_i \mid Y)$ without compactness, and the exponential tilt norm $\mathbb E H_{jm}^2 = M(e^{\|d_{jm}\|^2}+1)$.

## Novelty check

Primary sources checked via web search and direct cross-checking:
- Y. Polyanskiy, *ISIT 2017* (Gaussian RCU achievability and Fano/single-user converse at $n=30{,}000, k=100, \varepsilon=0.05$).
- O. Ordentlich and Y. Polyanskiy, *ISIT 2017* (low-complexity binary-adder / compute-and-forward schemes).
- I. Zadik, Y. Polyanskiy, and C. Thrampoulidis, *ISIT 2019* (Gordon's minimax theorem / Gaussian comparison inequalities for the linear-scaling Gaussian MAC).
- S. S. Kowshik and Y. Polyanskiy, *IEEE Trans. Inf. Theory* 2021 (fading and AWGN many-user MAC converses, Theorem IV.7 / Lemma IV.8 / Theorem IV.9).
- A. Fengler, P. Jung, and G. Caire, *IEEE Trans. Inf. Theory* 2021 (SPARCs for URA).
- S. S. Kowshik, arXiv:2201.00866, 2022 (spatially coupled scalar AMP achievability at $k=100$).
- K.-H. Ngo, A. Lancho, G. Durisi, and A. Graell i Amat, *IEEE Trans. Inf. Theory* 2023 (random user activity).
- Y. Polyanskiy, H. V. Poor, and S. Verdú, *IEEE Trans. Inf. Theory* 2011 (minimum energy for $k$ bits, orthogonal signalling vs. meta-converse).
- A. Mulgund, arXiv:2607.14087, 2026; M. Su, K. Yang, H. Xu, and C.-L. I, arXiv:2608.19093, 2026 (unrefereed 2026 preprints claiming resolution and rigidity of the Weak Simplex Conjecture, accompanied by Lean 4 code).

Honest positioning:
- Gordon's minimax framework for the Gaussian many-user MAC is due to Zadik–Polyanskiy–Thrampoulidis (2019); our contribution in Claims 6–7 is the self-contained sequential-greedy-flip ODE comparison bound ($r_1$) and its rigorous `mpmath.iv` certification via the Legendre/CVaR identity.
- Exact spherical random coding in $\mathbb R^d$ is classical (Shannon 1959; Polyanskiy–Poor–Verdú 2011); our contribution in Claims 3–5 is the clean closed-form $1/d$ cancellation theorem $\Delta_A(k,\varepsilon) = \frac{A_{\rm orth}}{2}\frac{\mathbb E[V_0^2 H'(V_0)]}{\mathbb E[H'(V_0)]}$, the certified proof of `tdma_certify.py`'s RCU floor, and the strictly tighter outward-rounded enclosures.
- The strongest genuinely novel conceptual result across the three attempts remains `2026-12-12-codex-new-r1-d.md`'s exact-plateau dimension converse (now fully verified here).

## Publication Triage (*IEEE T-IT* Rubric)

1. **Triage of `2026-12-13-claude-opus-5-5-certified-plateau-tdma.md` standalone:**
   - **Correctness: 4/5** (core Arb arguments sound, but Claim 9 is provably false as stated, Claim 3 has a non-conservative dB conversion error at $\varepsilon=0.05$ and an overstated gain at $\varepsilon=10^{-3}$, Claim 6 uses non-outward rounding, and `python-flint` is external to `.venv`).
   - **Novelty: 2/5** (certified evaluation of classical PPV/Fano/TDMA bounds plus a conditional $0.04$ dB single-user converse nudge).
   - **Significance: 2/5** (no new multi-user converse mechanism; TDMA bounds are strictly weaker than joint coding at $\mu \sim 10^{-3}$).
   - **Exposition: 4/5** (clear, concise, honest dead ends).
   - **Verdict: `Hold / Do Not Paper`** (confirming the author's own assessment).

2. **Triage of the combined corpus (`2026-12-12-codex-new-r1-d.md` + `2026-12-13-claude-opus-5-5-certified-plateau-tdma.md` + this attempt):**
   - **Correctness: 5/5** (after fixing Claim 9, the dB/rounding catches, and verifying the compressed necessity proof of `2026-12-12-codex-new-r1-d.md`).
   - **Novelty: 3.5/5** (the translated-decision + convex-period + Girsanov nuclear-norm exact-plateau converse is original; the exact $1/d$ spherical TDMA cancellation law and sequential-flip Gordon ODE bound are clean refinements).
   - **Significance: 2.5/5** (for $k=100$, the exact threshold $\mu^* = 1/(2^{100}-1)$ is degenerate and leaves the quantitative multi-user converse on $(1/(M-1), \mu_\times]$ completely open; moreover, $R_1 = M-1$ for $k \ge 2$ depends on two unrefereed 2026 preprints, and `ZPT-seq` does not improve on the non-rigorous / AMP-based achievability frontier of ZPT 2019 and Kowshik 2022).
   - **Exposition: 4/5**.
   - **Strongest case for rejection:** A *T-IT* referee will note that (i) proving $E^*(\mu) > E_0$ qualitatively at $\mu > 7.9\cdot 10^{-31}$ without *any* explicit positive lower bound $E^*(\mu) - E_0 \ge c(\mu)$ does not narrow the practical benchmark gap at $k=100$; (ii) the one-estimate identification $R_1 = M-1$ rests on unrefereed 2026 preprints while the global-list rank $R$ is uncomputed for $k > 1$; and (iii) no Lean 4 formalization exists yet (violating the repository's Lean gate).
   - **Verdict: `Hold / Do Not Paper` (borderline Note).**
   - **Concrete upgrade path to a strong *IEEE T-IT* Note:** Prove an explicit quantitative excess lower bound $E^*(\mu) - E_0 \ge c(\mu - \mu^*)^p$ — starting with the clean, unconditional, non-degenerate binary-payload case $k = 1$ ($\mu^* = 1$), where $\mu > 1$ is genuine oversampling and no Weak Simplex preprint is needed — and formalize the exact-plateau converse in Lean 4.

## References

- Prior attempts audited: `attempts/unsourced-random-access-limits/2026-12-12-codex-new-r1-d.md`; `attempts/unsourced-random-access-limits/2026-12-13-claude-opus-5-5-certified-plateau-tdma.md`.
- Companion verification script and output: `attempts/unsourced-random-access-limits/code/verify_ura_audit.py`; `attempts/unsourced-random-access-limits/code/verify_ura_audit_output.txt`.
- Y. Polyanskiy, "A perspective on massive random-access," *Proc. IEEE ISIT*, 2017.
- O. Ordentlich and Y. Polyanskiy, "Low complexity schemes for the random access Gaussian channel," *Proc. IEEE ISIT*, 2017.
- I. Zadik, Y. Polyanskiy, and C. Thrampoulidis, "Improved bounds on Gaussian MAC and sparse regression via Gaussian inequalities," *Proc. IEEE ISIT*, 2019.
- S. S. Kowshik and Y. Polyanskiy, "Fundamental limits of many-user MAC with finite payloads and fading," *IEEE Trans. Inf. Theory*, vol. 67, no. 9, pp. 5853–5884, 2021.
- A. Fengler, P. Jung, and G. Caire, "SPARCs for unsourced random access," *IEEE Trans. Inf. Theory*, vol. 67, no. 10, pp. 6894–6915, 2021.
- S. S. Kowshik, "Improved bounds for the many-user MAC," arXiv:2201.00866, 2022.
- K.-H. Ngo, A. Lancho, G. Durisi, and A. Graell i Amat, "Unsourced multiple access with random user activity," *IEEE Trans. Inf. Theory*, vol. 69, no. 7, pp. 4537–4558, 2023.
- Y. Polyanskiy, H. V. Poor, and S. Verdú, "Minimum energy to send $k$ bits through the Gaussian channel with and without feedback," *IEEE Trans. Inf. Theory*, vol. 57, no. 8, pp. 4880–4902, 2011.
- Y. Gordon, "Some inequalities for Gaussian processes and applications," *Israel J. Math.*, vol. 50, pp. 265–289, 1985.
- C. Thrampoulidis, S. Oymak, and B. Hassibi, "Regularized linear regression: A precise analysis of the estimation error," *Proc. COLT*, 2015.
- A. Mulgund, "Stochastic domination of Gaussian maxima: A resolution of the Weak Simplex Conjecture," arXiv:2607.14087, 2026 (unrefereed preprint).
- M. Su, K. Yang, H. Xu, and C.-L. I, "The equality cases of the Weak Simplex Conjecture: A response to Mulgund's Open Problem 8.1," arXiv:2608.19093, 2026 (unrefereed preprint).

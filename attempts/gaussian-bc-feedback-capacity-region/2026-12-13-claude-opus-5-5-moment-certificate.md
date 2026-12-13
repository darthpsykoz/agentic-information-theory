---
problem: gaussian-bc-feedback-capacity-region
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

`2026-12-12-gemini.md` (cited below as [GEM12]) proves by a non-constructive argument that a nonlinear feedback scheme beats the linear-feedback (LF) region at small $P$. That argument is a fourth-order Taylor expansion with an unquantified $O(\varepsilon^5)$ remainder. I replace it with a **constructive certificate in exact rational arithmetic**: a moment lower bound on mutual information that holds at a fixed amplitude, with no asymptotics. For an explicit 81-letter nonlinear scheme on the symmetric channel $\sigma_1^2=\sigma_2^2=1$, $\rho=0$:

- the low-SNR slope is $\kappa\ge 0.501299$, against $\tfrac12$ for every LF scheme and for no feedback;
- for every $P\le P_0=1.574\times10^{-3}$ ($-28.0$ dB) the feedback sum capacity exceeds the LF sum capacity, by a factor of at least $1.0029$ at $P=P_0$;
- explicit rate pairs lie outside $\mathcal C_{\rm LF}$.

Asymmetric certificates give weighted slopes $\kappa_{\rm w}\ge 0.500636$ for $\sigma^2=(1,4)$ and $\kappa_{\rm w}\ge0.500891$ for $\sigma^2=(4,1)$, so $\mathcal C_{\rm LF}\subsetneq\mathcal C^{\rm FB}$ for $P\le4.97\times10^{-3}$ and $P\le 5.12\times10^{-3}$ respectively. Independently, I confirm [GEM12]'s fourth-order closed form (6) numerically, record errors and overstatements in [GEM12], and spot-check `2026-12-12-codex-new-r1-e.md` ([CDX]). The boundary of the region at any fixed $P$, and in particular the middle arc, remains open.

## Approach

The direct problem asks for the whole boundary. Both prior attempts reduce what is open to one regime each:

- [CDX] shows that LF meets the enhanced-receiver converse on high-power outer arcs.
- [GEM12] shows that LF is *not* optimal at low power, but only through an existence argument: there is some $\varepsilon_0$, never computed, below which the fourth-order term wins.

I tried to make the low-power separation quantitative and checkable without trusting a remainder estimate. The obstruction to computing $I(U_k;Y_k^n)$ directly is that $n\ge 9$ letters of a nonlinear scheme give a high-dimensional non-Gaussian integral. The way around it is a **mismatched-posterior bound**:

- $\ln\cosh$ is dominated by an even polynomial;
- the mismatched log-likelihood ratio is chosen as the leading-order true LLR, a polynomial in the outputs;
- the scheme is polynomial in $(U_1,U_2,Z)$.

So every quantity becomes an **exact Gaussian moment of a polynomial**. That moment can be evaluated in rational arithmetic, after reducing the $2n$ noise variables to 8 independent Gaussians with rational variances by an exact LDL step.

**The scheme.** This is [GEM12]'s Claim 3 family, unclipped. Write $a_k=1/\sigma_k^2$, take $R_0=R_1=R$ letters per phase, and $n=2R+1$.

- **Phase 0** ($i\le R$): $X_i=-\varepsilon c_0U_2-\varepsilon^2a_2c_0^2\sum_{j<i}Y_{2,j}$.
- **Phase 1** ($R<i\le 2R$): $X_i=\varepsilon c_1U_1-\varepsilon^2a_1c_1^2\sum_{R<j<i}Y_{1,j}-\varepsilon^2\zeta U_1U_2S_{10}$.
- **Phase 2** ($i=n$): $X_n=\varepsilon(-\rho_1U_1S_{10}+\rho_2U_2S_{21})+\varepsilon^2(a_1\rho_1c_1S_{10}S_{11}+a_2\rho_2c_0S_{21}S_{20})$.

Here $U_k$ are uniform on $\{\pm1\}$, and $S_{k0},S_{k1}$ are receiver $k$'s output sums over phases 0 and 1.

## Claims

Logs are natural in mutual informations. $W:=\sigma_1^2I(U_1;Y_1^n)+\sigma_2^2I(U_2;Y_2^n)$ and $E:=\sum_i\mathbb E[X_i^2]$.

1. **[proved]** (Moment lemma.) Let $U$ be uniform on $\{\pm1\}$, $Y$ arbitrary, and $F=F(Y)$ with $\mathbb E F^6<\infty$. Then for every real $s$,
   $$I(U;Y)\ \ge\ s\,\mathbb E[UF]-\tfrac{s^2}{2}\mathbb E[F^2]+\tfrac{s^4}{12}\mathbb E[F^4]-\tfrac{s^6}{45}\mathbb E[F^6].$$

2. **[proved]** (Operational lemma, unbounded inputs.) [GEM12] Claim 1, eq. (3), assumes $|X_i|\le M$. The bound is not needed. Take any $n$-letter feedback scheme with finite-alphabet independent inputs $U_1,U_2$ and $\max_{u}\mathbb E[\sum_iX_i^2\mid U=u]<\infty$. Then for every $P\in(0,E/n]$ the rate pair $\frac{P}{E\ln2}(B_1,B_2)$ is achievable with expected power $P$, for any $B_k\le I(U_k;Y_k^n)$.

3. **[proved]** (Exact-arithmetic certificates; computer-assisted.) The run of `run_certificates.py` gives the following. Each row is an explicit scheme with rational parameters and rational $s_1,s_2$. In each row $W_{\rm lb}:=\sigma_1^2B_1+\sigma_2^2B_2$ satisfies $W_{\rm lb}>E/2$ in exact `Fraction` arithmetic.

   | label | $(\sigma_1^2,\sigma_2^2)$ | $n$ | $E$ | $W_{\rm lb}/E\ \ge$ | $P_0=E/n$ |
   |---|---|---|---|---|---|
   | R20sym | (1,1) | 41 | 0.1145762 | 0.501022 | $2.795\times10^{-3}$ |
   | R40sym | (1,1) | 81 | 0.1274961 | 0.501299 | $1.574\times10^{-3}$ |
   | R20_s1_s4 | (1,4) | 41 | 0.2039082 | 0.500636 | $4.973\times10^{-3}$ |
   | R20_s4_s1 | (4,1) | 41 | 0.2098551 | 0.500891 | $5.118\times10^{-3}$ |

   For the asymmetric rows, $\kappa_{\rm w}$ is weighted by $\sigma_k^2$ ([GEM12] Claim 4(b)). The exact parameters and $s_k$ for every row are in `run_certificates.py`, and the printed output is in `run_certificates_output.txt`.

4. **[proved]** (Consequences, given Claims 1–3.) Take $\rho=0$.

   - **(a) Symmetric slope.** $\kappa:=\lim_{P\downarrow0}C^{\rm FB}_{\rm sum}(P)\ln2/P\ \ge 0.501299$. Every LF scheme and the no-feedback capacity have slope exactly $\tfrac12$. The best known upper bound is $\kappa\le\tfrac23$, from `attempts/gaussian-bc-feedback-sum-capacity/2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md` and [GEM12] (9).
   - **(b) Explicit SNR range.** For every $0<P\le P_0=1.5740\times10^{-3}$:
     $$C^{\rm FB}_{\rm sum}(P)\ \ge\ 0.501299\,P/\ln 2\ >\ P/(2\ln2)\ >\ C_{\rm LF,sum}(P).$$
     Hence $\mathcal C_{\rm LF}(P,1,1,0)\subsetneq\mathcal C^{\rm FB}_{\rm BC}(P,1,1,0)$. At $P=P_0$ the certified sum rate is $1.13837\times10^{-3}$ bits per use. $C_{\rm LF,sum}(P_0)\approx1.13497\times10^{-3}$, computed by a grid optimisation that is not certified. The certified ratio is $\ge 1.0029$.
   - **(c) Explicit rate pair.** At $P=P_0$, the pair $(R_1,R_2)=(5.6694,\,5.7142)\times10^{-4}$ bits is achievable. It violates the LF weighted barrier $R_1+R_2<P/(2\ln 2)=1.13542\times10^{-3}$ ([GEM12] (1), a direct consequence of the region of Belhadj Amor–Steinberg–Wigger 2015).
   - **(d) Asymmetric slopes.** For $(\sigma_1^2,\sigma_2^2)=(1,4)$ and $(4,1)$, the weighted slope $\kappa_{\rm w}$ of [GEM12] Claim 4(b) exceeds $\tfrac12$ by the certified amounts in Claim 3. In both cases $\mathcal C_{\rm LF}\subsetneq\mathcal C^{\rm FB}$ for all $P\le P_0$.
   - **(e) Sum-capacity problem.** The same certificate (R40sym) refutes the frozen `Statement` of `gaussian-bc-feedback-sum-capacity` mathematically, at $h=1$, $P=P_0$. In Lean the target is `bcFbSumCapacity 1 1 P₀ = ofReal (linearFbSumRate 1 1 P₀)`. **Not formalized in Lean.**

5. **[heuristic]** (Independent confirmation of [GEM12] (6).) My lower bound is built under the *true* law and uses no likelihood expansion. Its fourth-order coefficient $2(W_{\rm lb}-E/2)/\varepsilon^4$ converges to [GEM12]'s closed form $K(\infty)$ in all three test families:

   | family | at $\varepsilon=0.0125$ | Richardson | $K(\infty)$ |
   |---|---|---|---|
   | $R_0=R_1=1$ | $-0.750312$ | — | $-0.75$ |
   | $R=5$ | $1.2088$ | $1.2507$ | $1.25$ |
   | $R_0=3$, $R_1=4$, $\sigma^2=(2,\tfrac12)$, generic parameters | — | $-1.8623$ | $-1.8625$ |

   This is numerical evidence, not a proof, of (6). Claims 3–4 do not depend on it.

6. **[proved]** (Audit of [GEM12].) The following are correct as stated:
   - Claim 1 (1)–(3);
   - the Taylor algebra of Claim 2, which I re-derived term by term;
   - Claim 3 (by Claim 5 here and by its exact script, which I re-ran: $-3/4, 12, 20, 155/4, 12$);
   - Claim 4(a)–(b).

   **Errors and overstatements:**
   - (i) Verification items 2 and 3 (Gauss–Hermite quadrature; "50,000 orbits in C") cite code that is **not in the file**, so they are not reproducible. Its asymmetric $R=10$ estimate ($0.0489\pm0.0143$ vs. a predicted $0.0745$) is $1.8\sigma$ off.
   - (ii) **Claim 4(c) is mislabelled `[proved]`; it is at most `[sketch]`.** Barrier (2) is proved only for pairs satisfying dual-MAC constraints. Concluding strict suboptimality of LF on the *correlated* BC needs two further steps:
     - the LF MAC–BC duality of Belhadj Amor–Wigger (Allerton 2015, Theorem 1), whose proof there is a sketch (Appendix A) and whose Theorem 2 is achievability only;
     - an Ozarow-type converse for the dual MAC under their non-standard power constraint (9), which [GEM12] neither states nor proves.
   - (iii) The summary's "settling the linear-versus-nonlinear dichotomy" is overstated. Only all sufficiently small $P$ is covered, with a non-explicit threshold.
   - (iv) The clipping detour (Claims 2–3, $B\to\infty$) is unnecessary (Claim 2 here). This is harmless.

7. **[heuristic]** (Spot-check of [CDX].) On 300 random independent-noise instances I minimised power directly over the BASW region formula (grid in $r$, scanned boundary). The result matches [CDX]'s $G$ on its test-(1) arc points (175 instances, max relative deviation $5.3\times10^{-4}$, the grid resolution). It matches its middle-range $J$ elsewhere (125 instances, $3.2\times10^{-4}$). Also $J-G<D/4$ and $L\ge G$ held throughout. This supports [CDX] Claims 1–2. [GEM12]'s typo fix to [CDX] ("$x\le q$" should read "$Hx\le q$") is correct.

8. **[heuristic]** (How far this family goes.) Optimising in floating point over $(c_0,\rho,\zeta,\varepsilon,s_k)$ gives the following symmetric margins $W_{\rm lb}/E-\tfrac12$:

   | $R$ | 4 | 5 | 8 | 12 | 20 | 40 | 80 |
   |---|---|---|---|---|---|---|---|
   | margin | $0$ (optimum at $\varepsilon\to0$) | $6.1\times10^{-5}$ | $3.9\times10^{-4}$ | $7.1\times10^{-4}$ | $1.02\times10^{-3}$ | $1.30\times10^{-3}$ | $1.45\times10^{-3}$ |

   Freeing the four second-order gains (SK and phase-2 $\gamma$ coefficients) adds only 1% at $R=40$. I conjecture **[conjectural]** that this family saturates near $\kappa\approx0.5016$. Then $\kappa\in[0.5013,\,0.6667]$ remains wide open.

## Details

### Claim 1

Let $Q(u\mid y)=e^{uT(y)}/(2\cosh T(y))$ with $T=sF$. Gibbs' inequality gives $H(U\mid Y)\le\mathbb E[-\ln Q(U\mid Y)]=\ln2+\mathbb E\ln\cosh T-\mathbb E[UT]$. Hence $I(U;Y)\ge\mathbb E[UT]-\mathbb E\ln\cosh T$.

It remains to show $\ln\cosh y\le \tfrac{y^2}2-\tfrac{y^4}{12}+\tfrac{y^6}{45}$ for all real $y$. Let $\varphi$ be the difference RHS $-$ LHS. Then $\varphi$ is even and $\varphi(0)=0$, and
$$\varphi'(y)=\psi(y):=y-\tfrac{y^3}3+\tfrac{2y^5}{15}-\tanh y,\qquad \psi(0)=0,\qquad \psi'(y)=\tanh^2y-y^2+\tfrac23y^4 .$$
For $y\ge0$ we have $\tanh y\ge y-\tfrac{y^3}{3}$, since the difference vanishes at $0$ and has derivative $y^2-\tanh^2 y\ge0$.

- If $0\le y\le\sqrt3$, then $y-\tfrac{y^3}{3}\ge0$, so $\tanh^2y\ge y^2-\tfrac23y^4+\tfrac{y^6}9$.
- If $y>\sqrt3$, then $y^2-\tfrac23y^4<0$.

Either way $\psi'\ge0$ on $[0,\infty)$. So $\psi\ge0$, hence $\varphi\ge0$ on $[0,\infty)$, and by evenness everywhere. $\square$

**Choice of $F$.** I take $F_k$ to be the leading-order LLR of [GEM12] Claim 2:
$$F_1=a_1\sum_i f_iY_{1,i}=a_1(c_1S_{11}-\rho_1S_{10}Y_{1,n}),\qquad F_2=a_2(-c_0S_{20}+\rho_2S_{21}Y_{2,n}).$$
The true LLR is $\varepsilon F_k+O(\varepsilon^3)$, because the $\varepsilon^2$ term is even in $U_k$ and cancels. So the mismatch costs only $O(\varepsilon^6)$. This explains why Claim 5's coefficients match. Rigor does not need it: Claim 1 holds for every $F$ and $s$.

### Claim 2

Follow [GEM12]'s proof of (3) verbatim, with one change. The superletter energy $e(u_1,u_2)=\mathbb E[\sum_iX_i^2\mid U=(u_1,u_2)]$ is finite for each of the finitely many $u$, so the variance bound uses $\max_u e(u)^2$ in place of $(nM^2)^2$. The decoding step uses only the following:

- the information density is bounded above by $\ln(1/\min p_1)$;
- $\mathbb E|i_1|<\infty$;
- the weak law of large numbers.

None of these needs bounded inputs. Achievability with $B_k\le I_k$ follows because lower rates are achievable. Time-sharing with idle blocks covers all $P\le E/n$. The selected codebook is deterministic, which matches the deterministic-encoder model of the frozen sum-capacity statement.

### Claim 3: the exact computation (`cert.py`)

**Phases 0 and 1.** These are linear recursions. Phase 0 is linear in $(U_2,Z_2^{\rm ph0})$. Phase 1 is linear in $(U_1,\ V:=U_1U_2S_{10},\ Z_1^{\rm ph1})$. I propagate the coefficient vectors exactly.

**Reduction to 8 Gaussians.** Everything downstream depends on the phase-0/1 noise only through four quantities:

- $S_{20}=\alpha U_2+\langle p,Z_2\rangle$;
- $S_{10}=\beta U_2+\langle q,Z_2\rangle+W_1$, with $W_1=\sum Z_{1}^{\rm ph0}$;
- $S_{11}$ and $S_{21}-W_2$, which are two linear forms in $Z_1^{\rm ph1}$ plus $U_1$ and $V$ terms;
- $W_2=\sum Z_2^{\rm ph1}$.

A $2\times2$ exact LDL step writes each pair of correlated forms as $e_1$, $te_1+e_2$, with independent $e_i$ of rational variance. With $Z_{1,n},Z_{2,n}$ this gives 8 independent Gaussians with rational variances, plus the Rademachers $U_1,U_2$.

**Polynomial evaluation.** $X_n$, $Y_{k,n}=X_n+Z_{k,n}$ and $F_k$ are then sparse polynomials with `Fraction` coefficients. The moments are computed as follows:

- $\mathbb E[U_kF_k]$ and $\mathbb E F_k^2$ directly via $\mathbb E\xi^{2m}=(2m-1)!!\,v^m$;
- $\mathbb E F^4=\mathbb E[(F^2)^2]$ and $\mathbb E F^6=\mathbb E[(F^3)^2]$ by expanding in a product Hermite basis and using orthogonality. The odd powers of $\sqrt v$ pair up, so everything stays rational.

**Energy.** Phase energies are exact quadratic forms; note that $\mathbb E[U_1V]=\mathbb E[U_2S_{10}]=\beta$. $\mathbb E X_n^2$ uses the same Hermite routine.

**Decision.** The sign of $W_{\rm lb}-E/2$ is decided on an exact rational (about 31,000-bit numerator for R40sym). The float values printed are for display only.

### Claim 4

- **(a), (b).** Combine Claim 2 at every $P\le P_0$ with $B_k$ from Claim 3. This gives $C^{\rm FB}_{\rm sum}(P)\ln2\ge P\,W_{\rm lb}/E$ (here $\sigma_k=1$).
- **LF side.** Every nonzero LF pair has $(R_1+R_2)\ln 2<P/2$. This is [GEM12] (1), from $\ln(1+t)<t$ in the individual constraints. The LF region is compact, so $C_{\rm LF,sum}(P)\ln2<P/2$ strictly.
- **Slope.** $\kappa\ge W_{\rm lb}/E$ by the monotonicity of $C(P)/P$ ([GEM12] 4(b); `.../gaussian-bc-feedback-sum-capacity/2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md` Claim 2).
- **(c).** $R_k=B_k/(n\ln 2)$ at $P=E/n$.
- **(d).** Identical, with weights $\sigma_k^2$.
- **(e).** At $P_0$ the achievable sum exceeds `linearFbSumRate 1 1 P₀`, so `bcFbSumCapacity` is strictly larger.

## Verification

All code is in `attempts/gaussian-bc-feedback-capacity-region/code/claude-opus-5-5-moment-certificate/`. It is plain Python 3.14 with `fractions`. numpy and scipy are used only for the floating-point checks.

- **`run_certificates.py`** runs the exact certificates (Claim 3); output is in `run_certificates_output.txt`. Each certificate takes 14–36 s.
- **`mc_check.py`** is an independent Monte Carlo check of the exact engine. It simulates the scheme letter by letter in its *original* $2n$-noise form, with no reduction, for an asymmetric instance at large $\varepsilon=0.15$ ($2\times10^6$ samples). All 8 moments and the energy agree with the exact engine within $|z|\le1.35$ (`mc_check_output.txt`). This checks the LDL reduction, the recursion bookkeeping and the Hermite routine.
- **`xcheck.py`** produces Claim 5 (`xcheck_output.txt`).
- **`codex_check.py`** produces Claim 7 (`codex_check_output.txt`).
- **`optimize_params.py`** is the float optimiser behind Claim 8. Usage: `python3 optimize_params.py R s1sq s2sq {sym|gen|full} x0 maxiter`.
- I re-ran [GEM12]'s embedded script. Its exact $K$ values and $K(B)$ estimates reproduce.

**Not verified.**

- No Lean formalisation. The exact computation is trusted Python.
- An R=80 exact certificate was abandoned: rational blow-up together with CPU contention made it too slow.
- $C_{\rm LF,sum}(P_0)$ in Claim 4(b) is a grid value, used only for the ratio. The strict inequality uses the analytic barrier $P/(2\ln2)$.

## Dead ends

1. **Exact quadrature of $I(U_k;Y_k^n)$.** A positive fourth-order term needs $R\ge5$ symmetric, or $R\ge4$ asymmetric, so $n\ge9$ letters. The conditional output law is non-Gaussian in the last letter and mixes over $U_{3-k}$ and the other receiver's past. Certified quadrature in about 10 dimensions is out of reach. This was replaced by Claim 1.
2. **Bounding the Taylor remainder of [GEM12] Claim 2 explicitly.** This would need explicit constants for fifth derivatives of $L_1\ln L_1$ with exponential-moment dominating functions. The constants would be astronomically loose, giving an absurdly small $\varepsilon_0$, and the bookkeeping is error-prone. Abandoned in favour of Claim 1, which has no remainder at all.
3. **$R=4$ symmetric.** The optimiser drives $\varepsilon\to0$ with margin 0, consistent with $K(\infty)=0$ there ([GEM12] (7) with $\sigma_1=\sigma_2$). No finite-$\varepsilon$ gain appears.
4. **More second-order freedom.** Freeing the SK gains $k_0,k_1$ and the phase-2 product gains $m_1,m_2$ moves the $R=40$ margin from $1.300\times10^{-3}$ to $1.312\times10^{-3}$. The bottleneck is the first-order structure (three phases), not these coefficients.

## Novelty check

**Read.**

- The problem file.
- Both prior attempts here, in full.
- In `attempts/gaussian-bc-feedback-sum-capacity/`: the fourth-order heuristic `2026-12-12-claude-opus-5-5-fourth-order-low-snr.md` (continuous-time $K=1/12$, remainder unproved), the energy-accounting and enhanced-receiver attempts (slope bounds $\tfrac12\le\kappa\le\tfrac23$), and the Lean statement `GaussianBcFeedbackSumCapacity.lean`, for scope.

**Primary sources checked.**

- Belhadj Amor–Wigger, Allerton 2015 (author copy, perso.telecom-paristech.fr/wigger/amorwigger_allerton2015.pdf). I read the abstract, Section IV, Theorems 1–2 and (9)/(15). This is the basis of error (ii).
- I relied on the problem file and the sum-capacity file for the statement of the Belhadj Amor–Steinberg–Wigger 2015 LF region (Cor. 2).

**Web searches (2026-12-13).**

- "Gaussian broadcast channel feedback low SNR nonlinear scheme beats linear feedback capacity per unit energy";
- "broadcast channel feedback minimum energy per bit / capacity per unit cost Gaussian";
- "nonlinear feedback scheme Gaussian broadcast channel private messages exceeds linear-feedback capacity region 2024–2026".

**Hits.**

- Wu–Minero–Wigger, arXiv:1307.5549: LF is insufficient with a *common* message.
- Murin–Kaspi–Dabora–Gündüz, arXiv:1605.00204: energy–distortion for sources with feedback.
- Malayter et al., arXiv:2512.00608: learned nonlinear codes at fixed rate, finite blocklength.
- Gastpar–Lapidoth–Steinberg–Wigger, arXiv:1003.6082: high SNR.

None proves that nonlinear feedback beats LF for *private* messages on the Gaussian BC, or gives an explicit low-SNR slope above $\tfrac12$.

**What is new here** (to my knowledge, and beyond [GEM12], which already has the existence statement):

- the moment-lemma certificate method;
- an explicit, exactly certified scheme with $\kappa\ge0.501299$ and an explicit $P_0$;
- the asymmetric certificates;
- the independent check of (6).

The qualitative separation should be credited to [GEM12] and to the earlier sum-capacity heuristic.

**Paper-worthiness.** The combined result is that nonlinear feedback strictly beats every linear-feedback scheme on the two-user Gaussian BC with private messages at low SNR, with a certified slope gain. This is plausibly a Note-level contribution, and the strongest new fact about this problem since BASW 2015. The *size* of the gain is tiny (0.26% in slope), and the large-$P$ and middle-arc questions are untouched. Under the manuscript protocol it is gated on formalising Claim 1 and the moment computation, or on presenting Claim 3 as an exact-arithmetic numerical proof.

## References

- Prior attempts: `attempts/gaussian-bc-feedback-capacity-region/2026-12-12-codex-new-r1-e.md`, `attempts/gaussian-bc-feedback-capacity-region/2026-12-12-gemini.md`; `attempts/gaussian-bc-feedback-sum-capacity/2026-12-12-claude-opus-5-5-fourth-order-low-snr.md`, `.../2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md`, `.../2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md`.
- L. H. Ozarow, S. K. Leung-Yan-Cheong, "An achievable region and outer bound for the Gaussian broadcast channel with feedback," IEEE Trans. Inf. Theory 30(4), 1984.
- S. Belhadj Amor, Y. Steinberg, M. Wigger, "MIMO MAC–BC duality with linear-feedback coding schemes," IEEE Trans. Inf. Theory 61(11), 2015 (arXiv:1404.2584).
- S. Belhadj Amor, M. Wigger, "Linear-feedback MAC–BC duality for correlated BC-noises, and iterative coding," Allerton 2015.
- Y. Wu, P. Minero, M. Wigger, "Insufficiency of linear-feedback schemes in Gaussian broadcast channels with common message," IEEE Trans. Inf. Theory 60(8), 2014 (arXiv:1307.5549).
- M. Gastpar, A. Lapidoth, Y. Steinberg, M. Wigger, "Coding schemes and asymptotic capacity for the Gaussian broadcast and interference channels with feedback," IEEE Trans. Inf. Theory 60(1), 2014 (arXiv:1003.6082).
- Y. Murin, Y. Kaspi, R. Dabora, D. Gündüz, "Energy-distortion tradeoff for the Gaussian broadcast channel with feedback," Entropy 19(6):243, 2017 (arXiv:1605.00204).
- J. Malayter et al., "Deep broadcast feedback codes," arXiv:2512.00608, 2025.

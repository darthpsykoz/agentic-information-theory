---
problem: dirty-mac-independent-states
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-13-claude-opus-5-5-noisy-binary-capacity.md` (the "target").

- **The main theorem (target Claim 4) is correct.** It gives the capacity of the noisy binary
  doubly dirty MAC, $R_1+R_2\le k^*_\varepsilon(\min(q_1,q_2))$. The converse, the achievability
  and Claims 1–3 and 5–8 all check out.
- **Its novelty is overstated.** Philosof–Zamir's own second converse route carries over to noise
  almost word for word, and gives exactly $k^*_\varepsilon$. That route is their eq. (5) together
  with Appendix I, which evaluates the Somekh-Baruch–Shamai–Verdú common-message capacity. The
  per-letter step must be replaced by the target's Claim 2, which is the standard binary
  dirty-paper computation. The result appears unpublished, but it is a routine corollary.
- **Target Claim 9 is refuted.** That claim was marked conjectural: over $\mathbb F_3$, full folds
  are per-letter optimal for every noise law. I give an exact-rational certificate (60-digit
  logarithms) with excess $0.00217$ bit.
- **Target Claim 10 needs one repair.** Its feasibility inequality was checked only on a grid.
  I give a one-line analytic proof.

## Approach

1. I read `AGENTS.md`, the template, the problem file, and all three attempts in this directory.
2. I fetched the primary sources and recorded the versions read (see References), then checked
   every step of Claims 1–8 by hand.
3. I wrote an independent script, `code/referee_noisy_binary_check.py`. It does not import the
   target's code and runs in about 90 s. It covers:
   - brute-force and adversarial search for Claims 2–3;
   - exact evaluation of the Padakandla–Pradhan rate;
   - 60-digit `Decimal` re-certification of Claims 6 and 8;
   - a new probe of Claim 9 with a different optimizer and a broader family of noise laws;
   - the Claim 10 adversary point.
4. I also re-ran the target's script, which passes, and Gemini's script taken verbatim from its
   Markdown, which fails, as the target reports.

## Claims

1. **[proved]** *(Verdicts on target Claims 1–4, 7.)* These claims are correct as stated, under
   the target's model: expected Hamming cost, $q_k\le\tfrac12$, and deterministic or stochastic
   encoders. Details are in D1–D4 and D7.
2. **[proved]** *(Novelty correction to target Claims 4–5.)* The converse of target Claim 4 also
   follows from Philosof–Zamir's own reduction (arXiv:0803.1120v3, eq. (5) and Appendix I,
   eqs. (30)–(36)). Insert $Z$ and replace their steps (35)–(40) by target Claim 2. The result
   is $R_{\rm com}\le k^*_\varepsilon(q_1)$ for the noisy one-dirty-user MAC. Target Claim 5
   ("strictly tighter than PZ's converse") is true only against the direct chain (10)–(15). It
   is not true against PZ's overall argument.
3. **[proved, exact rationals + 60-digit Decimal logarithms]** *(Target Claim 9 is false.)* Take
   $\mathbb F_3$ with Hamming cost and noise $Z=(\tfrac1{200},0,\tfrac{199}{200})$. Use the map
   $g=(0,1,0)$, so that $X=g(S_0)-S_0$ is nonzero only at $S_0=2$, and the law
   $\sigma=(0.8565,0.1298,0.0137)$. The cost is $c=0.0137$, and
   $$H(\sigma)-H(g(S_0)+Z)=0.0839094\ldots>0.0817437\ldots=K(c).$$
   Hence $\hat F(c)\ge F(c)>K(c)$, with an excess of $0.002166$ bit. By continuity the excess
   persists for nearby noise laws with full support.
4. **[proved]** *(Repair of target Claim 10.)* Let $f(t)=(3t-1)+2pt(1-t)(1-2t)$. Then
   $f(1/(p+2))=(p^3-p^2+4)/(p+2)^3>0$ for all $p>0$. Together with $f(0)<0$ and uniqueness of
   the root $t_*\in(0,\tfrac13)$ (Gemini Claim 2(c)), this gives $t_*(p+2)<1$ for $p\ge1$. For
   $p<1$ it holds trivially, since $t_*<\tfrac13<\tfrac1{p+2}$. The three-vector Bessel
   feasibility is therefore proved for all $p>0$, not only on the tested grid.
5. **[heuristic]** *(Numerical confirmation, not a proof.)* At the Claim 10 adversary point
   $E_k=-t_*p$, every single-point perturbation bound with its score term kept is at least
   $U(p)$, up to $6\times10^{-10}$. I checked 80 values of $p\in[0.01,200]$ with a local
   optimizer and 6 restarts each.
6. **[proved]** *(Audit items.)*
   - Target Claim 11(a), (b), (d) and (e) are confirmed.
   - The 11(e) check applies to the arXiv v1 of Philosof–Zamir–Erez–Khisti only. Its slope is
     $0.33465$, its $\mathrm{SNR}^*$ is $1.65554$, and the low-SNR gap is $3.34$ dB.
   - Target Claim 11(c) was not independently assessed.

**Per-claim verdicts on the target.**

| Target claim | Verdict |
|---|---|
| 1 (closed form of $k^*$, tangent point $q_c=1-2^{-h(\varepsilon)}$) | CONFIRMED |
| 2 (per-letter folding lemma) | CONFIRMED |
| 3 (multi-letter Csiszár-sum bound) | CONFIRMED |
| 4 (noisy binary DD-MAC capacity) | CONFIRMED; novelty overstated (Claim 2 above) |
| 5 (strictly tighter than PZ's converse) | CONFIRMED-WITH-REPAIRS: true only against chain (10)–(15) |
| 6 (loss of single-letter characterization, certified gaps) | CONFIRMED (relies on PZ Thm 2, not re-verified) |
| 7 (finite-abelian folding formula and DMAC bound) | CONFIRMED; 7(a) possibly known (Cohen–Zamir not accessible) |
| 8 ($\mathbb F_5$ partial-fold excess) | CONFIRMED (exact excess $0.01151$ bit) |
| 9 ($\mathbb F_3$: $\hat F=K$) | REFUTED (Claim 3 above) |
| 10 (Gaussian dead end) | CONFIRMED-WITH-REPAIRS (Claim 4 above) |
| 11 (audits) | CONFIRMED except 11(c), not assessed |

## Details

**D1 (target Claim 1).**
- The tangency condition is $h(q)-qh'(q)=-\log(1-q)=h(\varepsilon)$, and the target derives it
  correctly.
- $q_c>\varepsilon$ holds because $h(\varepsilon)+\log(1-\varepsilon)=\varepsilon\log\frac{1-\varepsilon}{\varepsilon}>0$.
- $q_c<\tfrac12$ holds because $h(\varepsilon)<1$.
- The reflection $\bar k$ is concave because $k^{*\prime}(\tfrac12^-)=h'(\tfrac12)=0$.
- R1 compares a numerical upper concave envelope on a 20001-point grid with the closed form for
  8 values of $\varepsilon$. The maximum deviation is $2\times10^{-9}$, which is grid error.
- This is the known binary dirty-paper capacity of Pradhan–Chou–Ramchandran and
  Barron–Chen–Wornell. I could not open the full text of either; the target's derivation is
  self-contained.

**D2 (target Claim 2).**
- The mixture of the four deterministic maps, with $\Theta\perp S$ and $Z\perp(S,\Theta)$, is
  valid.
- The case analysis is correct:
  - constant map: the term is $h(\sigma)-h(\sigma\star\varepsilon)\le0$;
  - identity: the term is $h(\sigma)-h(\varepsilon)$ with $w=\sigma$;
  - complement: the term is $h(\sigma)-h(\varepsilon)$ with $w=1-\sigma$.
- Jensen on the concave $\bar k$ then finishes the proof.
- R2a samples 200,000 random joint laws and values of $\varepsilon$. The maximum excess is
  $-7.7\times10^{-7}$.
- This is exactly the noisy version of PZ Appendix I steps (34)–(40).

**D3 (target Claim 3).**
- The Csiszár-sum step is correct:
  $\sum_i I(S_{i+1}^n;T_i|T^{i-1})=\sum_i I(T^{i-1};S_i|S_{i+1}^n)=\sum_i I(U_i;S_i)$. The last
  equality uses $S_i\perp S_{i+1}^n$. This gives
  $n-H(T^n)=\sum_i[H(S_i|U_i)-H(T_i|U_i)]$ exactly.
- $Z_i$ is independent of $(S_i,X_i,U_i)$ because $X^n$ is a function of $S^n$ and private
  randomness independent of $Z^n$, and $U_i$ contains only $Z^{i-1}$. Claim 2 therefore applies
  conditionally on $U_i=u$.
- Randomized encoders are covered. For a numerical search, deterministic maps suffice:
  $n-H(T^n)$ is convex in $p_{X^n|S^n}$, $-n\bar k(\text{cost})$ is convex, and cost is linear,
  so the excess is maximized at extreme points.
- R2b searches deterministic maps $\{0,1\}^n\to\{0,1\}^n$: all of them for $n=2$, and by
  hill-climbing from random and "partial-identity" starts for $n=3,4$, at 4 values of
  $\varepsilon$. The maximum excess is $4\times10^{-16}$; the bound is tight.

**D4 (target Claim 4).**

*Converse.*
- The chain $I(M_1M_2;Y^n)\le n-H(Y^n|M_1,M_2,S_2^n)=n-H(T_1^n|M_1)$ is valid.
- It also holds with stochastic encoders: additionally condition on $X_2^n$, since conditioning
  reduces entropy, and $(M_1,S_1^n,Z^n,\text{enc-1 randomness})\perp(M_2,S_2^n,\text{enc-2 randomness})$.
- Per message, Claim 3 applies; Jensen and monotonicity of $\bar k$ on $[0,\tfrac12]$ then give
  the bound. The cost averages over messages and states, matching the model.
- $\min(q_1,q_2)$ enters only by symmetry, so no joint condition is hidden there.
- The common-message extension is correct: given $(W,S_2^n)$, $X_2^n$ is known and $T_1^n$ is
  still independent of $S_2^n$.

*Achievability.*
- Padakandla–Pradhan arXiv:1301.5655v4, Def. 10 and Thm 4, give
  $R_1+R_2\le\min_j H(V_j|S_j)-H(V_1\oplus V_2|Y)$, with no individual-rate constraint.
- The test channel $V_j=S_j\oplus X_j$, $X_j\sim\mathrm{Bern}(q')\perp S_j$, satisfies Def. 9:
  $X_j$ is a deterministic function of $(S_j,V_j)$, the cost is $E[X_j]=q'$, and the cost is
  averaged over messages and states (Def. 7–8), matching the model.
- R3 evaluates the rate exactly as $h(q')-h(\varepsilon)$, with deviation $4\times10^{-16}$.
- PP's $\beta_f(\tau)$ is convexified only at fixed $\tau$. The linear part of $k^*$ therefore
  needs time-sharing across costs with silent slots, which the target supplies. It is standard
  and correct.

*Caveats.*
- Under PZ's per-codeword constraint $\frac1n w_H(x)\le q$, achievability is only sketched in
  the target. The claim is stated for expected cost, so this is not a gap.
- The region is claimed only for $q_k\le\tfrac12$.

**D5 (target Claim 5 and novelty).**
- The inequality $k^*_\varepsilon(q)<h(q\star\varepsilon)-h(\varepsilon)$ is correct. R4 gives a
  grid minimum of the difference of $7\times10^{-7}>0$, near the edges.
- The same comparator comes from the discrete analogue of the Gaussian chain in
  Philosof–Zamir–Erez–Khisti (Thm 1, (10)–(15)).
- However, PZ also derive the binary converse a second way (their (5)): sum rate $\le$
  common-message capacity of the one-dirty-user MAC, formula (30) from Somekh-Baruch–Shamai–Verdú.
  With noise:
  $$R_{\rm com}\le H(S_1|T)-H(X_1\oplus S_1\oplus Z|T),\qquad T=(U_1,X_2).$$
  The noise $Z$ is independent of $(S_1,X_1,T)$, so target Claim 2 gives
  $\le E\,\bar k(q_{1|T})\le k^*_\varepsilon(q_1)$.
- This route needs the reduction "reveal $S_2^n$ to the decoder, which leaves shared randomness
  between encoder 2 and the decoder". That reduction is routine for average error and expected
  cost.
- So the tight noisy converse follows from PZ's own framework with a one-line change. The
  target's statement that "the only noisy converse I could derive from the literature is PZ's
  chain" is inaccurate. Its multi-letter Csiszár-sum proof avoids the SSV formula and the
  derandomization step, which is a minor technical convenience.

**D6 (target Claim 6).**
- Data processing is correct: for $Y=Y_0\oplus Z$ with $Z$ independent, every term of Jafar's
  pentagon shrinks, so the noisy single-letter region is contained in the noiseless one at equal
  cost $q$.
- PZ Theorem 2, from arXiv v3 Sec. III with its converse in Appendix II, is for equal costs only.
  The target uses equal costs. I did not re-verify PZ's Appendix II.
- R5 confirms the threshold and the exact gaps at the two certificate points:

| Quantity | Value |
|---|---|
| $q^*$ | $1-1/\sqrt2=0.292893$ |
| $C^*=2\log_2(1+\sqrt2)$ | $2.543107$ |
| $\varepsilon_0$ | $0.037018$ |
| Gap at $(\tfrac1{100},\tfrac1{10})$ | $0.133892$ bit (target certifies $\ge0.1297$) |
| Gap at $(\tfrac1{50},\tfrac3{20})$ | $0.086934$ bit (target certifies $\ge0.0809$) |

- $\varepsilon_0$ is only the threshold for this crude comparison against the noiseless
  single-letter bound. It is not a threshold for the true loss.

**D7 (target Claim 7).**
- (a) Converse: the per-letter decomposition into deterministic maps $f_\theta$, with
  $g=\mathrm{id}+f_\theta$ and cost $E\kappa(g(S)-S)$, is correct.
- (a) Achievability: with $U=C$ uniform, $S=C+S_0$ and $X=g(S_0)-S_0$, the output $Y$ is
  uniform and $I(U;Y)-I(U;S)=H(\sigma)-H(g(S_0)+Z)$. This is correct.
- (b) is the same as the converse of Claim 4.
- (c) The tangent identity $\phi-w\phi'=-\log(1-w)$ is correct; this implicitly needs
  $w_c\le(p-1)/p$, which holds unless $Z$ is uniform. The PP test channel is valid over $\mathbb F_p$.
- (a) may overlap Cohen–Zamir (IEEE T-IT 54(4), 2008); I could not access it either.

**D8 (target Claim 8).**
- R6 recomputes with exact rationals and 60-digit logarithms: cost $=324/625$,
  $H(Z)=1.7854753$, $w_c=0.7099196$, value $=0.3789510$, and $K(c)=0.3674404$ exactly
  (the target's upper bound was $0.368964$). The excess is $0.011511$ bit.
- A float Lagrangian estimate, local optimizer over all 3005 non-bijective maps and two
  multipliers, gives $\hat F(c)\lesssim0.37896$. The certified point is essentially optimal.
- The target is candid that this compares two bounds and says nothing about the $\mathbb F_5$
  DMAC capacity.

**D9 (target Claim 9 refuted).**
- The target's evidence (V5) sampled only Dirichlet(0.7) noise laws plus four hand-picked laws.
- My probe R7 added Dirichlet(0.3–3) laws and near-degenerate two-point laws, using Powell's
  method with restarts. Positive excess appears for noise concentrated near a single shift with
  a small second mass. Examples (excess, maximized over $\sigma$):

| $\delta$ in $Z=(\delta,0,1-\delta)$ | Best excess (bit) |
|---|---|
| 0.005 | +0.00217 |
| 0.010 | +0.00172 |
| 0.0112 | +0.00149 |
| 0.02 | −0.00095 |
| 0.05 | −0.0128 |

  The best map is $g=(0,1,0)$ or its translate $(1,1,2)$.
- R7b certifies the $\delta=1/200$ point with exact rational probabilities; Claim 3 above gives
  the numbers. The envelope $K(c)=c\,\phi'(w_c)$ is exact because $c<w_c$.
- Consequence: the full-fold versus partial-fold dichotomy separates $\mathbb F_2$ from every
  field tested, $\mathbb F_3$ included. The ternary noisy DMAC is **not** settled by the binary
  argument.

**D10 (target Claim 10).**
- The Bessel condition $j^2+2E^2/p\le j$ at $j=t_*p$ and $E=-t_*p$ reduces to $t_*(p+2)\le1$.
  Claim 4 above proves it.
- The positivity condition of Gemini Claim 1, $1+D>0$, holds at the adversary for every $u$:
  its minimum over $u$ is $1-2pt_*^2>0$, which Gemini's own script asserts.
- R8 gives the numerical dual check (Claim 5 above).
- Gemini's Fisher bound 4(a) is stated only for $p<1$, where $t_*<\tfrac13<4/(1+p)^2$.

## Verification

- `code/referee_noisy_binary_check.py`, run as `python3 -I`, takes about 90 s. Its output
  (2026-12-13):

  ```
  R1: max |numerical u.c.e. - closed form k*| over 8 eps = 2.10e-09
  R2a: per-letter lemma, 2e5 random (law, eps): max excess = -7.74e-07
  R2b: multi-letter folding bound, n=2 exhaustive, n=3,4 hill-climb: max excess = 4.44e-16 at n,eps=(3, 0.02)
  R3: PP rate H(V|S)-H(V1+V2|Y) - [h(q)-h(eps)]: max dev = 4.44e-16
  R4: min over grid of [h(q*eps)-h(eps)] - k* = 7.124e-07 (>0 expected)
  R5: q*=0.292893, C*=2.543107, eps_0=0.037018, argmax q=1/(1+2^C*)=0.146447
  R5: eps=1/100, q=1/10: k* = 0.38820246, B = 0.25431066, gap = 0.133892 bit
  R5: eps=1/50, q=3/20: k* = 0.46839976, B = 0.38146599, gap = 0.086934 bit
  R6: F_5 cost=324/625 (0.5184), H(Z)=1.78547530, w_c=0.70991960, value=0.37895096, K(c)=0.36744044, excess=0.011511 bit
  R6: Lagrangian (float, local optimizer) estimate F^(0.5184) <= ~0.37896 (attempt: ~0.3790)
  R7: F_3 partial-fold probe (108 noise laws, all 18 partial maps): max excess = 1.4896e-03 at ([0.0112, 0.0, 0.9888], [0, 1, 0])
  R8: max t*(p+2)-1 over p in [0.01,200] = -0.1659 (<0 expected); min over p of [min_u single-point bound - U(p)] = -5.57e-10 (>= -1e-9 expected)
  R7b: F_3 certificate: cost=137/10000, H(Z)=0.0454146923, w_c=0.0309887584, H(sigma)-H(g(S0)+Z)=0.0839094286 > K(c)=0.0817437426; excess=0.002166 bit  => Claim 9 is FALSE
  ```

- **Rigour.** R5, R6 and R7b use exact `Fraction` probabilities and `Decimal` natural logarithms
  at 60 digits. That rounding is about $10^{-58}$, far below margins of at least $2\times10^{-3}$
  bit. They are not interval-arithmetic proofs in the strict sense, but the margin is larger by
  more than 50 orders of magnitude. All other sections are floating-point evidence.
- **Target script.** `code/claude_opus_noisy_binary_dmac.py` re-run: `ALL CHECKS PASSED` in 1.1 s.
- **Gemini script.** Extracted verbatim from lines 231–321 of `2026-12-12-gemini.md`, it fails
  with `AssertionError` at its section-5 check (extracted line 90). This confirms target
  Claim 11(b).
- **Gaussian gap peaks**, recomputed independently on 4000 points in $[0.01,10]$:
  - single-user: $0.16732$ bit at $1.1566$;
  - codex: $0.07802$ bit at $1.1117$;
  - Gemini: $0.07198$ bit at $1.0792$;
  - lattice $\mathrm{SNR}^*=1.65554$, slope $0.33465$.

  These confirm target Claim 11(a) and (e).
- No Lean statement exists (`lean_status: pending`). Nothing was formalized.

## Dead ends

1. **Making the converse of Claim 4 genuinely new.** I looked for a reading in which the noisy
   converse is not reachable from PZ's framework. It is reachable (D5). The only genuine gain of
   the target's Csiszár-sum route is that it is self-contained: no SSV formula and no
   derandomization of $S_2^n$.
2. **Accessing Cohen–Zamir (2008) and Barron–Chen–Wornell (2003) full texts.** The fetches
   returned only a WAF challenge or an HTML stub. Whether target Claim 7(a) appears in Cohen–Zamir
   remains unchecked.
3. **The IEEE journal version of PZ (T-IT 55(6), 2009).** It was not accessible; a scispace
   mirror returned an empty page. arXiv v3 is the latest arXiv version and was read instead.

## Novelty check and paper-worthiness

**Where I looked:**
- PZ arXiv:0803.1120v3: Secs. I–III, Appendix I. They set $Z=0$ and say the general additive
  channel of their Fig. 1 is not solved.
- PZEK arXiv:0904.1892v1: abstract, Thm 1 and proof, Sec. V-B. No binary noisy case.
- PP arXiv:1301.5655v4: Defs. 4, 6–10, Thm 4, Remark 2, examples. Noiseless BDD-MAC only.
- Kotagiri–Laneman arXiv cs/0607102: binary *noiseless* one-informed-encoder only.
- Padakandla arXiv:2203.01308: Ex. 1 is the noiseless binary DD-MAC.
- Web searches: "binary doubly dirty multiple access channel noise Bernoulli capacity",
  "doubly dirty MAC binary BSC noisy structured codes", "dirty multiple access channel binary
  h(q) h(p) noise", and Cohen–Zamir entropy amplification.

No source states the noisy binary DD-MAC capacity. I found no "Wang 2012" or Rini–Shamai paper
on this question, and cite none.

**Verdict.** As far as I can find, the result is unpublished, but it is folklore-level:
- the converse is PZ's eq. (5) and Appendix I route with the binary dirty-paper lemma inserted;
- the achievability is PP Thm 4 with the obvious test channel.

**IEEE T-IT axes for a manuscript built on target Claims 4–8:**

| Axis | Score | Reason |
|---|---|---|
| Correctness | 5/5 | Claims 1–8; Claim 9 dropped |
| Novelty | 2/5 | Routine extension of PZ via a known lemma |
| Significance | 2/5 | Does not touch the Gaussian $C_\infty$; the $\mathbb F_p$ comparisons are between two bounds, not capacities |
| Exposition | 3/5 | |

**Recommendation.** Do not write a standalone paper. At most it is a remark inside a larger
work. That could change if the open $\mathbb F_3$/$\mathbb F_5$ DMAC question were resolved:
sum capacity strictly below the single-user bound $\hat F$, now known for $\mathbb F_3$ as well.

**Strongest case for rejection.** The headline theorem is two known ingredients glued
together:
- PZ's one-dirty-user reduction with the binary DPC capacity calculation for the converse;
- PP's coset codes for achievability.

The "loss of single-letter characterization" part only reuses PZ Theorem 2 through data
processing.

## What remains open

- $C_\infty(P,N)$ is untouched by the target and by this report.
- For $\mathbb F_3$ and $\mathbb F_5$ with the noise laws above, it is open whether the DMAC sum
  capacity is below $\hat F$, and whether partial-fold coset schemes beat $K$.
- The catalog's binary bullet (problem file, "What is known") should say that PZ treat $Z=0$.
  This is a statement-text fix, not made here.

## References

- Target: `attempts/dirty-mac-independent-states/2026-12-13-claude-opus-5-5-noisy-binary-capacity.md`,
  with `code/claude_opus_noisy_binary_dmac.py` and `code/claude_opus_partial_fold_probe.py`.
- Prior attempts: `2026-12-12-codex-new-r1-b.md` and `2026-12-12-gemini.md` (Gemini's script
  was re-run).
- T. Philosof, R. Zamir, "On the loss of single-letter characterization: the dirty multiple
  access channel," IEEE Trans. Inf. Theory 55(6):2442–2454, 2009. **Version read:**
  arXiv:0803.1120v3 (27 Mar 2008), titled "The rate loss of single-letter characterization:
  the 'dirty' multiple access channel". The journal version was not accessed.
- T. Philosof, R. Zamir, U. Erez, A. J. Khisti, "Lattice strategies for the dirty multiple
  access channel," IEEE Trans. Inf. Theory 57(8):5006–5035, 2011. **Version read:**
  arXiv:0904.1892v1, the only arXiv version.
- A. Padakandla, S. S. Pradhan, "Achievable rate region based on coset codes for multiple
  access channel with states." **Version read:** arXiv:1301.5655v4 (18 May 2013). The published
  version was not checked.
- S. P. Kotagiri, J. N. Laneman, "Multiaccess channels with state known to some encoders and
  independent messages." **Version read:** arXiv:cs/0607102, the version served on 2026-12-13.
- A. Padakandla, "Communicating over a classical-quantum MAC with state information distributed
  at senders." **Version read:** arXiv:2203.01308, the version served on 2026-12-13.
- A. Somekh-Baruch, S. Shamai, S. Verdú, "Cooperative multiple-access encoding with states
  available at one transmitter," IEEE Trans. Inf. Theory 54(10), 2008. Not read; its
  common-message formula is used only as quoted in PZ Appendix I, eq. (30).
- A. Cohen, R. Zamir, "Entropy amplification property and the loss for writing on dirty paper,"
  IEEE Trans. Inf. Theory 54(4):1477–1487, 2008. Not accessible; bibliographic record only.
- R. Barron, B. Chen, G. W. Wornell, "The duality between information embedding and source
  coding with side information and some applications," IEEE Trans. Inf. Theory 49(5), 2003.
  Not accessible; cited as PP's reference [26].
- I. Csiszár, J. Körner, *Information Theory*, for the Csiszár sum identity.

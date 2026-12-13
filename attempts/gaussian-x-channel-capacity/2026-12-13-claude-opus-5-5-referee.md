---
problem: gaussian-x-channel-capacity
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is an adversarial referee report on `2026-12-12-claude-opus-5-5-hk-tdma-certificate.md`
(commit b766f105). It also carries one small new result.

- **Main result stands.** Claims 1–2 are confirmed. At $(\alpha,P)=(1/2,10)$, Gaussian
  superposition Han–Kobayashi (HK) with coded time-sharing and power control has largest sum rate
  exactly $\tfrac12\log_2 21$, which is the TDMA value. I re-certified the inequality independently
  in Arb ball arithmetic, using a different exclusion geometry.
- **One stated slack is wrong.** The claimed "slack $\ge 0.0113$ nats away from TDMA" is false: the
  true value is $0.00933$ nats, at $(23,0)$.
- **Claim 3 can be proved.** I prove it for the stated layered X-channel family, using the same
  certificate with a different dual vertex.
- **Claim 4 is partly refuted.** Arb-certified schemes show that Gaussian HK-TS strictly beats
  TDMA at $(\alpha,P)=(1/2,30)$ and at $(0.9,10)$. The attempt says it equals TDMA at both points.
  So the upper end of the TDMA-optimal band at $\alpha=1/2$ lies in $(25,30)$, not $(30,33)$.
- **Claims 5–6 are confirmed**, with scope repairs.
- **Prior art.** Mehanna–Marcos–Jindal (2010) is closely related and is not cited.
- **Paper-worthiness:** none.

## Approach

1. I read AGENTS.md, the template, the problem file, both earlier attempts in this directory and
   every script in `code/`.
2. I re-derived Claim 1 and the genie bound used in Claim 5 by hand.
3. I wrote independent certificates and numerics. Every script is in `code/` with the prefix
   `referee_`.
4. I fetched the primary sources needed to judge novelty.

## Claims

1. **[proved]** *Verdict on attempt Claim 1 (TDMA certificate): CONFIRMED.* The non-unique-decoding
   HK constraints $a_1+c_2\le I(X_1,U_2;Y_1|U_1,Q)$ and $a_2+c_1\le I(X_2,U_1;Y_2|U_2,Q)$ belong to
   the pre-Fourier–Motzkin system of El Gamal–Kim Thm 6.4: four error events per receiver under
   superposition coding.
   - The Gaussian evaluation, the closed-form maximisation over common powers and the
     tangent-price step are all correct.
   - TDMA lies in the family.
   - The family is general within Gaussian superposition HK. If a receiver treats the other user's
     common layer as noise, that is the same as merging the layer into the private layer, and the
     merged region contains the original. So nothing is lost by fixing non-unique decoding.
2. **[proved]** *Verdict on attempt Claim 2 (computer-assisted certificate at $(1/2,10)$):
   CONFIRMED-WITH-REPAIRS.*
   - **The inequality holds.** $\sup_{x,y\ge0}G^*\le T^*=\ln21-20/21$. I re-certified it with
     `code/referee_hk_tdma_arb.py` (Arb, 200-bit precision, exact rational box corners). That run
     differs from the attempt's in three ways:
     - the exclusion boxes are different: $[17,30]\times[0,3/2]$ and its mirror;
     - the derivative bound is re-checked: $\partial_yG^*\le-0.02507$ on that box;
     - the tail bound is re-checked: $1.66397<T^*$.
   - **Result:** 1572 boxes are certified, with minimum certified box slack $4.726\cdot10^{-6}$. I
     also reran the attempt's Decimal script and got the same 4050 boxes and minimum.
   - **Repair.** The attempt says the slack "away from the two TDMA points is at least 0.0113 nats,
     attained near $(0,17)$", and its Verification reports a grid maximum of $-0.01129$ outside the
     exclusion boxes. Both are wrong.
     - On the complement of $E_1\cup E_2$ the smallest pointwise slack is
       $T^*-(\ln24-23/21)=0.0093258$ nats ($0.00673$ bits). It occurs at the box edge $(23,0)$
       and its mirror (Arb value in the script output).
     - The value $0.0112935$ is the slack at the other edge, $(17,0)$.
     - In any case, "slack away from TDMA" depends on how the excluded neighbourhood is chosen,
       because the slack tends continuously to 0 at the TDMA points.
     - A dense map confirms that $G^*$ has no interior local maximum. Its only maximisers are
       $(20,0)$ and $(0,20)$.
   - **Correction to the attempt's description of its own script.** `hk_tdma_certificate.py` does
     not add a separate margin to its rational operations. They are rounded at 40 digits, which is
     covered by the $10^{-30}$ margins given the $4.7\cdot10^{-6}$ slack. This is sound but
     informal; the Arb run removes the issue.
3. **[proved]** *Verdict on attempt Claim 3 (layered X-channel schemes top out at TDMA):
   CONFIRMED, and upgraded from [heuristic] to [proved] for exactly the family in
   `x_layered_colgen.py`.*
   - **Family.** Each transmitter has independent Gaussian layers: private $V_i$, common $U_i$
     and cross $K_i$. Receiver 1 decodes $\{V_1,U_1,K_2\}$ uniquely and $\{U_2,K_1\}$
     non-uniquely, and treats $V_2$ as noise; receiver 2 is symmetric. The family allows coded
     time-sharing and power control.
   - **Dual vertex.** Use the constraints with error sets $S_1=\{V_1,U_2,K_2\}$ at receiver 1 and
     $S_2=\{V_2,U_1,K_1\}$ at receiver 2. Each set meets its receiver's intended set, and together
     they cover each of the six layer rates exactly once.
   - **Bound.** In nats, per phase,
     $$2\ln2\cdot R_\Sigma\le\ln\frac{1+x+ay+a(w+k_2)}{1+ay}+\ln\frac{1+y+ax+a(u+k_1)}{1+ax}.$$
     This is the HK expression of Claim 1 with common power $w$ replaced by $w+k_2$ and $u$ by
     $u+k_1$. The power price is $\lambda(x+u+k_1+y+w+k_2)$, so maximising over $u+k_1$ and
     $w+k_2$ again gives at most $G^*(x,y)$. Claim 2 then gives $R_\Sigma\le C(2P)$ at
     $(1/2,10)$. $\square$
   - **Numerical checks** (`code/referee_xlayer_check.py`):
     - the phase inequality over $2\cdot10^5$ random phases: largest violation $8.9\cdot10^{-16}$,
       which is floating-point rounding;
     - 3000 random multi-phase schemes through the attempt's exact LP: largest value of
       $R_\Sigma-C(20)$ is $-0.046$.
   - **Scope caveat.** The family has no option to treat $U_j$ or $K_i$ as noise at receiver $i$. It
     also has no superposition between layers. Other Gaussian layered X schemes are not covered.
4. **[proved]** *Verdict on attempt Claim 4 (numerical map): REFUTED in two items; the rest
   CONFIRMED-WITH-REPAIRS.* `code/referee_hk_beats_tdma_arb.py` exhibits explicit Gaussian
   superposition HK-TS schemes. Each uses rational powers and probabilities. All 8 HK constraints
   and both average-power constraints are verified in Arb. Certified sum-rate excess over
   $C(2P)$, in bits:

   | $(\alpha,P)$ | attempt says | certified HK-TS sum | TDMA | excess $\ge$ |
   |---|---|---|---|---|
   | $(0.9,10)$ | **= TDMA** | 2.1965185 | 2.1961587 | $3.59\cdot10^{-4}$ |
   | $(0.5,30)$ | **= TDMA** | 2.9654595 | 2.9653687 | $9.08\cdot10^{-5}$ |
   | $(0.5,4)$ | $>$ TDMA (1.59009) | 1.5902025 | 1.5849625 | $5.24\cdot10^{-3}$ |
   | $(0.5,33)$ | $>$ TDMA (3.03408) | 3.0353905 | 3.0330446 | $2.35\cdot10^{-3}$ |
   | $(0.5,35)$ | $>$ TDMA (3.08029) | 3.0805496 | 3.0748736 | $5.68\cdot10^{-3}$ |

   **What this changes in the attempt:**
   - At $\alpha=1/2$, the upper end of the band where Gaussian HK-TS equals TDMA lies in
     $(25,30)$, not $(30,33)$. The point $P=25$ is equal to TDMA only on a grid LP, to
     $3\cdot10^{-13}$, and is not certified.
   - The bullet "HK-TS equal to TDMA at $(0.9,10)$, well outside the certificate band" is false. So
     is the conclusion drawn from it, that the single-vertex band is "far from" the true region.
   - The column generation evidently missed small improving columns at these two points.
     This matters for any use of that code as evidence; Claim 3 no longer depends on it, by the
     proof in Claim 3 above.
   - The schemes at $(0.9,10)$ and $(0.5,30)$ use 4–5 phases mixing near-TDMA phases with
     "common-heavy" phases. For example, at $(0.9,10)$: probability 0.4469 on
     $(x,u,y,w)=(0,3,17,0)$, 0.0531 on $(0,7.5,5,7.5)$, and the mirrors of both.

   **What stands:**
   - The certificate band at $\alpha=1/2$ is $[4.5911,17.3802]$, which I reproduced by
     bisection.
   - The other certificate bands are only grid-resolution statements. Numerically they are
     $[75.24,156.32]$ at $\alpha=0.3$ (stated $[79,135]$) and $P\lesssim0.476$ at $\alpha=0.9$
     (stated $\lesssim0.43$).
5. **[proved]** *Verdict on attempt Claim 5 (genie family saturated at 2.53691): CONFIRMED.*
   - **The bound is valid.** I re-derived the correlated-genie bound
     $Q_i\le G_i-d_i(s_i)+d_j(v_j)$ in full, including the conditional-EPI monotonicity
     $d(v)\le d(u)$ for $u\le v$. That monotonicity is all that is needed for the symmetric
     $s\le v$ case, so the bound $C_\Sigma\le 2G(s,c)$ with $c\le\sqrt{s(1-s)}$ is valid; see
     Details.
   - **Numerics** (`code/referee_numerics.py` part (d)):
     - the attempt's closed-form identity for $G_i$ agrees to $10^{-15}$;
     - the earlier attempt's point gives exactly $\log_2(7883/1358)=2.5372613$;
     - a 1-D minimisation over $s=v$ gives $2.5369083$ at $s=0.85790$;
     - the $s<v$ grid gives the same value;
     - a 4-parameter asymmetric search $(s_1,s_2,v_1,v_2)$ gives $2.5369117$, no better.
   - **Scope.** "Saturated" is established only for this one genie family.
6. **[heuristic]** *Verdict on attempt Claim 6: CONFIRMED-WITH-REPAIRS as a heuristic.*
   - The conclusion that improvement "must leave Gaussian layered superposition" is established
     only for the two families of Claims 1 and 3.
   - Gaussian layered X schemes outside them are not excluded. Examples: cross layers treated as
     noise at the transmitter-side receiver, and cross layers superposed on common layers.
   - The conditional statement about the Gaussian IC at $a=b=1/4$ in power gain
     ($\alpha=1/2$), $P=10$ is fine.
7. **[proved]** *Dead-end constants:* CONFIRMED (part (e) of `referee_numerics.py`):
   - TIN gives 1.947533;
   - the cooperative MIMO bound gives 3.180972;
   - the ETW-type bound $\log_2(1+aP+P/(1+aP))$ gives 2.668379;
   - the Sato/Kramer bound gives 2.703482;
   - the low-SNR perturbation quantity $2\alpha^2+2\alpha^4P=1.75$.

## Details

**Claim 1 re-derivation.**
- Per phase, $I(X_1,U_2;Y_1|U_1)=\tfrac12\ln\frac{1+x+ay+aw}{1+ay}$ (nats).
- $\max_{w\ge0}[\ln(s+aw)-\lambda w]=\varphi_m(s)$ with $m=a/\lambda$. The stationary point is
  $s+aw=m$, which is admissible only if $s<m$.
- So $2\ln2\,R_\Sigma\le\mathbb E_Q[G^*]+\lambda\,\mathbb E_Q[\text{power}]\le T^*+2P\lambda=\ln(1+2P)$.
- Directions are correct, and $\varphi_m$ is $C^1$ at $s=m$ (value $\ln m$, slope $1/m$ on both
  sides).

**Claim 2 certificate structure.**
- **Tail.** $\varphi_m(s)-\ln s$ is nonincreasing on $[1,m]$ and vanishes beyond $m$. Hence
  $G^*\le g(x)+g(y)+2E$, with $E=\ln m-1+1/m$ and $g(t)=\ln(1+t)-\lambda t\le T^*$.
- **Box bounds.** On a box, each term of $G^*$ is monotone in each variable. The upper-corner
  bound is therefore valid, and my Arb implementation uses the same orientation.
- **Near-TDMA region.** On the line $y=0$ with $x\ge17$, $G^*(x,0)=g(x)\le T^*$, and
  $\partial_yG^*<0$ on the near-TDMA box. Together these close the box.

**Claim 5 genie bound.** Write $U_i=M_{ij}$ and $A_i=\alpha X_i+N_i$, with
$\mathrm{Var}N_i=s_i$ and $\mathrm{Cov}(N_i,Z_i)=c_i=\sqrt{s_i(1-v_j)}$.
1. Fano gives
   $nQ_i\le h(A_i|U_i)-h(N_i^n)+h(Y_i|A_i,U_i)-h(Y_i|A_i,U_i,M_{ii},M_{ji})$.
2. In the last term, $X_i$ is fixed by the conditioning and $Z_i\,|\,N_i$ has variance $v_j$. The
   term is therefore $h(\alpha X_j+\sqrt{v_j}Z|U_j)$ with $U_j=M_{ji}$.
3. The LMMSE bound with the trace power constraint gives
   $V_i=P_i+L_i-(\alpha P_i+c_i)^2/(p_i+s_i)$, where $L_i=1+p_j$ and $p_j=\alpha^2P_j$ in the
   notation of the earlier attempt. The cross terms $(1-\beta\alpha)^2E X_i^2$ are bounded using
   $E X_i^2\le P_i$.
4. Conditional EPI and Jensen give $2^{-2d(v)}\ge\lambda2^{-2d(u)}+(1-\lambda)\ge2^{-2d(u)}$. So
   $d(v)\le d(u)$ whenever $u\le v$.
5. Summing over $i$ with $s_i\le v_i$, which is $c\le\sqrt{s(1-s)}$ in the symmetric case, gives
   $S\le G_1+G_2$.

## Verification

Commands, all run from `attempts/gaussian-x-channel-capacity/code/`:

- **`referee_hk_tdma_arb.py`** (needs `python-flint`; 0.05 s). Output: derivative upper bound
  $-0.0250722$; 1572 boxes; minimum box slack $4.72604\cdot10^{-6}$ nats on box
  $[0.146,0.220]\times[16.26,16.41]$; $T^*=2.09214148534247$; tail $1.66397$; edge slacks
  $0.0112935$ at $(17,0)$ and $0.0093258$ at $(23,0)$.
- **`hk_tdma_certificate.py`** (the attempt's script). Reproduced: 4050 boxes, minimum slack
  $4.726\cdot10^{-6}$, derivative bound $-0.043254$.
- **`referee_hk_beats_tdma_arb.py`** (needs `python-flint`; under 1 s). Prints the five certified
  excesses in the table above.
- **`referee_xlayer_check.py`** (23 s). Output as in Claim 3.
- **`referee_numerics.py`** (17 s; floating point only):
  - (a) 20000 random 2- and 3-phase HK-TS schemes at $(1/2,10)$: largest value of
    $R_\Sigma-C(20)$ is $-0.00966$;
  - (b) certificate bands;
  - (c) coarse grid LP;
  - (d) genie bound;
  - (e) dead-end constants.
- **Grid LPs used to find the Claim 4 schemes.** These are not certified, and they were run in a
  private scratch area, not committed. Power grid: 91 levels on $[0,3P]$ plus $2P$. Split grid:
  26 values. Results, as differences from TDMA in bits:
  - $P=25$: $-2.6\cdot10^{-13}$ (equal to TDMA);
  - $P=30$: $+9.09\cdot10^{-5}$;
  - $P=31$: $+6.98\cdot10^{-4}$;
  - $P=32$: $+1.68\cdot10^{-3}$;
  - $P=4.5$: $+1.13\cdot10^{-4}$, all at $\alpha=1/2$;
  - $(0.9,10)$: $+3.62\cdot10^{-4}$.

  So, numerically, the lower end of the $\alpha=1/2$ band lies in $(4.5,4.5911]$; the
  certificate itself holds from $4.5911$.

  The certified schemes in the table were rounded from the supports of these LPs.

No Lean work was done, by instruction. The problem has no frozen Lean statement
(`lean_status: pending`).

## Dead ends

- **Testing the attempt's Claim 4 with a log-spaced power grid** (`referee_numerics.py` (c)). A
  grid that omits the exact power $2P$ cannot even reproduce TDMA, and it under-reports the
  improvements at $P=33,35$. Linear grids that include $2P$ are needed. Do not read part (c) as
  evidence of TDMA optimality.

## Novelty and paper-worthiness

**Sources read** (versions):
- **Huang–Cadambe–Jafar.** arXiv:0810.4741 v1 (27 Oct 2008, "On the capacity and generalized
  degrees of freedom of the X channel"), abstract page. The published *IEEE T-IT* 58(8), 2012
  version has a different title and was not accessible to me. The attempt's Lemma 5.2 and
  Thm 5.3 numbers are reproduced (Claim 7), but I did not re-read those lemmas.
- **Niesen–Maddah-Ali.** arXiv:1112.4879 v3 (*IEEE T-IT* 59, pp. 4855–4888, Aug. 2013),
  abstract. It gives a constant-gap result for real, time-invariant channels.
- **Kumar–Bhashyam.** arXiv:1505.06317 v1 (ISIT 2015), abstract. It treats the mixed regime only.
- **Jafar–Shamai.** arXiv:cs/0607099 (v2, May 2007), abstract-level. It is about degrees of
  freedom only.
- **Mehanna–Marcos–Jindal.** "On achievable rates of the two-user symmetric Gaussian
  interference channel," arXiv:1010.2437 v1 (Allerton 2010). I read the full text of Sec. III-C
  and Sec. IV.
- **Not fetched:** Maddah-Ali–Motahari–Khandani (*IEEE T-IT* 2008), Cadambe–Jafar (X networks)
  and Motahari et al. (real interference alignment). None of the attempt's claims depend on them:
  all are DoF or high-SNR results.

**Missing prior art.**
- Mehanna–Marcos–Jindal numerically optimise symmetric-IC HK. Without time-sharing, they identify
  an $(a,P)$ region where orthogonal signaling (TDMA/FDMA) beats every HK power split.
- For equal-length two-slot time-sharing they *conjecture* that the optimum is the largest of
  TDMA and two HK variants.
- Sason (*IEEE T-IT* 2004) and Shang–Chen also compare TDM/FDM with HK.
- The attempt's Claim 2 is a rigorous statement for *arbitrary* coded time-sharing and power
  control at one point. That goes beyond these numerical observations, and I found no prior
  rigorous statement of this kind. But the closely related Mehanna–Marcos–Jindal observation
  should be cited.

**Paper-worthiness: none (not a Note).**
- The result is a one-point, computer-assisted statement about an *achievability family*. It
  says nothing about capacity.
- The certificate method is a single LP dual vertex plus a tangent power price, which is
  routine.
- Claim 4 shows that the TDMA-optimality band is narrow and $\alpha$-dependent: $(0.9,10)$ is
  already outside it.
- On the IEEE T-IT scale I score Novelty 2/5 and Significance 2/5, which means reject or archive.
- What would change this:
  - a closed-form or certified characterisation of the full $(\alpha,P)$ region where Gaussian
    HK-TS equals TDMA, with both an inner certificate and certified violations;
  - or a converse narrowing $[2.19616,2.53691]$ at $(1/2,10)$.

**Precise standing of the problem after this report.**
- $C_\Sigma(1/2,10)\in[\tfrac12\log_2 21,\ 2.53691]$.
- The lower end is optimal within Gaussian superposition HK with coded time-sharing and power
  control, and within the independent-layer X family of Claim 3.
- The gap remains open.

## References

- Attempts referred to (all in `attempts/gaussian-x-channel-capacity/`):
  `2026-12-12-claude-opus-5-5-hk-tdma-certificate.md` (the target) and
  `2026-12-12-codex-new-r1-a.md` (the earlier attempt).
- C. Huang, V. R. Cadambe, S. A. Jafar, arXiv:0810.4741 v1 (2008); *IEEE Trans. Inf. Theory*
  58(8), 2012.
- U. Niesen, M. A. Maddah-Ali, "Interference alignment: From degrees-of-freedom to constant-gap
  capacity approximations," *IEEE Trans. Inf. Theory* 59, 4855–4888, 2013; arXiv:1112.4879.
- S. A. Jafar, S. Shamai, "Degrees of freedom region of the MIMO X channel," *IEEE Trans. Inf.
  Theory* 54(1), 2008; arXiv:cs/0607099.
- P. Kumar V, S. Bhashyam, "On the sum capacity of the Gaussian X channel in the mixed
  interference regime," ISIT 2015; arXiv:1505.06317.
- O. Mehanna, J. Marcos, N. Jindal, "On achievable rates of the two-user symmetric Gaussian
  interference channel," Allerton 2010; arXiv:1010.2437.
- I. Sason, "On achievable rate regions for the Gaussian interference channel," *IEEE Trans. Inf.
  Theory* 50(6), 2004.
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, Cambridge 2011, Thm 6.4.
- Referee code: `code/referee_hk_tdma_arb.py`, `code/referee_hk_beats_tdma_arb.py`,
  `code/referee_xlayer_check.py`, `code/referee_numerics.py`.

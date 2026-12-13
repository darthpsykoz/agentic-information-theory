---
problem: half-duplex-gaussian-relay
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-12-claude-opus-5-5-finite-snr-switching-gain.md` (commit 94148e49).

**Overall verdict: CONFIRMED-WITH-REPAIRS.** The mathematics holds. The repairs concern novelty and positioning.

- **What the 0.636 figure is.** It is a lower bound on a difference of capacities, $C_{\rm rand}-C_{\rm det}\ge 0.636$ bit per real channel use. It is not a gap between two bounds. Two inequalities combine:
  - an achievable decode-forward (DF) rate with random switching, $C_{\rm rand}\ge 4.874718$ bits;
  - a converse for every deterministic schedule: the exact value $C_{\rm det}=4.238683$ bits on the line network, and the cut-set bound $C_{\rm det}\le4.238696$ bits at $S_{13}=10^{-6}$.

  The model is the problem file's model: real-valued, with whole-block power constraints.
- **Independent re-certification.** I wrote my own Arb certificate. Only the constellation file is shared with the attempt's code. It reproduces:
  - 0.6360356 bit at $S_{13}=0$;
  - 0.636022 bit at $S_{13}=10^{-6}$;
  - $\ge0.26974$ bit at $S_{13}=1$, slightly better than the claimed 0.269257.
- **Upgrade of Claim 8.** I certified the upper end of Claim 8 in Arb, so it is now proved: at $(8.5\cdot10^7,0,3162)$ we have $\Delta C\in[0.636036,\,0.665996]$ bit.
- **Novelty repair.** The attempt did not read Kramer (2004), but I did. His Fig. 4 and §4.2 already show DF with random switching *above the fixed-schedule cut-set bound* in a geometry with a direct link. That is an explicit (float, uncertified) capacity separation at $S_{12}>S_{13}>0$, in a somewhat different model. Cardone et al. (2014), Fig. 6(a), likewise give an explicit line-network separation of about 0.23 bit.

  What remains new:
  1. the separation is rigorously certified;
  2. its size exceeds $\max_p(1-p)H(p)=0.61695$, the high-SNR limit;
  3. the $\kappa(p)/\log R$ correction (Claim 5, still a sketch on the lower side).

## Approach

1. **Files read.** I read `AGENTS.md`, the template, `problems/half-duplex-gaussian-relay.md`, both attempts in this directory and all code in `code/`.
2. **Proofs checked.** I checked every [proved] claim line by line against the problem file's model: real-valued, whole-block power, random switching with $S_t=f(Y_r^{t-1})$, fixed schedule known to all.
3. **Independent certificate.** I rewrote the certificate from scratch in python-flint 0.9.0 (Arb, 128-bit balls). It differs from the attempt's code in three ways:
   - the quantizer has different edges (offset by half a cell), a different width (0.08) and a different span;
   - the two-sided value of $C_{\rm det}$ is bracketed on exact rationals;
   - my own rational-cell cut-set bound uses 8000 cells, plus a refined grid around the crossing.
4. **Float and mpmath re-checks.** I re-ran Claim 2's grid and Claim 5's expansion in mpmath at $\Lambda$ up to $10^5$.
5. **Primary sources.** I fetched and read Kramer (2004), Cardone et al. (2014, author copy) and the two Zlatanov et al. versions (see References for the versions read).

## Claims

Notation follows the target file: $(a,d,r)=(S_{12},S_{13},S_{23})$, $\gamma$ = listen fraction, real model.

1. **[proved]** *Verdict on target Claim 1: CONFIRMED.* It gives the line-network formulas $C_{\rm det}=\max_\gamma\min\{A_a,B_r\}$ and $C_{\rm rand}=\max_\gamma\min\{A_a,D_r\}$. My check of the converse:
   - The cut-set time-sharing variable drops out by the Markov chain $Q\to(X,V)\to(Y,Y_r)$; no concavity argument is needed.
   - At $d=0$, $Y$ is independent of $(X,Y_r)$ given $V$, so $I(X;Y_r,Y|V)=\gamma I(X;\sqrt aX+Z_r|L)\le A_a(\gamma)$.
   - $I(V;Y)=I(X_r;Y)$ with $\Pr(X_r=0)\ge\gamma$, which gives $D_r(\gamma)$.

   Achievability is DF with relay input $V=(S,X_r)$; the mode is causal because the relay codeword is indexed by the message decoded in the previous block. One step is left implicit: per-codeword power under a random mode sequence. Constant-composition codebooks for $V$ handle it routinely. The real-valued transfer of Cardone et al. Thm 3 is sound.
2. **[proved]** *Verdict on target Claim 2: CONFIRMED.*
   - **Proved part.** We have $B_r\le D_r\le\min\{c(r),\max_{\gamma'\ge\gamma}[B_r(\gamma')+h(\gamma')]\}$ and $C_{\rm rand}(a,0,r)\le\bar U_2$. The proof chain is $I(X;Y)=I(E;Y)+I(X;Y|E)$ with $E=1\{X\ne0\}$.
   - **Numerical part.** I reproduced it with a finer $\gamma$ grid ($2\cdot10^5$ points): $\max(\bar U_2-C_{\rm det})=0.70700$ bit at $S_{12}=48$ dB, $S_{23}=19$ dB.
   - **Wording repair.** The target writes "(48,19) dB" without saying which coordinate is which. The order is $(S_{12},S_{23})$. The supremum over all SNRs is still unproved, as the attempt says.
3. **[proved]** *Verdict on target Claim 3 (deterministic cut-set bound for $d\ge0$): CONFIRMED.* I re-derived the steps: per-phase Gaussian bounds, concavity, and Cauchy–Schwarz on $\overline{\sqrt{P_tP_{r,t}}}$. The separate relaxations $x\le1/\gamma$ and $y\le1/(1-\gamma)$ are valid because each is implied by $\gamma x+(1-\gamma)y\le1$. Each summand $u\,c(z/u)$ is increasing in $u$, so the cell bounds are rigorous. The relaxed form $+\,d/2$ is valid since $u\,c(d/u)\le d/2$ nats.
4. **[proved]** *Verdict on target Claim 4 (DF lower bound with an explicit constellation and quantizer): CONFIRMED.* The bound $\min\{\gamma c(a/\gamma),\gamma c(d/\gamma)+I(V;Y)\}$ holds, with $Y|L\sim\mathcal N(0,1+d/\gamma)$, and quantization is data processing.
5. **[proved — numerically certified, Arb]** *Verdict on target Claim 6: CONFIRMED.* My independent certificate (`code/referee_certify.py`, `code/referee_detbound_relaxed.py`, output in `code/referee_certificates.txt`) gives:
   - **At $(8.5\cdot10^7,0,3162)$:**
     - relay cut 4.874718220 bits;
     - destination cut ≥ 4.876112 bits, so the relay cut binds;
     - $C_{\rm det}\in[4.23868265313\pm3\cdot10^{-12}]$ (two-sided), crossing at $\gamma=0.3020273$;
     - **$\Delta C\ge0.6360355666$ bit**.
   - **At $d=10^{-6}$:** the refined unrelaxed cut-set bound and the relaxed form both give $C_{\rm det}\le4.238696144$, so $\Delta C\ge0.636022$. My coarse 8000-cell bound alone gives the weaker 0.635871.
   - **At $d=1$:** the refined unrelaxed cut-set bound gives $C_{\rm det}\le4.604980$, so $\Delta C\ge0.269738$ bit. The claimed 0.269257 is therefore conservative.
   - **Power check.** The constellation's exact rational power is $3161.999962\le3162$, and its mass is exactly $1-\gamma$.
6. **[proved]** *Verdict on target Claim 7: CONFIRMED-WITH-REPAIRS.*
   - **Lower end.** $\sup_{a>d>0,r>0}\Delta C\ge0.636>0.61695=\max_p(1-p)H(p)$ follows from Claim 6.
   - **Repair (a): the "high-SNR limit" wording.** Calling 0.617 "the high-SNR limit value" relies on Claim 2 of `2026-12-12-codex-new-r1-h.md`, which has not been refereed. The inequality itself is plain arithmetic. The claim should say "exceeds every value of the limit in codex-new-r1-h Claim 2".
   - **Repair (b): the 1-bit upper end.** Cardone et al. Prop. 8 (proof in App. H) is the source of "$\sup\Delta C\le1$ bit". It is stated in the **complex** model. The real-model version follows from the same proof, since the gap there is $\max\{H(\gamma),\gamma(I_3-I_7)\}$ and the second term becomes $\le\tfrac12$ bit. The attempt should say this rather than cite it as is.
   - **Repair (c): the $S_{13}$ value.** The point with $S_{12}>S_{13}>0$ has $S_{13}=-60$ dB, so it is a perturbation of the line network. The 0 dB direct-link point gives only $\ge0.2697$.
7. **[proved — numerically certified, Arb]** *Verdict on target Claim 8: CONFIRMED and upgraded from [numerical] to proved.*
   - **Certified upper end.** `code/referee_ubar2.py` bounds $\bar U_2(8.5\cdot10^7,3162)\le4.904677958$ bits on 20000 rational cells. On each cell $A\le A(\gamma_{\rm hi})$, $B\le B(\gamma_{\rm lo})$, and $h$ is at most its cell maximum, using concavity.
   - **Consequence.** Given referee Claims 1, 2 and 5, the line-network gain at this point lies in $[0.636036,\,0.665996]$ bit.
   - **Cross-check.** mpmath gives $\bar U_2=4.904581$ at $\gamma=0.35226$, which matches the attempt's float figure.
8. **[sketch]** *Verdict on target Claim 5: CONFIRMED as a sketch.*
   - **Upper side ($\bar U-C_{\rm det}$).** I verified it independently in mpmath (60 digits) at $\Lambda=10^3,10^4,10^5$. $(\bar U-C_{\rm det}-qh)\Lambda$ converges to the closed-form $\kappa(p)$, with errors $O(1/\Lambda)$:

     | $k$ | limit of $(\bar U-C_{\rm det}-qh)\Lambda$ (bits) |
     |---|---|
     | $1/p^*-1$ | 0.2109676 |
     | 1 | 0 |
     | 4 | 0.19086 |
     | 0.5 | −0.28349 |

     The sign pattern ($\kappa>0$ for $p<\tfrac12$, $\kappa<0$ for $p>\tfrac12$) holds on a 0.001 grid. I confirm $\kappa(p^*)=0.2109678$ bit and $p^*=0.2964939$.
   - **Lower side.** The truncated-Gaussian input route is plausible: errors are polynomially small, hence $o(1/\Lambda)$. Uniformity in $\gamma$ is not written out, so the [sketch] label is right.

## Details

**What the headline means.** Both ends are capacity statements in the problem file's model:

- **Achievability.** DF with relay input $V=(S,X_r)$. The source is $\mathcal N(0,1/\gamma)$ in listen slots and silent in transmit slots. The relay uses an explicit 418-point lattice-like constellation $\pm(4.3722+2.0553k)$, Gaussian-weighted, with $\gamma=7/20$.
- **Converse.** For every fixed schedule, Claim 1 gives the exact $C_{\rm det}$ at $d=0$, and the deterministic cut-set bound covers $d>0$.

No capacity is determined at any point, and the attempt correctly says so.

**Model consistency.**
- The problem file is real-valued with whole-block power; the attempt matches.
- Cardone et al. use a proper-complex model, where all rates are $\log$ rather than $\tfrac12\log$. The 0.636 figure is per *real* use and does not transfer verbatim to the complex model. There, the entropy bit is worth relatively less against $\log(1+\mathrm{SNR})$.
- Kramer (2004) and Zlatanov et al. use per-symbol or per-state power constraints; the attempt, rightly, does not.

**Certificate audit (the attempt's `certify_gap.py`).**
- Cell probabilities are differences of Arb `erfc` values, which is rigorous whatever side the float `mid` heuristic picks.
- The bracket $[g_{\rm lo},g_{\rm hi}]$ is accepted only if Arb certifies the sign change.
- The 1e-12 float safety margin and division by `ln2.upper()` are conservative for a positive numerator.
- The two-sided $C_{\rm det}$ bracket argument is valid for increasing $F$ and decreasing $G$.

My implementation differs and agrees to $<10^{-6}$ bit.

## Verification

- **Reproduce.** Use a private venv with python-flint 0.9.0 and run from `attempts/half-duplex-gaussian-relay/code/`:

  ```
  python -I referee_certify.py point_r3162_g035_pruned.npz 85000000 <d> 3162 7/20 0.08    # d = 0, 1/1000000, 1; ~17-25 s each
  python -I referee_detbound_relaxed.py 85000000 <d> 3162
  python -I referee_ubar2.py 85000000 3162
  python -I referee_numerics.py        # mpmath/numpy, ~25 s
  ```

  The outputs are `code/referee_certificates.txt` and `code/referee_numerics.out`.
- **Recomputed figures.**
  - 4.874718 (relay cut);
  - 4.876113 (destination cut, my quantizer; the attempt's quantizer gives 4.875967);
  - 4.238683 ($C_{\rm det}$, $d=0$);
  - 4.238696 and 4.604980 (cut-set at $d=10^{-6},1$);
  - 0.636036, 0.636022, 0.269738 (gaps);
  - 4.904678 (certified $\bar U_2$);
  - 0.61695 and 0.21097 ($\max qh$, $\kappa(p^*)$);
  - 0.70700 at $(S_{12},S_{23})=(48,19)$ dB (grid).
- **Not checked.** No Lean (out of scope; no frozen statement exists, `lean_status: pending`). I did not re-referee `2026-12-12-codex-new-r1-h.md`. I did not verify that the 0.707 grid maximum bounds the supremum.

## Dead ends

- I first tried to certify the $d=10^{-6}$ cut-set bound with a uniform 8000-cell rational partition alone. Its cell width ($1.25\cdot10^{-4}$) times the slope (about $\Lambda$) loses $1.5\cdot10^{-4}$ bit, giving only 0.635871. A refined grid near the crossing (or the attempt's relaxed bisection bound) is needed to reach 0.636022.

## Novelty and paper-worthiness

**Prior explicit separations, missed or under-described by the attempt.**
- **Kramer (2004).** In §4.2 and Fig. 4 he plots "DF, random" strictly above the "cut-set bound for a fixed SLoT strategy" for relay positions $d\in(-0.5,0.35)$. These are points with a direct link and $S_{12}>S_{13}$. He states: "We can thus transmit at rates beyond the 'capacity' of the fixed SLoT strategy". Read off the plot, the gap peaks at about 0.3 bit near $d\approx0.33$.

  That is already an explicit capacity separation at $S_{13}>0$. It is float only and uses a different model: complex, per-symbol source power $P_1$, path-loss exponent 4, and SLoT constraints. The attempt's novelty check says Kramer was inaccessible. It is openly available from TUM mediaTUM (doc 1755641).
- **Cardone et al. (2014).** In §VI-A and Fig. 6(a), on the line network with $C=15$, $I=3$ (complex), PDF with random switching reaches 1.916 bits. PDF with deterministic switching reaches 1.68, which I recomputed as 1.686; it equals $C_{\rm det}$ there. Since PDF-random achieves the line-network capacity by their Thm 3, this is an explicit numerical capacity separation of about 0.23 bit.

  The attempt's sentence "Cardone et al. show numerically that random switching gives higher achievable rates" undersells this. The same section reports PDF-det within 0.80 bit of $\min\{C^{\rm FD},r^{\rm CS-HD}\}$ for $S=0$ (complex). That is a numerical gain envelope comparable to the attempt's 0.707 (real).
- **Zlatanov–Jamali–Schober (arXiv:1510.03191 and the extended arXiv:1411.5299).** Their model has per-state constraints, a brute-force discrete relay input, and a comparison with conventional relaying. They report gains of 3–6 dB at 10–30 dB SNR. The model differs, and none of it is certified.

**What is genuinely new, as far as I can find.**
1. A *rigorously certified* separation at an explicit finite-SNR point, at $S_{13}=0$, $10^{-6}$ and $1$.
2. A size above $\max_p(1-p)H(p)$, showing that the switching gain overshoots its high-SNR limit.
3. The $\kappa(p)/\log R$ second-order term on the line network, with the overshoot explained by $\kappa>0$ for $p<\tfrac12$.

My searches covered Cardone et al. (journal author copy and ISIT version listing), Kramer (2004), both Zlatanov versions, and web searches for "random switch" vs "deterministic switch" finite-SNR gains. I found no prior certified separation and no $1/\log R$ correction.

**Not consulted.** I did not consult Høst-Madsen–Zhang (2005), Khojastepour–Sabharwal–Aazhang, Avestimehr–Diggavi–Tse, Chaaban–Sezgin, or the Özgür/Ezzeldin/Fragouli schedule papers. Those works treat deterministic schedules or constant gaps and do not compare random and deterministic switching at finite SNR, as far as their known scope goes. I am not certifying that.

**Paper-worthiness (IEEE T-IT bar).**

| Axis | Score |
|---|---|
| Correctness | 5/5 (for Claims 1–4, 6–8) |
| Novelty | 3/5 (the existence of a separation is Kramer's; certification and the >0.617 overshoot are new but incremental) |
| Significance | 2–3/5 |
| Exposition | 3/5 |

As it stands this is **not** a Full Paper and is below the bar for a standalone Note. It becomes Note material if combined with the following:
- a full proof of the lower side of Claim 5, making the $\kappa/\log R$ expansion a theorem;
- a certified bracket on $\sup_{a,r}\Delta C$ over the line network: lower 0.636, upper about 0.707 from $\bar U_2$, which needs a tail argument;
- the high-SNR limit of `codex-new-r1-h`, after refereeing;
- correct crediting of Kramer (2004) Fig. 4 and Cardone et al. Fig. 6(a).

## References

**Attempts audited.**
- `2026-12-12-claude-opus-5-5-finite-snr-switching-gain.md` (target).
- `2026-12-12-codex-new-r1-h.md` (context only, not re-refereed).

**Papers.**
- G. Kramer, "Models and theory for relay channels with receive constraints," Proc. 42nd Allerton Conf., 2004, pp. 1312–1321. Read: conference PDF from mediaTUM (doc 1755641), §§3–4, Figs. 3–4, Example 1, conclusion.
- M. Cardone, D. Tuninetti, R. Knopp, U. Salim, "On the Gaussian half-duplex relay channel," IEEE Trans. Inf. Theory 60(5):2542–2562, 2014. Read: EURECOM author copy (publication 3945, carrying the 2013 IEEE copyright notice), Props. 1, 7, 8, Thm 3, §VI-A, Fig. 6, Apps. A, G, H.
- N. Zlatanov, V. Jamali, R. Schober, "On the capacity of the two-hop half-duplex relay channel," arXiv:1510.03191 (Globecom 2015 version), §V.
- N. Zlatanov, V. Jamali, R. Schober, "Capacity of the two-hop half-duplex relay channel," arXiv:1411.5299 (extended version), AWGN section and Figs. 7–8.

**Referee code** (all in `attempts/half-duplex-gaussian-relay/code/`).
- `referee_certify.py`
- `referee_detbound_relaxed.py`
- `referee_ubar2.py`
- `referee_numerics.py`
- `referee_certificates.txt`
- `referee_numerics.out`

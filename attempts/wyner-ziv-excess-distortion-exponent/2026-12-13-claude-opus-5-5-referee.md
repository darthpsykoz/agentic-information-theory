---
problem: wyner-ziv-excess-distortion-exponent
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial referee report on `2026-12-12-claude-opus-5-5-translate-codes-sandwich.md` (commit fa3678af). It also re-checks the prior file `2026-12-12-codex-new-r1-d.md` on which that attempt builds. The report proves nothing new about $E_{\rm WZ}$, so its type is `survey`. The core results survive:

- the MRRW strengthening of the distance converse (Claim 3);
- the interval table (Claim 4), now re-certified with interval arithmetic;
- the translate-code achievability bound (Claim 5);
- the zero-excess sandwich $F(\tfrac12,\tfrac D2)\le E^*(D)\le B/2$ (Claim 6).

Three statements are false as written:

- **Claim 2** fails in the time-sharing regime near $R_{\rm WZ}(D)$. There is an explicit counterexample, and the attempt also states the direction of the time-sharing regime backwards.
- **Claim 3's side remark** that MRRW-1 strictly beats Elias–Bassalygo "for all $0<r<1$" is false for $r>0.5925$.
- **Claim 6's worked example** rounds a lower bound upward.

Claim 5 needs three small proof repairs. The novelty statement for Claim 5 is overstated: it omits Haim–Kochman (2017/18), which already pairs expurgated (spectrum-good) linear binning with ball-dominated quantization noise for the DSBS. That paper also notes the use for Wyner–Ziv excess distortion. Not paper-ready. With repairs and a Kelly–Wagner Theorem 3 comparison, it is at most a Note.

## Approach

1. Read AGENTS.md, the template, the problem file, both attempts and all of `code/`.
2. Re-derived every [proved] step by hand, in particular:
   - the change-of-measure / common-law argument (prior Claim 1);
   - the overlap, transitivity and multilinear-polynomial class bound (prior Claim 3);
   - the code construction, cell pruning, covering, union/Chernoff and min-entropy steps (Claim 5);
   - the limits in Claim 6.
3. Recomputed all figures with new code that does not import the attempt's module:
   - `code/referee_verify.py`, which uses mpmath interval arithmetic for the certificate;
   - `code/referee_claim5.py`, an independent float implementation of Claim 5 with a sanity search against every valid upper bound.
4. Read the primary sources listed under References and searched for prior art.

## Claims

Per-claim verdicts on the target file. Labels: the target's own label, then this referee's verdict.

1. **[proved]** *Target Claim 1 (prior Claims 1–3 correct): CONFIRMED.* I independently re-derived prior Claims 1, 2 and 3 of `2026-12-12-codex-new-r1-d.md` and found no gap. The target's caveat about Kelly–Wagner's $\epsilon$-slack at $R=R_0$ is also correct: their (8)–(9) allow $\log|M|\le n(R+\epsilon)$.
2. **[proved]** *Target Claim 2: CONFIRMED-WITH-REPAIRS.* The bound $E_{\rm out}(R,D)\ge d_b(q_R\|p)$ is **false as stated for all $R\in(R_{\rm WZ}(D),R_0)$**. It fails when time sharing is active and $R<h(D*p)-h(D)$, i.e. $q_R<p$.
   - Explicit counterexample: $p=0.1$, $D=0.05$, $R=0.23119$. Then $R_{\rm WZ}(D)=0.22919$ and $q_R=0.07327$, so $d_b(q_R\|p)=0.00625$. But $E_{\rm out}\le d_b(u^+\|p)=0.00195$, rigorously, because $R_{\rm WZ}({\rm DSBS}(q),D)\ge h(q)-h(D)>R$ for $q>u$.
   - In fact $E_{\rm out}(R)\to0$ as $R\downarrow R_{\rm WZ}(D)$, while $d_b(q_R\|p)$ stays bounded away from 0.
   - Correct statement: the bound holds for $R\ge h(D*p)-h(D)$ (equivalently $q_R\ge p$). The equality clause needs the same restriction.
   - The parenthetical "no-time-sharing regime, $D\ge d_c(q)$" and the Details remark "time-sharing regime $D<d_c(q_R)$" both have the direction reversed. For the DSBS, time sharing with $(p,0)$ is active for **large** $D\in(d_c(p),p)$. For $p=0.1$ it is already active at $D=0.01$: $R_{\rm WZ}=0.41255<0.41306$.
   - No downstream use is affected, because Claim 4 and the code use only $q_R>p$.
3. **[proved]** *Target Claim 3: CONFIRMED-WITH-REPAIRS.*
   - The bound $\overline E\le B\max\{4D,\delta_{\rm LP}(R_0-R)\}$ is correct. It is a plug-in of MRRW-1, which holds for arbitrary binary codes, into the prior reduction to a code of rate $R_0-R-o(1)$ with relative distance $>\delta$.
   - The side remark is **refuted**. The claim reads "strictly improves Elias–Bassalygo whenever $4D<\delta_{\rm LP}$ and $R<R_0$", justified by "$\delta_{\rm LP}(r)<2\theta(1-\theta)$ for all $0<r<1$". In fact $\delta_{\rm LP}(r)<\delta_{\rm EB}(r)$ only for $r<r_c=0.59246$, and the order reverses above. Example: $r=0.9$ gives $0.03508$ against $0.02564$.
   - A DSBS instance where Elias–Bassalygo is the better bound: $p=0.05$, $D=0.01$, $R=0.25$, $r=0.669$. There $\delta_{\rm LP}=0.11996>\delta_{\rm EB}=0.11429$.
   - Repair: use $\min\{\delta_{\rm LP},\delta_{\rm EB}\}$, which the claim's "any asymptotic upper bound" clause already allows. The Claim 4 table has $r\le0.115$ and is unaffected.
4. **[proved]** *Target Claim 4: CONFIRMED.* All six intervals are re-certified by mpmath **interval** arithmetic, using monotone cells of width $10^{-4}$ up to $R_0$ (`code/referee_verify_output.txt`, section A). The smallest margin is $1.1\times10^{-5}$. Float crossovers agree to $10^{-4}$:
   - 0.74338, 0.84431, 0.78766, 0.65369, 0.82873, 0.68795.

   Two cosmetic defects in the "prior (U only)" column:
   - the row $p=0.1$, $D=0.01$ shows "—", but the interval is $(0.91680,0.91921)$;
   - three left ends are off by about $2\times10^{-4}$: $0.85485$, $0.85643$ and $0.71216$, against the printed 0.8550, 0.8566 and 0.7124.
5. **[proved]** *Target Claim 5: CONFIRMED-WITH-REPAIRS.* Each step checks: the GV/spectrum code, the cell-pruning count, random translates, the Chernoff identity $pe^s+(1-p)e^{-s}=\cosh(s-a)/\cosh a$, $\Pr_x[e(x)=e]\le M2^k2^{-n}$, monotonicity of $J$ for $\mu\ge\omega D'$ and of $F$ in $\mu$, and the $D'=0$ reduction to the linear-code expurgated BSC exponent. Three gaps need repair:
   - (a) The code is only required to have $A_w=0$ for $0<w<w_{\rm GV}$, yet the minimum is taken over $\omega\le1-\delta_{\rm GV}$. Weights $w>n-w_{\rm GV}$ are neither excluded nor bounded in the exponent. Fix: also require $A_w=0$ for $w>n-w_{\rm GV}$. By symmetry the expected count is $\le1/4$, and the union of the three bad events is $\le3/4$.
   - (b) If no root exists, then $\mu^*=\min\{D',\omega\}$ with the strict "$<$" still prunes the boundary layer $|e\cap A|=nD'$, and the exclusion count then has no $2^{-n\eta}$ guarantee. Fix: do not prune at such weights. The exponent formula, with $\mu\le\mu^*$ closed, is unchanged.
   - (c) For **fixed** $\rho$ the proof yields the stated bound minus $\gamma=R+\rho+h(D')-1>0$, not minus $\eta$ alone. The bound as displayed is valid only in the limit $\rho\downarrow1-h(D')-R$; right-continuity holds. Fix: state it with $-\gamma-\eta$, or at the limit.

   An independent float implementation found no case exceeding any valid upper bound ($U$, $B\max\{4D,\min(\delta_{\rm LP},\delta_{\rm EB})\}$, the both-ends exponent $d_b(u\|p)$, or the numerical $E_{\rm out}$). That is 0 violations over 60 $(p,D,R)$ points (`code/referee_claim5_output.txt`). Pruning changes the value only near $R_0$: for example $0.5440$ against $0.5303$ unpruned at $p=0.05$, $D=0.02$, $R=0.8576$. Novelty is overstated; see Verification.
6. **[proved]** *Target Claim 6: CONFIRMED-WITH-REPAIRS.*
   - The sandwich holds. The lower bound needs repair 5(c): take $\rho=2(R_0-R)$, so that $\gamma=R_0-R\to0$.
   - The upper bound is $B\max\{4D,\delta\}\le B/2$ for every $R\le R_0$ when $D\le1/8$. That already follows from the prior Claim 3 ($2u(1-u)\le1/2$), so the upper half is not new.
   - The closed form $F(\tfrac12,\mu)\ge B/2-\mu\log_2\cosh2a$ (take $s=a$) and the identity for $\cosh 2a$ are correct.
   - Worked example: at $p=0.1$, $D=0.02$, $F(\tfrac12,0.01)=0.3467465$. The printed lower end **0.3468 is rounded upward** and should read 0.3467; it is still below the true value.
7. **[heuristic]** *Target Claim 7: CONFIRMED as heuristic.* The values are reproduced to grid accuracy. Note that $d_b(q_R\|p)$ is only a lower bound on $E_{\rm out}$ in the time-sharing regime, which covers every $p=0.1$ row.
8. **[heuristic]** *Target Claim 8: CONFIRMED as heuristic.* The ratio $\to(1-2D)^2$ follows from a quadratic expansion: minimise $\sum_i w_i(\beta_i-p)^2$ subject to $(1-D)\beta_0-D\beta_1\ge\Delta$, with $\sum c_i^2/w_i=1$. Numerically, at $10^{-4}$ above threshold the ratio is $0.81002$ against $0.81$, and $0.88362$ against $0.88360$.
9. **[conjectural]** *Target Claim 9:* no verdict; it is correctly labelled.

## Details

### Claim 2 counterexample (rigorous)
For any $q$, the Wyner–Ziv rate is at least the conditional rate-distortion function: $R_{\rm WZ}({\rm DSBS}(q),D)\ge h(q)-h(D)$ for $D\le q$. Take $q=u+10^{-9}$ with $h(u)=R+h(D)$. Then ${\rm DSBS}(q)$ is feasible in the infimum, so $E_{\rm out}\le d_b(q\|p)$. Results for the time-sharing rows of `referee_verify_output.txt` §E:

| $p$ | $D$ | $R$ | $R_{\rm WZ}(D)$ | $q_R$ | $d_b(q_R\|p)$ | rigorous $E_{\rm out}\le$ |
|---|---|---|---|---|---|---|
| 0.10 | 0.05 | 0.23119 | 0.22919 | 0.0733 | 0.00625 | 0.00195 |
| 0.10 | 0.08 | 0.09368 | 0.09168 | 0.0341 | 0.04551 | 0.00059 |
| 0.25 | 0.20 | 0.13906 | 0.13706 | 0.1402 | 0.05251 | 0.00435 |

The error in the target's proof is the step "$b>q_R$ hence $d_b(b\|p)>d_b(q_R\|p)$". That step needs $q_R\ge p$.

### Claim 5: what is new and what is not
Haim–Kochman (arXiv:1801.00310v1) already contains several ingredients for the DSBS:
- nested linear codes with a spectrum-good (expurgated) coarse code;
- Lemma 1: the quantization noise of a covering-good code is stochastically dominated by noise uniform on a Hamming ball;
- an exponent $E_{BB}$ for ball noise plus BSC, obtained by a union over the spectrum.

Their §IV-E states that nested codes apply directly to the DSBS Wyner–Ziv problem, and that $R_{\rm bin}$ can be chosen to balance binning errors against other excess-distortion events (citing Kelly–Wagner). That paper does not state a Wyner–Ziv excess-distortion theorem. The unpruned version of Claim 5 is essentially that ball-noise union analysis. The new ingredients are:
- (i) pruning quantization cells so that $|e\cap{\rm supp}\,c''|<n\mu^*$ for every codeword, and
- (ii) the zero-excess limit $F(\tfrac12,\tfrac D2)$.

Pruning gives a strict gain over the unpruned bound and over the naive i.i.d.-noise expurgated value $B(D*p)/2$ at zero excess. The four values are pruned / unpruned / i.i.d. / $B/2$:

| $p$ | $D$ | pruned | unpruned | i.i.d. | $B/2$ |
|---|---|---|---|---|---|
| 0.1 | 0.02 | 0.34675 | 0.33950 | 0.32142 | 0.36848 |
| 0.1 | 0.05 | 0.31469 | 0.29794 | 0.26352 | 0.36848 |
| 0.05 | 0.02 | 0.56661 | 0.55174 | 0.49498 | 0.59898 |

So pruning is a genuine improvement, but it is a modest one. Csiszár (1982) is the classical source for linear codes achieving expurgated Slepian–Wolf exponents, which covers the $D'=0$ case. The target cites neither paper.

The target also does not compare with Kelly–Wagner Theorem 3, the only published achievable Wyner–Ziv exponent for discrete sources. So the headline "first lower bound for the DSBS beyond Kelly–Wagner's random binning" is unsupported as an *improvement* claim. It is only a different lower bound.

## Verification

- **Code** (all in `code/`, run with the repo `.venv`, which has mpmath and numpy; no scipy needed):
  - `referee_verify.py` produces `referee_verify_output.txt` in about 22 s. Its sections:
    - A: interval-arithmetic certificate of Claim 4;
    - B/C: the U-only thresholds and float crossovers;
    - D: MRRW-1 against Elias–Bassalygo;
    - E: the Claim 2 counterexample;
    - F: $F(\tfrac12,\tfrac D2)$ by ternary search, valid because the objective is convex in $s$;
    - G: the Claim 8 ratio.
  - `referee_claim5.py` produces `referee_claim5_output.txt` in about 60 s. It runs Claim 5 pruned and unpruned, the i.i.d. baseline, and all upper bounds on 12 $(p,D)$ pairs, 6 of them random with seed 20261213, at 5 rates each.
- **What the certificate establishes.** The interval run certifies the Claim 4 intervals: it uses outward-safe $h^{-1}$ by bisection, $q_R>p$, and $\delta_{\rm LP}$ from a lower bound on $h^{-1}(r)$. Claim 5 numerics are float grid minima, so they can only over-estimate the achievable bound. An absence of violations is evidence, not proof.
- **Hand checks.** These were re-derived line by line:
  - the identity $1-h(\frac{1+\tanh\theta}2)-\theta\tanh\theta/\ln2=-\log_2\cosh\theta$;
  - the $\ell_1$-move step $(t-r)_+\le2t$;
  - $\binom{k}{\lfloor k/2\rfloor}(p(1-p))^{k/2}\ge2^{-kB}/(k+1)$, using $2\sqrt{p(1-p)}=1/\cosh a$;
  - the per-parity bound of $V_n$ for a diameter-$2r$ set;
  - the derivative $\partial_\mu\nu=h'(\mu/\omega)-h'((D'-\mu)/(1-\omega))<0$ for $\mu>\omega D'$;
  - that the $\min\{\cdot,\tfrac12\}$ in $\nu$ is never active when $1-\omega\ge\delta_{\rm GV}>2D'$.
- **Not done.** No Lean (none was run, and the problem has `lean_status: pending`). Kelly–Wagner Theorem 3 (a sup–inf–sup–inf) was not evaluated for the DSBS either.

### Paper-worthiness (IEEE T-IT bar)
- **Correctness:** 4/5 after the repairs above.
- **Novelty:** 3/5.
  - Claims 3 and 4 are a one-line plug-in of MRRW into the prior reduction.
  - In Claim 5 the pruning and the $F(\tfrac12,\tfrac D2)$ limit look new.
  - The structured expurgated quantize-and-bin framework is in Haim–Kochman and Csiszár.
- **Significance:** 2–3/5. The result is a DSBS-only limiting regime. The exact exponent stays open at every rate, and there is no demonstrated improvement over Kelly–Wagner Theorem 3.
- **Exposition:** 3/5.
- **Verdict:** no Full Paper. A Note becomes possible only if all of the following are done:
  - (i) the repairs;
  - (ii) a Kelly–Wagner Theorem 3 evaluation showing strict improvement at some rate;
  - (iii) positioning against Haim–Kochman and Csiszár 1982;
  - (iv) the repository's Lean gate.

  As it stands, archive.

## Dead ends

- I tried to find a DSBS case where Claim 5's float value exceeds a valid upper bound, using random $(p,D)$ and rates spread over $(R_{\rm WZ},R_0)$. I found none (see Verification). This search cannot certify Claim 5. Its value lies in failing to refute it.
- My first attempt at a Claim 2 counterexample used small $D$ at $p=0.25$ and failed: time sharing is inactive for small $D$. That failure is what exposed the reversed $d_c$ direction in the target.

## References

- Target: `attempts/wyner-ziv-excess-distortion-exponent/2026-12-12-claude-opus-5-5-translate-codes-sandwich.md` and its `code/` (certify.py, sweep.py, alignment.py, wz_dsbs_bounds.py and their outputs). Prior: `2026-12-12-codex-new-r1-d.md`.
- B. G. Kelly and A. B. Wagner, "Reliability in source coding with side information," *IEEE Trans. Inf. Theory*, vol. 58, no. 8, 2012. **Version read:** arXiv:1109.0923v1 (5 Sep 2011): §I-B, §IV (7)–(10), Theorems 3–4. The journal version was not accessed. Per §I-B:
  - Arutyunyan–Marutyan (Haroutunian school, *Probl. Peredachi Inf.* 1989) studied Wyner–Ziv exponents, but those results "have recently been retracted";
  - Jayaraman–Berger (ISIT 1995, and Jayaraman's 1995 Cornell M.S. thesis) treated only the binning-error exponent.

  Neither of these was accessible to me, and neither was read.
- E. Haim and Y. Kochman, "On binary distributed hypothesis testing," arXiv:1801.00310v1 (31 Dec 2017). **Read:** §IV-C to §V (Lemma 1, Definition 16, Theorem 1, the §IV-E remark on Wyner–Ziv).
- I. Csiszár, "Linear codes for sources and source networks: Error exponents, universal coding," *IEEE Trans. Inf. Theory*, vol. 28, no. 4, 1982. Known from Haim–Kochman's citation [29]; not re-read.
- K. Marton, *IEEE Trans. Inf. Theory* 20(2), 1974; S. Ihara and M. Kubo, *IEICE Trans. Fundamentals*, 2000 (Gaussian Marton exponent). These are background only and were not re-read. The Marton statement used is the one in the problem file and in Kelly–Wagner (6).
- S. Watanabe, "Tight exponential strong converses for lossy source coding with side-information and distributed function computation," arXiv:2504.16380v1 (2025). Abstract read. It covers the strong-converse regime, a different regime.
- S. Watanabe, S. Kuzuoka, V. Y. F. Tan, "Non-asymptotic and second-order achievability bounds for coding with side-information," arXiv:1301.6467. Second-order, a different regime; not read in detail.
- N. Weinberger and N. Merhav, variable-rate Slepian–Wolf error and excess-rate trade-off (*IEEE Trans. Inf. Theory*, 2017). Lossless; not re-read.
- R. J. McEliece, E. R. Rodemich, H. Rumsey, L. R. Welch, *IEEE Trans. Inf. Theory* 23(2), 1977 (MRRW-1 form $r\le h(\tfrac12-\sqrt{\delta(1-\delta)})$).
- **Searches (2026-12-13):**
  - "Wyner-Ziv excess distortion exponent binary symmetric side information expurgated linear codes";
  - "Wyner-Ziv error exponent / excess-distortion exponent binary source structured codes 2018–2026";
  - "Merhav Wyner-Ziv coding exact error exponent excess distortion".

  No DSBS Wyner–Ziv excess-distortion exponent result with structured codes, MRRW converse or zero-excess sandwich was found beyond Haim–Kochman's remark. This does not establish priority.

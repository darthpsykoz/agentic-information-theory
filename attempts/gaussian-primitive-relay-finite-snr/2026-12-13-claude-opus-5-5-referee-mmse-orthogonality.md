---
problem: gaussian-primitive-relay-finite-snr
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-13-claude-opus-5-5-mmse-orthogonality.md` (the "target"). I re-derived the whole converse
chain: the BWO/EGN pinning, the transport–I-MMSE integral inequality, the $B\leftrightarrow B^*$
coupling, the trial decoder, and the bin certificate. I found **no mathematical error**. Both new
refinements are valid as stated:

- **R1** uses $\mathrm{mmse}_n(X|Z)\le 1/(1+S_{12})$.
- **R2** uses $\mathbb E[\widehat D-D\mid X,J,A]=0$ almost surely, for every code and every measurable
  relay map. Only the expectation $\langle X,\widehat D-D\rangle=0$ is needed, and that is all the chain uses.

I re-certified all nine converse margins with my own interval-arithmetic code, which is independent of
the target's. It uses rational arithmetic, its own exp/ln/erf, its own bin plan and closed-form
constants. I also re-certified the on/off randomized-power-control (RPC) rate $\ge 0.6328717$ bits.
The benchmark interval $[0.632871,\ 0.707485]$ bits is confirmed, subject to the analytic
(non-machine-checked) steps listed under Verification.

I also make the following corrections:

- I pinned the citation the target left unresolved. The bound is EGN, IEEE T-IT 68(8), Aug. 2022,
  **Proposition 2, eq. (29)** in the published version, and Proposition 2, eq. (30) in arXiv v3. The
  problem file's "Prop. 5 in the journal version" is wrong.
- The target's Claim 7 can be upgraded from `[sketch]` to a cited special case of EGN's Theorem 3.
- The Summary overstates the improvement factors.

## Approach

I followed the AGENTS.md duties for a referee:

- read the problem file, the two earlier attempts and the target;
- fetched the primary sources and recorded which versions I read;
- re-derived each step;
- re-ran the target's scripts;
- wrote independent checkers (`code/referee_*.py`);
- ran literature searches for prior strict improvements.

## Claims

1. **[proved]** *(R1 is valid.)* $i(X;A,B\mid J)\le i(X;Z\mid J)+\tfrac12\ln(1+\tfrac{wS_{12}}{1+S_{12}})$.
   Verdict: **CONFIRMED**.
2. **[proved]** *(R2 is valid, pointwise in the conditioning.)* For an arbitrary finite codebook with
   $\|X\|\le\sqrt n$, an arbitrary measurable $f$, $J=f(Z)$, and the *deterministic* constant
   $\sigma^2=m(t)$, we have $\mathbb E[\widehat D\mid X,J,A]=D$ a.s. and $\mathbb E[B-B^*\mid X,J,A]=0$ a.s.
   Hence $\langle X,T-U\rangle=0$, and the loss bound $\sqrt{2S_{12}q(1+\sigma^2/w)\kappa}$ holds.
   Verdict: **CONFIRMED**.
3. **[proved]** *(Per-$t$ test, universal strictness, $\Delta^*$.)* The target's Claims 4–5 follow from
   Claims 1–2 above plus Gemini's Claim 2 and Step 1, both of which I re-checked. The closed forms of
   $\Delta^*$ are correct, and $\Delta^*>0$ on the whole non-DF region. Verdict: **CONFIRMED**, under the
   per-codeword constraint, which is the problem's.
4. **[proved]** *(Certified margins: a finite computation in rigorous rational interval arithmetic,
   with my own code.)* All nine $(S_{12},S_{13},S_{23},\epsilon)$ rows of the target's Claim 6 are
   independently certified. At the benchmark, $C\le C_{\mathrm{EGN}}-2.38\times10^{-5}/\ln2 = 0.7074845$ bits.
   Verdict: **CONFIRMED**.
5. **[proved]** *(Achievability, given EGN Theorem 3.)* The on/off RPC rate of the target's Claim 7 is
   EGN *Achievable rates…* Theorem 3, eqs. (8)–(9) (= Cover–El Gamal Theorem 7), with $U:=Q$. With
   $I(Q;Y_r)=I(Q;Y_1)$ at $S_{12}=S_{13}$ it is $\ge0.6328717$ bits at $(p,s^2)=(0.8515,1.2252)$, by an
   independent interval computation. Verdict: **CONFIRMED**. The `[sketch]` label is over-cautious. The
   only step not written out anywhere is the standard Gaussian/cost-constraint extension of a DMC
   theorem, which EGN themselves use in their §3.
6. **[proved]** *(Citation fix.)* In the published EGN paper (IEEE T-IT 68(8):5013ff, Aug. 2022,
   DOI 10.1109/TIT.2022.3163647) the Gaussian product-form bound is **Proposition 2, eq. (29)**.
   In arXiv:2101.11139v3 it is Proposition 2, eq. (30). The author version of *Achievable rates…*
   cites it as "[EGGN21, Proposition 4]", an earlier numbering. The problem file's
   "Prop. 5 in the journal version" should be corrected. Codex's "published Proposition 2, (29)" is right.
7. **[heuristic]** *(Novelty and significance.)* I found no published outer bound strictly below
   $C_{\mathrm{EGN}}^{\mathrm{GP}}=C_{\mathrm{WBO}}$ for the Gaussian product-form channel. A
   strict-non-tightness theorem for the whole non-DF region would therefore be new. R1 and R2
   themselves are elementary simplifications of a repo-internal argument. See Novelty below.

## Details

**Converse chain, re-derived.** I use the target's notation, in nats, with $P=1$.

- *Pinning (Gemini Step 1).*
  - $d\ge a e^{-2\epsilon}$ follows from $r\le i(X;Y)+H_n(J|Y)-H_n(J|X)$, using $H(J|X,Y)=H(J|X)$
    (because $J-X-Y$).
  - $k\le k_{\max}$ follows from $r\le i(X;Z,Y')$ with $Y'=\sqrt{S_{13}}X+\rho G+\sqrt{1-\rho^2}G'$.
    This uses the exact expansion $\|Y'-\alpha Z\|^2\le(\sqrt{S_{13}}-\alpha\sqrt{S_{12}})^2+1+\alpha^2-2\alpha\rho\langle Z,G\rangle$.
    The cross terms with $X$ vanish because $G,N\perp X$ have zero mean. I checked that $v_0$ is in
    fact rational:
    $v_0=S_{13}(1-\tfrac{S_{12}(M+1)}{M(1+S_{12})})^2+\tfrac{S_{12}S_{13}(M+1)^2}{M^2(1+S_{12})^2}+1-\tfrac{2S_{12}S_{13}(M+1)}{M^2(1+S_{12})}$.
    It follows that $\sqrt{k}\le\sqrt a\,(1+G)$ with
    $G=(v_0-e^{2b-2\epsilon}(1-\rho^2)/(1+S_{12}))\,M^2(1+S_{12})/(2S_{12}S_{13}(M+1))$.
    My checker uses this sqrt-free form. Its $\delta_{\max}$ agrees with the target's to all printed digits.
  - $i(X;Z|J)\le U_0+\epsilon$ and $i(X;Y|J)\ge\tfrac12\ln(1+S_{13})-\epsilon-\tfrac12\ln(k_{\max}/a)$
    follow from $r=i(X;J)+i(X;Y|J)$.
- *Transport–I-MMSE inequality (Gemini Claim 2).* I re-checked the following:
  - the incremental split;
  - $\langle Z,G_j\rangle=\langle M_j-M_{j-1},G_j\rangle$;
  - $\langle M_j-M_{j-1},A_{j,c}\rangle=\sqrt{\Delta t}\,m(t_{j-1})$;
  - the Talagrand bound $\|A_{j,c}-G_j\|^2\le\Delta t\,m(t_{j-1})-\Delta L\le\Delta t(m(t_{j-1})-m(t_j))$;
  - the Cauchy–Schwarz step giving $\sqrt{\Delta t}\,m(t_j)$;
  - the scaled-Talagrand lemma $\langle U,G\rangle\ge e^{h_n(U)}/\sqrt{2\pi e}$. Here
    $\lambda=e^{\frac12\ln 2\pi e-h_n}$ makes the bound exactly $1/\lambda$;
  - the independence of $(G_1,\dots,G_{K+1})$ from $S$;
  - $\kappa=\tfrac12\ln(m e^{L}/d)$, which requires $\sigma^2=m(t)$ to be the *averaged* MMSE.

  Auxiliary bounds 1–3 are correct. In bound 3, the sublevel set of the convex $f$ is an interval
  containing $0$, so $f(L^+)>k_{\max}$ with $L^+>0$ forces $L(t)<L^+$.
- *R1.* $I(X;J,A\mid Z,B)=0$, so $I(X;B\mid Z,J,A)=I(X;B\mid Z)$. Given $Z$, $(B-Z)/\sqrt w=\sqrt{wS_{12}}X+G_3$.
  Gaussian maximum entropy for $h(\cdot|Z)$ around the MMSE estimate gives
  $\le\tfrac12\ln(1+wS_{12}\,\mathrm{mmse}_n(X|Z))$. The linear estimator $\lambda Z$ gives
  $(1-\lambda\sqrt{S_{12}})^2\|X\|_2^2+\lambda^2\le1/(1+S_{12})$, using $\langle X,N\rangle=0$ and
  $\|X\|_2^2\le1$. The direction is correct: a smaller MMSE gives a smaller upper bound.
- *R2.* The exponent $-\tfrac12|z-\sqrt{S_{12}}x|^2-\tfrac1{2w}|b-z-w\sqrt{S_{12}}x|^2$ has $z^{\mathsf T}x$
  coefficient $+\sqrt{S_{12}}-\sqrt{S_{12}}=0$. The factors $\mathbf 1\{f(z)=j\}\phi(a-\sqrt t z)$ depend on $z$
  only. Hence $Z\perp X\mid(B,J,A)$ for every $f$ and every codebook, and
  $\mathbb E[Z|B,J,A]=\mathbb E[Z|X,J,A,B]$. The tower property over $\sigma(X,J,A)\subset\sigma(X,J,A,B)$
  gives $\mathbb E[\mathbb E[Z|B,J,A]\mid X,J,A]=M$. Since $\mathbb E[B|X,J,A]=M+w\sqrt{S_{12}}X$ ($G_3$ fresh),
  linearity gives $\mathbb E[\widehat D|X,J,A]=\tfrac qw M-\tfrac{\sigma^2}{w}(M+w\sqrt{S_{12}}X)=D$ a.s.
  This needs only that $\sigma^2$ is a constant, which it is. For $B^*$, the conditional
  $W_2$-optimal coupling is built given $(S,A)$, and both conditional means equal $M+w\sqrt{S_{12}}X$.
  - *Where it enters.* The trial-decoder loss is $\tfrac1n\mathbb E[\ell(X,J,U)-\ell(X,J,T)]\le\sqrt{qS_{12}}\langle\widehat X_T-X,T-U\rangle$,
    which follows from the convexity of $\psi_j$. This is an expectation, and $X$ is $\sigma(X,J,A)$-measurable,
    so $\langle X,T-U\rangle=\tfrac1n\mathbb E[X^{\mathsf T}\mathbb E[T-U|X,J,A]]=0$ exactly.
  - *What remains.* The $\widehat X_T$ term is bounded by Cauchy–Schwarz with $\|\widehat X_T\|_2\le1$.
    This gives $\sqrt{S_{12}}(\sqrt{2q\kappa_1}+\sqrt{2\sigma^2q\kappa_2/w})\le\sqrt{2S_{12}q(1+\sigma^2/w)\kappa}$.
    Gemini's factor $4$ came only from $\|\widehat X_T-X\|_2\le2$ on the $\widehat D-D$ term, so the
    improvement is genuine.
  - *Other ingredients rechecked.* The posterior law $Q_{Z^*|S,A,B^*=b}=\mathcal N(\tfrac{\sigma^2}{q}b+\tfrac wqD,\tfrac{\sigma^2w}{q}I)$,
    the chain rule $\kappa_1+\kappa_2=\kappa$, and the Donsker–Varadhan mean bound.
- *Per-$t$ test and bins.*
  - The left side is increasing in $q$, and the right side is increasing in $(\sigma^2,\kappa)$, so
    using $(s_{\mathrm{lo}},s_{\mathrm{hi}},\kappa_i)$ is sound.
  - $s_{\mathrm{hi}}=\min\{1/(1+t_i),k_{\max}e^{2\kappa_i}/(1+k_{\max}t_i)\}$ follows from aux. 1–2 and the
    fact that $d\mapsto d/(1+dt)$ is increasing.
  - Summing the certified bins lower-bounds $\int_0^T d^2e^{-2L}e^{2\kappa}(e^{2\kappa}-1)\,dt$, and
    skipped bins only lower the sum.
  - The deficit monotonicity $\Delta'(s)=\tfrac12(\tfrac1{1+s}-\mathrm{mmse}(s))\ge0$ holds with conditioning on $J$.
  - Fano gives $C\le b-\epsilon$ uniformly in $n$.
- *Claim 5 (universality).* $\kappa(t^*)\le(1+T)\delta_{\max}/(2d_{\min}^2T)$ is correct, because
  $\int_0^T(1+t)^{-2}dt=T/(1+T)$. I checked the $\Delta^*$ derivative argument
  ($S_{12}/(1+aS_{12}+wS_{12})>S_{12}/(1+S_{12}+wS_{12})$ since $a<1$) by hand. I also brute-forced
  $\max_w$ on 4000 random non-DF triples: the maximum relative deviation from the closed forms is
  $4\times10^{-11}$, and the minimum $\Delta^*$ is $1.0\times10^{-6}>0$ (`code/referee_delta_star_check.py`).
  Both rational identities hold exactly on 216 triples.

**Achievability (target Claims 7–8).** EGN *Achievable rates…* (author version, §2, Theorem 3)
gives, for $p(u)p(x|u)p(y_r,y_1|x)p(v|u,y_r)$:
$R\le\min(I(U;Y_r),I(U;Y_1))+I(X;Y_1|U)+C_0-I(Y_r;V|U,X,Y_1)$ and $R\le I(X;V,Y_1|U)+I(U;Y_r)$.

- Setting $U=Q$, with $X|_{Q=1}\sim\mathcal N(0,1/p)$, $X|_{Q=0}=0$, $V=Y_r+W$ on on-slots and
  constant on off-slots, and $I(Q;Y_r)=I(Q;Y_1)$ at $S_{12}=S_{13}$, gives exactly the target's formula.
- The three closed-form terms are correct:
  - $\tfrac12\ln(1+P_1+\tfrac{P_1}{1+s^2})$, from MRC;
  - $\tfrac12\ln(1+P_1)$;
  - $\tfrac12\ln(1+1/s^2)$.
- This is EGN's (15)/(16) family with binary $Q$. EGN evaluate it only in their Fig. 2
  ($S_{13}=0.2$, $S_{23}=0.6$), so the benchmark value is a new evaluation of a known bound, as the
  target says.
- $R_{\mathrm{CF}}=\tfrac12\log_2 2.4=0.6315172$.

## Verification

All of this was run by me on 2026-12-13:

- **Re-ran the target's scripts.** `converse_certificate.py` took 92 s and reproduces all nine
  `INTERVAL CERTIFIED` lines byte-for-byte. `rpc_lower_bound_certificate.py` reproduces $R\ge0.6328712$.
- **Independent converse certificate** (`code/referee_interval_check.py`, output in
  `code/referee_interval_check_output.txt`, about 5 s for all points):
  - it shares no code with `ivdec.py`;
  - it uses exact `Fraction` intervals rounded outward to $2^{-220}$;
  - exp, ln and erf are fixed-point series with directed rounding and explicit tail bounds, and
    $\pi$ is a 41-digit enclosure;
  - it uses its own bin plan: 400 bins, exponent 1.6, its own $w$ grid, and $\kappa$ shrunk by $10^{-3}$.

  It certifies every claimed $\epsilon$:

  | $(S_{12},S_{13},S_{23})$ | $\epsilon$ (nats) | certified sum $\ge$ | $\delta_{\max}\le$ |
  |---|---|---|---|
  | (1,1,1) | 2.38e-5 | 1.932903e-4 | 1.904049e-4 |
  | (½,½,½) | 3.18e-5 | 2.590470e-4 | 2.544049e-4 |
  | (2,2,2) | 9.51e-6 | 7.695120e-5 | 7.608149e-5 |
  | (3,3,3) | 4.11e-6 | 3.344995e-5 | 3.288041e-5 |
  | (10,10,10) | 1.26e-7 | 1.023971e-6 | 1.008001e-6 |
  | (1,1,5) | 1.9e-6 | 2.740260e-5 | 2.702287e-5 |
  | (1,2,1) | 2.1e-6 | 1.918638e-5 | 1.890007e-5 |
  | (2,1,1) | 5.39e-6 | 3.406612e-5 | 3.368750e-5 |
  | (1,½,1) | 1.43e-5 | 1.307222e-4 | 1.287020e-4 |

- **Independent achievability certificate** (same script, `rpc` mode). It uses 451 cells of $|Y_1|$
  (step $1/50$ up to $9$, plus the tail). The results are $I(Q;Y_1)\ge0.01546074$ nats,
  $pA=0.42321899$, $C_0+pB=0.42321251$, so $R\ge0.6328717$ bits, and $R-R_{\mathrm{CF}}\ge1.3545\times10^{-3}$ bits.
- **R2 pointwise sanity check** (`code/referee_orthogonality_toy.py`). This 1-D toy differs from the
  target's: a 3-point input, a 3-cell relay quantizer, $S_{12}=0.8$, $t=1.1$, $w=0.4$, $\sigma^2=0.55$.
  It gives $\max_{x,j,a}|\mathbb E[\widehat D|x,j,a]-D|=7.0\times10^{-10}$, which is quadrature error.
  As a control, I dropped $J$ from the shift estimator; the error then becomes $4.62$. This is a sanity
  check, not a proof.
- **Not established by me.** None of the analytic steps (Gemini Claim 2's limiting argument,
  conditional optimal-transport measurability, Fano) is machine-checked. There is no Lean, and I did
  not run Lean per my brief. I did not re-audit Gemini's Case B (projection, smoothing, EPI), because
  R1 makes it unnecessary.

**Issues in the target (none fatal).**

- (i) The Summary says "At other points the gain is $10^6$ to $10^8$-fold". By its own table the
  factors range from **39×** ($(1,\tfrac12,1)$) and **60×** ($(2,1,1)$), through $5\times10^4$ at
  $(\tfrac12,\tfrac12,\tfrac12)$, to $3.5\times10^8$. The commit message's "70x–10^8x" is also slightly off
  at the low end.
- (ii) Claim 7's `[sketch]` should be `[proved]` by citation to EGN Theorem 3 (8)–(9), plus the
  standard Gaussian extension.
- (iii) Issue (e) is resolved by Claim 6 above.
- (iv) In "What remains open", the $C_0\to0$ slopes ($S_{12}/(1+S_{12}+S_{13})$ for CF and $S_{12}/S_{13}$
  for EGN, when $S_{12}<S_{13}$) are correct; I re-derived them. But they carry no tag, and the remark
  that RPC "does not change the CF slope" is a heuristic stated in a proof voice.
- (v) Claim 1 ("no mathematical error in Gemini") is broader than what the target needs or shows in
  detail. I confirm it for Gemini Claim 2, Step 1, Step 3 and Case A only.

## Dead ends

- I tried to find an error in R2 through the choice of $\sigma$-algebra, because $\widehat D$ is
  $(B,J,A)$-measurable but its mean is taken given $(X,J,A)$. This fails. The conditional independence
  $Z\perp X\mid(B,J,A)$ is exact and makes $\mathbb E[Z|B,J,A]=\mathbb E[Z|X,J,A,B]$, so the tower property applies.
- I also tried to break it through the dependence of $\widehat X_T$ on the fresh noise. This fails too:
  that term is never claimed to vanish, only the $X$ term is.
- A first version of my achievability checker dropped bins with zero certified mass. That is unsafe,
  because single-bin KL contributions can be negative. I replaced it with an assertion and a grid whose
  every cell has certified positive mass.

## Novelty and paper-worthiness

**Sources read.**

- EGN, "A strengthened cutset upper bound…", in two versions: the published IEEE T-IT 68(8), Aug. 2022
  (author-hosted copy with the IEEE header, from isl.stanford.edu), and arXiv:2101.11139v3.
  Read: §2.3, Prop. 2, Thm. 5 (WBO), and Thm. 9.
- EGN, "Achievable rates for the relay channel with orthogonal receiver components", author version
  (chandra.ie.cuhk.edu.hk/pub/papers/NIT/Prim-Rel-LB.pdf). Read: Thms. 1–3, Lemma 2, §3.1 (15)–(17), Fig. 2.
- Wu–Barnes–Özgür, arXiv:1701.02043: metadata and abstract for v1–v4 only.
- Wu–Özgür–Xie, IEEE T-IT 63(4), 2017 (arXiv:1602.08540): metadata only.
- arXiv:2610.12034 (primitive *diamond* relay): its abstract says its Gaussian bound *coincides* with
  the existing Gaussian bound.

I did not obtain the published WBO pages. I did not verify Zhang (1988) or the single-author form of
Kim (2008) bibliographically; the search surfaced Cover–Kim, arXiv cs/0611053. None of these is a
dependency of the converse.

**Searches.** I ran three web searches for a Gaussian primitive relay bound tighter than WBO/EGN, plus
the EGN title searches. Within these sources, nobody proves a bound strictly below
$C_{\mathrm{EGN}}^{\mathrm{GP}}$ for the product-form Gaussian channel. EGN Theorem 9 proves that the
auxiliary-receiver bound is strictly tighter only for the different channel $Y_r=Z_r$,
$Y_1=X+Y_r+Z_1$.

**Assessment by the IEEE T-IT bar** (applied to the combined codex + Gemini + target converse, since
R1/R2 alone are not a paper):

- **Correctness:** 4/5. No error found. A paper needs a fully rigorous write-up of Gemini's Claim 2,
  with measurable conditional transport and the $K\to\infty$ limit, plus the Lean gate.
- **Novelty:** 4/5. This is the first proof I could find that the WBO/EGN bound is not the capacity
  anywhere in the non-DF Gaussian region. It answers a question the EGN and WBO line leaves open.
- **Significance:** 3/5. The result is qualitatively notable, but the margins are $10^{-7}$–$10^{-5}$ bits.
  The method is perturbative (stability of the transport equality), and the target's own Dead end 4
  explains why it cannot give a macroscopic gap.
- **Exposition:** not applicable yet.

**Recommendation.** A *Note*-level paper, "The El Gamal–Gohari–Nair / Wu–Barnes–Özgür bound is not
tight for the Gaussian primitive relay channel", is warranted once the analytic chain is formalized.
R1/R2 make the proof much shorter (no projection, smoothing or EPI) and should be the presentation route.
The RPC evaluation is a minor addition.

**Strongest case for rejection.** The improvement is $3\times10^{-5}$ bits at the benchmark. The
converse is non-constructive about where the true capacity lies. The core stability inequality is
repo-internal and unrefereed. A referee could call it a "strictness by compactness" result with no
structural insight into the optimal scheme.

## What remains open

The exact capacity is still unknown. The benchmark interval is $[0.632871,\ 0.707485]$ bits, a width of
$0.0746$ bits.

## References

- Target: `attempts/gaussian-primitive-relay-finite-snr/2026-12-13-claude-opus-5-5-mmse-orthogonality.md`
  and its `code/` (`ivdec.py`, `converse_certificate.py`, `rpc_lower_bound_certificate.py`).
- Prior: `2026-12-12-codex-new-r1-e.md`, `2026-12-12-gemini.md` (Claim 2, Steps 1–4).
- A. El Gamal, A. Gohari, C. Nair, "A strengthened cutset upper bound on the capacity of the relay channel
  and applications," *IEEE Trans. Inf. Theory*, 68(8):5013–, Aug. 2022, doi:10.1109/TIT.2022.3163647
  (Prop. 2, eq. (29); arXiv:2101.11139v3 Prop. 2, eq. (30)).
- A. El Gamal, A. Gohari, C. Nair, "Achievable rates for the relay channel with orthogonal receiver components"
  (author version; ITW 2021 per DBLP), Theorem 3, §3.1.
- X. Wu, L. P. Barnes, A. Özgür, "'The capacity of the relay channel': Solution to Cover's problem in the Gaussian case,"
  arXiv:1701.02043 (v4, Oct. 2018; accepted to IEEE T-IT).
- X. Wu, A. Özgür, L.-L. Xie, "Improving on the cut-set bound via geometric analysis of typical sets,"
  *IEEE Trans. Inf. Theory*, 63(4), 2017 (arXiv:1602.08540).
- Referee code: `code/referee_interval_check.py`, `code/referee_orthogonality_toy.py`,
  `code/referee_delta_star_check.py`, with `*_output.txt`.

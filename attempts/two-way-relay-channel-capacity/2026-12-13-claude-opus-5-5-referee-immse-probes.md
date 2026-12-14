---
problem: two-way-relay-channel-capacity
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-13-claude-opus-5-5-immse-probes.md` (the "target"). I re-derived the whole
strict-converse chain from scratch: the codex architecture of `2026-12-12-codex-new-r1-a.md`,
the audit tightenings of `2026-12-12-claude-opus-5-5-audit-and-bounds.md`, and the target's
general design with P1–P3. I found no mathematical error in any step that the certified numbers
depend on.

I re-certified all six rows of the target's Claim 7 with my own exact-rational, outward-rounded
interval code. That code is written from the text of Claim 5 and does not use `ivdec.py`.
In particular, $C_{\rm sym}(1)\le\tfrac12-2.2795\times10^{-7}$ bits.

Claim 8 (Ghasemi-Goojani–Behroozi) has the right conclusion, but its formula is mislabelled as the
region's best symmetric rate. It is only an upper bound, and it is attained only for
$S\ge2/\sqrt3$. At $S=1$ the published region contains no positive symmetric rate at all.

Three smaller labelling and precision issues are listed below. None affects a certified number.

## Approach

1. I read AGENTS.md, the template, the problem file, the three earlier attempts and all the code.
2. I re-derived every inequality in my own notation. For each step I state below its hypothesis and
   the direction of the inequality.
3. I checked primary sources: Guo–Shamai–Verdú (Thm 1 and 2), Ghasemi-Goojani–Behroozi (§IV,
   Thm 2, (9)–(12)), and the Nam–Chung–Lee arXiv record. I also searched for a published strict
   TWRC converse.
4. I wrote two scripts. `code/referee_interval_recertify.py` is an independent interval
   certificate (stdlib `fractions`, dyadic outward rounding at $2^{-320}$, rigorous series and
   `isqrt` brackets). `code/referee_ggb_check.py` checks Claim 8.

Units: nats; $C(t)=\tfrac12\ln(1+t)$, $b=1+S$, $c=C(S)$, $h_0=\tfrac12\ln(2\pi e)$, $H=(Y_R^n,D)$,
$D=(Y_A^n,Y_B^n)$.

## Claims

1. **[proved]** (Converse chain, general design.) Claim 5 of the target holds for every
   deterministic causal code in the problem's model under expected average-power constraints.
   Every step was re-derived (Details §1). **Verdict: CONFIRMED.**
2. **[proved]** (P1, I-MMSE probe lemma, target Claim 2.) Correct as stated. Its hypotheses hold:
   given $H=h$, $V$ takes finitely many values, so $\mathbb E\|V\|^2<\infty$, which is the
   hypothesis of GSV Theorem 2. **Verdict: CONFIRMED.**
3. **[proved]** (P2, weighted-difference dependence bound, target Claim 3.) Both the posterior
   exponent $-(1-2\beta\gamma)\langle x_A,x_B\rangle$ and the covariance inequality
   $-C\le s/(2(1+\beta)^2)$ are correct. The latter is in fact algebraically equivalent to
   $-C\le(V_A+V_B)/2$. **Verdict: CONFIRMED.**
4. **[proved]** (P3, noise replacement, target Claim 4.) Both directions are correct, including
   $\mathbb E\|s(U')\|^2\le n$ (conditional Jensen), the Donsker–Varadhan step for nonnegative
   unbounded $g$, and the mixture-convexity bound $\mathbb E_DD(p_D\|q_D)\le I(Q;D|M)\le n\eta$.
   **Verdict: CONFIRMED.**
5. **[proved; finite computation in exact-rational interval arithmetic]** (Re-certification of
   target Claim 7.) All six rows reproduce. At the target's designs the largest $x$ that still
   certifies exceeds the stated $x$ by 2–4%, so the stated values are not at the edge
   (table in Details §5). **Verdict: CONFIRMED.**
6. **[proved]** (Target Claim 8, corrected.) The region (12) of Ghasemi-Goojani–Behroozi never
   beats $\tfrac12\log_2(\tfrac12+S)$ at the symmetric point. That conclusion is correct. But
   $\tfrac12\log_2\frac{S+\alpha^\ast(1+S)}2$ is the region's best symmetric rate only for
   $S\ge2/\sqrt3$; below that it is merely an upper bound.
   - For $S<1$ every $\mathcal R_1(\alpha)$ is empty, because the $R_2$ bound is negative.
   - At $S=1$ the only nonempty region is $\alpha=1$, which gives symmetric rate $0$, not $0.136$.

   **Verdict: CONFIRMED-WITH-REPAIRS** (wording only; the conclusion stands).
7. **[proved]** (Label and precision issues; none affects a certified number.)
   - (a) The target's Claim 1(a) diagnostic ("the $m$-copy probe costs $G^4/256$ in $x^\ast$") is
     an asymptotic comparison. It belongs under `[sketch]`, not `[proved]`.
   - (b) The sketched margin $G_0^2/(4b^2S)$ in target Claim 6 drops the $-G\gamma^2/2$ term of
     $G/(2K)=G\gamma/(2(1+\gamma))$. To leading order the margin is $G_0^2/(4(b^2S+2G_0))$; at $S=1$
     this is 7% smaller. It is asymptotically equivalent as $S\to0$ and as $S\to\infty$.
   - (c) The "previous certified gaps" in the target's factor column come from the audit's
     round-to-nearest `decimal` computation, not an interval certificate. The target concedes this
     in Claim 1(b). The margins there are huge, so I do not dispute those numbers, but the column
     compares an interval certificate with a non-interval one.
8. **[heuristic]** (Novelty and paper-worthiness.) Details §7.
   - The qualitative result "the cut-set bound is strictly loose for the symmetric full-duplex
     Gaussian TWRC at every $S>0$" is, as far as I could find, not in the literature.
   - P1–P3 are standard tools (GSV I-MMSE monotonicity, Talagrand, Polyanskiy–Wu-style score
     bounds) applied to a new chain.
   - The result is Note-level at best: it is qualitative strictness with gaps of at most
     $2.3\times10^{-7}$ bits.
   - I recommend *not* merging it into `paper/gaussian-primitive-relay-strict-converse/` at this time.

## Details

### 1. The chain, step by step (hypothesis → conclusion)

Code: deterministic $f_{A,i}(M_A,Y_A^{i-1})$, $f_{B,i}(M_B,Y_B^{i-1})$, $f_{R,i}(Y_R^{i-1})$, with
$\tfrac1n\sum_i\mathbb E X_{u,i}^2\le S$. Hence $X_A,X_B$ are functions of $(M,D)$, and
$X_{k,i}$ is $(M_k,D^{i-1})$-measurable.

- **Deficit bookkeeping.** $h(Y_k^n)\le n(h_0+c)$ (max-entropy plus Jensen on relay power), and
  $h(Y_k^n|M)\le h(Y_k^n|M_k)-n(c-x)$. Given $(M,Z_R^n)$, $D$ is a causal translate of the two
  downlink noises, so $h(D|M,Z)=2nh_0$. Hence $\eta=I(Z;D|M)/n\le2x$. ✓
- **Chronological expansion.** $h(Y,D|U)=L(Y|U)+2nh_0$, because $Z_{A,i},Z_{B,i}$ are independent
  of $(Y^i,D^{i-1},M)$ and $X_{R,i}=f(Y^{i-1})$. Also $L(Y|M)=nh_0$. ✓
- **Dependence.** Conditioning on $(\text{past},M_k)$ makes $X_{k,i}$ known, so
  $c-x\le C(S-p)$ and $p\le b(1-e^{-2x})$.
  - $\bigl|\sum_i\mathbb E X_{A,i}X_{B,i}\bigr|=\bigl|\sum_i\mathbb E[\mathbb E(X_{j,i}|\text{past},M_k)X_{k,i}]\bigr|\le n\sqrt{Sp}=n\kappa$.
  - $I(M;H)=L(Y)-nh_0\le nC(2S+2\kappa)$.
  - Message independence gives $I(M_A;M_B|H)=I(M_A;H|M_B)+I(M_B;H|M_A)-I(M;H)\ge nG$. ✓
- **(i)** $(Y,T)\mapsto(W,T)$, $W=Y+\lambda T$, has unit Jacobian. In the expansion of
  $h(W,T,D)$, $(W^{i-1},T^{i-1})$ recover $Y^{i-1}$, so each downlink term is $2h_0$.
  Also $h(T|H)=nh_0+J$, because given $(H,M)$ the probe is a known shift of $N$.
  Then $L((W,T))=L(Y)+nh_0+J\le L(W)+\sum_ih(T_i|W_i)$, where the inequality drops conditioning. ✓
- **(ii)** $T_1-\alpha W_1=c_AX_A+c_BX_B-\alpha Z+(1-\alpha\lambda)N_1$. I re-expanded this:
  $\lambda\sqrt\gamma=t\gamma=e$, which gives the target's $c_A,c_B$. $Z_i,N_{1,i}$ are
  independent of $(X_{A,i},X_{B,i})$. The coefficients $c_A^2,c_B^2\ge0$ multiply the power
  constraints, the cross term is bounded by $|c_Ac_B|\kappa$, and Jensen over $i$ finishes it.
  Check: at $\beta=0,t=b,\mu=1,\gamma=d/b$ this reproduces the audit's $\tilde u$. ✓
- **(iii)** $L(W_1|M_A)$: given $(M_A,D^{i-1})$ the term $(1+e)X_{A,i}$ is known. The remainder has
  second moment $(1-\beta e)^2\mathbb EX_{B,i}^2+v$. Jensen gives the bound. ✓
- **(iv)** $h(W_1,D|M)=h(D|M)+h(Z+\lambda N_1|M,D)\ge(2nh_0+n\eta)+(\tfrac n2\ln(2\pi ev)-n\eta)$.
  This uses the Markov chain $Z+\lambda N\to Z\to D$ given $M$. ✓
- **(v)** $I(M_B;W_1,D|M_A)\ge I(M_B;Y_A^n|M_A)\ge n(c-x)$. ✓
- **Combination.** I recomputed
  $h(W_1,D)\ge[L(W_1)-L(W_1|M_A)]+I(M_B;W_1,D|M_A)+h(W_1,D|M)$, using
  $\sum_iI(M_A;D_i|W^i,D^{i-1})\ge0$. With $h(Y,D)=L(Y)+2nh_0$ this gives exactly
  $J_1\le h(W_1/\sqrt v|D)-h(Y|D)+nx+\tfrac n2\ln(uL_f)$, with
  $L_f=((1-\beta e)^2S+v)/b$. Arm 2 is the mirror image and has the same $u,L_f$. ✓
- **Midpoint.** Both fresh arms use a common $Q'$. Each entropy depends only on the law of its own
  arm given $D$, so this coupling is admissible.
  - Arm $\ell$ equals mid $\pm\delta$ with mid $=a(X_A+X_B)+Q'$ and
    $\delta=\frac{e(1+\beta)}{2\sqrt v}(X_A-X_B)$; both re-expanded.
  - $\ln q+\tfrac12\|\cdot\|^2$ is a log-MGF, hence convex. Gibbs gives
    $\sum_\ell h\le 2h(\text{mid}|D)+\mathbb E\|\delta\|^2$.
  - Degradation: $h(aS+Q'|D)=n\ln a+h(S+Q'/a|D)\le h(S+Q'|D)$ for $a\le1$, because
    $I(S;S+\sigma Q'|D)$ decreases in $\sigma$.
  - $\mathbb E\|X_A-X_B\|^2\le2n(S+\kappa)$. ✓
- **Noise replacement (P3).** Details §4. It is applied as an upper replacement to each $W$ arm
  and a lower replacement to $Y'$, which is the right pairing of directions. Total:
  $J_1+J_2\le2nr(x)$. ✓
- **Probe step (P1+P2).** $nG\le I(M_A;M_B|H)\le I(M;P|H)+I(M_A;M_B|H,P)\le(J_1+J_2)K$.
  - The first term uses conditional independence of $T_1,T_2$ given $(M,H)$.
  - The second term uses
    $\mathbb E\,\mathrm{Var}(V_\ell|H,T_1,T_2)\le\mathrm{mmse}(V_\ell|H,T_\ell)\le2J_\ell/\gamma$. ✓
- **Monotonicity and rates.** $G$ decreases in $x$. $u$, the mid term and $R$ increase in $x$ for a
  fixed design. In the certificate the DV parameter $\lambda=\sqrt{2x^\ast}$ is a fixed number,
  and $\sigma^2_\lambda(\eta)$ increases in $\eta\le2x^\ast$. So failure at $x^\ast$ excludes every
  code deficit $\le x^\ast$. Fano then gives $x_{\rm code}\le c-R\ln2+o(1)$. ✓

Scope remarks (not errors):
- The posterior factorization and the downlink identity $h(D_i|\cdot)=2h_0$ use deterministic
  relay and terminal maps, which is exactly the problem's model.
- Expected (not per-codeword) power is used throughout, which also matches the model.

### 2. P1 against the primary source

GSV (arXiv cs/0412108 v1; IEEE T-IT 51(4), 2005) Theorem 2 states: for $N$ standard Gaussian
independent of $X$ and every $P_X$ with $\mathbb E\|X\|^2<\infty$,
$\frac{d}{d\,\mathrm{snr}}I(X;\sqrt{\mathrm{snr}}HX+N)=\tfrac12\mathrm{mmse}(\mathrm{snr})$
(eq. (22)). The target applies it with $H=I$, conditionally on $H=h$, to a finitely-valued $V$.

$I(s)$ is Lipschitz on $[0,\gamma]$ because its derivative is at most $\tfrac12\mathbb E\|V\|^2$,
and $I(0)=0$. So $I(\gamma)=\tfrac12\int_0^\gamma\mathrm{mmse}$. MMSE is non-increasing because
lower SNR is a degraded observation. Hence $\gamma\,\mathrm{mmse}(\gamma)\le2I(\gamma)$, and
averaging over $h$ preserves the inequality. $J=I(V;T|H)$ holds because $M\to V\to T$ given $H$.
Every direction is correct.

### 3. P2

The probe likelihood $\exp(-\tfrac12\|T_\ell-\sqrt\gamma(\cdot)\|^2)$ contributes
$+\gamma\beta\langle x_A,x_B\rangle$ per probe. The uplink contributes $-\langle x_A,x_B\rangle$.
The exact identity $D(q\|r)+D(r\|q)=-(1-2\beta\gamma)C$ holds because $q$ and $r=q_Aq_B$ share
marginals. With $V=V_A+V_B$ and $s=(1+\beta^2)V-4\beta C$, the inequality
$2(1+\beta)^2(-C)\le s$ rearranges to $-2C(1+\beta^2)\le(1+\beta^2)V$, i.e.
$-C\le V/2\Leftarrow|C|\le\sqrt{V_AV_B}$. It needs $1-2\beta\gamma\ge0$, which is asserted.

### 4. P3

- **Coupling.** Couple $Q$ and $Q'$ conditionally on $(M,D)$ by Talagrand $T_2$, which is valid
  whenever $D(P_{Q|M,D}\|\mathcal N)<\infty$ a.s. Then
  $\mathbb E_{M,D}D(P_{Q|M,D}\|\mathcal N)=I(Q;D|M)$, because $Q\perp M$ and $Q\sim\mathcal N(0,I)$.
  For $W$, $Q=(Z+\lambda N)/\sqrt v$ and $I(Q;D|M)\le I(Z;D|M)$.
- **Upper direction.** The tangent at $U'$ gives
  $\ln q(U)\ge\ln q(U')+\langle s(U'),U-U'\rangle-\tfrac12\|U-U'\|^2$; I re-derived this from
  convexity of $\ln q+\tfrac12\|\cdot\|^2$. With $s=-\mathbb E[Q'|U',D]$ and
  $\mathbb E\|s(U')\|^2\le n$, this gives $n(\sqrt{2\eta}+\eta)$.
- **Lower direction.** Cross-entropy to entropy costs $\mathbb E_DD(p_D\|q_D)\le n\eta$, by joint
  convexity over the common $M|D$ mixture. Then apply DV with $g=\lambda\|s\|^2\ge0$ and
  $\mathbb E e^{\lambda\|s(U')\|^2}\le(1-2\lambda)^{-n/2}$. This gives
  $n(\sqrt{2\eta\sigma^2}+2\eta)$. ✓

### 5. Independent re-certification

`code/referee_interval_recertify.py` uses stdlib only and runs in 0.5 s. It encloses every quantity
of target Claim 5 from the text. Exact rationals are rounded outward to $2^{-320}$ after each
operation. Bounds are rigorous:
- $\ln$: atanh series with separately rounded lower and upper partial sums plus a geometric tail;
- $\sqrt{\ }$: `isqrt` bracket;
- $1-e^{-y}$: alternating-series bracket;
- $|c_Ac_B|$: case split.

The DV parameter is the fixed rational $\lambda=\lfloor\sqrt{2x}\rfloor_{2^{-320}}$. The script
asserts $2\beta\gamma\le1$, $a\le1$ and $0<\lambda<\tfrac12$. Output:

| $S$ | stated $x$ (nats) | LHS$_{\rm lo}$ | RHS$_{\rm hi}$ | gap $\ge$ (bits) | largest certifying $x$, same design (bits) |
|---|---|---|---|---|---|
| 0.1 | 7.93e-11 | 7.2422535e-05 | 7.2055641e-05 | 1.1441e-10 | 1.1677e-10 |
| 0.5 | 4.64e-8 | 1.8522759e-03 | 1.8431321e-03 | 6.6941e-08 | 6.8355e-08 |
| 1 | 1.58e-7 | 3.6031425e-03 | 3.5836415e-03 | **2.2795e-07** | 2.3351e-07 |
| 3 | 8.49e-8 | 2.7269359e-03 | 2.7146196e-03 | 1.2248e-07 | 1.2507e-07 |
| 10 | 2.21e-9 | 4.1743071e-04 | 4.1524343e-04 | 3.1884e-09 | 3.2629e-09 |
| 100 | 5.91e-14 | 2.0054734e-06 | 1.9948539e-06 | 8.5263e-14 | 8.7132e-14 |

These agree with the target's `ivdec` output to all printed digits. The factor column of target
Claim 7 is arithmetically right: for example $2.28\times10^{-7}/1.81\times10^{-13}=1.26\times10^6$.
The first-order algebra of target Claim 6 also checks by hand. Expanding $u$ and $L_f$ to $O(\gamma)$
reproduces $\Phi$, with minimiser $\mu=1$, $t=b+\beta S$ and $\Phi^\ast=\beta^2S/b$. At
$\beta=0,t=b,\mu=1$, $uL_f=1+b^2(S+b)\gamma^3+O(\gamma^4)$.

### 6. Claim 8 against the source

I read arXiv:1408.4100v1, §IV, Thm 2 and (9)–(12). The target transcribes the region correctly:
$A(\alpha)=\tfrac12\log\frac{S}{(\alpha-1)^2S+\alpha^2}$ and
$B(\alpha)=\tfrac12\log\frac{\alpha^2S}{(\alpha-1)^2S+\alpha^2}$, with $0\le\alpha\le1$.
The swap-symmetry argument and the stationary point $\alpha^{\ast2}=S/(1+S)$ are also correct.

What the target misses is nonnegativity of rates. $\mathcal R_1(\alpha)$ is nonempty iff
$B(\alpha)\ge0$, i.e. iff $\alpha^2-2S\alpha+S\le0$. This is impossible for $S<1$, and at $S=1$ it
holds only at $\alpha=1$. Also $B(\alpha^\ast)\ge0\iff\alpha^{\ast2}+2\alpha^\ast-2\ge0\iff S\ge2/\sqrt3$.

`code/referee_ggb_check.py` output (bits):

| $S$ | upper bound $(A+B)/2$ at $\alpha^\ast$ | best over nonempty regions | lattice |
|---|---|---|---|
| 0.5 | −0.275 | (all empty) | 0 |
| 1 | 0.1358 | 0 | 0.2925 |
| 1.5 | 0.3905 | 0.3905 | 0.5 |
| 10 | 1.6784 | 1.6784 | 1.6962 |

The conclusion holds: the region never exceeds $\tfrac12\log_2(\tfrac12+S)$, nor the audit's
envelope.

I did not access the ITW 2014 proceedings version; only arXiv v1 was read. The venue attribution
in the target is not checked.

### 7. Novelty and paper-worthiness

**Literature check.** I searched (Dec 2026) for outer bounds for the full-duplex Gaussian TWRC
below the cut-set bound, and for "cut-set not tight two-way relay". This found:
- Wu–Özgür (arXiv:1606.01374) and El Gamal–Gohari–Nair (arXiv:2101.11139), which treat one-way
  relaying;
- Yuan et al. (arXiv:1704.04641), which treats the two-pair model;
- arXiv:1208.2116, which treats a half-duplex TWRC with a direct link (abstract read).

None treats the single-pair full-duplex TWRC. Nam–Chung–Lee (arXiv:0902.2438 v1, record read) gives
the lattice rate and cut-set bound only. I did not read Wilson et al. 2010, Rankov–Wittneben 2007,
Wu–Özgür–Xie, Wu–Barnes–Özgür or Barnes–Wu–Özgür in full. The architecture does not use them, so
they bear only on novelty, and there only through the searches above.

**Novelty assessment.**
- The qualitative strictness result is the codex architecture's. It is apparently new and answers
  the problem file's secondary question.
- The target's contribution is quantitative, a gain of $10^1$ to $10^7$ in the certified gap,
  using standard tools.
- P1, $\mathrm{mmse}\le2I/\mathrm{snr}$, is a textbook corollary of I-MMSE monotonicity.
- P3 is in the spirit of Polyanskiy–Wu (Wasserstein continuity of entropy, regular densities).

**Paper-worthiness.**
- *Standalone.* A Note "The cut-set bound is strictly loose for the symmetric Gaussian two-way
  relay channel" is plausible. My estimated scores are Correctness 4 (prose-checked by three
  agent readings, no Lean), Novelty 3–4, Significance 3, Exposition to be determined. Gaps of at
  most $2.3\times10^{-7}$ bits rule out a Full Paper.
- *Combined with `paper/gaussian-primitive-relay-strict-converse/`.* That Note is at
  `major-update` after two review rounds; I read its abstract and REVIEW frontmatter. The two
  results share a theme (perturbative strictness of cut-set-type bounds, I-MMSE plus transport,
  certified margins). A unified "strictness in two Gaussian relay networks" paper would read
  coherently. But the proof cores differ:
  - the primitive relay paper uses synthetic observations, exact conditional independence and an
    integral transport–I-MMSE inequality;
  - the TWRC proof uses posterior-dependence probes, a chronological entropy expansion and a
    midpoint/degradation step.

  So merging would mostly concatenate rather than unify, and it would reset the primitive-relay
  paper's review state. The baselines also differ: the strongest published bound (EGN) there, only
  the cut-set bound here. **Recommendation:** keep them separate. If editors want a TWRC Note, write
  it as a companion that cites the primitive-relay Note for the shared transport/score lemma.
  Formalize the chain first, since the Lean gate is unmet.

## Verification

- Analytic chain: re-derived independently in this file (Details §§1–4) from the problem
  statement, not from the target's prose. I found no error. This is the fourth agent reading of
  the codex core, but the first one written from fresh context with the explicit hypothesis
  checklist above. A human or Lean check is still outstanding.
- Numbers: `python3 code/referee_interval_recertify.py` (stdlib, about 0.5 s; independent of
  `ivdec.py`). `python3 code/referee_ggb_check.py` (floats, about 1 s; a sanity check only — Claim 6
  rests on the closed-form feasibility condition above).
- Not done: Lean (excluded by task constraints; the problem has no frozen statement). I did not
  re-run the target's float search (`immse_probe_search.py`). The largest-$x$ column above shows
  that the given designs are within about 2% of their own edge, which is consistent with the
  target's "search optimum ≤2% above".

## Dead ends

- I looked for a counterexample to the midpoint/degradation step, given that the two arms carry
  different noises $Z+\lambda N_1$ and $Z+\lambda N_2$. There is none: each entropy term depends only
  on the marginal law given $D$, so a common fresh $Q'$ is admissible.
- I looked for a failure of P1 at low SNR along the path, e.g. non-differentiability at $s=0$. There
  is none: $I(s)$ is Lipschitz with $I(0)=0$, so the integral form holds.

## References

- Target: `attempts/two-way-relay-channel-capacity/2026-12-13-claude-opus-5-5-immse-probes.md` and its
  `code/immse_probe_*.py`, `ivdec.py`, `*_output.txt`.
- Prior: `2026-12-12-codex-new-r1-a.md` (architecture); `2026-12-12-claude-opus-5-5-audit-and-bounds.md`
  (tightenings, envelope).
- D. Guo, S. Shamai, S. Verdú, "Mutual information and minimum mean-square error in Gaussian channels,"
  IEEE Trans. Inf. Theory 51(4):1261–1282, 2005. Read: arXiv:cs/0412108v1, Theorems 1–2.
- S. Ghasemi-Goojani, H. Behroozi, "On the Ice-Wine problem: recovering linear combination of codewords
  over the Gaussian multiple access channel," arXiv:1408.4100v1. Read: §IV, Theorem 2, (9)–(12).
- W. Nam, S.-Y. Chung, Y. H. Lee, "Capacity of the Gaussian two-way relay channel to within 1/2 bit,"
  IEEE Trans. Inf. Theory 56(11), 2010. Read: arXiv:0902.2438v1, record and abstract only.
- Searched, not read in full: Wu–Özgür arXiv:1606.01374; El Gamal–Gohari–Nair arXiv:2101.11139;
  Yuan et al. arXiv:1704.04641; arXiv:1208.2116 (abstract).
- `paper/gaussian-primitive-relay-strict-converse/` (abstract and REVIEW.md frontmatter).
- Scripts: `code/referee_interval_recertify.py`, `code/referee_ggb_check.py`.

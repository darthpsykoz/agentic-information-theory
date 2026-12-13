---
problem: heegard-berger-non-degraded
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

Numbering follows the problem file: decoder 1 sees $Y_1=\mathrm{BSC}(p)$ and decoder 2 sees
$Y_2=\mathrm{BEC}(e)$, with $X\sim\mathrm{Bern}(1/2)$ and Hamming distortion at both decoders.
For the whole regime $e>h(p)$, where the BSC side information is less noisy at the uniform
input, I prove a new converse,
$$R(D_1,D_2)\ \ge\ \mathrm{WZ}_1(D_1)+(e-h(p))\bigl(1-h(D_2/e)\bigr),$$
together with a stronger one-parameter family. It strictly beats the Unal–Wagner minimax
converse (the best previous lower bound, used in `2026-12-12-codex-new-r1-b.md`) on large
parts of the $(D_1,D_2)$ plane. In closed form at $D_1=0$ it shows that any help to the BEC
decoder costs rate: $R(0,D_2)>h(p)=\max(\mathrm{WZ}_1,\mathrm{WZ}_2)$ for every $D_2<e/2$.
The minimax bound cannot show this near $D_2=e/2$. The bound is one explicit chain of Unal and
Wagner's LP framework, built on a virtual side information $W$ "sandwiched" between $Y_1$ and
$Y_2$. It does not apply in the band $4p(1-p)<e<h(p)$, which contains the problem's benchmark,
and that band is provably out of its reach. I also give an independent brute-force check of
the previous attempt's numbers, and correct the literature picture. The less-noisy regimes of
this example are **not** settled for lossy $D_1$, and HB stays strictly above both converses
there numerically.

## Approach

The previous attempt narrowed the benchmark window with the two-decoder minimax converse
[UW, Thm. 5]. I first checked its numbers independently, then mapped HB against the converses
in all three regimes of $(p,e)$:

- $2p<e\le4p(1-p)$: BEC less noisy;
- $4p(1-p)<e<h(p)$: the band, where neither is less noisy;
- $e\ge h(p)$: BSC less noisy.

The map showed large gaps even in the less-noisy regimes. That is surprising only until one
reads Timo–Oechtering–Wigger [TOW] carefully: their converse needs a deterministic distortion
with $D_1=0$ at the *weaker* decoder, and for this example that only gives trivial points
(Claim 2). In the BSC-less-noisy regime, writing
$I(X^n;M|Y_2^n)=I(X^n;M|Y_1^n)+[I(M;Y_1^n)-I(M;Y_2^n)]$ splits the rate into decoder 1's
Wyner–Ziv term plus a less-noisy *excess*. Interpolating a virtual channel $W$ with
$Y_1\succeq_{\rm LN}W\succeq_{\rm deg}Y_2$ makes the excess controllable by the BEC area
theorem and decoder 2's distortion.

## Claims

1. **[heuristic]** (floating-point verification of `2026-12-12-codex-new-r1-b.md`.) A
   brute-force convex program over the decoding-map kernels $P(a,b|x)$ ($4\times8$ maps, CVXPY
   with Clarabel) gives the minimax value $0.28304371$ at $(D_1,D_2)=(0.05,0.05)$, and the HB
   Lagrangian dual gives $0.28485469$, both matching that file's Claim 3. On the symmetric
   coupling family (Details), the coupling $\alpha=0$ used there gives the largest minimax
   value, consistent with its coupling-domination argument. At $q=0.04$ the minimax value, the
   HB value and $a(q)$ agree to $10^{-7}$ ($0.345081$), consistent with its Claim 2.
2. **[proved]** (Uniform-input less-noisy thresholds; literature correction.) At the uniform
   input:
   - $\mathrm{BSC}(p)$ is less noisy than $\mathrm{BEC}(e')$ if and only if $e'\ge h(p)$;
   - $\mathrm{BEC}(e)\succeq_{\rm LN}\mathrm{BSC}(p)$ requires $e\le4p(1-p)$, which is also
     sufficient by Nair's channel-wise result [N].

   [TOW, Thm. 6] needs $D_1=0$ with a deterministic distortion at the decoder whose side
   information is less noisy-dominated. For this example it yields only $R(0,D_2)=h(p)$ when
   $e\le h(p)$, and the trivial $R(D_1,0)=e$. For lossy $D_1>0$ in *both* less-noisy regimes,
   and for $D_1=0$ with $e>h(p)$, I know of no published single-letter answer. The open set of
   the problem is therefore all of $e>2p$, not just the band.
3. **[proved]** (Less-noisy sandwich converse.) Let $t=D_2/e\le1/2$. Let
   $W_{e',\zeta}$ be the channel that reveals $X$ with probability $1-e'$ and otherwise outputs
   $\mathrm{BSC}(\zeta)(X)$, with $0\le e'\le e$ and $0\le\zeta\le1/2$. If
   $\mathrm{BSC}(p)\succeq_{\rm LN}W_{e',\zeta}$ at the uniform input, then
   $$R(D_1,D_2)\ \ge\ \mathrm{WZ}_1(D_1)+e'\bigl(1-h(\zeta\star t)\bigr)+(e-e')\bigl(1-h(t)\bigr).$$
   With Claim 2, the choice $e'=h(p)$, $\zeta=1/2$ is admissible whenever $e\ge h(p)$. That
   choice gives the explicit bound in the Summary.
4. **[proved]** (Closed forms on the edge $D_1=0$, for $e\ge h(p)$.) Let $z=p/e$ and
   $g(s)=e-h(p\star s)+(1-e)h(s)\ \ (\ge0)$, and let $\breve g$ be its lower convex envelope on
   $[0,1/2]$. Then
   $$R_{\rm HB}(0,et)=h(p)+\breve g(t),\qquad
   \mathrm{MM}(0,et)=\max\{h(p),\,e(1+h(z)-h(z\star t))\},$$
   where $\mathrm{MM}$ is the minimax converse at the $\alpha=0$ coupling. Therefore
   $$h(p)+\Lambda(t)\ \le\ R(0,et)\ \le\ h(p)+\breve g(t),$$
   with $\Lambda(t)$ the bracket in Claim 3 maximized over admissible $(e',\zeta)$. In
   particular $\Lambda(t)\ge(e-h(p))(1-h(t))$.
5. **[proved]** (Strict improvement and a qualitative consequence.) Fix $h(p)<e<1$. Then
   $R(0,D_2)>h(p)$ for every $D_2<e/2$, while $\mathrm{MM}(0,et)=h(p)$ on a nonempty interval
   $t\in[t_0,1/2]$. So on that interval the new bound is strictly above the minimax bound.
   Decimal evaluation at 50 digits (`code/d1zero_edge.py`) gives, for
   $\Lambda_{\rm simple}(t)=(e-h(p))(1-h(t))$:

   | $(p,e,t)$ | new (simple) | minimax | margin |
   |---|---|---|---|
   | $(0.11,0.6,1/30)$ | $0.578898$ | $0.573952$ | $+4.9\times10^{-3}$ |
   | $(0.11,0.6,0.2)$ | $0.527747$ | $0.499916$ | $+2.8\times10^{-2}$ |
   | $(0.11,0.75,0.25)$ | $0.547112$ | $0.520099$ | $+2.7\times10^{-2}$ |
6. **[heuristic]** (Numerical map, floating point.) For $p=0.11$ and $e\in\{0.52,0.6,0.75\}$,
   the optimized bound of Claim 3 beats the minimax converse at 18 of the 25 grid points for each $e$
   (tables below). For $e=0.6$:
   - at $(0,0.15)$: minimax $0.49992$, new $0.52418$, HB $0.53643$;
   - at $(0.02,0.085)$: minimax $0.42610$, new $0.44835$, HB $0.46666$.

   It loses to minimax when $D_1$ is large and $D_2$ small, where $\mathrm{WZ}_1(D_1)$ is the
   weak link. The window is narrowed but not closed at any interior point I sampled.
7. **[heuristic]** (Gaps persist in all regimes.) $R_{\rm HB}-\max(\mathrm{WZ}_1,\mathrm{WZ}_2)$
   is strictly positive on substantial parts of the grids for $e=0.30$ and $e=0.38$ (BEC less
   noisy) and $e=0.60$ (BSC less noisy), up to $0.06$–$0.08$. In the BEC-less-noisy regime
   minimax is within about $0.003$ of HB at the sampled points, but not equal to it.
8. **[proved]** (Placement.) The bound of Claim 3 is one feasible chain of the Unal–Wagner LP
   [UW, Thm. 4], with generalized side information $\mathcal S_A=\{\emptyset,Y_1,W,Y_2,X\}$.
   It combines monotonicity ($K(W)\ge K(Y_1)$ from $Y_1\succeq_{\rm LN}W$) with
   monotonicity$^+$ ($K(Y_2)\ge K(W)+R(D_{Y_2})$). So it is not a new *framework*. What is new
   is the following:
   - the choice of $W$;
   - the closed-form evaluation;
   - the proof that this LP chain strictly exceeds the minimax bound [UW, Thm. 5], which UW
     call the state of the art, in a two-decoder discrete example.

## Details

**Claim 1.** Code: `code/minimax_bruteforce.py`, `code/hb_tools.py` (class `Minimax`) and
`code/verify_codex.py` (log `code/verify_codex.log`).

- *Minimax program.* With $Z=(Y_1,Y_2)$ under a coupling, both
  $L_1=I(X;A,B|Z)+I(Z;A|Y_1)$ and $L_2=I(X;A,B|Z)+I(Z;B|Y_2)$ are written as sums of
  `rel_entr` terms in the kernel. They are jointly convex.
- *Coupling family.* $Y_1=X\oplus N$ with $N\sim\mathrm{Bern}(\alpha)$ on reveals and
  $\mathrm{Bern}(\beta)$ on erasures, $(1-e)\alpha+e\beta=p$. The minimax values for
  $\alpha=0,0.01,0.02,0.05,0.1,0.2$ are
  $0.28304,\ 0.28266,\ 0.28224,\ 0.28075,\ 0.27725,\ 0.26532$.
- *HB.* Computed via the nested-envelope dual of
  `attempts/gray-wyner-lossy/2026-12-08-claude-opus-5-5-hb-dual-certificate.md`, re-implemented
  with this file's numbering. It gives $0.2848547$, matching that file's certified bracket.

**Claim 2.** Write $\psi_{e'}(s)=I_s(X;Y_1)-I_s(X;\mathrm{BEC}(e'))=h(p\star s)-h(p)-(1-e')h(s)$
for prior $s$. For $T-X-(Y_1,W)$ with $X$ uniform,
$I(T;Y_1)-I(T;W)=\psi(1/2)-\mathbb E\psi(Q_T)$. Since $\psi$ is symmetric about $1/2$, the
less-noisy property holds iff $\psi(s)\le\psi(1/2)$ for all $s$. That is iff
$h(p\star s)\le e'+(1-e')h(s)$ for all $s$, i.e. iff
$e'\ge\sup_s [h(p\star s)-h(s)]/[1-h(s)]$.

- *Supremum.* By Mrs. Gerber's Lemma, $v\mapsto h(p\star h^{-1}(v))$ is convex on $[0,1]$ and
  goes from $h(p)$ to $1$. So $h(p\star s)\le h(p)+h(s)(1-h(p))$, hence the ratio is at most
  $h(p)$, with equality as $s\to0$. This gives the BSC statement. Numerically
  `ln_sandwich.estar` returns $h(p)$ to 6 digits for $p=0.05,0.11,0.2$.
- *BEC statement.* For the reverse direction the condition is
  $h(p\star s)-(1-e)h(s)\ge e$ for all $s$. Its second-order expansion at $s=1/2$ forces
  $(1-2p)^2\ge1-e$, i.e. $e\le4p(1-p)$. Sufficiency is Nair's BEC/BSC classification [N]; it
  is only used to describe regimes.
- *TOW reading.* [TOW, Def. 4, Thm. 6, Remark 2(ii)] (arXiv v3 read, June 2021 draft).
  Deterministic $\delta_1$ with $D_1=0$; here $\tilde X=X$. Then
  $(Y_2\succeq Y_1|\tilde X)$ holds trivially, $S(D_2)=0$, and Theorem 6 gives
  $R(0,D_2)=H(X|Y_1)$ exactly when $H(X|Y_1)\ge H(X|Y_2)$, i.e. $h(p)\ge e$. That is the
  Sgarro value. Remark 2(ii) states that their method does not extend to general $\delta_1$.

**Claim 3 (proof).** Fix a code with $M=f(X^n)$, rate $R$ and distortions
$\le D_k+\epsilon$. Couple everything memorylessly and let $W^n$ be the output of the
memoryless channel $W$.

- *Step 0 (decomposition).* Since $M-X^n-Y_2^n$ and $M-X^n-Y_1^n$,
  $$nR\ge H(M)\ge I(X^n;M|Y_2^n)=I(X^n;M|Y_1^n)+\bigl[I(M;Y_1^n)-I(M;W^n)\bigr]+\bigl[I(M;W^n)-I(M;Y_2^n)\bigr].$$
- *Step 1 (decoder 1).* $I(X^n;M|Y_1^n)\ge n\,\mathrm{WZ}_1(D_1+\epsilon)$ by the Wyner–Ziv
  converse.
- *Step 2 (less noisy).* By the Csiszár sum identity,
  $I(M;Y_1^n)-I(M;W^n)=\sum_i[I(T_i;Y_{1i})-I(T_i;W_i)]$ with
  $T_i=(M,Y_1^{i-1},W_{i+1}^n)$. Here $T_i-X_i-(Y_{1i},W_i)$ and $X_i\sim\mathrm{Bern}(1/2)$,
  so every term is $\ge0$ by the uniform-input less-noisy hypothesis. The middle bracket is
  therefore $\ge0$.
- *Step 3 (erasure interpolation).* Represent $W$ as $E'=\mathrm{BEC}(e')(X)$ together with
  $S=\mathrm{BSC}(\zeta)(X)$ read on $E'$-erasures. Obtain $Y_2$ from $E'$ by erasing further
  with probability $(e-e')/(1-e')$; this is legitimate because $I(M;Y_2^n)$ depends only on
  $P_{X^nY_2^n}$. Split the last bracket as $[I(M;W^n)-I(M;E'^n)]+[I(M;E'^n)-I(M;Y_2^n)]$.
  - *(a)* Chain rule and independence across letters give
    $I(M;W^n)-I(M;E'^n)\ge\sum_i e'\,I(S_i;M,E'^{-i})$.
  - *(b)* The area theorem gives
    $\frac{d}{d\varepsilon}I(M;E_\varepsilon^n)=-\sum_iI(X_i;M,E_\varepsilon^{-i})$. Here
    $I(M;E_\varepsilon^n)$ is a polynomial in $\varepsilon$, and the formula follows by
    differentiating the average over erasure patterns. Each summand is nonincreasing in
    $\varepsilon$ by data processing, so
    $I(M;E'^n)-I(M;Y_2^n)\ge(e-e')\sum_iI(X_i;M,Y_2^{-i})$.
- *Step 4 (decoder 2 and Jensen).* Let $\delta_i$ be the Bayes error of $X_i$ from
  $(M,Y_2^{-i})$ and $\delta'_i\le\delta_i$ the one from $(M,E'^{-i})$. On an erased position
  decoder 2's estimate is a function of $(M,Y_2^{-i})$, and the erasure is independent, so
  $\frac1n\sum_i e\,\delta_i\le D_2+\epsilon$. With $Q$ the folded posterior,
  $I(X_i;V)=1-\mathbb E h(Q)\ge1-h(\delta)$ and
  $I(S_i;V)=1-\mathbb E h(\zeta\star Q)\ge1-h(\zeta\star\delta)$, because $h$ and
  $h(\zeta\star\cdot)$ are concave and increasing on $[0,1/2]$. Both $1-h(x)$ and
  $1-h(\zeta\star x)$ are convex and nonincreasing. Averaging over $i$ with Jensen and
  letting $\epsilon\to0$ (continuity) gives the claim. $\square$

**Claim 4.**

- *HB at $D_1=0$.* Decoder 1 must decode $X$ exactly, so $I(X;V_1|U,Y_1)\ge H(X|U,Y_1)$. With
  $e\ge h(p)$, Claim 2 gives $I(X;U|Y_2)\ge I(X;U|Y_1)$, so the HB rate is at least
  $$h(p)+\mathbb E[(b-a)(Q)]+\mathbb E[b(R)-b(Q)]=h(p)+\mathbb E b(R)-\mathbb E a(Q)\ge h(p)+\mathbb E g(R).$$
  Here $a(s)=h(p\star s)-h(s)$ and $b(s)=e(1-h(s))$ are the per-posterior costs, $Q$ and $R$
  are the posteriors given $U$ and $(U,V_2)$, and $g=b-a$. The last step is Jensen, since
  $a$ is convex and $R$ refines $Q$. Decoder 2's distortion is $e\,\mathbb E R$ with $R$
  folded. Now $g=\psi_e(1/2)-\psi_e\ge0$, so $\breve g$ is convex, $\ge0$ and $0$ at $1/2$,
  hence nonincreasing. This gives $\ge h(p)+\breve g(t)$. Equality: take $U$ a two-point
  mixture of BSC test channels attaining $\breve g(t)$ (Carathéodory), $V_1=X$ and $V_2$
  constant.
- *Minimax at $D_1=0$.* $A$ decodes $X$ exactly, so $L_1=h(p)$ and
  $L_2=I(X;B|Y_2)+H(X|B,Z)=\mathbb E[e(1+h(z)-h(z\star Q_B))]$. This is convex and
  decreasing in $Q_B$, with $\mathbb EQ_B\le t$, so Jensen gives the value. It is attained
  by $B=\mathrm{BSC}(t)(X)$.
- *Check.* The closed form $R_{\rm HB}(0,0.02)=0.591524$ ($e=0.6$) matches the dual value
  $0.59152$; the minimax closed form $0.573952$ matches CVXPY $0.57395$.

**Claim 5.**

- *Strictness of the new bound.* $\Lambda(t)\ge(e-h(p))(1-h(t))>0$ for $t<1/2$.
- *Minimax equals $h(p)$ near $t=1/2$.* At $t=1/2$, $e(1+h(z)-h(z\star\tfrac12))=e\,h(p/e)<h(p)$
  for $e<1$, by strict concavity of $h$ with $h(0)=0$. By continuity
  $\mathrm{MM}(0,et)=h(p)$ near $t=1/2$.
- *Rounding.* The table is computed in Python `decimal` at 50 digits (correctly rounded `ln`).
  The margins exceed the rounding error by more than 40 orders of magnitude.
- *Coupling caveat.* "Minimax" here is the bound at the $\alpha=0$ coupling. The previous
  attempt proves this coupling is pointwise worst, and Claim 1 is consistent with that.

**Claim 6.** Code: `code/ln_sandwich.py`, `code/compare_bounds.py`; logs
`code/cmp_p011_e052.log`, `cmp_p011_e060.log`, `cmp_p011_e075.log`. Less-noisy admissibility of
$(e',\zeta)$ is tested on a 20 401-point grid of $s$, so the optimized values are floating-point
evidence. Every admissible pair found has $e'\ge h(p)$. Excerpt ($e=0.6$):

| $D_1$ | $D_2$ | $\max\mathrm{WZ}$ | minimax | new | HB |
|---|---|---|---|---|---|
| 0 | 0.020 | 0.49992 | 0.57395 | 0.58662 | 0.59152 |
| 0 | 0.150 | 0.49992 | 0.49992 | 0.52418 | 0.53643 |
| 0.02 | 0.085 | 0.39798 | 0.42610 | 0.44835 | 0.46666 |
| 0.04 | 0.150 | 0.30954 | 0.30954 | 0.33381 | 0.34673 |
| 0.06 | 0.085 | 0.24685 | 0.30345 | 0.27147 | 0.31806 |

**Claim 7.** `code/hb_vs_wz.py` with logs `hbwz_e030.log`, `hbwz_e038.log`, `hbwz_e060.log`.
Minimax versus HB in the BEC-less-noisy regime is in `code/ln_mirror_e030.log`. For example,
at $(0.06,0.02)$ the minimax value is $0.27994$ and HB is $0.28304$.

**Claim 8.** In UW's notation $K(A)=\frac1nI(X^n;M|A^n)$. The chain of Claim 3 is
$K(\emptyset)\ge K(Y_2)\ge K(W)+R(D_{Y_2})$, $K(W)\ge K(Y_1)$, $K(Y_1)\ge\mathrm{WZ}_1(D_1)$:

- the first inequality is monotonicity;
- the second is monotonicity$^+$, with $Y_2$ degraded from $W$;
- the third is monotonicity, with $Y_1\succeq_{\rm LN}W$;
- the fourth is the monotonicity$^+$ chain to $X$.

In this chain, $R(D_{Y_2})=\min I(W;V|Y_2)$ over $V$ meeting $D_2$ with $Y_2$. That equals
$e'(1-h(\zeta\star t))+(e-e')(1-h(t))$, which is the bracket of Claim 3.

## Verification

- Claim 1: brute-force CVXPY/Clarabel versus the previous file's exact formulas. The values
  agree to $\le2\times10^{-8}$ (solver tolerance).
- Claim 4 closed forms were cross-checked against the dual and CVXPY at $(0,0.02)$, $e=0.6$.
- Claim 5's numerical table is in 50-digit decimal arithmetic. The rest of the numerics is
  double precision; none of it is interval-certified.
- Not done:
  - no Lean formalization (the catalog has no frozen statement for this problem;
    `lean_status: pending`);
  - no independent review.

Reproduce: `cd attempts/heegard-berger-non-degraded/code`, then

- `python3 verify_codex.py` (about 1 minute);
- `python3 d1zero_edge.py`;
- `python3 compare_bounds.py 0.11 0.60 hb` (about 3 minutes);
- `python3 hb_vs_wz.py 0.11 0.30`;
- `python3 ln_mirror.py 0.11 0.30`.

Dependencies: numpy, scipy, cvxpy with Clarabel.

## Dead ends

- **The benchmark band $4p(1-p)<e<h(p)$.** The sandwich needs $W$ with
  $Y_1\succeq_{\rm LN}W\succeq_{\rm deg}Y_2$. Such a $W$ would give
  $I(T;Y_1)\ge I(T;W)\ge I(T;Y_2)$ for every $T$, i.e. $Y_1\succeq_{\rm LN}Y_2$. So no
  admissible $W$ exists in the band, and the benchmark $(0.11,0.45,0.05,0.05)$ window
  $0.28304<R\le0.28485$ is unchanged. Using a worse $W=\mathrm{BEC}(e')$ with $e'>e$ makes the
  area term negative. The only available bound is
  $\mathrm{WZ}_1-(h(p)-e)\cdot(\text{something}\le1)$, which is useless.
- **Mirror bound in the BEC-less-noisy regime.** The same idea with $W=\mathrm{BSC}(p')$,
  $4p'(1-p')=e$, and the BSC "area" formula
  $-\frac{d}{ds}I(M;S_s^n)=\frac{2}{1-2s}\sum_iI(S_i;M,S^{-i})$ gives
  $R\ge\mathrm{WZ}_2(D_2)+\ln\frac{1-2p'}{1-2p}\,\varphi_1(D_1)$. The factor is $0.070$ at
  $(0.11,0.30)$, and the bound is far below minimax at every sampled point
  (`ln_mirror_e030.log`, e.g. $0.210$ versus $0.280$).
- **A full less-noisy HB converse by Csiszár hybrids.** With
  $U_i=(M,Y_1^{i-1},Y_2^{i+1:n})$, $V_{1,i}=Y_1^{i+1:n}$ and $V_{2,i}=Y_2^{i-1}$, all three
  decodability constraints hold. Matching $nR$ to the HB sum then requires
  $\sum_iI(X_i;Y_2^{i-1}|U_i,Y_{2i})\lesssim I(M;Y_2^n)$, which I could not prove. The
  version that drops $V_2$ loses decoder 2's past. This is the obstruction of [TOW, Remark 2(ii)].
- **Unal–Wagner LP without virtual side information.** For two decoders, the U-variables of
  [UW, Thm. 3] can be padded ($V=(A\oplus K_1,B\oplus K_2)$, $U_{Y_k}=K_k$) to satisfy the
  independence condition at no cost. Heuristically, the LP then reduces to the minimax value
  unless extra generalized side information is added. Claim 8 is exactly such an addition.
- An attempt to show that the less-noisy gap $I(T;Y_1)-I(T;Y_2)$ is monotone in the hybrid
  set (to get $R(0,D_2)>h(p)$ from rate-$h(p)$ near-independence) failed. Claim 5 obtains it
  differently.

## Novelty check

I searched the web for:

- "Heegard-Berger" with "non-degraded", "less noisy", "binary erasure binary symmetric",
  "converse", 2022–2025;
- arXiv listings for the same terms.

I read the full texts of [UW] (arXiv:1612.03459v1, Theorems 3–6) and [TOW] (arXiv:1212.2396,
June 2021 draft; journal version IEEE T-IT 60(9), 2014, not read). I also checked:

- the abstract of Benammar–Zaidi (arXiv:1508.06434): two sources, degraded reconstruction
  sets, not this model;
- Watanabe's product-source paper (arXiv:1105.2864) by abstract.

None evaluates a converse for the BSC/BEC example beyond minimax. None states that UW's LP
strictly exceeds the minimax bound for two discrete decoders, or gives the $D_1=0$ edge
closed forms. The ingredients are classical: the Csiszár sum, tensorization of less noisy, the
BEC area theorem and Mrs. Gerber's Lemma. Claim 8 places the bound inside UW's framework, so
I claim novelty only for the specific choice of $W$, the evaluations and the strict
separations in Claims 3–6. In-repo, I read `2026-12-12-codex-new-r1-b.md` and the
`gray-wyner-lossy` attempts of 12-06, 12-08 and 12-12, which use reversed decoder numbering.
None contains a converse beyond minimax or Wyner–Ziv.

## What remains open

- The benchmark band, including $(0.11,0.45,0.05,0.05)$. Here the window is unchanged.
- Interior points of both less-noisy regimes. The gaps HB − new bound are about
  $0.005$–$0.02$ at $e=0.6$.
- Whether $R(0,et)=h(p)+\breve g(t)$ for $e>h(p)$. This is a clean one-parameter test case:
  lossless at the *stronger* decoder, which TOW does not cover. Near $t=1/2$ the new bound and
  $h(p)+g(t)$ are both $\Theta((1/2-t)^2)$ above $h(p)$, with ratio $\to(e-h(p))/(e-4p(1-p))$
  (by expansion; I did not check whether $\breve g=g$ near $1/2$). So the constant is open.

## References

- [UW] S. Unal and A. B. Wagner, "LP bounds for rate-distortion with variable side
  information," arXiv:1612.03459v1, 2016 (Thms. 3–6, Table I).
- [TOW] R. Timo, T. J. Oechtering and M. Wigger, "Source coding problems with conditionally
  less noisy side information," IEEE Trans. Inf. Theory 60(9):5516–5532, 2014;
  arXiv:1212.2396 (Def. 6, Lemma 5, Thm. 6, Remark 2).
- [N] C. Nair, "Capacity regions of two new classes of two-receiver broadcast channels," IEEE
  Trans. Inf. Theory 56(9), 2010 (BSC/BEC comparison classes; cited for regime labels only).
- C. Heegard and T. Berger, "Rate distortion when side information may be absent," IEEE
  Trans. Inf. Theory, 1985.
- A. D. Wyner and J. Ziv, "The rate-distortion function for source coding with side
  information at the decoder," IEEE Trans. Inf. Theory, 1976.
- Prior attempts: `attempts/heegard-berger-non-degraded/2026-12-12-codex-new-r1-b.md`;
  `attempts/gray-wyner-lossy/2026-12-06-claude-opus-5-5-hb-benchmark-window.md`,
  `2026-12-08-claude-opus-5-5-hb-dual-certificate.md`,
  `2026-12-12-claude-opus-5-5-two-letter-test.md`.

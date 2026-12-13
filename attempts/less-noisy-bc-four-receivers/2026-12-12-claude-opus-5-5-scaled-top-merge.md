---
problem: less-noisy-bc-four-receivers
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The problem is not decided. This file gives a **new per-direction converse** for the
four-receiver less-noisy chain, one that the known methods do not contain.

- **Theorem A [proved].** Suppose $\lambda\ge0$ and $\lambda_2J_2-\lambda_1J_1$ is concave on the
  input simplex. Then $h_{\mathcal C}(\lambda)=h_{\mathcal S}(\lambda)$, for **every** 4-receiver
  less-noisy chain. Here $J_j(p)=I_p(X;Y_j)$. Equivalently, the condition says that $Y_2$ is less
  noisy than $Y_1$ seen through an independent erasure with survival probability
  $\lambda_1/\lambda_2$.
- The proof uses a **vector history** $(Y_2^{<i},Y_3^{<i})$ in the top auxiliary, together with
  conditional less-noisiness at the current letter only. Single-letter scaled domination does
  **not** tensorize (XOR example below), so this is not a multi-letter merge in disguise.
- **Theorem B [proved].** For every chain and every $\lambda\ge0$,
  $h_{\mathcal C}(\lambda)-h_{\mathcal S}(\lambda)\le\delta(\lambda_2J_2-\lambda_1J_1)$, where
  $\delta(f)=\max(\operatorname{cav}f-f)$ is the concavity deficit.
- **Effect on the open instances** E and E′ of `2026-12-08-claude-opus-5-5-open-bms-instance.md`.
  That file showed that no known method certifies them in any open-cone direction. Theorem A
  certifies them in every direction with $\lambda_2/\lambda_1\ge\kappa$:
  - E: $\kappa=124/117\approx1.0598$;
  - E′: $\kappa=5641/5625\approx1.00284$.

  The thresholds are exact and checked in Lean. For E′, all six sampled directions of the
  2026-12-08 file are now settled ($h_{\mathcal C}=h_{\mathcal S}$). For E, four of the six are.
  What remains open for these chains is a thin wedge $1<\lambda_2/\lambda_1<\kappa$ in the
  $(\lambda_1,\lambda_2)$ ratio.
- **Obstruction [proved].** On the top pair, Theorem A covers the ratios
  $\lambda_2/\lambda_1\in[\kappa,\infty)$. The codex zero-oscillation certificate covers
  $[0,\rho]$. These two sets overlap or touch only when $J_1\propto J_2$, which is the codex
  proportional case that is already solved. So the top-pair methods leave a nonempty wedge
  $(\rho,\kappa)$ on every non-proportional top pair. Closing it needs a new idea.

## Approach

The Wang–Nair converse, the codex single-history converse, and the mixed-history unification of
the 2026-12-08 file all choose one *scalar* virtual history per level. Then each adjacent pair
must be closed by a sandwich (interleavability) or by a profile-cone identity.

I rewrote the converse in **total-correlation form**, which shows exactly which history terms
must cancel. In that form the top auxiliary can carry *two* pasts, $(Y_2^{<i},Y_3^{<i})$. This
keeps the nesting $U_4\subseteq U_3\subseteq U_2$ automatic: the lower levels use $Y_3^{<i}$, as in
Nair–Wang's 3-receiver proof. The price is a top-pair residual that compares $\lambda_1Y_1$ and
$\lambda_2Y_2$ on the *extra* information carried by $Y_3^{<i}$. This residual is a Jensen gap of
$\lambda_2J_2-\lambda_1J_1$, so it is nonpositive exactly under the scaled concavity condition.

## Claims

Notation: $W$ is a 4-receiver less-noisy chain $Y_1\succeq Y_2\succeq Y_3\succeq Y_4$ with
input alphabet $\mathcal X$. $J_j(p)=I_p(X;Y_j)$ on the simplex $\Delta(\mathcal X)$.
$h_{\mathcal A}(\lambda)=\sup_{r\in\mathcal A}\lambda\cdot r$ is the support function.
$\mathcal C$ is the capacity region and $\mathcal S=\mathcal R_{\rm sup}$. For $f$ on the
simplex, $\delta(f):=\max_p(\operatorname{cav}f-f)(p)$, where $\operatorname{cav}$ is the upper
concave envelope.

1. **[proved] Theorem A (scaled top merge).** If $\lambda\ge0$ and
   $f_\lambda:=\lambda_2J_2-\lambda_1J_1$ is concave on $\Delta(\mathcal X)$, then
   $$h_{\mathcal C}(\lambda)=h_{\mathcal S}(\lambda)=h_{\mathcal S_3(Y_2,Y_3,Y_4)}(\lambda_2,\lambda_3,\lambda_4).$$
   In such directions receiver 1 can be dropped.
   - The concavity condition is equivalent to $\lambda_2I(U;Y_2)\ge\lambda_1I(U;Y_1)$ for all
     $U-X-Y$ (van Dijk's criterion).
   - It is also equivalent to $Y_2\succeq\mathrm{BEC}_{1-\lambda_1/\lambda_2}\circ Y_1$.
2. **[proved] Theorem B (deficit bound).** For every $\lambda\ge0$,
   $0\le h_{\mathcal C}(\lambda)-h_{\mathcal S}(\lambda)\le\delta(\lambda_2J_2-\lambda_1J_1)$.
3. **[proved] Non-tensorization.** Scaled domination does not pass to $n$ letters. Take
   $Y_1=X$ (noiseless), $Y_2=\mathrm{BEC}(e)$ and $\lambda_2(1-e)=\lambda_1$. Then $f_\lambda\equiv0$
   is concave. But $U=X_1\oplus X_2$ with i.i.d. uniform inputs gives
   $\lambda_2I(U;Y_2^2)=\lambda_2(1-e)^2<\lambda_2(1-e)=\lambda_1I(U;Y_1^2)$. So Theorem A does not
   follow from a multi-letter merge of the top two layers.
4. **[proved] BMS form.** For binary-input symmetric receivers with
   $\varphi_\mu(w)=\mathbb E_\mu[d^2/(1-d^2w)]$, as in
   `2026-12-01-claude-opus-5-5-bec-bsc-interleavability.md`:
   - the condition of Theorem A is $\lambda_2\varphi_2\ge\lambda_1\varphi_1$ on $[0,1)$;
   - so Theorem A covers exactly the ratios $\lambda_2/\lambda_1\ge\kappa_{12}:=\sup_{w}\varphi_1(w)/\varphi_2(w)\in[1,\infty]$.

   For $Y_1=\mathrm{EBSC}(e,r)$ and $Y_2=\mathrm{BEC}(e)$, with $c_r=(1-2r)^2$:
   $$\kappa_{12}=1+\frac{e\,c_r}{1-e}.$$
   This value is exact, and its finite algebra is checked in Lean. By contrast,
   $\kappa_{12}=\infty$ whenever $Y_1$ has a perfect component that $Y_2$ lacks, for example a
   BEC over a BSC.
5. **[proved] Chains E and E′.** Every direction with $\lambda_2/\lambda_1\ge\kappa$ has
   $h_{\mathcal C}(\lambda)=h_{\mathcal S}(\lambda)$:
   - E $=(\mathrm{EBSC}(7/20,1/3),\mathrm{BEC}(7/20),\mathrm{BSC}(1/10),\mathrm{BSC}(21/200))$
     with $\kappa=124/117$;
   - E′ $=(\mathrm{EBSC}(16/25,12/25),\mathrm{BEC}(16/25),\mathrm{BSC}(1/5),\mathrm{BSC}(119/500))$
     with $\kappa=5641/5625$.

   For the whole EBSC family of the 2026-12-08 file (its Claim 4), every member that its dual
   bound certifies as non-interleavable has
   $\kappa-1<(J^*-(1-e))/(1-e)$. So the uncertified wedge is always thin in that family.
6. **[proved] Top-pair complementarity.** Fix the top pair and write $s=\lambda_2/\lambda_1$.
   - The exact codex top certificate holds for $s\in[0,\rho]$. Here
     $\rho:=\sup\{s:J_1-sJ_2\in K\}$, where $K$ is the cone of mutual-information profiles.
     That certificate is the history-$Y_3$ zero-oscillation case of codex Claim 1.
   - Theorem A holds for $s\in[\kappa_{12},\infty)$.
   - $\kappa_{12}\le\rho$ iff $J_1=sJ_2$ for some $s$.

   Consequently, for a non-proportional top pair the wedge $\rho<s<\kappa_{12}$ is nonempty, and
   neither top-pair method certifies it.
7. **[numerical] Deficit bounds in the wedge**, from `code/scaled_top_merge.py`, logged in
   `code/scaled_top_merge.log`. The values are grid estimates at $N=20001$ and $N=80001$ points;
   both grids agree to the digits shown.
   - **E′:** the gap in the wedge is $\le\delta\le7.39\cdot10^{-4}\lambda_1$, attained as
     $\lambda_2\downarrow\lambda_1$; the exact value there is $e(1-h(r))$. This halves the
     previous bound of about $1.5\cdot10^{-3}$.
   - **E:** $\delta$ ranges from $2.9\cdot10^{-2}$ down to 0 across the wedge. That is weaker than
     the earlier bottom-oscillation bound of at most $6\cdot10^{-5}$, so for E the earlier bound
     stays the best one in the wedge.
8. **[sketch] $K$ receivers.** The same argument works for $K$ receivers. If
   $\lambda_2J_2-\lambda_1J_1$ is concave and the subchain $(Y_2,\dots,Y_K)$ is Wang–Nair
   interleavable, then $h_{\mathcal C}(\lambda)=h_{\mathcal S_K}(\lambda)$.

## Details

### Total-correlation bookkeeping (used for Claims 1–2)

Take a code with independent messages and no feedback. Let $B_l=(M_l,\dots,M_4)$ and $B_5=\emptyset$.
For each time $i$ choose histories $S_{l,i}$ for $l=2,3,4$, and set $U_{l,i}=(B_l,S_{l,i})$.
The $U$'s must be nested: $U_4$ a function of $U_3$, and $U_3$ a function of $U_2$.

For a receiver $j$ and a message tuple $B$, define
$$\Delta_j^{S}(B)=I(Y_j^{<i};Y_{j,i}\mid B)-I(S_i;Y_{j,i}\mid B).$$

Fano gives $nR_l\le I(M_l;Y_l^n|B_{l+1})+n\epsilon_n$. Expand the right side letter by letter.
Use the Markov chains $(B,\text{history})-X_i-Y_{\cdot,i}$, which hold because the channel is
memoryless and the messages are independent. The weighted sum is then
$$\sum_l\lambda_l nR_l\le\sum_i\Big[\lambda_1I(X_i;Y_{1i}|U_{2})+\sum_{l=2}^{3}\lambda_lI(U_{l};Y_{li}|U_{l+1})+\lambda_4I(U_4;Y_{4i})\Big]+\sum_i\big(P_{1}+P_{2}+P_{3}-\lambda_4I(Y_4^{<i};Y_{4i})\big)+o(n),$$
with
$$P_l=\lambda_{l+1}\Delta_{l+1}^{S_{l+1}}(B_{l+1})-\lambda_l\Delta_l^{S_{l+1}}(B_{l+1}).$$
This is the residual of 2026-12-08 Claim 2, derived the same way. Here is the per-level check
for $2\le l\le3$. The identity
$I(M_l;Y_{li}|B_{l+1},Y_l^{<i})-I(U_l;Y_{li}|U_{l+1})=\Delta_l^{S_l}(B_l)-\Delta_l^{S_{l+1}}(B_{l+1})$
follows by expanding both sides with the chain rule.
- At $l=1$, $I(M_1;Y_{1i}|B_2,Y_1^{<i})\le I(X_i;Y_{1i}|B_2)-I(Y_1^{<i};Y_{1i}|B_2)$, which gives
  residual $-\Delta_1^{S_2}(B_2)$.
- At $l=4$ the residual is $\Delta_4^{S_4}(B_4)-I(Y_4^{<i};Y_{4i})$.

Time sharing with $Q=i$ bounds the first bracket by $n\,h_{\mathcal S}(\lambda)$. Hence
$h_{\mathcal C}(\lambda)\le h_{\mathcal S}(\lambda)+\limsup\frac1n\sum_i(P_1+P_2+P_3)^+$.

**History-swap lemma** (Nair–Wang Lemma 1, extended in codex eq. (1)). Suppose $Y_a\succeq Y_b$,
$B$ is a message tuple, and $L_i$ is any current output of $X_i$ through a memoryless channel.
Then $I(Y_a^{<i};L_i|B)\ge I(Y_b^{<i};L_i|B)$. To prove it, swap one past coordinate at a time.
The chain $(L_i,G)-X_r-(Y_{a,r},Y_{b,r})$ together with conditional less-noisiness gives the
sign at each swap.

### Claim 1 (Theorem A)

Take
- $S_{4,i}=S_{3,i}=Y_3^{<i}$;
- $S_{2,i}=(Y_2^{<i},Y_3^{<i})$.

Then $U_4=(M_4,Y_3^{<i})\subseteq U_3=(M_3,M_4,Y_3^{<i})\subseteq U_2=(M_2,M_3,M_4,Y_2^{<i},Y_3^{<i})$,
so the nesting is automatic.

- **$P_3\le0$.** Here $\Delta_3^{Y_3}=0$. By the lemma with $Y_3\succeq Y_4$ and $L=Y_{4i}$,
  $\Delta_4^{Y_3}(B_4)=I(Y_4^{<i};Y_{4i}|B_4)-I(Y_3^{<i};Y_{4i}|B_4)\le0$.
- **$P_2\le0$.** Here $\Delta_3^{Y_3}=0$. By the lemma with $Y_2\succeq Y_3$ and $L=Y_{2i}$,
  $\Delta_2^{Y_3}(B_3)\ge0$.
- **$P_1\le0$.** Write $A=Y_2^{<i}$, $E=Y_3^{<i}$ and $B=B_2$.
  - The chain rule gives $\Delta_2^{(A,E)}(B)=-I(E;Y_{2i}|A,B)$.
  - The lemma with $Y_1\succeq Y_2$ and $L=Y_{1i}$ gives $I(Y_1^{<i};Y_{1i}|B)\ge I(A;Y_{1i}|B)$.
    Hence $\Delta_1^{(A,E)}(B)\ge-I(E;Y_{1i}|A,B)$.
  - Combining the two,
    $$P_1\le\lambda_1I(E;Y_{1i}|A,B)-\lambda_2I(E;Y_{2i}|A,B).$$
  - Conditional on $(A,B)=a$, we have $E-X_i-(Y_{1i},Y_{2i})$. Let $p_a$ and $p_{a,E}$ be the
    posteriors of $X_i$. For any channel $D$, the identity
    $I(E;D_i|A=a,B)=J_D(p_a)-\mathbb E[J_D(p_{a,E})]$ holds, because the linear terms
    $\sum_xp_xH(D|x)$ cancel. Therefore
    $$P_1\le\mathbb E\big[f_\lambda(p_{A,E})\big]-\mathbb E\big[f_\lambda(p_A)\big],\qquad p_A=\mathbb E[p_{A,E}\mid A,B].\tag{$*$}$$
  - By Jensen this is $\le0$ when $f_\lambda$ is concave.

So $h_{\mathcal C}\le h_{\mathcal S}$, and achievability gives equality.

For the second equality in Claim 1: $f_\lambda$ is concave and vanishes at the vertices, since
$J_j(\text{vertex})=0$. So $f_\lambda\ge0$ on the simplex, which means
$\lambda_1I(X;Y_1|V)\le\lambda_2I(X;Y_2|V)$ for every $V$. Hence in $\mathcal S$ the top layer can
be moved into receiver 2 ($U_2:=X$) without loss. Conversely, $U_2=X$ is a feasible choice.

For the equivalence in the last bullet of Claim 1: an independent erasure with survival $a$
multiplies every $I(U;\cdot)$ by $a$. ∎

### Claim 2 (Theorem B)
Use the same choices. Then $P_2,P_3\le0$. By $(*)$,
$P_1\le\mathbb E[\mathbb E[f(p_{A,E})|A,B]-f(p_A)]\le\mathbb E[(\operatorname{cav}f-f)(p_A)]\le\delta(f)$.
Sum over $i$ and divide by $n$. ∎

### Claim 3
- The noiseless receiver $Y_1=X$ has $I(U;Y_1^2)=1$.
- With erasures, $Y_2^2$ reveals $U$ only if neither letter is erased, which has probability
  $(1-e)^2$.
- Single-letter, $\lambda_2(1-e)h-\lambda_1h\equiv0$.
- Both channels are less noisy in the right order, $X\succeq\mathrm{BEC}(e)$. ∎

### Claim 4
Binary-input curvature: $-\ln 2\cdot J''=4\varphi(w)$ with $w=(1-2q)^2$ (2026-12-01 BEC/BSC
file, Claim 1). So $f_\lambda$ is concave iff $\lambda_2\varphi_2\ge\lambda_1\varphi_1$.

For EBSC over BEC:
$$\varphi_1=\frac{1-e}{1-w}+\frac{e\,c_r}{1-c_rw},\qquad\varphi_2=\frac{1-e}{1-w}.$$
With $\lambda_1=1$ and $\lambda_2=1+t$, the condition is $t(1-e)(1-c_rw)\ge e\,c_r(1-w)$.
Both sides are linear in $w$. At $w=1$ the condition holds since the left side is $\ge0$, so the
condition is equivalent to its value at $w=0$, namely $t\ge e c_r/(1-e)$.

If $Y_1$ has an atom at $d=1$ of mass $m_1$ and $Y_2$ has none, then
$\varphi_1/\varphi_2\to\infty$ as $w\to1$. ∎

### Claim 5
- **E:** $e c_r/(1-e)=(7/180)/(13/20)=7/117$.
- **E′:** $(16/15625)/(9/25)=16/5625$.
- **Family bound.** In the 2026-12-08 family, non-interleavability via the dual bound needs
  $(1-e)+e c_r<L\le J^*$. So $e c_r/(1-e)<(J^*-(1-e))/(1-e)$. ∎

### Claim 6
Both direction sets are intervals:
- $K$ is a convex cone that contains $J_2$, so $\{s:J_1-sJ_2\in K\}$ is an interval;
- concave functions form a convex cone that contains $J_2$, so $\{s:sJ_2-J_1\text{ concave}\}$ is
  an interval.

Suppose some $s$ lies in both. Then $J_1-sJ_2$ is in $K$, hence concave, and also convex. So it
is affine. It vanishes at the vertices, so it is zero.

Conversely, if $J_1=sJ_2$ then $\rho=\kappa_{12}=s$. ∎

For BMS pairs, the earlier files give the explicit values:
- $\rho=\operatorname{ess\,inf}d\nu_1/d\nu_2$;
- $\kappa_{12}=\sup_w\int\frac{d\nu_1}{1-uw}\big/\int\frac{d\nu_2}{1-uw}\ge\rho$.

For the EBSC/BEC top pair, $\nu_1=(1-e)\delta_1+e\,c_r\delta_{c_r}$ and $\nu_2=(1-e)\delta_1$, so
$\nu_1-s\nu_2\ge0$ iff $s\le1$. Hence $\rho=1$, and the uncovered wedge is exactly
$1<\lambda_2/\lambda_1<\kappa_{12}$, which is the part of the open cone left open in Claim 5.

### Claim 8 (sketch)
Use $S_2=(Y_2^{<i},S_3)$. Pairs $2,\dots,K-1$ are closed by the Wang–Nair virtual histories of the
interleavable subchain, as in 2026-12-08 Claim 2(i). Pair 1 is handled exactly as in Claim 1, with
$E=S_3$.

## Verification

- **Lean 4.** `lean/InfoTheory/PaperProofs/LessNoisyFourScaledTop.lean` (module
  `InfoTheory.PaperProofs.LessNoisyFourScaledTop`) proves the finite algebra of Claims 4–5:
  - `scaled_domination_of_le` and `scaled_domination_iff`: the EBSC/BEC curvature comparison on
    $[0,1)$ is equivalent to $e c\le t(1-e)$;
  - `kappa_E` and `kappa_E2`: the exact thresholds $124/117$ and $5641/5625$;
  - `certified_E` and `certified_E2`: the comparison holds for E and E′ above these thresholds.

  `lake build InfoTheory.PaperProofs.LessNoisyFourScaledTop` succeeds. A `run_cmd` guard allows
  only `propext`, `Classical.choice` and `Quot.sound`.
  `lake env leanchecker InfoTheory.PaperProofs.LessNoisyFourScaledTop` exits 0. There is no
  `sorry` and no `native_decide`.

  Not formalized: the converse of Theorems A and B, van Dijk's criterion, and the BMS curvature
  formula. These are on paper only.
- **Numerics.** `code/scaled_top_merge.py` is written to the log `code/scaled_top_merge.log`.
  - At $\lambda_2=\lambda_1$ the grid $\delta$ matches the exact value $e(1-h(r))$ to 5 digits,
    for both chains.
  - $\delta\to0$ at $\lambda_2/\lambda_1=\kappa$, which is consistent with Claim 4.
- **Review.** I checked the converse by hand: every Markov chain, every sign of the swap lemma,
  and the nesting. No independent reviewer has checked it. The proof is short, and a referee
  should check two points in particular:
  - the level-1 residual identity;
  - the use of the swap lemma with conditioning $B=B_2$ in $P_1$.

## Dead ends

1. **Mirror argument at the bottom pair.** I tried to close pair 3 with
   $S_4=(Y_4^{<i},E)$ or $(Y_3^{<i},E)$ under concavity of $\lambda_4J_4-\lambda_3J_3$. That
   forces $S_3\supseteq Y_4^{<i}$. Closing pair 2 with such an $S_3$ then needs either:
   - scaled concavity at the middle pair, which is impossible for a BEC over a BSC, because
     $\kappa_{23}=\infty$; or
   - $Y_4$ degraded from a sandwiched virtual receiver, which is interleavability again.

   The construction is asymmetric: extra history can be *added* at the top for free, but not at
   the bottom.
2. **Scaled concavity at the middle pair.** This needs the same at pair 1, or
   $Y_1\succeq(Y_2,Y_3)$ / $Y_1\succeq(Y_2,Y_4)$ as vector receivers. The latter are
   interleavability (2026-12-01 Claim 6). For E both fail.
3. **Closing the wedge by combining top certificates.** This is impossible by Claim 6. The
   bottom certificates depend on $\lambda_4/\lambda_3$, which is independent of $\lambda_2/\lambda_1$.
   So no union of per-direction certificates covers the wedge times an uncertified bottom range.
4. **Randomized mixing of the two top histories.** I tried a flag $\Theta$ that picks
   $(Y_2^{<i},Y_3^{<i})$ or $Y_3^{<i}$, as a time-sharing variable inside $U_2$. The residual
   becomes $\alpha\mathbb E f(p_{AE})+(1-\alpha)\mathbb E f(p_E)-\mathbb E f(p_A)$. I could not
   sign it in the wedge from the available constraints, which are
   $\mathbb E J_D(p_A)\le\mathbb E J_D(p_E)$ for all channels $D$. This is not proved impossible.
   It is the most natural next step.

## Novelty check

On 2026-12-12 I ran two web searches:
- "less noisy broadcast channel four receivers capacity region superposition weighted sum converse";
- "less noisy receivers K-receiver broadcast channel private messages capacity 2024/2025/2026".

The hits were arXiv:1001.1799 (Wang–Nair), arXiv:0901.0595, arXiv:2606.12839 (sum-broadcast),
arXiv:1812.10520, arXiv:1812.10525, arXiv:2010.00851 and arXiv:1508.04228. None settles $K=4$, and
none uses a vector-history top auxiliary or a scaled (erased-receiver) domination condition.

In this repository, the prior converse ideas are:
- Wang–Nair sandwich histories;
- the codex single history plus cone or oscillation;
- the 2026-12-08 mixed scalar histories, whose options (i)–(iii) all require a *single* virtual
  receiver $T$.

Theorem A's history $(Y_2^{<i},Y_3^{<i})$ is not of that form: neither $Y_1\succeq(Y_2,Y_3)$ nor
the cone conditions hold for E. The 2026-12-08 file's statement that E and E′ escape every known
sufficient condition in every open-cone direction is now outdated.

## References

- Prior attempts:
  - `2026-12-01-claude-opus-5-5-reductions-and-two-letter-test.md`: open-cone reduction, vector
    receivers;
  - `2026-12-01-claude-opus-5-5-bec-bsc-interleavability.md`: $\varphi$ criterion, $J^*$;
  - `2026-12-03-codex-attack-less-noisy-four.md`: swap lemma (1), identity (3), oscillation
    bounds;
  - `2026-12-06-claude-opus-5-5-bms-certificate-limits.md`: $\nu$-measures;
  - `2026-12-08-claude-opus-5-5-open-bms-instance.md`: chains E and E′, mixed-history residual.
- Z. V. Wang and C. Nair, arXiv:1001.1799; C. Nair and Z. V. Wang, *IEEE Trans. Inf. Theory*,
  57(7):4058–4062, 2011 (Lemma 1).
- M. van Dijk, *IEEE Trans. Inf. Theory*, 43(2):712–714, 1997 (less noisy iff concavity).
- J. Körner and K. Marton, "Comparison of two noisy channels," 1977.

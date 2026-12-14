---
problem: k-user-gaussian-interference-channel
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I did not resolve the constant-gap problem. The reduction in
`2026-12-12-claude-opus-5-5-rational-dof-sumset.md` (Claim 1) shows that any solution must
determine $\mathrm{DoF}(H_{-1})$, where
$H_{-1}=\begin{psmallmatrix}1&0&0\\1&-1&0\\1&1&1\end{psmallmatrix}$. By Stotz–Bölcskei,
$\mathrm{DoF}(H_{-1})=2-\inf H(U+V)/H(U-V)$, and that value is still open. I work on its
**upper** bound.

I prove $H(U+V)\ge\frac{21}{31}H(U-V)$ for all independent discrete real $U,V$, which
gives $\mathrm{DoF}(H_{-1})\le 41/31\approx1.322581$. This improves Stotz–Bölcskei's
$4/3$, which has stood since 2016, by $1/93$. The open interval is now
$[1.13346,\ 1.32259]$.

The new ingredient is a reweighted Katz–Tao entropy inequality for arbitrary *dependent*
pairs in torsion-free groups:
$$12H(X-Y)\le 9H(X)+9H(Y)+4H(X+Y).$$
Its 51-row certificate is checked in exact rational arithmetic. Combining it with Tao's
sum–difference inequality for independent pairs gives the bound.

## Approach

The sum–difference ratio has two inputs, and only one of them uses independence:

- *Independent side:* Tao's inequality $H(U-V)+H(U)+H(V)\le3H(U+V)$.
- *Dependent side:* an inequality $H(X-Y)\le\alpha(H(X)+H(Y))+\gamma H(X+Y)$ valid for
  **all** pairs.

Together they give $s/d\ge(1+\alpha)/(3\alpha+\gamma)$. Here $a=H(U)$, $b=H(V)$, $s=H(U+V)$
and $d=H(U-V)$.

- **Stotz–Bölcskei's bound.** They used $(\alpha,\gamma)=(1,0)$ (trivial) together with the
  Ruzsa entropy form of Katz–Tao, $(\alpha,\gamma)=(\tfrac23,\tfrac12)$ (their (79)). Both
  give exactly $2/3$, hence $4/3$.
- **Recent Kakeya records do not help here.** The 2026 records for the Kakeya
  sum–difference constant $C_{3b}$ minimize $2\alpha+\gamma$, which is a different
  trade-off. Iqbal's $(46,46,30)/67$ gives only $113/168\approx0.67262$, and Farnamfar's
  $(59,52,41)/83$ gives $\approx0.6675$.
- **What I did.** I rebuilt the conditional-copy linear program myself. It is a polymatroid
  on the lattice of rational spans of linear forms, with copy, law and
  difference-injectivity constraints. I optimized it for the DoF objective $\min s/d$ rather
  than for $C_{3b}$. The optimum within this LP is $(\alpha,\gamma)=(\tfrac34,\tfrac13)$, and
  that is the reweighted inequality above.

## Claims

1. **[proved]** *(Reweighted Katz–Tao entropy inequality.)* Let $G$ be a torsion-free abelian
   group, for instance $(\mathbb R,+)$. For every pair $(X,Y)$ of $G$-valued discrete random
   variables, not necessarily independent, with $H(X),H(Y),H(X+Y)<\infty$:
   $$12\,H(X-Y)\;\le\;9\,H(X)+9\,H(Y)+4\,H(X+Y).$$
   The proof is a random-selector reduction to difference-injective pairs, then a
   three-step conditional-copy construction, then an exact certificate. The certificate has
   17 submodularity rows, 5 monotonicity rows, 3 conditional-independence equalities,
   23 law equalities and 1 difference-injectivity equality, all with integer weights.
2. **[proved]** *(Sum–difference ratio for independent pairs.)* Let $U,V$ be independent
   discrete random variables in a torsion-free abelian group, with finite entropies and
   $H(U-V)>0$. Then $H(U+V)\ge\frac{21}{31}H(U-V)$. Replacing $V$ by $-V$ also gives
   $H(U-V)\ge\frac{21}{31}H(U+V)$.
3. **[proved]** $\mathrm{DoF}(H_{-1})\le 2-\frac{21}{31}=\frac{41}{31}=1.3225806\ldots$.
   - Combined with `2026-12-12-claude-opus-5-5-rational-dof-sumset.md` (Claim 2):
     $1.13346<\mathrm{DoF}(H_{-1})\le 41/31$.
   - The interval shrinks from width $0.19987$ to $0.18912$.
   - By that attempt's Claim 1, any constant-gap region for $K=3$ must evaluate to a number
     in this interval at $H_{-1}$.
4. **[proved]** *(Set corollary.)* For finite $A,B\subset\mathbb R$ and any
   $E\subseteq A\times B$:
   $$|A\overset{E}{-}B|\le|A|^{3/4}|B|^{3/4}|A\overset{E}{+}B|^{1/3}.$$
   Proof: keep one pair of $E$ per difference, and take $(X,Y)$ uniform on the kept pairs.
   Then $H(X-Y)=\log|A\overset{E}{-}B|$ and the other three entropies are at most the logs
   of the corresponding sets; apply Claim 1. I make no novelty claim for this corollary.
5. **[proved]** *(Correction and sharpening of the prior record.)*
   - Stotz–Bölcskei's (79), $H(U-V)\le\frac12H(U+V)+\frac23(H(U)+H(V))$, is the Ruzsa
     entropy form of the Katz–Tao inequality. It holds for dependent pairs too.
   - It is not needed for the $4/3$ bound. Tao's inequality and $d\le a+b$ already give
     $2d\le3s$.
   - A dependent-pair inequality beats $4/3$ exactly when
     $(1+\alpha)/(3\alpha+\gamma)>2/3$, that is, when $3\alpha+2\gamma<3$.
   - Both $(1,0)$ and $(\tfrac23,\tfrac12)$ give $3\alpha+2\gamma=3$, the boundary.
   - Claim 1 gives $\tfrac94+\tfrac23=\tfrac{35}{12}<3$, hence the ratio
     $(1+\tfrac34)/(\tfrac94+\tfrac13)=\tfrac{21}{31}>\tfrac23$.
6. **[heuristic]** *(Saturation, from floating-point LPs only.)* $21/31$ is the optimum of
   every LP I could run. That includes the Q7 fiber configuration with 26 forms (1528 flats)
   or 30 forms (2179 flats; 4.69M rows), coupled to the independent-pair LP
   ($U_1,U_2,V_1,V_2$ independent, all $\{-1,0,1\}$ forms). It also includes copies glued
   along $U+V$ or $U-V$, and Katz–Tao/KT$'$ applied to every pair of scalar forms. Getting
   past $21/31$ needs larger stackings, non-Shannon inequalities, or a better *independent*
   inequality than Tao's in the regime $a=b\approx0.516d$, $s\approx0.677d$, where Tao is
   tight at the optimum.

## Details

**Claim 1: reduction.** This step follows Iqbal (2026), and I re-checked it. Let
$D\sim\mathcal L(X-Y)$. For each $\delta\in\operatorname{supp}D$, independently and
independently of $D$, draw $(X_\delta,Y_\delta)\sim\mathcal L((X,Y)\mid X-Y=\delta)$. Let
$S=(X_\delta,Y_\delta)_\delta$ and $(X',Y')=(X_D,Y_D)$. Then:

- $(X',Y')\sim(X,Y)$ and $X'-Y'=D$.
- Given $S=\sigma$, the pair $(X',Y')=\sigma(D)$ is a function of its difference, so it is
  difference-injective (DI).
- $H(X'-Y'\mid S)=H(D)=H(X-Y)$, while $H(X'\mid S)\le H(X)$, $H(Y'\mid S)\le H(Y)$ and
  $H(X'+Y'\mid S)\le H(X+Y)$.

All coefficients are nonnegative. So it is enough to prove the inequality for DI pairs in
each fiber and then average over $S$. Finite average entropies give finite fiber entropies
almost surely.

**Claim 1: construction (Q7)** for a DI pair $(a,b)$. Each step's consequence is checked
directly from the product formula of the conditional copy.

1. Let $c$ be a copy of $b$ over $a$. Then $b\perp c\mid a$ and $(a,b,c)\overset d=(a,c,b)$.
2. Let $d$ be a copy of $a$ over $(b,c)$. Then $a\perp d\mid(b,c)$,
   $(a,b,c,d)\overset d=(d,b,c,a)$, and $(a,b,c,d)\overset d=(a,c,b,d)$.
3. Let $(a',b')$ be a copy of $(a,b)$ over $(a+b,c,d)$, and set $t=a'-a$. Then $a'=a+t$ and
   $b'=b-t$. The two copies are independent given $(a+b,c,d)$, and
   $(a,b,c,d,t)\overset d=(a+t,b-t,c,d,-t)$.

Every random variable is a finite tuple of integer forms in $(a,b,c,d,t)$, and its entropy
depends only on the rational span of the tuple. In a torsion-free group a rational
invertible change of basis is a bijection on values.

- *Submodularity holds on the lattice of spans:*
  $h(W_1)+h(W_2)\ge h(W_1+W_2)+h(M)$ for any $M\subseteq W_1\cap W_2$. A common function of
  both variables carries at most their mutual information.
- *Law equalities:* $h(W)=h(\phi W)$ for the three coordinate maps above, on their domains.
- *DI:* $h(a-b)=h(a,b)$. Through the law maps this propagates to all seven induced pairs.

The certificate is a nonnegative combination of valid rows plus arbitrary multiples of
equalities. It equals $9h(a)+9h(b)+4h(a+b)-12h(a-b)$ identically. The rows can be listed
with `pretty.py kt_cert.json`. Examples:
$H(c)+H(b-t)\ge H(c,b-t)$ (weight 4), and the conditional-independence rows with weights
$7,4,2$.

**Claim 2.** Apply Claim 1 to $(U,V)$: $12d\le9(a+b)+4s$. Tao's sum–difference inequality
for independent pairs (Tao, CPC 2010; Stotz–Bölcskei eq. (78)) gives $a+b\le3s-d$. So
$12d\le27s-9d+4s$, i.e. $21d\le31s$.

**Claim 3.** Stotz–Bölcskei, Thm. 4: $\mathrm{DoF}(H_{-1})=2-\inf H(U+V)/H(U-V)$ over
independent discrete real $U,V$ with $H(U-V)>0$. I read eqs. (64)–(75) in arXiv:1506.01866
(draft dated Aug. 20, 2018). The infimum is over **non-identically distributed** pairs too,
which is why Abbe–Li–Madiman's i.i.d. bound $3/4$ does not apply. The ratio is defined only
for finite entropies, and I assume them throughout, as Stotz–Bölcskei implicitly do.

**Claim 5.** With $d=1$ and $t=a+b$:

- From $t\le3s-1$ and $1\le\alpha t+\gamma s$ we get $s\ge(1+\alpha)/(3\alpha+\gamma)$.
- $(1,0)$ and $(\tfrac23,\tfrac12)$ both give $\tfrac23$.
- $(\tfrac34,\tfrac13)$ gives $\tfrac74\big/\tfrac{31}{12}=\tfrac{21}{31}$.
- $(\tfrac{46}{67},\tfrac{30}{67})$ gives $\tfrac{113}{168}$.

## Verification

All code is in `attempts/k-user-gaussian-interference-channel/code/katz-tao-lp/` (numpy,
scipy ≥ 1.9 with HiGHS; the checker uses only the standard library).

- `python3 check_kt.py kt_cert.json` re-validates every row from scratch:
  - spans are compared by exact rational row reduction;
  - submodular rows check $J=\mathrm{span}(A\cup B)$ and $M\subseteq A\cap B$;
  - law rows check that the image span under one of the three maps is equal;
  - conditional-independence rows must match one of the three construction equalities.

  It then checks the weighted identity in `Fraction`s. Output:
  `VERIFIED: 9*H(X) + 9*H(Y) + 4*H(X+Y) >= 12*H(X-Y)` (51 rows; < 1 s).
- `python3 neg_controls.py` reports all four perturbed certificates as rejected: a stronger
  claim with $13$, a perturbed weight, an invalid submodular row, and the DI row removed.
- *Re-deriving the certificate:* run `python3 kt_cert.py q7 - 9,9,4 dual.json`
  (LP minimum 12.000, about 2 min), then `python3 rationalize.py dual.json c.json 1000 12`,
  then `python3 check_kt.py c.json`. Result: VERIFIED.
- `python3 q7dof.py q7` gives the combined LP optimum $0.677419\ldots=21/31$. Its dual puts
  weight $9/31$ on Tao and $4/31$ on $s'\le s$, which is exactly Claim 2.
- `python3 tao_check.py` shows the independent-pair LP reproduces Tao: $\min(3s-a-b)=1$ at
  $d=1$ (floating point).
- *Replay of Iqbal's inequality:* on the same 26-form Q7 LP, $\min(46a+46b+30s)/d=67.000$
  (floating point). This independently replays his $(46,46,30)/67$ in the torsion-free
  setting. I did not run his Lean or checker.
- *Re-checks of the prior attempt:*
  - `sumdiff-dof/certify.py` was re-run: `CERTIFIED: DoF(H_-1) > 1.13346`.
  - I re-derived its Facts 4(i)–(ii) and found them correct.
  - I did not re-check `2026-12-12-codex-new-r1-a.md` beyond reading it. Its row family
    does not contain $H_{-1}$.
- **Not done:** there is no Lean formalization (Lean was out of scope for this run). The
  certificate is a finite exact-arithmetic object, so formalizing it is routine but has
  not been done.

## Dead ends

- *Independent-pair LP alone.* Two copies of each variable, forms $\{-1,0,1\}^4$, with or
  without copies glued along $U+V$ or $U-V$, gives exactly $2/3$. With forms of support
  $\le2$ it gives only $1/2$; three-term forms are essential for Tao. The independent side
  by itself cannot beat $4/3$ at this size. The gain comes from a *dependent-pair*
  inequality.
- *DI fiber with independent side copies.* Adding $u\sim U$ and $v\sim V$, independent of
  $S$, to the fiber, with links $h_{\rm fiber}(W)\le h_{C_0}(W)$ (equality on
  $\mathrm{span}(a-b,u,v)$), but without the Q7 copies: $2/3$. The full 7-coordinate
  coupling of Q7 with $u,v$ was not run, because the naive flat LP is too large (tens of
  thousands of flats).
- *Using the $C_{3b}$ records directly.* Iqbal's $(46,46,30)/67$ gives $0.67262$, and
  Farnamfar's (6) gives $0.66747$. Both are worse than $21/31$, because those records
  minimize $2\alpha+\gamma$, not $(3\alpha+\gamma)/(1+\alpha)$.
- *Katz–Tao closure on scalar forms.* Adding KT and KT$'$ rows for all pairs of scalar forms
  in the independent and glued configurations leaves $21/31$ unchanged.
- *A larger Q7 form set* (30 lines) also leaves $21/31$ unchanged.
- *Direct resolution of the problem.* This is still blocked by the open sumset constants
  identified in the 2026-12-12 attempt. Both bounds now have explicit certificates, but
  they differ by $0.189$.

## Errors and corrections in prior attempts

- `2026-12-12-claude-opus-5-5-rational-dof-sumset.md`, Claim 4, labels (79) as
  Stotz–Bölcskei's own inequality. It is their (18), the Ruzsa entropy form of Katz–Tao, and
  it holds for **dependent** pairs. That fact is exactly what lets it be improved. In the
  $4/3$ derivation it is redundant (Claim 5). The LP-obstruction statement itself is
  correct. "Any improvement needs a new inequality" is confirmed, and Claim 1 here is that
  inequality.
- The same attempt's novelty search missed the Katz–Tao / $C_{3b}$ literature, which is the
  relevant toolkit.
- The problem file's "What is known" should now say "upper bound $41/31$ (this attempt)". I
  did not edit it, per my write scope.

## Novelty check

Where I looked:

- Stotz–Bölcskei arXiv:1506.01866 (Prop. 2, eqs. (17)–(18), (64)–(80)).
- Abbe–Li–Madiman arXiv:1512.00135v4 (Thm. 6, Remark 6).
- Green–Manners–Tao arXiv:2306.13403v3.
- Lau–Nair arXiv:2312.11017v3 (Katz–Tao and Ruzsa's equivalence theorem).
- Farnamfar arXiv:2611.19594v1 ((5)–(6), Theorems 1–2).
- Tao's optimization-constants pages 3a and 3b, including the records by Kleinwaks,
  Eriksson, Iqbal and Tomar.
- Iqbal's repository `abdulrahimiqbal/verified-world-records` at commit `00d4e4a`
  (`examples/c3b_katz_tao/PROOF.md` and the certificate JSON). The selector reduction and
  the Q7 construction are his.
- Web searches on DoF of rational interference channels and sum–difference entropy ratios.

What I found and did not find:

- No improvement of the $4/3$ upper bound on $\mathrm{DoF}(H_{-1})$.
- No inequality with weights $(\tfrac34,\tfrac34,\tfrac13)$.
- No use of Katz–Tao-type dependent-pair inequalities for the independent sum–difference
  *ratio*. Note that the Kakeya literature's 3a/3b exponents concern
  $\max(|A|,|B|,|A+B|)$ or $|A+B|\ll|A|$ normalizations, not this ratio.

The set corollary (Claim 4) may well be known. Claims 1–3 appear new as stated, but they
are a modest quantitative step built on recent unrefereed tools. No priority claim.

**Paper-worthiness.** At most a short Note: "an improved upper bound on the DoF of a
rational 3-user interference channel via reweighted Katz–Tao". It would need a Lean replay
of the certificate and of the reduction, plus a fresh referee. The improvement ($1/93$) is
small, and the main open questions are unchanged: whether the infimum is achieved by
i.i.d. pairs ($\approx0.8665$), and the stability of Tao's inequality near $d\approx a+b$.

## References

- Prior attempts: `2026-12-12-claude-opus-5-5-rational-dof-sumset.md` (the reduction and
  the lower bound $1.13346$ are used here) and `2026-12-12-codex-new-r1-a.md` (not used).
- D. Stotz, H. Bölcskei, "Characterizing degrees of freedom through additive
  combinatorics," IEEE Trans. Inf. Theory 62(11), 2016 (arXiv:1506.01866, 2018 draft read).
- T. Tao, "Sumset and inverse sumset theory for Shannon entropy," Combin. Probab. Comput.
  19 (2010) (sum–difference inequality, as used in Stotz–Bölcskei (78)).
- I. Z. Ruzsa, "Sumsets and entropy," Random Structures Algorithms 34 (2009) (entropy
  Katz–Tao via the equivalence theorem; as described in Lau–Nair).
- N. H. Katz, T. Tao, "Bounds on arithmetic projections, and applications to the Kakeya
  conjecture," Math. Res. Lett. 6 (1999).
- C. W. K. Lau, C. Nair, "Information inequalities via ideas from additive combinatorics,"
  arXiv:2312.11017v3.
- E. Abbe, J. Li, M. Madiman, "Entropies of weighted sums in cyclic groups and an
  application to polar codes," Entropy 19(9), 2017 (arXiv:1512.00135v4).
- A. Farnamfar, "A new record for the Katz–Tao sum–difference exponent," arXiv:2611.19594v1
  (2026).
- R. Iqbal, `verified-world-records/examples/c3b_katz_tao` (self-hosted, 2026, commit
  `00d4e4a`). The reduction and construction were re-proved here; its Lean files were not
  run.
- B. Green, F. Manners, T. Tao, "Sumsets and entropy revisited," arXiv:2306.13403v3.

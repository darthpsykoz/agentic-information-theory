---
problem: k-user-gaussian-interference-channel
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-13-claude-opus-5-5-reweighted-katz-tao.md` (code in `code/katz-tao-lp/`). I wrote my own
exact checker, ran a semantic replay of the conditional-copy construction on explicit
distributions, redid the algebra, and read the primary sources.

**The mathematics holds.**

- The 51-row certificate for $12H(X-Y)\le9H(X)+9H(Y)+4H(X+Y)$ is valid.
- The combination with Tao's inequality gives exactly $21/31$.
- The transfer to $\mathrm{DoF}(H_{-1})\le41/31$ through Stotz–Bölcskei Thm. 4 is sound.

**The inequality holds more widely than claimed.** It is valid in every abelian group, not just
torsion-free ones. Every form tuple in the certificate generates a saturated $\mathbb Z$-lattice.

**The repairs concern scope, attribution and novelty framing.**

1. "$4/3$ has stood since 2016" needs qualifying. Every 2026 Katz–Tao ($C_{3b}$) certificate
   (Farnamfar, arXiv Nov. 2026; Iqbal; Eriksson), combined with Tao, already implies
   $\mathrm{DoF}(H_{-1})<4/3$. The best of these gives $223/168\approx1.32738$. The attempt's
   real gain over what was already implied is about $0.0048$.
2. The random-selector reduction is Lemma 6 of Farnamfar (arXiv:2611.19594v1). It is not Iqbal's.
3. The novelty search missed the $C_{3a}$ literature. Kleinwaks (2026) and Eriksson (2026) prove
   the *set* analogue $|X-Y|\le|X+Y|^{\lambda}$ with $\lambda\approx1.4543<31/21$, and their
   transfer $C_{3a}\le2-1/\lambda$ has the same shape as the DoF formula. It does not imply the
   entropic result for independent pairs, but it is the closest prior art.

**Verdicts.**

| claim | verdict |
|---|---|
| Claim 1 | CONFIRMED-WITH-REPAIRS (scope wider; countable-support technicality) |
| Claim 2 | CONFIRMED |
| Claim 3 | CONFIRMED |
| Claim 4 | CONFIRMED (equivalent to Claim 1 via Ruzsa's equivalence theorem) |
| Claim 5 | CONFIRMED-WITH-REPAIRS (wording about what Stotz–Bölcskei used) |
| Claim 6 | heuristic, supporting LP replayed |
| Correction of the 2026-12-12 attempt | CONFIRMED in substance |

**Paper-worthiness.** Not a standalone paper. At most a short Note, and only bundled with more,
for example bounds for all rational $\lambda$ or an entropic analogue of the Kleinwaks method.

## Approach

1. Read `AGENTS.md`, the template, the problem file, all three attempts in this directory,
   `sumdiff-dof/` and all of `code/katz-tao-lp/`.
2. Fetched and read the primary sources (versions in References).
3. Wrote four independent scripts, listed in Verification. None imports the attempt's code.

## Claims

1. **[proved; exact computation]** *(Certificate identity.)* The 51 rows of
   `code/katz-tao-lp/kt_cert.json` are valid on the Q7 configuration, and their weighted sum is
   identically $9h(a)+9h(b)+4h(a+b)-12h(a-b)$.
   - Row types: 17 submodularities $h(A)+h(B)\ge h(A\vee B)+h(M)$ with $M\subseteq A\cap B$,
     5 monotonicities, 3 conditional-independence (CI) equalities, 23 law equalities,
     1 difference-injectivity (DI) equality, plus a normalization row and a trivial row.
   - There are 54 distinct entropy terms.
   - I re-derived every row type from first principles, with no reliance on the `kind` labels
     or on `check_kt.py`.
2. **[proved; exact computation + argument]** *(Torsion is not needed.)* Claim 1 holds for
   finitely supported $(X,Y)$ in **every** abelian group.
   - Every form list in the certificate generates a saturated sublattice of $\mathbb Z^5$
     (Smith invariants all 1).
   - Every identification and containment the certificate uses holds at the level of
     $\mathbb Z$-lattices: equal spans, $J=A\vee B$, $M\subseteq A,B$, law images.
   - So each step is an integer unimodular re-encoding, valid in any abelian group.
   - The CI, law and DI equalities and the selector reduction never use the group structure.
   - The attempt's "torsion-free; division by integers" justification is sufficient, but not
     necessary. Iqbal claims the same scope for his $(46,46,30)/67$.
3. **[proved]** *(Construction semantics.)* I re-derived the three copy steps.
   - Step 1, $c$ a copy of $b$ over $a$: $p(a,b,c)=p(a)p(b|a)p_{B|A}(c|a)$. This gives
     $I(b;c|a)=0$ and $(a,b,c)\overset d=(a,c,b)$.
   - Step 2, $d$ a copy of $a$ over $(b,c)$: this gives $I(a;d|bc)=0$ and
     $(a,b,c,d)\overset d=(d,b,c,a)$. Because $p_{BC}$ and $p_{A|BC}$ are symmetric under
     $b\leftrightarrow c$ (from step 1), it also gives $(a,b,c,d)\overset d=(a,c,b,d)$.
   - Step 3, $(a',b')$ a copy of $(a,b)$ over $W=(a+b,c,d)$: this gives $a'+b'=a+b$. Exchanging
     the two conditionally i.i.d. copies maps $(a,b,c,d,t)\mapsto(a+t,b-t,c,d,-t)$, where
     $t=a'-a$. The CI is $I(ab;a'b'\mid W)=0$.
   - All three law maps are involutions, so the direction of a law row does not matter.
   - This matches `check_kt.py`'s `MAPS`/`CI` and `q7.py`, and Iqbal's `PROOF.md`.
4. **[proved]** *(Selector reduction.)* The reduction is correct for finitely supported pairs.
   It is identical to Farnamfar's Lemma 6: nonnegative weights, $H(X'-Y'|S)=H(D)$, and
   conditioning reduces entropy.
   - For countably supported pairs with finite entropies, as in Claim 1, the selector $S$ is an
     infinite product. A sentence is needed: $S$ lives in a standard Borel space, so conditional
     entropies are averages over regular conditional laws. A truncation argument also works.
   - **Repair:** add that sentence, or restrict Claim 1 to finite support. Nothing downstream
     needs more than finite support (Claim 6 below).
5. **[proved; exact arithmetic]** *(Claim 2 algebra.)* From $12d\le9(a+b)+4s$ and
   $a+b\le3s-d$ we get $21d\le31s$.
   - Add the trivial constraints $\max(a,b)\le s,d\le a+b$ and the swapped Tao inequality
     $s+a+b\le3d$. The exact LP minimum of $s/d$ is still $21/31$, attained at
     $(a,b,s)=(21/31,11/31,21/31)$ with $d=1$.
   - $41/31=2-21/31$ and $4/3-41/31=1/93$.
   - The attempt's combined Q7 LP (`q7dof.py q7`, replayed in 40 s) returns $0.6774193548=21/31$,
     with duals $9/31$ (Tao) and $4/31$ ($s'\le s$).
6. **[proved]** *(Transfer to DoF.)* I read Stotz–Bölcskei, arXiv:1506.01866.
   - Thm. 4, (64): $\mathrm{DoF}(H_\lambda)=2-\inf H(U+V)/H(U+\lambda V)$. The infimum is over
     independent *discrete* $U,V$ with $H(U+\lambda V)>0$.
   - Footnote 8: "discrete random variable" means one taking **finitely many values**. The values
     are real, since they are channel inputs.
   - $\mathbb R$ is torsion-free, all entropies are finite, and independence is not used by
     Claim 1. So Claim 2 applies and $\mathrm{DoF}(H_{-1})\le41/31$.
   - The attempt says Stotz–Bölcskei "implicitly" assume finite entropy. In fact they explicitly
     restrict to finite support. This is harmless.
7. **[proved; exact arithmetic]** *(Already-implied improvements of $4/3$.)* Symmetrize
   $H(X-Y)\le\alpha_xH(X)+\alpha_yH(Y)+\gamma H(X+Y)$ by $X\leftrightarrow Y$ and combine with Tao.
   This gives $s/d\ge(1+\alpha)/(3\alpha+\gamma)$, where $\alpha=(\alpha_x+\alpha_y)/2$.
   Results, from `referee_dof_algebra.py`:

   | dependent-pair inequality | implied $\mathrm{DoF}(H_{-1})\le$ |
   |---|---|
   | Katz–Tao/Ruzsa $(2/3,2/3,1/2)$ | $4/3$ |
   | Farnamfar (6) $(59,52,41)/83$ (arXiv Nov. 14, 2026) | $1.332530$ |
   | Farnamfar Thm. 1 (no 2-torsion) | $1.329973$ |
   | Iqbal $(46,46,30)/67$ (Dec. 10, 2026, self-hosted) | $223/168=1.327381$ |
   | Eriksson $(377990,377990,246559)/550576$ (Dec. 12, 2026) | $1.327384$ |
   | **this attempt $(3/4,3/4,1/3)$** | $41/31=1.322581$ |

   So the first improvement of $4/3$ was already a two-line corollary of a public arXiv preprint,
   although I found no one who stated it. The attempt's Dead-ends section notes these numbers, but
   its Summary sentence "improves … $4/3$, which has stood since 2016" overstates the point.
   - $(3/4,1/3)$ is **not** implied by any convex combination of these inequalities, the trivial
     $(1,0)$, or the elementary $(1/2,1)$. I checked this exactly, so the inequality is a genuinely
     new trade-off point.
   - Its $C_{3b}$ value is $2\alpha+\gamma=11/6$, the same as Katz–Tao. It is no Kakeya record, as
     the attempt says.
8. **[proved]** *(Attribution.)*
   - The random-selector reduction to DI pairs is Lemma 6 ("Removal of the injectivity
     restriction") of Farnamfar arXiv:2611.19594v1 (Nov. 14, 2026). Iqbal (Dec. 10, 2026) used it
     after that. The Q7 configuration itself is Iqbal's (`PROOF.md` at `00d4e4a`, Step 2,
     identical construction).
   - The attempt's Approach says Stotz–Bölcskei "used $(1,0)$ (trivial) together with" Ruzsa's
     form. In fact they used Tao (78) $\times\tfrac23$ + (79). They never use the trivial bound.
     Claim 5's mathematics, that both give exactly $2/3$, is correct.
9. **[proved]** *(Correction of the 2026-12-12 attempt.)* The correction is confirmed in
   substance, with one point of tone.
   - Stotz–Bölcskei state (18)/(79) only "for independent discrete random variables" and cite
     Ruzsa 2009 and Tao 2010.
   - Lau–Nair v3, Thm. 4, records Ruzsa's entropy Katz–Tao
     $H(X-Y)\le\tfrac23H(X)+\tfrac23H(Y)+\tfrac12H(X+Y)$ for **arbitrary (dependent)** finitely
     supported pairs in finitely generated torsion-free groups. It is obtained from the set
     Katz–Tao lemma by Ruzsa's Equivalence Theorem 2 (their Thm. 3).
   - The 2026-12-12 file wrote "Stotz–Bölcskei's (79)", which is an equation reference rather than
     an authorship claim. The substantive point stands: (79) is not SB's, and it holds for
     dependent pairs, so it could be improved. The 2026-12-12 LP-obstruction statement remains
     correct.
   - Ruzsa's equivalence theorem also shows that Claim 4 (the restricted-sumset corollary) is
     **equivalent** to Claim 1 in finitely generated torsion-free groups, not merely implied by
     it.
10. **[heuristic]** *(Missed prior art, and a direction.)* The DoF quantity
    $2-\inf H(U+V)/H(U-V)$ is the entropic, independent-pair twin of the two-set exponent
    $\lambda$ in $|X-Y|\le|X+Y|^\lambda$.
    - Kleinwaks (2026, v1.1 Oct. 6, 2026) proved $\lambda\le1.454277$ for all finite sets in any
      abelian group, improving the classical $3/2$. Eriksson (Dec. 9, 2026) proved $1.453970$.
      Both use two-copy certificates with Matúš/Csirmaz–Csirmaz non-Shannon inequalities, and
      both transfer to $C_{3a}\le2-1/\lambda$. The classical $3/2$ and $C_{3a}\le4/3$ are the set
      shadows of exactly the LP $2d\le3s$ behind Stotz–Bölcskei's $4/3$.
    - Their proofs bound entropies of *independent convolutions of the DI coupling's marginals* by
      **support sizes**. So they do not give $H(U-V)\le\lambda H(U+V)$ for independent $U,V$, and
      they neither supersede nor imply $41/31$. Conversely, $31/21\approx1.476$ does not imply a
      set result.
    - Adapting the Kleinwaks/Eriksson grid and two-copy method to the entropic setting is the
      obvious next attack. A paper would have to position against these works.

## Details

**Claim 2 (lattices).** For an integer matrix $M$ of rank $r$, the index of its row lattice in
its saturation is the product of its Smith invariants. `referee_check_cert.py` computes this
for every form list in every row. It also tests each $\mathbb Z$-containment $L_1\subseteq L_2$ as
$\mathrm{snf}(L_2\cup L_1)=\mathrm{snf}(L_2)$ together with the $\mathbb Q$-containment. The result:
every term is saturated, and no row-level $\mathbb Z$ issue arises. Here is why saturation
suffices.

- If two tuples generate the same $\mathbb Z$-lattice, each form of one is an integer combination
  of the other. So each tuple is a function of the other in any abelian group.
- Two saturated lattices with the same $\mathbb Q$-span are equal.

The semantic replay below also passes every row in $\mathbb Z/2,\dots,\mathbb Z/6$.

**Claim 4 (countable support).** For finite support, $S$ ranges over a finite product, so all
quantities are ordinary finite conditional entropies. Countable support is fine with regular
conditional laws, but the file should say so.

## Verification

All four scripts are in `attempts/k-user-gaussian-interference-channel/code/`. Run them from
`code/katz-tao-lp/`.

- `python3 ../referee_check_cert.py kt_cert.json` (stdlib only, about 3 s).
  - My own Fraction elimination, with subspace equality by rank tests, not RREF keys.
  - It re-derives each row's validity from scratch and does the $\mathbb Z$-lattice audit.
  - Output: `identity exact: sum_rows == 9 h(a)+9 h(b)+4 h(a+b) - 12 h(a-b)`, kinds
    `submod 17, mono 5, CI 3, law 23, DI 1, norm 1, nn 1`, `row-level Z issues: []`,
    `non-saturated … : 0`.
- `python3 ../referee_semantic.py kt_cert.json 70 7`.
  - Random DI pairs (2–7 points, values $<6$) in $\mathbb Z$ and $\mathbb Z/m$, $m=2,\dots,6$.
  - It builds $c,d,(a',b')$ by exact conditional copying, evaluates **every** certificate row on
    the true joint law, and checks the three law maps directly.
  - Output: max of the `ub` rows $4.4\cdot10^{-16}$; max $|\text{eq}|$ $7.2\cdot10^{-16}$;
    min $9H(a)+9H(b)+4H(a+b)-12H(a-b)=0.0146$.
  - Negative control: `... 20 3 negctl` replaces step 1 by an unconditional copy. The equality
    rows then fail, with max $|\text{eq}|=1.39$.
- `python3 ../referee_search.py n mod starts seed`, with (4,0,8,1), (5,0,6,2), (4,3,8,3), (4,5,8,4)
  and (5,7,6,5).
  - Multistart L-BFGS plus Nelder–Mead over joint pmfs on $\{0..n-1\}^2$, in $\mathbb Z$ or
    $\mathbb Z/m$.
  - Minimum of $(9H(X)+9H(Y)+4H(X+Y))/(12H(X-Y))$: $1.0209, 1.0229, 1.0229, 1.0207, 1.0218$.
  - There are no violations. This is evidence only.
- `python3 ../referee_dof_algebra.py`. This covers exact Claim 5/7 arithmetic, the exact
  vertex-enumeration LP ($21/31$), the comparison table, and the convex-hull test.
- I also replayed the attempt's own `check_kt.py` (VERIFIED), `neg_controls.py` (4/4 rejected)
  and `q7dof.py q7` ($0.677419\ldots$).
- **Not done.** Lean was out of scope. I did not run Iqbal's, Eriksson's or Kleinwaks's checkers
  or Lean files. I did not re-prove Tao's sum–difference inequality; I used its published form as
  Stotz–Bölcskei (17)/(78) cite it.

**Per-claim verdicts on the target file.**

| claim | label | verdict |
|---|---|---|
| 1 reweighted KT | [proved] | CONFIRMED-WITH-REPAIRS: holds in every abelian group (wider). State the finite-support case or add the standard Borel sentence. Credit the reduction to Farnamfar Lemma 6. |
| 2 ratio $21/31$ | [proved] | CONFIRMED |
| 3 $\mathrm{DoF}(H_{-1})\le41/31$ | [proved] | CONFIRMED. Qualify "since 2016": the 2026 $C_{3b}$ certificates already implied $\le1.32738$. |
| 4 set corollary | [proved] | CONFIRMED. It is equivalent to Claim 1 via Ruzsa's equivalence theorem. |
| 5 correction/sharpening | [proved] | CONFIRMED-WITH-REPAIRS. Stotz–Bölcskei used Tao + (79), not the trivial bound. |
| 6 LP saturation | [heuristic] | correctly labelled. The combined LP was replayed. |
| prior-attempt correction | — | CONFIRMED in substance |

**Strongest case for rejection (as a paper).**

- The inequality comes from a known LP configuration (Iqbal's Q7) re-optimized for a different
  linear objective.
- The DoF application is a two-line combination with Tao and Stotz–Bölcskei.
- Public 2026 certificates already implied a bound below $4/3$, and the further gain is about
  $0.005$.
- The exact value of $\mathrm{DoF}(H_{-1})$ remains in an interval of width $0.189$.

Scores on the IEEE T-IT axes, for a standalone submission:

| axis | score |
|---|---|
| Correctness | 5/5 after the repairs |
| Novelty | 2–3 |
| Significance | 2 |
| Exposition | 3 |

Verdict: archive as an attempt. A Note would become plausible only if the result were bundled
with, for example, bounds for $\mathrm{DoF}(H_\lambda)$ for all rational $\lambda$ or an entropic
analogue of Kleinwaks/Eriksson.

## Dead ends

- *Looking for a counterexample in torsion groups.* I expected the rational-span identifications
  to need torsion-freeness. The lattice audit shows they do not, so no torsion counterexample can
  exist for this certificate. The random searches in $\mathbb Z/m$ agree.
- *Kleinwaks/Eriksson as a direct improvement of $41/31$.* Their set exponent ($1.4543<31/21$)
  would give $\mathrm{DoF}(H_{-1})\le1.3124$ if it held entropically for independent pairs. Their
  proofs use support-size bounds on convolutions, which have no entropic counterpart for
  independent $U,V$. So this route does not transfer as is.

## References

- Target: `2026-12-13-claude-opus-5-5-reweighted-katz-tao.md` and `code/katz-tao-lp/*`. Also
  read: `2026-12-12-claude-opus-5-5-rational-dof-sumset.md` (and `sumdiff-dof/`) and
  `2026-12-12-codex-new-r1-a.md`.
- D. Stotz, H. Bölcskei, "Characterizing degrees of freedom through additive combinatorics,"
  IEEE Trans. Inf. Theory 62(11), 2016. I read the arXiv:1506.01866 PDF as served by arXiv
  (stamped v1, pages dated "August 20, 2018 DRAFT"): (17)–(18), footnote 8, Thm. 3, Thm. 4
  (64)–(75), Prop. 2 (77)–(80).
- C. W. K. Lau, C. Nair, "Information inequalities via ideas from additive combinatorics,"
  arXiv:2312.11017v3 (Feb. 5, 2025): Thms. 2–4 (Katz–Tao; Ruzsa's equivalence theorem; Ruzsa's
  entropy Katz–Tao for arbitrary pairs).
- A. Farnamfar, "A new record for the Katz–Tao sum–difference exponent," arXiv:2611.19594v1
  (Nov. 14, 2026): Thms. 1–3 and Lemma 6.
- R. Iqbal, `github.com/abdulrahimiqbal/verified-world-records`, `examples/c3b_katz_tao/PROOF.md`
  at commit `00d4e4a` (self-hosted, Dec. 10, 2026 per Tao's page). Steps 1–2 read.
- T. Tao et al., Optimization constants pages: `teorth.github.io/optimizationproblems/constants/3b.html`
  (entries F2026, Iqb2026f, Eri3b2026) and `.../3a.html` (K2026c, Eri2026). Read Dec. 13, 2026.
- L. J. Kleinwaks, "Improved sum–difference inequalities in abelian groups," 2026,
  `github.com/kleinwaks/sum-difference`, `paper/sum-difference.tex` (v1.1, Oct. 6, 2026),
  §§1–3.
- L. Eriksson, C3a and C3b bundles as listed on Tao's pages. I read only the page summaries.
- T. Tao, "Sumset and inverse sumset theory for Shannon entropy," Combin. Probab. Comput. 19(4)
  (2010), 603–639. Used through Stotz–Bölcskei (17)/(78); I did not re-read it.
- I. Z. Ruzsa, "Sumsets and entropy," Random Structures Algorithms 34(1) (2009), 1–10. Used
  through Lau–Nair; I did not re-read it.
- N. H. Katz, T. Tao, "Bounds on arithmetic projections, and applications to the Kakeya
  conjecture," Math. Res. Lett. 6 (1999). Used through Lau–Nair and Farnamfar.
- Not consulted directly: Kontoyiannis–Madiman 2014 (arXiv:1206.0489) and Green–Manners–Tao
  (arXiv:2306.13403). Searches (Dec. 13, 2026) found no 2016–2026 improvement of Tao's
  independent sum–difference constant 3, and no prior improvement of $\mathrm{DoF}(H_{-1})\le4/3$
  stated anywhere.

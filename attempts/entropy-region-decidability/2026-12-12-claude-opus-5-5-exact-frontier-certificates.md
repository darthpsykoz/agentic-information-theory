---
problem: entropy-region-decidability
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt continues the integer Ingleton frontier $R^*$ of
`2026-12-08-claude-opus-5-5-integer-ingleton-frontier.md`. $R^*$ is the least height $h(N)$ of
an almost-entropic integer polymatroid on four elements that violates an Ingleton instance.
Below $R^*$, exact membership of integer (equivalently, scaled rational) queries in
$K=\overline{\Gamma^*_4}$ is decided by Shannon plus the six Ingleton instances.

- **$R^*\ge 8$ is now proved.** The 12-08 file had this only numerically. The proof uses
  99 exact rational Farkas certificates for copy-lemma LPs, replayed in `Fraction`
  arithmetic. So the rigorous window is $8\le R^*\le 15$; before it was $[6,15]$.
- **Height 8 comes down to 9 explicit points (4 symmetry orbits).** Of the 276 maximal
  height-8 candidates, 267 have exact certificates. So $R^*=8$ exactly when one of the 9
  listed tight integer polymatroids is almost entropic. This includes $h_8$ from the 12-08
  file.
- **None of the 9 is cut** by the following:
  - every two-step copy program on at most 7 variables;
  - Chang's four-step, six-auxiliary program, which gives the best published Ingleton-score
    bound $19/124$, in all four symmetric placements;
  - several thousand random three- and four-step programs on at most 9 variables.

  Excluding them would need copy programs beyond the current state of the art.
- **Upper side (heuristic).** Column generation over *convex combinations* of binary and
  ternary laws gets no closer than slack $0.0445$ to any height-14 point. Single laws were
  already known to fail; this extends that observation.

The frozen `Statement` is untouched.

## Approach

**Direct attempt.** I reread all seven earlier attempts. The barrier they document still
stands (the 12-05 six-way equivalence, the 12-03 boundary issues). Membership is in
$\Pi^0_2$. Even co-r.e.-ness is equivalent to a complete r.e. inequality system, and no
known method decides exact rational boundary points. I found no new idea that gets past this
barrier, so I followed priority 2: make the finite, graded version of the problem rigorous.

**Graded version.** After scaling, a rational query is an integer polymatroid. Integer
polymatroids of height $\le R$ are finitely many. A decider restricted to height $\le R$ is a
finite object, and $R^*$ is the first height at which non-Shannon information becomes
necessary. The 12-08 attempt bracketed $R^*\in[6,15]$ rigorously and claimed $R^*\ge 8$ only
from floating-point MILP cuts. Here I turn the lower bound into exact certificates, and I
reduce the next level (height 8) to an explicit finite list of hard points.

## Claims

Notation is as in the 12-08 file. Labels are $i,j,k,l=0,1,2,3$, and
$J=I(k;l|i)+I(k;l|j)+I(i;j)-I(k;l)$. Write $r$ for the exceptional ray and $v_1,\dots,v_{10}$
for the rank functions of the Matúš–Csirmaz tight chamber, with ranks
$\mathrm{rk}=(1,3,1,1,2,2,1,1,1,1)$. Every tight $h$ equals $(-J)r+\sum_s c_s v_s$, where
$$
(c_1,\dots,c_{10})=\bigl(I(i;j),\,I(k;l|ij),\,I(k;l|i),\,I(k;l|j),\,I(i;j|l),\,I(i;j|k),\,
I(j;l|k),\,I(i;l|k),\,I(j;k|l),\,I(i;k|l)\bigr).
$$
For $d\in\mathbb Z^{10}_{\ge0}$ put $P(d)=r+\sum_s d_sv_s$. Its height is $4+w(d)$, where
$w(d)=\sum_s\mathrm{rk}_s d_s$.

1. **[proved]** (Reduction.) Let $h\in K$ be an integer polymatroid that violates some
   Ingleton instance, with $h(N)\le 4+W$ and $W\le 7$. Then $P(d)\in K$ for some $d$ with
   $w(d)=W$.
2. **[proved]** (Exact certificates, weight 3.) For each of the 99 vectors $d$ with
   $w(d)=3$, some copy program has an exact rational Farkas certificate that $P(d)\notin K$.
   The programs used have 1, 2 and 3 steps (54, 24 and 21 points respectively), with at most
   9 variables in total (5, 7, 8 and 9 variables for 54, 6, 33 and 6 points). Hence **$R^*\ge 8$**. Every integer polymatroid of height $\le7$ lies
   in $K$ if and only if it satisfies Shannon and all six Ingleton instances. Combined with
   12-08 Claim 2, $8\le R^*\le 15$.
3. **[proved]** (Height 8 reduced to nine points.) Of the 276 vectors with $w(d)=4$, 267
   have exact certificates (117, 93 and 57 with 1, 2 and 3 copy steps). The other nine are
   $$
   \begin{aligned}
   &(0,0,0,0,0,0,1,1,1,1);\\
   &(0,0,0,1,0,0,0,1,1,1),\ (0,0,0,1,0,0,1,1,0,1),\ (0,0,1,0,0,0,1,0,1,1),\ (0,0,1,0,0,0,1,1,1,0);\\
   &(0,0,1,1,0,0,0,0,1,1),\ (0,0,1,1,0,0,1,1,0,0);\\
   &(0,0,1,1,0,0,0,1,1,0),\ (0,0,1,1,0,0,1,0,0,1).
   \end{aligned}
   $$
   These are four orbits under the chamber symmetries $i\leftrightarrow j$ and
   $k\leftrightarrow l$. The 12-08 point $h_8$ is $(0,0,1,0,0,0,1,0,1,1)$, in the second
   orbit. Consequently, **$R^*=8$ if and only if one of these nine polymatroids is almost
   entropic, and otherwise $R^*\ge 9$**.
4. **[heuristic]** (The nine points resist current copy programs.) These are float LP
   feasibility results from HiGHS: no rational witness is given for feasibility. All nine
   points admit copy extensions for:
   - every one- and two-step program on at most 7 variables;
   - Chang's program $rs=bd{:}ac;\ tu=cd{:}abs;\ v=b{:}acrst;\ w=b{:}crstv$ (10 variables),
     in all four placements related by symmetry;
   - its three-step prefix;
   - 1,500 random three-step programs on at most 7 variables;
   - 9,494 random 3–4 step programs on at most 9 variables (about 2,400 per orbit; see Details).

   The encoding is validated in two ways. The real LP over the tight chamber reproduces
   Zhang–Yeung's $\rho\ge 6$ exactly. With Chang's program in all four placements, it
   reproduces $\rho\ge 124/19=6.526\ldots$, his published score bound $19/124$. The nine
   points have $\rho=8$, that is, Ingleton score $-1/8$. This lies strictly between Chang's
   outer bound $-19/124\approx-0.153$ and the best known inner value $\approx-0.0924$.
5. **[conjectural]** None of the nine points is almost entropic, so $R^*\ge9$. The evidence
   is the inner side. If one were in $K$, finite laws would reach Ingleton score $\le -1/8$.
   Extensive searches (12-06 attempt; the literature record of Boston–Nan) stop near
   $-0.0924$.
6. **[heuristic]** (Upper side.) In 4 column-generation runs (binary laws: 3 runs, up to 60
   rounds; ternary: 1 run, 25 rounds), no convex combination of the generated laws reaches a
   point $d$ of weight 10 (height 14). The smallest uniform slack $t$ in
   $\sum_k\lambda_k u(p_k)\le d+t\mathbf 1$ was $0.0445$, at $d=(2,0,0,0,1,0,2,2,1,1)$. The
   same code reaches $t=0$ at weight 11, consistent with $h_{15}$. Closing $R^*\le14$
   therefore seems to need laws of a different kind, not just mixtures.

## Details

**Claim 1.**
1. Relabel so that the violated instance is $J$. Relabelling preserves $K$ and $h(N)$.
2. Tighten: $h^{\rm ti}(S)=h(S)-\sum_{a\in S}(h(N)-h(N\setminus a))$.
   - $h^{\rm ti}$ is again an integer polymatroid.
   - It lies in $K$ by Matúš–Csirmaz, Theorem 1.
   - It has the same $J$ and the same $c_s$, since these are balanced.
   - $h^{\rm ti}(N)\le h(N)$.
3. Write $h^{\rm ti}=m\,r+\sum_s d_s v_s$ with $m=-J\in\mathbb Z_{\ge1}$ and
   $d_s=c_s(h^{\rm ti})\in\mathbb Z_{\ge0}$. This is 12-08 Claim 1. The height is
   $h^{\rm ti}(N)=4m+w(d)$.
4. Case $m\ge 2$. The Zhang–Yeung inequality and its $i\leftrightarrow j$ image read
   $d_3+d_8+d_{10}\ge m$ and $d_4+d_7+d_9\ge m$ in these coordinates. The exact 11-term
   identity is checked in `verify_entropy_decidability.py` (12-05). So
   $h(N)\ge 4m+2m\ge 12>4+7$, which is impossible under the hypothesis.
5. So $m=1$ and $w(d)\le W$. Put $d'=d+(W-w(d))e_1$. Then $w(d')=W$ and
   $P(d')=h^{\rm ti}+(W-w(d))v_1$. The rank function $v_1$ is entropic (one shared fair bit),
   and $K$ is a convex cone, so $P(d')\in K$.

**Claim 2 (certificate format).**
- Copy programs are lists of steps $(A,B)$, as in 12-08 `integer_frontier_cuts.py`.
- The LP for $P(d)$ is $Ax=b$, $Gx\ge0$. Here $x$ ranges over the entropies of all nonempty
  subsets of the $n\le 9$ final variables. $A$ fixes the 15 base coordinates and imposes the
  copy equalities. $G$ lists the elemental Shannon inequalities.
- A certificate is $(y,z)$ with $z\ge0$, $y^\top A+z^\top G=0$ and $y^\top b=1$. It shows
  infeasibility, because $1=y^\top Ax=-z^\top Gx\le 0$.
- Every almost-entropic point has a copy extension for every program. This is the copy lemma
  applied step by step, followed by closure. Hence infeasibility gives $P(d)\notin K$.
- Pipeline:
  1. HiGHS (dual simplex) solves $\min\sum z$ over certificates in floating point, which
     gives a vertex.
  2. The support of that vertex is re-solved exactly by Gaussian elimination over `Fraction`.
  3. Each certificate is re-checked from scratch.
- The stored files `code/certs_W3.json` and `code/certs_W4.json` hold $d$, the program, $y$
  and $z$ as exact rationals. `code/check_frontier_certs.py` replays them with no floating
  point, and also checks that the weight-3 list covers all 99 vectors.
- Then Claims 1 and 2 give $R^*\ge8$: a violator of height $\le7$ would put some $P(d)$ with
  $w(d)=3$ into $K$.

**Claim 3.**
- Programs:
  - the 12 Zhang–Yeung single steps;
  - the five iterated programs found in 12-08;
  - 16 two-step programs found by exhaustive search (`code/schemes_W4.json`). These are four
    base programs, each in its four images under the chamber symmetries.
- Command: `python3 exact_frontier_lb.py 4 "$(cat schemes_W4.json)"` certifies 267/276 in
  89 s.
- The "if and only if" follows from Claim 1 with $W=4$, together with the exclusion of all
  $w(d)\le 3$. In the converse direction, any of the nine points in $K$ is itself an integer
  violator of height 8, with $J=-1$.

**Claim 4.**
- `frontier_scheme_search.py certs_W4.json 7 1500 1` performs the exhaustive two-step search
  (at most 7 variables) and 1,500 random three-step programs per orbit.
- `frontier_chang.py` gives Chang's program in our labels. His $a,b,c,d$ are our $k,l,i,j$,
  that is, $2,3,0,1$.
- `frontier_real_lp.py zy` prints `rho >= 6.0`. `frontier_real_lp.py chang` prints
  `rho >= 6.526315789473681`, which is $124/19$. Its real minimiser is
  $c\approx(0,0,.368,.368,0,0,.447,.447,.447,.447)$. The ratio
  $c_7{:}c_8{:}c_9{:}c_{10}$ matches the first survivor orbit.
- `frontier_deep_search.py 9 120 7` runs random 3–4 step programs (at most 9 variables)
  for 120 s per orbit. Result: 2,202, 2,332, 2,493 and 2,467 programs for the four orbit representatives (9,494 in total, seed 7); every LP was feasible.

**Claim 6.** `frontier_ub_colgen.py W ROUNDS STARTS ALPH SEED` works as follows:
1. Collect Ingleton-violating starting laws by minimising the smooth score $J/H(N)$.
2. Repeat:
   - solve a MILP over integer $d$ with $w(d)\le W$ and library weights $\lambda$ that
     minimises the uniform slack $t$;
   - price new laws at the master LP's dual weights by multistart L-BFGS, using an analytic
     gradient (checked against finite differences, error $6\cdot10^{-9}$);
   - add each new law with its 4 symmetric images.

Runs and their final $t$:

| run | $t$ |
|---|---|
| `10 12 16 2 1` | 0.0445 |
| `10 60 30 2 2` | 0.0686 |
| `10 25 12 3 3` | 0.0939 |
| `11 10 16 2 1` | $9\cdot10^{-8}$ (feasible, as expected) |

The $t$ coordinate is bounded below by 0 because $c_2=0$ is forced for the target $d_2=0$.
So $t\approx0$ means feasible. The minimiser depends on the library, so these runs only
indicate the result.

## Verification

All of the following were run by me on 2026-12-12 in `attempts/entropy-region-decidability/code/`:
- `python3 check_frontier_certs.py certs_W3.json certs_W4.json` gives:
  - weight 3: 99/99 replayed OK;
  - weight 4: 267/276 replayed OK, with the 9 uncertified points listed.
- Negative tests of the checker:
  - perturbing one $z$ entry by $1/1000$ makes the check fail;
  - for the sampled certificate, the 15 base rows alone carry $y^\top b=1$.
- `python3 frontier_real_lp.py zy` gives 6.0, and `chang` gives $124/19$. This is the
  encoding sanity check for Claim 4.

Lean: no module this round. A formal version would need two things:
- the copy lemma for `InAlmostEntropicCone`, which is not yet in `Bridge/`;
- a replay of 99 rational certificates over 31- to 511-dimensional systems.

The certificates are exact and replayable, so this is a feasible follow-up, but it is beyond
this budget.

## Dead ends

1. **Chang's 19/124 program on the height-8 survivors.** It is the strongest published
   program, but it only bounds the *real* chamber minimum $\rho\ge 6.53$. Integer points at
   $\rho=8$ sit well inside its outer region. Neither the program nor its three-step prefix
   cuts any of the nine, in any of the four symmetric placements.
2. **Random deep programs.** The 3–4 step programs on at most 9 variables described in
   Claim 4 failed. This is consistent with Claim 5: if the nine points are outside $K$, the
   copy programs needed to exclude them are deeper or wider than these.
3. **Inner side by mixtures.** Convex combinations do not buy a height-14 violator over
   single laws, at least among laws reachable from Ingleton-score optima (Claim 6).
4. **The full `Statement`.** The barrier is unchanged. Claim 3 shows that even height 8 of
   the graded problem already needs either new non-Shannon inequalities or new constructions.

## What remains open

- Decide the four orbit representatives in Claim 3. Cutting all four gives $R^*\ge 9$, and
  this is a concrete finite target for new non-Shannon inequalities. An inner construction
  for any one of them would give $R^*=8$ and Ingleton score $\le-1/8$, far below the record.
- Close $R^*\le 14$, or show that it needs non-binary, non-mixture constructions.
- Formalise Claims 1–2 in Lean, once a copy lemma is available for `InAlmostEntropicCone`.
- The problem file's line "$6\le R^*\le15$, and numerically $R^*\ge8$" can now read
  "$8\le R^*\le15$ (exact certificates); height 8 reduces to four explicit orbits".

## Novelty check

- I read all seven prior attempts here. 12-08 Claim 4 is the numerical statement made
  rigorous by Claim 2.
- I read Chang (arXiv:2610.05168, v1, HTML: §VII eq. (20) and the abstract) for the copy
  program. My LP reproduces his bound, which confirms the transcription.
- I searched for exact certificates for integer polymatroids or Ingleton frontiers and found
  nothing. Earlier work (DFZ 2011; Matúš–Csirmaz 2016; Boston–Nan 2020; Chang 2026) concerns
  the real Ingleton score.
- I believe the exact $R^*\ge8$ certificate set and the reduction of height 8 to four orbits
  are new. Both are finite computations. Their interest is as concrete graded milestones
  toward the decision problem.

## References

- Prior attempts: `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-attack-entropy-decidability.md`,
  `2026-12-03-codex-next-entropy.md`, `2026-12-03-codex-wave-entropy-decision.md`,
  `2026-12-05-gemini-4-neon-group-cutoffs-dual-equivalences-and-chamber-bounds.md`,
  `2026-12-06-claude-opus-5-5-ingleton-score-small-alphabets.md`,
  `2026-12-08-claude-opus-5-5-integer-ingleton-frontier.md`.
- F. Matúš and L. Csirmaz, "Entropy region and convolution," *IEEE Trans. Inf. Theory*
  62(11):6007–6018, 2016 (Theorem 1; §6 chamber).
- Z. Zhang and R. W. Yeung, "On characterization of entropy function via information
  inequalities," *IEEE Trans. Inf. Theory* 44(4):1440–1452, 1998.
- R. Dougherty, C. Freiling, K. Zeger, "Non-Shannon information inequalities in four random
  variables," arXiv:1104.3602, 2011 (copy lemma programs).
- J. Chang, "Improved bounds on the Ingleton score of four random variables,"
  arXiv:2610.05168v1, 2026 (preprint), §VII eq. (20).
- N. Boston and T.-T. Nan, "Violations of the Ingleton inequality and revising the four-atom
  conjecture," *Kybernetika* 56(5):916–933, 2020.

---
problem: witsenhausen-counterexample
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

This is a fresh-context adversarial referee pass on `2026-12-13-claude-opus-5-5-cluster-chain.md`
(the "target"). I checked its bound chain line by line and found no mathematical error. The genie
reduction, the cumulative-weight lemma, the supermodular split, the box envelopes, the
$h$-grid rounding and the dynamic programme each give a valid lower bound. The target's
certificate used float64 with a-priori margins and numpy's `exp`. I re-implemented it with
outward rounding at every step. The resulting computer-assisted bound is
$$J^*(0.2,5)\ \ge\ \tfrac{37903}{250000}=0.151612 .$$
The target's stated bound $0.15159$ is therefore confirmed. My slightly larger number comes only
from a sharper constant for $\sqrt{2\pi}$. The bound is my certification of the target's theorem,
not a new idea. Literature: I found no published lower bound at $(0.2,5)$ anywhere near this
value. The best numerical upper bound I could source is $0.166897$ (Tseng–Tang, CDC 2017), so the
ratio of upper to lower bound is $1.101$.

## Approach

1. I read AGENTS.md, the template, the problem file, `2026-12-12-codex-new-r1-b.md` (the
   "prior") and the target, including `code/cluster_split_cert.py` and
   `code/cluster_split_cert.out.txt`.
2. I re-derived every inequality by hand (Details, R1–R8).
3. I wrote `code/referee_rigorous_cert.py`. It keeps the target's parameters, tables and recursion
   but replaces all floating-point steps with directed rounding (R9).
4. I wrote `code/referee_checks.py` for independent numerical cross-checks: the lemma, the split,
   the DP against brute force, the tables against quadrature, and the $L_{tt}$ constant.
5. I checked the literature for the benchmark values (References).

## Claims

Verdicts on the target's claims:

| target claim | label there | verdict |
|---|---|---|
| 1. Prior Claims 1–2 correct; prior code reproduces $0.14320$ | [proved] | **CONFIRMED-WITH-REPAIRS.** The audit is right. The $d$-scan values ($\le 0.1436$) are uncertified float output and should carry [heuristic]. I did not rerun the scan. |
| 2. Cumulative-weight edge lemma | [proved] | **CONFIRMED** (R2) |
| 3. Supermodular split of $\psi(a,b)=ab/(a+b)$ | [proved] | **CONFIRMED** (R3) |
| 4. Reduction: genie, residue mesh, $T_4$ | [proved] | **CONFIRMED** (R1, R4, R5) |
| 5. $J^*(0.2,5)\ge0.15159$ | [proved], float with margins | **CONFIRMED-WITH-REPAIRS.** It was not interval-certified (R9). With outward rounding it holds, and in fact $\ge 0.151612$. |
| 6. Saturation near $0.158$ | [heuristic] | not checked; the label is appropriate |
| 7. Exact-chain genie value $\to J^*$ as $d\to0$ | [conjectural] | label appropriate. The monotonicity along $d_0/2^m$ is actually provable: the residue modulo $d/2$ is a function of the residue modulo $d$, so the $d/2$ genie reveals less. |

My own claims:

1. **[proved]** (computer-assisted, outward rounding.) $J^*(0.2,5)\ge 37903/250000 = 0.151612$.
   The parameters are those of the target: $d=128h$, $h=\mathrm{fl}(0.02)$, $|u|\le4.5$ plus an
   overflow state, 17 chain points, 18 mesh nodes on $[0,d/2]$, neighbour gaps $\le2.5$ and main
   gaps $\le9$. Code: `code/referee_rigorous_cert.py`. Output: `code/referee_rigorous_cert.out.txt`
   (261 s on 10 processes).
2. **[proved]** The target's bound chain, Claims 2–4, is a valid lower bound on $J^*$ over all
   measurable policies (Details R1–R8). Two caveats: the float64 rounding argument of Claim 5 was
   an a-priori analysis rather than a certificate, and it relied on unverified `libm` `exp`
   accuracy. Claim 1 above removes both.
3. **[heuristic]** (float cross-checks, `code/referee_checks.out.txt`.) These are all consistent
   with the proofs:
   - the lemma has no violation beyond $1.4\cdot10^{-14}$ roundoff in $2\cdot10^5$ random chains;
   - the split's minimum relative slack is $+9\cdot10^{-15}$;
   - the DP equals the brute-force minimum over all grid configurations, overflow included, on
     two five-point chains ($0.0564453336254$, $0.1245224084136$);
   - the F0 tables sit at least $0.1\%$ below quadrature, and the D envelopes at least $5.7\%$
     below quadrature at random interior box points;
   - $\sup_{t,\lambda}\partial_t^2[L/\sqrt{ab}]\approx1.000$, far below the constant 6 used.

## Details

**R1. Genie reduction (target Claim 4, steps 1–2). Valid.**

- Any $\gamma_1$ may be replaced by the monotone map $T=F_{X_1}^{-1}\circ F_{X_0}$. It has the
  same law of $X_1$, hence the same mmse, and no larger quadratic transport cost, because $X_0$ is
  atomless. So $J^*=\inf$ over nondecreasing $f$.
- Given $f$, revealing $r=X_0-d\lfloor X_0/d+1/2\rfloor$ to the estimator cannot increase the
  mmse. The joint density gives exactly
  $$J(f)\ \ge\ \frac1{5\sqrt{2\pi}}\int_{-d/2}^{d/2}\Big[\sum_{i}w_i k^2u_i^2+\int\min_v\sum_i w_i\phi(y-s_i)(v-s_i)^2dy\Big]dr,$$
  with $w_i=e^{-x_i^2/50}$, $x_i=r+id$, $s_i=f(x_i)$, ordered in $i$.
- Truncating to $|i|\le n$ drops nonnegative terms. Minimizing over $u$ separately for each $r$
  is a relaxation.
- The integrand is even in $r$ by the reflection $x\mapsto-x$, $u\mapsto-u$ with the chain
  reversed, because the truncated index set is symmetric.

**R2. Cumulative-weight lemma (target Claim 2). Correct.**

- Take $v>s_j$, and let $m$ be the first index with $s_m\ge v$. Then $p_i=s_{i+1}$ for
  $j\le i<m-1$, $p_{m-1}=v$, and $p_i=s_i$ for $i\ge m$.
- The telescoping gives $(v-s_j)^2=\sum_{i\ge j}[(p_i-s_j)^2-(s_i-s_j)^2]$. If $m=n+1$ it gives
  only "$\ge$", which is the right direction.
- Each increment equals $(p_i-s_i)(p_i+s_i-2s_j)\ge(p_i-s_i)^2$, because $p_i\ge s_i\ge s_j$.
- When $p_i>s_i$, every $j\le i$ satisfies $s_j\le s_i<v$, so edge $i$ collects the full
  $A_i$. The $B$ side is symmetric. Ties give zero.
- Minimizing $A(p-s_i)^2+B(p-s_{i+1})^2$ over $p\in\mathbb R$ gives $t^2AB/(A+B)$.
- Truncating $A_i$ and $B_{i+1}$ to four levels is allowed because
  $\psi_a=b^2/(a+b)^2\ge0$.

**R3. Supermodular split (target Claim 3). Correct.**

- $\psi_{ab}=2ab/(a+b)^3\ge0$.
- The increment $\psi(A+A_1,B)-\psi(A,B)$ equals $A_1B^2/((A+A_1+B)(A+B))$, which I re-derived.
- Directions of monotonicity, as used by the envelopes:
  - the $D_L$ integrand increases in $A_1$ and $B$ (log-derivative
    $2/B-1/(A+A_1+B)-1/(A+B)>0$) and decreases in $A$;
  - the $D_R$ integrand increases in $A$ and $B_1$ and decreases in $B$.
- The DP indexing pairs each term with the correct gaps: $D_L$ of edge $(j,j+1)$ is indexed by
  $[t_{j-1},t_j]$, and $D_R$ of edge $(j-1,j)$ by $[t_{j-1},t_j]$. Each $D$ term is used exactly
  once; the two end terms vanish ($l=0$, $c=0$).

**R4. Residue mesh. Valid.**

- $E\,w_i(R)\le w_i(r)\,E\,e^{-x_i(R-r)/25}\le(1+q^2/4)w_i(r)$. This uses
  $|x_i(R-r)/25|\le1$ (here $|x_i|\le21.76$), $e^z\le1+z+z^2$ for $|z|\le1$, and
  $\mathrm{Var}(R)\le q^2/4$.
- Then concavity (Jensen), monotonicity and 1-homogeneity of $T_4$ in $w$ give
  $T_4(w(r),u)\ge E\,T_4(w(R),u)/(1+q^2/4)$. Taking the minimum inside the expectation gives
  trapezoid weights.
- The $h^2$ deduction integrates to at most $0.76h^2\cdot5\sqrt{2\pi}$ after the
  $(1+q^2/4)$ factors cancel, which gives $-0.76h^2$ after normalization.
- Using computed weights $\tilde w\le w$ is legitimate because $T_4$ is monotone in $w$. The split
  and the envelopes are then evaluated at $\tilde w$ consistently, including the "max" factor
  $A_{\max}=\tilde a\,\phi_{\max}$; there is no direction error there.

**R5. Grid rounding and the $0.76h^2$ deduction. Valid.**

- The common shift $u'=h\lfloor u/h+V\rfloor$ rounds each $u_i$ and each gap unbiasedly to its two
  neighbouring grid points. Gaps stay $\ge0$ because $d/h=128$ exactly in binary.
- I re-derived $\partial_t^2[L/\sqrt{ab}]\le e^{-t^2/8}(1+tE|Z|+t^4/16+t^2/4)\le5.12<6$. It uses
  $(\ln g)''\le0$, so $g''\le g((\ln g)')^2$.
- So the excess is $\le(0.01+0.75)h^2\sum_i\tilde w_i$, with $\sum\sqrt{w_iw_{i+1}}\le\sum w_i$.
  The constant is loose (the numerical sup is $1.00$; tightening it would gain about $3\cdot10^{-4}$).
- The $D$ terms instead use deterministic box envelopes over $|g-g'|<h$, so they need no
  Taylor step.

**R6. Overflow and DP. Valid.**

- Overflow vertices have $|u'|\ge226h>4.5$. They are charged $k^2\cdot4.5^2\,\tilde w$, and all
  edge, $D$ and order terms touching them are dropped. This is a relaxation.
- The recursion over the state $(u_{j-1},u_j)$ is exact for an objective with only pair and triple
  terms. Brute force on independent code agrees to the last digit (Claim 3).

**R7. Tables. Valid lower bounds.**

- The tables are lower Riemann sums over cells. The cell-and-box intervals are formed in integer
  node units, so every Gaussian extremum is at an endpoint, or at $\phi(0)$ when the interval
  contains 0 (only for the "max" factor $B_{\max}$; the cell itself never straddles 0 in its
  interior).
- The $y$-truncation to $[-7,\,t_{\max}+7]$ only drops mass.
- The $(t^-)^2$ prefactor is correct.
- No numpy index wraps around; I checked the padding.

**R8. Minor issues (none affects validity).**

- `K2=0.04` in binary is slightly larger than $0.04$.
- The mesh nodes are float multiples of $q$, while the trapezoid weights use $\mathrm{Fr}(q)$.

Both perturbations are about $10^{-17}$ relative. The target's $1-10^{-9}$ margin absorbs them,
and my version removes them (`K2LO<0.04`, exact node positions, last node exactly $d/2=64h$). The
target's printed DP values reproduce $0.1515904926>0.15159$ exactly in rationals.

**R9. Rigorous re-implementation (`referee_rigorous_cert.py`).**

- **Gaussian values and weights.** Every $\phi(m\,\delta y)$ and every weight $e^{-x^2/50}$ is
  computed with Python `decimal` at 50 digits. Its exp and sqrt are correctly rounded, and $\pi$
  is hard-coded to 50 digits and checked against `math.pi`. Each value is then stepped two ulps
  outward in float64. numpy's `exp` is not used in the certified path.
- **Table operations.** Every elementwise $+,\times,\div$ in the tables is followed by
  `nextafter` one ulp in the safe direction: numerators and products down, denominators up,
  quotients down. Values are clamped at 0.
- **Cell sums.** Sums over $n<2^{15}$ nonnegative cell terms are multiplied by $1-2^{-30}$ and
  stepped down. Any summation order loses at most a factor $(1-u)^{n-1}\ge1-2^{-38}$.
- **The DP.** It uses only additions of nonnegative floats and min. Rounding is monotone, so the
  computed value is the min over paths of computed path sums. Each path has at most 64 roundings,
  which gives a factor $\ge1-10^{-14}$. I apply $1-10^{-12}$ in exact rationals.
- **Final assembly.** It is exact (`fractions`): exact trapezoid weights from the actual nodes,
  $q_{\max}$ in $(1+q_{\max}^2/4)$, and $\sqrt{2\pi}<2.506629$ (checked as
  $2.506629^2>2\cdot3.1415927$).
- **Result.** The per-residue DP lower values agree with the target's to $\le10^{-12}$; for
  example, $r=0$ gives $0.745077277718$ against the target's $0.745077277$. The output is
  `rigorous lower bound J*(0.2,5) >= 0.15161297`, i.e. $\ge37903/250000$.

What this does **not** certify:

- the correctness of IEEE-754 hardware addition, multiplication and division;
- the correctness of Python's `decimal`;
- the correctness of the code relative to the mathematics. The cross-checks of Claim 3 address
  this last point, but they are not a formal proof. Nothing is Lean-verified; this problem has
  no frozen statement.

## Verification

- Target certificate rerun in `--quick` mode: $0.146645$, as stated. The rigorous quick mode
  gives $0.146667$ (a sanity check only, since $51h$ is not exact in quick mode).
- Full rigorous run: `python3 code/referee_rigorous_cert.py --procs 10`, 261 s, output in
  `code/referee_rigorous_cert.out.txt`.
- Checks: `python3 -W ignore code/referee_checks.py`, about 30 s, output in
  `code/referee_checks.out.txt`.
- Not rerun: `residue_genie_explore.py` (the target's Claims 1 and 6 scan numbers).

**Paper-worthiness (IEEE T-IT bar), my assessment.**

- **Correctness:** 5/5 after the R9 certification.
- **Novelty:** 4. In the sources I checked I found no rigorous scalar lower bound above about
  $0.04$ at $(0.2,5)$. The two ingredients that carry the gain, the residue genie with a
  cumulative chain relaxation and the supermodular split, appear new.
- **Significance:** 3–4. The ratio of upper to lower bound at the founding benchmark falls from
  about 4.5 (published) to 1.10. That is notable for the decentralized-control community. But it
  is a single-parameter computer-assisted bound, and the method saturates near 0.158 at
  $d\approx2.5$ (target Claim 6).
- **Exposition:** not yet applicable.

Recommendation: a **Note**, perhaps better suited to IEEE TAC or a T-IT correspondence. A Full
Paper would need more, such as the bound over a $(k,\sigma)$ grid, a smaller-$d$ cluster DP, or
an analytic statement such as "$J^*\ge c\cdot J_{\rm UB}$ uniformly in a regime". The
repository's Lean gate also applies: Claims 2 and 3 and the reduction need Lean proofs, and the
certificate must be labelled "numerically proved (directed rounding)".

**Strongest case for rejection.** The result is one number at one parameter pair, obtained by a
heavy computation. Its analytic ingredients are elementary (projection telescoping,
supermodularity of the harmonic mean). It gives no structural insight into $\gamma_1^*$ and does
not determine $J^*$. Its trust rests on about 300 lines of numerical code.

## Dead ends

- **Full arb/interval evaluation of every table entry.** Each residue needs about $10^9$
  integrand evaluations, which is infeasible in a pure-Python interval library within the time
  budget. Neither `python-flint` nor `mpmath` was installed. Directed rounding via `nextafter`,
  with `decimal` for the transcendental values, achieves the same guarantee at numpy speed.
- **A one-ulp step after round-to-nearest without clamping** produced negative "lower bounds"
  for signed inputs. A first run zeroed the control charge of negative displacements and gave
  only $0.0052$ in quick mode, still valid but useless. Fixed by rounding $|u|$.

## References

- Target `2026-12-13-claude-opus-5-5-cluster-chain.md` and prior `2026-12-12-codex-new-r1-b.md`,
  both in this directory.
- S.-H. Tseng and A. Tang, "A local search algorithm for the Witsenhausen's counterexample,"
  *Proc. 56th IEEE CDC*, 2017, pp. 5014–5019. I read the CDC proceedings PDF (author copy). Its
  Table I gives $0.166897$ (theirs), $0.16692291$ (Mehmetoglu–Akyol–Rose, ISIT 2014),
  $0.16692462$ (Karlsson et al., ACC 2011) and $0.1670790$ (Li–Marden–Shamma, CDC 2009). All
  are numerical (uncertified) upper bounds.
  - The problem file's $0.166922310$ matches none of these digit strings; the closest is
    Mehmetoglu et al.'s $0.16692291$. A problem-file correction is suggested. Its best upper
    bound should be $\approx0.166897$ (Tseng–Tang).
  - The target cites $0.16692$ and the ratio $1.101$; against $0.166897$ the ratio is $1.1008$.
- P. Grover, S. Y. Park, A. Sahai, "Approximately optimal solutions to the finite-dimensional
  Witsenhausen counterexample," *IEEE Trans. Autom. Control* 58(9), 2013. I read
  arXiv:1003.0514v1 (2 Mar 2010), which states Witsenhausen's own Section 7 lower bound is
  loose for small $k$ and large $\sigma$. I did not locate the source of the problem file's
  $0.03708$ figure, and I did not verify it.
- A. A. Kulkarni and T. P. Coleman, "An optimizer's approach to stochastic control problems with
  nonclassical information structures," *IEEE Trans. Autom. Control* 60(4), 2015. I read
  arXiv:1309.3745v1. It gives a convex-relaxation framework and a lower-bound construction, but
  no numerical bound at $(0.2,5)$ in v1.
- Searches: "Witsenhausen counterexample lower bound k=0.2 sigma=5", "...benchmark 0.1669
  improved lower bound 2019–2025", "arXiv 2026 Witsenhausen scalar lower bound certified" and
  "Kulkarni Coleman Witsenhausen lower bound". None turned up a scalar lower bound above about
  $0.04$ at the benchmark. I did not access Witsenhausen (1968) or Mitter–Sahai (1999) directly.

Code: `code/referee_rigorous_cert.py` (rigorous certificate), `code/referee_rigorous_cert.out.txt`,
`code/referee_checks.py` and `code/referee_checks.out.txt`.

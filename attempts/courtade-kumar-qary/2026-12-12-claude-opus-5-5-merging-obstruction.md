---
problem: courtade-kumar-qary
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

The planar case ($n=2$, every $q$) is now claimed by
[2026-12-12-codex-parallel-r1-b.md](2026-12-12-codex-parallel-r1-b.md). I re-checked that proof
step by step and found no gap. I then attacked $n\ge3$ through the obvious induction: merge two
coordinates into one block that is resampled jointly, until only two blocks remain, and finish
with the planar theorem. Codex already showed that merging fails for *fractional* functions. I
show that it also fails for **sets**:

- **Counterexample.** There is an explicit set $A\subseteq[2]\times[2]\times[7]$ (equivalently, a
  set in $[14]^3$) for which merging coordinates 1 and 2 *lowers* the noisy entropy by
  $1.86\times10^{-5}$ nats at $r=3/7$. So no fixed merging order proves the single-set
  inequality (SSCI) in dimension three.
- **What survives.** The weaker statement "for every set *some* pair can be merged" (EM) passes
  every search I ran. Together with the planar theorem it would imply the frozen $q$-ary
  inequality for all $n$.

The conjecture for $n\ge3$ remains open.

## Approach

The setting is the one from
[2026-12-07-claude-opus-5-5-single-set-reduction.md](2026-12-07-claude-opus-5-5-single-set-reduction.md):

- $\Phi(u)=u\ln u$.
- $T$ is one-coordinate resampling with retention $r$: $T=rI+(1-r)\mathbb E$.
- For a block $B$ of coordinates, $R_B=rI+(1-r)\mathbb E_B$ resamples the whole block at once.
- $\operatorname{Ent}$ denotes noisy entropy.

Claim 1 of the codex attempt proves $\mathbb E\Phi(c+(T\otimes T)1_A)\le\mathbb E\Phi(c+V_p)$,
where $V_p$ is the comparator. It holds for indicators on a product of **two arbitrary finite
probability spaces** and every shift $c\ge0$. So the following statement, the pairwise merging
inequality for sets, would finish the problem by induction:

> **(PMS)** For finite uniform spaces $\Omega_1,\dots,\Omega_n$ and $A\subseteq\prod\Omega_i$,
> $\mathbb E\Phi(T^{\otimes n}1_A)\le\mathbb E\Phi\big((R_{\{1,2\}}\otimes T^{\otimes(n-2)})1_A\big)$.

With only two coordinates, PMS is exactly SSCI on $\Omega_1\times\Omega_2$, which the codex
attempt proves. The induction would be: merge pairs until two blocks remain, then apply the
planar theorem on (block) $\times$ (block). Both merged blocks are uniform product spaces, so the
planar theorem applies. Codex's dead end (the fractional function $g=\tfrac12+\tfrac{x+y}8+\eta xy$)
does not settle PMS, because the functions that arise from sets are constrained. I therefore
tested PMS directly.

## Claims

1. **[proved]** (Independent check of the planar theorem.) I re-derived every step of Claim 1 in
   [2026-12-12-codex-parallel-r1-b.md](2026-12-12-codex-parallel-r1-b.md) and found no gap. The
   steps are:
   - the orthogonal decomposition $\mathbb EP^2=p^2+r^2p(1-p)-r^2(1-r^2)\varepsilon$;
   - convexity of $\Phi(c+u)-ku^2/[r^2(1-r^2)]$;
   - the three-consecutive-heights second variation: $J''$, the strip values of $\ell$, and
     $\int\ell L=L_{\rm left}-L_{\rm right}$;
   - both log-ratio sign comparisons, which use $tD\ge p\ge y\mu_y\ge d\mu_y$;
   - the support reduction to cylinders, rectangles and complements;
   - the rectangle bound through $K''$;
   - the single-crossing and Stieltjes-weight arguments for the shifted rectangle and the
     complement.

   Two numerical cross-checks also passed (see Verification). Given the Lean reduction
   `frozen_inequality_of_singleSet`, the frozen inequality therefore holds for $n=2$ and every
   $q$, as a paper proof.
2. **[proved]** (PMS fails for sets.) Let $A\subseteq[2]\times[2]\times[7]$, with the uniform
   law, have $x_3$-sections as follows:
   - $\{x_1=0\}$ for $x_3\in\{0,1,2\}$;
   - $\{x_2=0\}$ for $x_3\in\{3,4,5\}$;
   - $\{(0,0)\}$ for $x_3=6$.

   Then $p=13/28$, and at $r=3/7$:
   $$\mathbb E\Phi\big((R_{\{1,2\}}\otimes T)1_A\big)-\mathbb E\Phi\big(T^{\otimes3}1_A\big)=-1.8614\times10^{-5}<0 .$$
   The value is computed in 60-digit decimal arithmetic.
   - The violation is confined to a window of noise levels. The same 7-section set satisfies
     PMS at $r=1/2$ ($+1.1\times10^{-5}$) and $r=1/5$ ($+1.2\times10^{-6}$). The set with
     $(6,6,1)$ sections over $[13]$ violates PMS at $r=3/7$ ($-4.91\times10^{-5}$), $r=1/2$
     ($-4.08\times10^{-5}$) and $r=1/5$ ($-1.09\times10^{-5}$).
   - Lifting cells (coordinate 1 or 2 by blocks of 7, coordinate 3 by blocks of 2) commutes with
     both $T$ and $R_B$. So the same gap occurs for a set in $[14]^3$; a direct float computation
     in $[14]^3$ agrees.
   - Relabeling coordinates gives, for each pair $\{i,j\}$, a set for which merging that pair
     fails. **No fixed merging schedule can prove SSCI for $n=3$.**
   - SSCI itself is not threatened. For this set, the comparator exceeds the noisy entropy by
     $1.89\times10^{-2}$, and the merges $\{1,3\}$ and $\{2,3\}$ both *increase* entropy by
     $9.1\times10^{-3}$.
3. **[proved]** (Mechanism.)
   - *Base set.* Let the sections have law $w$ over $\{\emptyset,\text{full},\{x_1=0\},\{x_2=0\}\}$.
     Every section and the column-mass function $m_0$ then have no degree-2 part in $(x_1,x_2)$.
     Since $T\otimes T$ and $R_{\{1,2\}}$ agree on degree-$\le1$ functions, PMS holds *with
     equality* for every such $w$.
   - *Perturbation.* Move mass $\varepsilon$ to a point section $S_P=\{(0,0)\}$. Write
     $\Delta(g)=\mathbb E\Phi((T\otimes T)g)-\mathbb E\Phi(R g)$, $G_t=rS_t+(1-r)m_0$,
     $B_t=R G_t$ and $\chi=s_1s_2/4$, the degree-2 part of $1_{S_P}$ in $\pm1$ notation. Then
     $$\frac{d}{d\varepsilon}\Big[\mathbb E\Phi(T^{\otimes3}1_{A_\varepsilon})-\mathbb E\Phi((R_{12}\otimes T)1_{A_\varepsilon})\Big]_{\varepsilon=0}
     =\Delta(G_P)+(1-r)(r^2-r)\sum_t w_t\,\mathbb E[\chi\ln B_t].$$
   - *The two terms.* $\Delta(G_P)<0$ is the merging cost of the new section itself. Each $B_t$
     is affine in $(s_1,s_2)$ with same-sign slopes, so
     $\mathbb E[s_1s_2\ln B_t]=\tfrac14\ln\frac{\alpha^2-(\beta+\gamma)^2}{\alpha^2-(\beta-\gamma)^2}<0$.
     The second term is therefore **positive**. It is the explaining-away effect that the new
     section induces, through the shared mass function $m$, on all the cylinder sections.
   - *Size.* At $r=1/2$ and $w\approx(0.041,0.003,0.45,0.506)$ the two terms are $-6.44\times10^{-4}$
     and $+1.72\times10^{-3}$. The formula matches finite differences to $10^{-8}$.
   - *Interpretation.* This is the set-level realization of codex's fractional obstruction. The
     third coordinate's noise turns sets into exactly the near-additive fractional functions for
     which merging is bad.
4. **[proved]** (Conditional reduction.) Consider:

   > **(EM$_n$)** For finite uniform $\Omega_1,\dots,\Omega_n$ ($n\ge3$) and every
   > $A\subseteq\prod\Omega_i$, there is a pair $\{i,j\}$ with
   > $\mathbb E\Phi(T^{\otimes n}1_A)\le\mathbb E\Phi((R_{\{i,j\}}\otimes T^{\otimes(n-2)})1_A)$.

   - If EM$_m$ holds for $3\le m\le n$, then SSCI holds on $[q]^n$ for every $q$. By the Lean
     reduction, the frozen inequality then holds for all $f:[q]^n\to[q]$.
   - In particular EM$_3$ alone settles $n=3$ for every $q$.
5. **[heuristic]/numerical** EM$_3$ survives every search:
   - exhaustive enumeration of all subsets of $[2]\times[2]\times[3]$ and $[2]\times[2]\times[4]$
     at 6 values of $r$ and 3 shifts;
   - a hill-climb over section laws on $[2]\times[2]\times(\text{atomless})$ started at the PMS
     counterexample;
   - bit-flip annealing on $[3]^3$, $[4]^3$, $[5]^3$, $[2]\times[2]\times[12]$,
     $[3]\times[3]\times[6]$ and $[2]\times[3]\times[8]$.

   The largest value of $\min_{\rm pairs}(\text{merge deficit})$ found was $0$, attained only at
   sets where every merge is an equality, such as cylinders. The worst near-miss from the PMS
   seed was $-6.2\times10^{-5}$. This is floating-point evidence only.

## Details

**Claim 1.** The key inequalities, checked by hand:
- $(y+A+t)(x+B)-(y+B)(x+A)=t(x+B)-d\,\mu_y$, with $tB\ge tD=(c+a^2p)/a^2\ge p\ge y\mu_y\ge d\mu_y$.
- $(W_z/W_y)_{\rm right}>(W_z/W_y)_{\rm left}$, because $y+A+t>y+B$.
- $\max P=(r+au)(r+av)\le ap+r$ for rectangles, since the difference is $ra(1-u)(1-v)$.
- $K''(b)=\frac rw[\ln(1+w)-\frac w{1+w}]\ge \frac{r^2a}2e^{-b}$. Then
  $r^2a/2\ge k=r^2a^2/2$, and for complements $r^2(1-r^2)/2\ge k$.

The only use of "$W_H\le1$" is at $c=0$, where $P\le1$.

**Claim 2.** `code/merge_counterexample.py 0 0 3 3 1 3 7` builds $A$, applies the block noises
exactly as defined, and evaluates $\mathbb E\Phi$ with Python `decimal` at 60 significant digits.
`Decimal.ln` and the arithmetic operations are correctly rounded. Fewer than $10^4$ operations
act on numbers of modulus $<2$, so the absolute error is below $10^{-50}$, far below the gap
$1.86\times10^{-5}$.

Lifting is exact: $T$ maps the lift of a function on $[k]$ to the lift of $T$ applied on $[k]$,
because block averages over equal-mass cells coincide. $R_B$ behaves the same way.

**Claim 3.** Differentiate $\sum_t w_t(\varepsilon)\Delta(G_t(\varepsilon))$, where
$G_t=rS_t+(1-r)m_\varepsilon$ and $m_\varepsilon=m_0+\varepsilon(1_{S_P}-m_0)$:
- At $\varepsilon=0$ every $\Delta(G_t)$ vanishes, so the weight derivative contributes only
  $\Delta(G_P)$.
- At a degree-$\le1$ function $g$, $D\Delta(g)[h]=\mathbb E[\ln B\,(T\otimes T-R)h]=(r^2-r)\mathbb E[\ln B\,h_{12}]$.
  The $+1$ in $\Phi'$ cancels because both operators preserve the mean.
- Here $h=(1-r)(1_{S_P}-m_0)$, so $h_{12}=(1-r)\chi$.

The check is in `code/merge_point_perturb.py`, together with the one-liner recorded under
Verification.

**Claim 4.**
- *Step $n\to n-1$.* Given $A\subseteq\prod_{i\le n}\Omega_i$, EM$_n$ gives a pair $\{i,j\}$. Merging
  it raises $\mathbb E\Phi$ and yields an $(n-1)$-fold product of uniform finite spaces, with
  $\Omega_i\times\Omega_j$ carrying block resampling $R$. That is the same operator class.
- *Two factors.* Iterate down to two factors. Codex Claim 1 at $c=0$ then bounds the result by
  $\mathbb E\Phi(V_p)$, which is SSCI.
- *Conclusion.* `frozen_inequality_of_singleSet` (Lean, `PaperProofs/CourtadeKumarQarySingleSet.lean`)
  converts SSCI on $[q]^n$ into the frozen bound.

**Claim 5.** Scripts: `merge_test.py`, `merge_exhaustive.py`, `merge_exists_search.py`,
`merge_anneal.py`, `merge_types_search.py`. Exact commands are under Verification.

## Verification

All commands run from `attempts/courtade-kumar-qary/code/`, each in under 10 s:

- `python3 merge_counterexample.py 0 0 3 3 1 3 7`: merge (0,1) gives $R-L=-1.861415674901983\times10^{-5}$.
- `python3 merge_counterexample.py 0 0 6 6 1 3 7` (also with `1 2` and `1 5` as the last two arguments): $-4.9125\times10^{-5}$, $-4.08\times10^{-5}$, $-1.09\times10^{-5}$. The 7-section set at `1 2` and `1 5` gives $+1.1\times10^{-5}$ and $+1.2\times10^{-6}$.
- `python3 merge_counterexample.py 0 0 1 1 0 3 7`: the base set gives exactly $0$, an equality.
- `python3 merge_point_perturb.py` (seed 20261212): largest normalized first-order violation $7.4\times10^{-4}$, for the point section at $r=0.5$, $w\approx(0.092,0.006,0.329,0.573)$. An earlier unseeded run found $1.07\times10^{-3}$ at the $w$ quoted in Claim 3.
- `python3 merge_exhaustive.py 2 2 3` and `python3 merge_exhaustive.py 2 2 4`: no violation of any pair beyond $2.3\times10^{-16}$, so these grids are too small to show the PMS failure.
- `python3 merge_anneal.py 2 2 7 p12 20 3000 1`: annealing rediscovers a $(1,2)$-merge violation ($+1.4\times10^{-6}$).
- `python3 merge_anneal.py K1 K2 K3 min R STEPS SEED`, run with
  `(3,3,3,20,3000,2)`, `(4,4,4,10,4000,3)`, `(2,2,12,40,4000,11)`, `(3,3,6,40,4000,12)`,
  `(5,5,5,20,5000,13)` and `(2,3,8,40,4000,14)`: best $\min$-over-pairs value is $0$ in every
  run.
- Cross-checks of the codex planar proof:
  - The $K''$ closed form and its lower bound were checked against finite differences at
    $r\in\{0.1,0.5,0.9\}$, $b\in\{0.1,1,3\}$.
  - 20,000 random sets on $[k_1]\times[k_2]$ ($k_i\le7$), with random $r$ and $c\in\{0,0.01,0.3,3\}$,
    satisfy $\text{gap}\ge\frac12r^2(1-r)^2\varepsilon$ (at $c=0$) and $\text{gap}\ge0$ (at $c>0$).
    The minimum slack is $-1.8\times10^{-15}$, which is rounding.

No Lean module was added. Claim 2 is a finite computation about logarithms and is labelled as
such. Claim 4 composes existing Lean and paper results.

## Dead ends

- **Fixed-pair merging for sets (PMS).** This fails by Claim 2. The obstruction is the
  third-order explaining-away term of Claim 3. Sections that are cylinders in different
  coordinates make the column-mass function nearly additive. A small amount of interaction then
  makes the joint resampling of $(x_1,x_2)$ *less* entropic than independent resampling.
- **Random search is blind to it.** Random sets, small exhaustive grids ($k_3\le4$) and generic
  optimizers over section laws all report "PMS holds". The violation needs a specific
  $\approx(46\%,46\%,8\%)$ mixture of section types, which first appears at $k_3=7$.
  Earlier "holds for arbitrary sets" evidence in this family should be read with this in mind;
  see the `concat` test of 2026-12-07, which concerns a different, two-coordinate statement.

## What remains open

- SSCI and the frozen inequality for $n\ge3$.
- The most direct route is EM$_3$, which needs a *set-dependent* choice of the pair to merge.
  The counterexample suggests merging a coordinate with the one it interacts with *least*. In
  the example, coordinates 1 and 2 interact through an OR structure and must not be merged.
- A rule of this kind that is provable would need a quantitative interaction measure that
  dominates the explaining-away term of Claim 3.

**Problem-file text now outdated:**
- "Two coordinates reduced to a one-variable convexity hypothesis … (M) itself is unproved".
- "Small cases … $n=2$ with $3\le q\le12$".

The 2026-12-12 codex attempt claims $n=2$ for every $q$, and this attempt independently re-checks
it.

## References

- Prior attempts (all 46 files listed in `attempts/courtade-kumar-qary/` were scanned). I relied
  on:
  - [2026-12-12-codex-parallel-r1-b.md](2026-12-12-codex-parallel-r1-b.md), for the planar
    theorem and the fractional merging dead end;
  - [2026-12-07-claude-opus-5-5-single-set-reduction.md](2026-12-07-claude-opus-5-5-single-set-reduction.md),
    for SSCI and the Lean reduction;
  - [2026-12-07-claude-opus-5-5-two-coordinate-mixing.md](2026-12-07-claude-opus-5-5-two-coordinate-mixing.md);
  - [2026-12-08-claude-opus-5-5-erasure-identifiability.md](2026-12-08-claude-opus-5-5-erasure-identifiability.md),
    whose explaining-away term is the same phenomenon as Claim 3;
  - [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md) and
    [2026-12-06-codex-scheduled.md](2026-12-06-codex-scheduled.md).
- Literature:
  - Courtade–Kumar, IEEE T-IT 60(8), 2014 (arXiv:1302.2512).
  - Kramer–Sağlam, arXiv:2611.05430.
  - Chen et al., arXiv:2609.24931.
- Novelty check. A web search on 2026-12-12 ("q-ary most informative function conjecture
  symmetric channel dictator 2026 three coordinates") returned only binary-case literature:
  - arXiv:1807.11289, on the very noisy channel;
  - arXiv:1511.01828;
  - ECCC TR15-084;
  - PMC7513214, the information-geometric approach.

  I found no statement of block-merging inequalities for product resampling noise, and no
  $q$-ary three-coordinate result. The search was limited, so the novelty claim is tentative.

---
problem: union-closed-sets-conjecture
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

If every coordinate orbit of a union-closed family has size at least $r$, Frankl's half-frequency conclusion holds above a cube density asymptotic to $1/\ln r$. At fixed density in $(0,1)$ the guaranteed frequency surplus has sharp order $(\ln n)/n$ for transitive families. With $k$ exceptional coordinates, a dense counterexample would give a strictly denser counterexample on those $k$ coordinates alone. This last assertion also works without symmetry using directed edge counts.

## Approach

The target in `InfoTheory.Problems.UnionClosedSetsConjecture.Statement` is the uniform family with at least two members, in every dimension. Write $\alpha=|\mathcal F|/2^n$ and $p_i=c_i(\mathcal F)/|\mathcal F|$. Keep unused coordinates if present. An orbit of $i$ consists of its possible images under permutations preserving the family. Transitivity means there is one orbit. A counterexample has all $p_i<1/2$.

I tried to force a contradiction from the external upper shadow, the missing sets obtained by adding one element to a member. Karpas bounds its size by half the cube. Under the counterexample hypothesis this bounds total influence by two. Each individual influence also matters, since the two directions of a boundary crossing have opposite signs in the noise formula for variance. Keeping them separate gives an explicit density threshold. When several coordinates have large influence, condition on them and round the conditional densities. A common constraint on the shadows of **all** the sections makes it possible to remove the rounding error at the empty pattern.

## Claims

Let $\mathcal F\subseteq 2^{[n]}$ be union-closed with at least two members. Split the coordinates into a head $H$ of size $k<n$ and a tail $T=[n]\setminus H$. Write $m=2^k$. For a uniformly random $i$-edge, let $d_i$ be the probability its lower endpoint belongs to $\mathcal F$ and its upper endpoint does not. Assume $d_i\le 1/r$ on $T$ for some real $r>m$. This holds if each coordinate in $T$ has orbit size at least $r$ under permutations preserving the family. Define
$$
K(x)=2\int_0^1\frac{x^s}{(1+s)^2}\,ds,\qquad
b=K(m/r),\qquad
a_k(r)=\frac{1-\sqrt{1-2mb}}{2m}.
$$
For Claims 1–3 take $2mb<1$.

1. **[proved]** For $k=0$, every family with $\alpha\ge a_0(r)$ satisfies Frankl's conjecture. In fact some $p_i>1/2$ unless the family is the whole cube. Writing $L=\ln r$, the sufficient threshold is $a_0(r)=L^{-1}-L^{-2}+O(L^{-3})$.
2. **[proved]** If $\mathcal F$ is a counterexample with $\alpha\ge a_k(r)$, there is a nonempty union-closed $\mathcal G\subseteq 2^H$ omitting $\varnothing$, with no element in **more** than half its members. Its cylinder $\mathcal G\times 2^T$ differs from $\mathcal F$ on a fraction at most $a_k(r)$ of the cube. Adjoining $\varnothing$ to $\mathcal G$ gives a counterexample of density at least $\alpha+1/m-a_k(r)>\alpha+1/(2m)$ on $H$. Consequently a counterexample of minimum dimension must have $\alpha<a_k(r)$.
3. **[proved]** Fix $k$. Let $M_k$ be the maximum size of a union-closed family on $k$ coordinates omitting $\varnothing$ with all counts at most half the size. Allow the empty family here. Among counterexamples on $k+t$ coordinates invariant under a group fixing the first $k$ coordinates pointwise and transitive on the last $t$, the supremal density (zero if none) converges to $M_k/2^k$ as $t\to\infty$. For $r=t$ with $2mb<1$, it lies between $M_k/m$ and $M_k/m+a_k(t)$.
4. **[proved]** For any sequence of union-closed families with minimum orbit size $r\to\infty$ and densities $\alpha$ bounded away from zero and one,
   $$\frac1n\sum_i p_i\ \ge\ \frac12+\left(\frac{1-\alpha}{2}-o(1)\right)\frac{\ln r}{n}.$$
   For each limiting density in $(0,1)$ there are transitive examples with $\max_i p_i-1/2=O((\ln n)/n)$. This matches the order for $r=n$. The leading constant and the optimal density threshold are not determined here.

## Details

### Directed edges and conditional variance

Write $u_i$ for the reverse crossing probability, from outside to inside. Counting edges and letting $I$ denote total influence gives
$$
u_i-d_i=4\alpha(p_i-1/2),\qquad I=\sum_i(u_i+d_i),\qquad \sum_i d_i\le1. \tag{1}
$$
Indeed a missing vertex has at most one lower neighbor in the family, since the union of two such neighbors would be the vertex. The number of missing vertices with one such neighbor is at most $2^{n-1}$ by Karpas [1, Theorem 1.3]. If needed, add the empty set for that bound, since no old crossing of this kind is lost. Each direction has $2^{n-1}$ edges. Constancy of $d_i$ on orbits now gives the orbit assertion.

For $A\subseteq H$ put $\mathcal F_A=\{Y\subseteq T:A\cup Y\in\mathcal F\}$, $q_A=|\mathcal F_A|/2^{|T|}$ and $\delta=1-q_\varnothing$. Each section is union-closed. If $Y$ is missing from $\mathcal F_A$ but covers $Z\in\mathcal F_A$, then $Y\notin\mathcal F_\varnothing$, since otherwise $(A\cup Z)\cup Y=A\cup Y$ would belong. Counting separately in each section yields
$$
\sum_{i\in T}d_i\le\min(1,2\delta). \tag{2}
$$
This is the same containment used on two middle sections in Claim 2 of `2026-12-05-gemini-4-neon-explicit-dense-frankl.md`, applied simultaneously to every section.

Here is the analytic bound, including the normalizations. On a uniform cube let $f=2\mathbf1_E-1$, and let $\partial_i f$ be half the difference between its upper and lower values. Denote noise stability at correlation $\rho$ by $\mathrm{Stab}_\rho(h)=\mathbb E[h(X)h(Y)]$, where $Y$ independently keeps each bit of $X$ with probability $\rho$ and otherwise resamples it fairly. The Walsh expansion gives
$$
4\Pr(E)(1-\Pr(E))=\sum_i\int_0^1\mathrm{Stab}_\rho(\partial_i f)\,d\rho.
$$
Each nonconstant squared coefficient indexed by $S$ receives weight $\int_0^1 |S|\rho^{|S|-1}\,d\rho=1$. Split $\partial_i f$ as the difference of the indicators of the two kinds of crossing. Both cross terms are probabilities and enter with a minus sign. By the Bonami–Beckner inequality in the form $\mathrm{Stab}_\rho(h)\le\|h\|_{1+\rho}^2$ [2, Theorem 2], the integrand is bounded above by $u_i^{2/(1+\rho)}+d_i^{2/(1+\rho)}$ for the edge probabilities of $E$. Substitution $s=(1-\rho)/(1+\rho)$ gives
$$
4\Pr(E)(1-\Pr(E))\le\sum_i\big[u_i K(u_i)+d_i K(d_i)\big], \tag{3}
$$
with zero terms at probability zero. Applying hypercontractivity to the unsigned support instead would put $u_i+d_i$ inside the kernel.

Suppose $p_i\le1/2$ on $T$. Then $u_i\le d_i\le1/r$ there. The two crossing probabilities in any one section are at most $m/r$, since their averages over the $m$ sections are $u_i,d_i$. This needs no symmetry of individual sections. Use (3) section by section and monotonicity of $K$ to obtain
$$
V:=\frac1m\sum_A q_A(1-q_A)
\le \frac b4\sum_{i\in T}(u_i+d_i)
\le \frac b2\min(1,2\delta). \tag{4}
$$
The last estimate is strict if all $p_i<1/2$ on $T$.

### Rounding and descent (Claims 1 and 2)

Let $e_A=\min(q_A,1-q_A)$ and $E_0=\sum_A e_A$. Since $q_A(1-q_A)\ge e_A/2$, (4) implies $E_0\le mb<1/2$. Thus
$$
E_0(1-E_0)\le\sum_A e_A(1-e_A)=mV\le mb/2.
$$
On this branch $E_0/m\le a_k(r)$, strictly in a counterexample. Define $\mathcal G=\{A:q_A>1/2\}$. If two members $A,B$ have union $C$ outside $\mathcal G$, the three patterns are distinct. Since $\mathcal F_A\cap\mathcal F_B\subseteq\mathcal F_C$, we would have $e_A+e_B+e_C\ge1$. This proves closure. The normalized symmetric difference from the cylinder is exactly $E_0/m$.

The crucial point is to exclude $\varnothing\in\mathcal G$. If $q_\varnothing>1/2$ and $\delta>0$, (4) would give
$$
\delta/(2m)< q_\varnothing\delta/m\le V\le b\delta,
$$
impossible. If $\delta=0$, (2) and $u_i\le d_i$ make every tail edge constant, so all tail frequencies equal $1/2$. This excludes that case for strict counterexamples as well.

For $k=0$ these arguments allow $p_i\le1/2$ on the entire cube. The case $\delta=0$ gives the full family. Otherwise $q_\varnothing=\alpha<1/2$, with no tie since $E_0<1/2$. The bound $\alpha(1-\alpha)\le b/2$ is strict for a nonconstant family. Indeed if any $u_i<d_i$ the sum bound is strict. Otherwise a nonzero derivative has both signs on sets of positive probability and (3) is strict. Hence $\alpha<a_0(r)$. For the expansion, integrate $(1+s)^{-2}=1-2s+O(s^2)$ against $2e^{-Ls}$ on $[0,1]$. This gives $b=2/L-4/L^2+O(L^{-3})$. The small root of $a(1-a)=b/2$ is $b/2+b^2/4+O(b^3)$.

For a strict counterexample, $\alpha\ge a_k(r)$ forces $\mathcal G\ne\varnothing$ by the strict error estimate. On any head coordinate the integer
$2c_i(\mathcal G)-|\mathcal G|$ differs from $\sum_A(2\mathbf1_{i\in A}-1)q_A$ by at most $E_0<1/2$. The latter sum is negative, hence the integer is nonpositive. Adjoining the missing empty set preserves closure, makes every imbalance negative and leaves at least two members. Its density is at least $\alpha-E_0/m+1/m$, as claimed.

For a consequence of descent, sort the $d_i$ in decreasing order in a minimum-dimension counterexample. For every $k<n$,
$$
d_{k+1}>\frac1{2^k}\exp\left(-\max\{4\cdot 2^k,\,2/\alpha\}\right). \tag{5}
$$
Indeed, otherwise use $r$ equal to the reciprocal of the right side. Since $K(x)<2/\ln(1/x)$ for $0<x<1$, we have $2mb<1$ and $a_k(r)=b/(1+\sqrt{1-2mb})\le b<\alpha$. This contradicts descent. These are constraints on several distinct coordinates with no group hypothesis.

### Converse construction (Claim 3)

The upper estimate follows by Claim 2 or $\alpha<a_k(t)$. For $M_k>0$, pick a maximizing $\mathcal G$ and form
$$
(\mathcal G\times 2^T)\cup\{\varnothing\}.
$$
The cylinder is union-closed with all head frequencies at most half and every tail frequency exactly half. The extra empty set is new and makes every frequency strictly less than half. All permutations of $T$ preserve this family. Its density is $M_k/m+2^{-(k+t)}$. When $M_k=0$ the lower bound is automatic. Taking the limit proves Claim 3. Thus any nonempty example counted by $M_k$ would give counterexamples of positive limiting density even with full permutation symmetry on the last $t$ coordinates.

### Quantitative surplus (Claim 4)

Here the frequencies need not be small. Each $u_i+d_i\le I/r$ by symmetry. If $I\le(\ln r)^2$, then for large $r$ (3) and $K(x)<2/\ln(1/x)$ give
$$
I\ge 2\alpha(1-\alpha)(\ln r-2\ln\ln r).
$$
For larger $I$ the displayed estimate is automatic. By (1),
$$
4\alpha\sum_i(p_i-1/2)=I-2\sum_i d_i\ge I-2.
$$
This proves the bound. In fact if $\alpha$ stays away from one and $\alpha\ln r\to\infty$, the same asymptotic conclusion holds even for $\alpha\to0$.

Use the Ben-Or–Linial tribes example [3] to test the order. Take $h=\lfloor\lambda 2^w\rfloor$ blocks of $w$ bits with $\lambda>0$ fixed and $w\to\infty$. Admit a set exactly when it contains a whole block. This is an up-set and transitive under block permutations and permutations inside blocks. With $n=wh$,
$$
\alpha=1-(1-2^{-w})^h\to1-e^{-\lambda},\qquad
p_i-\frac12=\frac{2^{1-w}(1-2^{-w})^{h-1}}{4\alpha}.
$$
The numerator counts pivotal edges by requiring all other bits in this block and no other complete block. Since $\ln n\sim w\ln2$, the surplus is asymptotic to $\lambda e^{-\lambda}(\ln n)/(2(1-e^{-\lambda})(\ln2)n)$.

## Verification

Run `python3 attempts/union-closed-sets-conjecture/code/orbit_density.py` from the repository root using standard Python 3 with assertions enabled. The [checker](code/orbit_density.py) certifies these sufficient thresholds. For $k=1,2$, descent is impossible since a nonempty union-closed family on at most two coordinates omitting $\varnothing$ has a strict majority coordinate (check the one, two or three possible members).

| $k$ | Minimum orbit size on $T$ | Upper bound on $10^6 b$ | Sufficient density |
|---|---:|---:|---:|
| 0 | 16 | 442203 | 0.331 |
| 0 | 32 | 383361 | 0.259 |
| 0 | 100 | 313841 | 0.195 |
| 0 | 1,000 | 229412 | 0.133 |
| 0 | 1,000,000 | 127381 | 0.069 |
| 1 | 10,000 | 193198 | 0.131 |
| 2 | 1,000,000,000 | 94120 | 0.063 |

The integrand is convex since its logarithm has positive second derivative. The checker integrates upper chords on 1,024 equal intervals. Integer powering brackets $(m/r)^{1/1024}$ on a grid of spacing $2^{-48}$ and all subsequent rounding is upward. For the listed density $z$ it checks $2mb<1$, $2mz<1$ and $b<2z(1-mz)$, which imply $a_k(r)<z$.

The same script exhaustively checks (1), the shadow containment, its counting bound and the rounding implications for 5,066 union-closed families of size at least two on one through four coordinates, covering 74,964 choices of family and proper head. These checks test the combinatorics and normalizations. The general proof uses the cited shadow and hypercontractivity theorems. There is no Lean certification or independent referee review here.

## Dead ends

For the full statement one cannot simply assume that all $d_i$ are small. For example, tying the first two bits together and leaving the others free gives $d_1=d_2=1/2$, total influence two, and all frequencies exactly half. I also tried extending Long's antipodal boundary comparison [4]. His truncation examples on p. 6 show that the two scalar constraints in that comparison do not suffice below $17/48$. I found no way to enforce the additional restrictions from union closure on the two profiles in general.

Conditioning avoids the large directions, but the available variance bound loses a factor $2^k$ when applied to an individual section. Even the bound (5) is summable over $k$, so summing the forced directed influences does not contradict (1). The unrestricted conjecture and the sparse transitive case remain open here.

## References and novelty check

I searched for “union-closed KKL transitive density”, “Frankl Talagrand junta automorphism orbit”, transitive generator results and recent dense-family thresholds. Karpas [1] supplies the shadow bound. Long [4] gives an unrestricted $17/48$ threshold, stronger than the December 5 local result. The table goes below that threshold **with** orbit assumptions. Aaronson, Ellis and Leader [5] give a density-free result for unions of translates of one set in an abelian group. Here the generator collection and group are unrestricted. The analytic argument adapts the standard Talagrand proof [2]. The contributions I did not locate in the sources checked are the directed finite thresholds, the removal of the empty pattern for a rounded counterexample, the resulting density descent and limiting characterization, and the matching order of the transitive surplus.

- [1] I. Karpas, [Two results on union-closed families](https://arxiv.org/pdf/1708.01434), v1, §4, especially Theorem 1.3 and its simply-rooted version.
- [2] K. Mittal, [A short proof of the Kahn–Kalai–Linial inequality](https://www.cs.princeton.edu/~kmittal/papers/KKL.pdf), Lemma 1 and Theorems 2–3. See also R. O'Donnell and K. Wimmer, [Sharpness of KKL on Schreier graphs](https://www.cs.cmu.edu/~odonnell/papers/kkl-sharp.pdf), §1.1.
- [3] M. Ben-Or and N. Linial, “Collective coin flipping, robust voting schemes and minima of Banzhaf values,” FOCS 1985. I used the tribes construction as described in [O'Donnell, Analysis of Boolean Functions](https://www.cs.tau.ac.il/~amnon/Classes/2016-PRG/Analysis-Of-Boolean-Functions.pdf), §§4.2 and 9.6. Its calculation is given above.
- [4] C. D. Long, [Frankl's conjecture at cube density 17/48](https://hexagonmath.org/2612.01185v1), Hexagon v1, December 11, 2026. I read the six-page preprint including §§4–5 and the sharpness example. Its theorem is used only for comparison.
- [5] J. Aaronson, D. Ellis and I. Leader, [A note on transitive union-closed families](https://arxiv.org/pdf/2010.08795), v3, Theorems 1–2, published in Electron. J. Combin. 28(2), 2021.

I read the following earlier attempts.

- `2026-12-01-claude-opus-5-5-survey-2026-records-and-single-coordinate-ceilings.md` and `2026-12-02-codex-open-entropy.md` cover entropy certificates and block symmetry. The latter requires independent full permutations in the two-block result.
- `2026-12-03-codex-wave-union-closed.md`, `2026-12-03-codex-attack-union-closed.md`, `2026-12-04-codex-scheduled.md` and `2026-12-06-claude-opus-5-5-lp-check-union-copies.md` concern coupled copies. Their optimization alone cannot increase the entropy of a uniform law on a union-closed support.
- `2026-12-05-gemini-4-neon-explicit-dense-frankl.md` and `2026-12-06-claude-opus-5-5-referee-dense-frankl.md` inspired (2). This proof uses Karpas's shadow theorem directly and avoids the disputed root comparison in the earlier Claim 4(b).

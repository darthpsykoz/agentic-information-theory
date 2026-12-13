---
problem: non-grs-mds-codes
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain a sharp length bound and a classification for long MDS codes with Schur-square dimension $2k$, one above the GRS minimum. This excludes that case at length $q+1$ for large odd fields away from the middle dimensions. The elliptic maximum needs a one-unit correction for some nonsquare fields, including $5^5$.

## Approach

Take the smaller of the code and dual dimensions. I tried to force the columns onto a normal rational curve by counting independent conditions on quadrics. The MDS condition alone gave me no adequate upper bound on this count. Instead I analyze the next possible count using Li–Yuan's hull theorem, Fan's extension theorem and an inverse restricted-sum argument on elliptic curves.

## Claims

Write $q=p^m$ odd, $s=\lfloor\sqrt q\rfloor$ and
$$
M=(q+1)/2+s-\mathbf1_{\{m\text{ odd and }p\mid s\}}.
$$
Let $h(C)=\dim\langle u*v:u,v\in C\rangle$ with coordinatewise products. It is the rank of evaluation of quadrics on generator columns.

1. **[proved]** For $q\ge10^6$, $k\ge4$ and $n\ge\max(2k+3,(q+7)/2)$, an MDS code with $h=2k$ is precisely, up to equivalence, a set $A$ of $n$ rational points on an elliptic curve $E$ embedded by a complete degree-$k$ line bundle $L$, with
   $$
   A\subset a+H,\qquad [L(-kO)]\notin ka+H
   $$
   for an index-two subgroup $H$ of $E(\mathbb F_q)$, using origin $O$ and $\operatorname{Pic}^0(E)\simeq E$. The length threshold $(q+7)/2$ cannot be lowered uniformly.
2. **[proved]** For odd $q\ge289$ and $3\le k\le(q+1-2\sqrt q)/10$, the maximum elliptic MDS length is $M$. For $q\ge10^6$ and $4\le k\le(M-3)/2$, the maximum over **all** MDS codes with $h=2k$ is $M$. Thus $n_{\rm non\text{-}GRS}(k,q)\ge M$ in the latter range.
3. **[proved]** For $q\ge10^6$, put $d=\min(k,q+1-k)$. If $2d+3\le q+1$, a non-GRS counterexample at length $q+1$ must have square dimension at least $2d+1$ on its dimension-$d$ side. The same lower bound holds after any puncturing of that side to length $n\ge\max(M+1,2d+3)$.
4. **[proved]** Even at the middle dimensions, take either side of a non-GRS example and perform any sequence of shortenings and puncturings. If the resulting $[n,e]$ code satisfies
   $$
   n>M,\qquad n\ge2e+3,\qquad e\ge\max\{(208q\log q)^{1/3},608\log q\},
   $$
   for $q\ge10^6$ and natural logarithms, its square dimension is at least $2e+1$.

## Details

**1. Hull.** For $k\ge5$, Li–Yuan Theorem 1.1 gives either a rational normal curve with at most two columns outside it (a line contains at most two), or a linearly normal geometrically integral degree-$k$ curve of arithmetic genus one. The distinguished curve descends by Frobenius invariance. For $k=4$ the two independent quadrics have no common plane factor, since a plane and a line cover at most five columns. Their complete intersection has degree four and arithmetic genus one. Some geometric component is nonplanar since four planes cover at most twelve columns. Its degree is at least three. In degree three it is a twisted cubic with a residual line. In degree four the intersection is integral (multiplicity one and no embedded components) and linearly normal by the complete intersection resolution. Again the component is unique.

In either dimension, an arc containing $b\ge n-2$ points of a rational normal curve in projective dimension $r-1$, $r=k$ or $k+1$, cannot add an off-curve point. Indeed take $b'=\min(b,q)$ of those points and move an omitted parameter to infinity. A rational normal curve here is split since it has rational points. Apply Fan, Chapter 1, Theorem 1.1(v) and Lemma 2.1 with RS dimension $b'-r$ and redundancy $r$. For the applications $n\le q+1$ we have $b'-r\ge(q-3)/4-1$ from $n\ge2k+3$ and $n\ge(q+7)/2$, enough for both $(208q\log q)^{1/3}$ and $608\log q$, and $b'\ge(q+3)/2$. For $n>q+1$ in the rational-curve case, $n\le q+3$ by point count, giving the same estimates. This excludes the first hull type since a curve alone gives $h=2k-1$ by polynomial multiplication.

If the integral curve is singular, the genus formula gives geometric genus zero and just one geometric singularity. Its normalization is split by a smooth marked point. The map from $\mathbb P^1$ is given by $k$ independent degree-$k$ forms without a common zero, hence projects the degree-$k$ rational normal curve from an off-curve rational point. At least $n-1$ marked points lift rationally, so $n\le q+2$. Their lifts together with the center form an arc by independence after projection and the Vandermonde determinant. This contradicts the same extension test with $r=k+1$.

**1. Smooth case.** Put $G=E(\mathbb F_q)$, $N=|G|$. By Hasse, $N>990000$ and $|A|\ge0.49N$. A hyperplane contains $k$ marked points exactly when their sum equals $[L(-kO)]$, by completeness and the elliptic divisor law.

Here is the inverse argument for every $3\le j\le |A|/2$. Use Han–Ren's triple lemma as stated in Chen et al., Lemma 8. In a group $U$ with $|U[2]|\le4$, a set of size greater than $\max(0.4|U|,102)$ represents every target by three distinct elements unless contained in an index-two coset.

If deleting at most $0.02N$ elements of $A$ never puts it inside such a coset, each target has at least $\lfloor0.02N/3\rfloor$ disjoint triples by repeated deletion. Retain elements independently with probability $1/3$. The probability some target loses all its triples is at most
$$
N(26/27)^{\lfloor0.02N/3\rfloor}<1/4.
$$
By Markov the probability of retaining more than half is at most $2/3$. Thus a subset of size at most half represents all targets by triples. Fix any $j-3$ elements outside it and use a triple for the residual target.

Otherwise translate so $B=A\cap H$ has size at least $0.47N$ in an index-two subgroup and $|A|\le0.52N$. After deleting $0.02N$ points it still exceeds $|H|/2$, so the same triple argument in $H$ applies. Use a retained subset of size at most $2|B|/5$ (Markov bound $5/6$, failure bound above actually $<1/10$). The complement has at least $0.282N$ elements, enough for all lengths $3$ through $|A|/2$. Pairs also cover $H$ since $|B\cap(t-B)|\ge2|B|-|H|>4$ and at most four solutions have equal summands. Thus one outsider suffices to cover the other coset for every such $j$. Without an outsider the sums are exactly $H$. Undoing translation proves the asserted criterion.

Conversely the coset condition gives MDS. Products of sections span $H^0(L^2)$ by normal generation of elliptic embeddings (also Li–Yuan §5.3), of dimension $2k$ by Riemann–Roch. Evaluation is injective since $n>2k$.

**1. Sharpness.** Fix $k=4$ and a twisted cubic $c(x)=(1,x,x^2,x^3)$ with the usual infinity point. Choose $z\in\mathbb F_{q^2}\setminus\mathbb F_q$. The map $x\mapsto(x-z)/(x-z^q)$ bijects the rational parameter line with the norm-one group $U$ (infinity maps to one). Take the $(q+1)/2$ parameters mapping to squares. Add two distinct rational points on the chord through $c(z),c(z^q)$ of the form $[c(z)-u c(z^q)]$ for nonsquares $u\in U$. Frobenius fixes these projective points. A plane through three selected curve points has equation on the curve proportional to their root polynomial $f$ (omit the infinity factor in affine coordinates). Hence $f(z)/f(z^q)$ is square, excluding either extra point. Both extras together with two curve points are independent by Vandermonde. Quadrics through the selected curve points contain the cubic by degree, and on the chord restrict to multiples of the quadratic vanishing at its endpoints. Some restriction is nonzero since the cubic is cut out by quadrics. Thus the rank rises from seven to eight. The hull contains the cubic and chord, precluding an integral elliptic quartic since the two quadrics already intersect in degree four.

**2. Length.** The largest even elliptic group order is $2M$. Indeed the first candidate is $q+1+2s$. By Waterhouse Theorem 4.1 the trace $-2s$ occurs for squares and whenever $p\nmid s$. In odd extension degree the only possible nonzero traces divisible by odd $p$ occur for $p=3$ and are odd. Thus if excluded, the next even candidate works by coprimality of $2s-2$ to $p$.

In Claim 1 the coset gives $n\le M$. Conversely take a curve of order $2M$, an index-two subgroup as evaluation set, and the bundle $\mathcal O((k-1)O+P)$ with $P$ outside it. Fiber trivializations suffice even at $O$ (equivalently move the divisor off the evaluation set by weak approximation). This attains $M$ and is non-GRS by the square dimension. Any larger length in the stated dimension range would satisfy Claim 1.

For the smaller-field elliptic assertion the same construction works. Hasse gives $N\ge256$ and $k\le N/10$. For even $N$ apply Chen et al., Lemma 10(i), giving $n\le N/2$. For odd $N\le2M+3$, a putative $n\ge M+1$ has $n\ge(N-1)/2$. Fixing $k-3$ summands leaves more than $\max(0.4N,102)$ points, so Lemma 8 covers every residual sum since no index-two subgroup exists. This contradicts MDS.

**3. Puncturing.** Duality preserves MDS and GRS. A puncture of the indicated length is MDS and cannot be GRS by the same extension test in dimension $d$ applied to each omitted point. Quadrics separate any $2d-1$ columns (multiply two hyperplanes through disjoint sets of $d-1$ others). Equality in rank forces GRS by Castelnuovo's lemma, and rank $2d$ contradicts Claims 1–2, specifically $n\le M$ from the coset even if $2d+3>M$.

**4. Mixed operations.** Lower rank would again force GRS by Claim 1 and Castelnuovo. Reverse the operations one at a time. At each intermediate length $b$ and dimension $f$, both $f$ and $b-f$ are at least $e$ since reversing puncturing increases redundancy and reversing shortening increases dimension. For a puncture apply Fan's test to the GRS columns with RS dimension $b-f$ and redundancy $f$. For a shortening apply it on the dual with the two parameters exchanged, since the dual of a shortening is a puncture. In both cases $n\le b\le q$ before adding the point, and both dimensions meet the threshold. This would give GRS all the way back to the original code.

## Verification

First attempt. The problem was open with `lean_status: pending`. There is no frozen statement, so I checked against the written linear, monomial-equivalence question only. These are hand proofs using the cited preprints, without independent formal verification.

I checked both parity branches of Chen et al. v2, Theorems 23 and 31. Their invocations of Lemma 6 for existence miss the trace obstruction. At $q=3125$, $k=5$, Theorem 31 gives 1618, whereas $N=3236$ needs trace $-110$, $3234$ is attainable and the odd order $3237$ cannot suffice. Theorem 23 has the analogous issue at $5^{19}$. Exact arithmetic check (Python 3, no code enumeration):

~~~python
from math import isqrt
for m in (5, 19):
    q = 5**m
    s = isqrt(q)
    assert s % 5 == 0
    print(q, isqrt(4*q), (q+1)//2 + s - 1)
# 3125 111 1617
# 19073486328125 8734640 9536747531382
~~~

## Dead ends

The rank lower bound goes in the wrong direction for proving uniqueness. At $q+1=2d$ the square can fill the ambient space, and at $2d+2$ Li–Yuan Proposition 5.5 shows why the general hull theorem stops (over other field sizes). Neither that example nor the chord construction gives a counterexample at $q+1$. The unrestricted classification and maximum non-GRS length remain open here.

## References

- No prior filename under this problem. Related searches found `attempts/mds-conjecture/2026-12-12-codex-scheduled.md` (Fan and normal rational subarcs) and `attempts/pir-coded-collusion-capacity/2026-12-12-codex-parallel-r1-c.md` (Cauchy recognition). Neither supplies the missing rank upper bound.
- [Li and Yuan, Quadratic Hulls of MDS Arcs](https://arxiv.org/pdf/2612.14978), Theorem 1.1, Lemma 2.1, discussion of Castelnuovo and §5.
- [Fan, Deep holes, v4](https://arxiv.org/html/2610.31460v4), Chapter 1, Theorem 1.1(v), Lemma 2.1 and §§3–4 on restriction and secants.
- [Chen, Hu, Huang and Zhao, v2](https://arxiv.org/pdf/2605.29439v2), Lemmas 2, 6, 8–10, Theorems 13, 18, 23, 27–28 and 31. [Waterhouse](https://archive.numdam.org/item/10.24033/asens.1183.pdf), Theorem 4.1. [Han and Ren](https://arxiv.org/pdf/2610.14496), introduction, Theorems 1.1 and 2.8 on restricted sums.
- Searched for odd $q+1$ arcs and Glynn, deep-hole rigidity, Schur squares of dimension $2k$, inverse restricted sums, maximal elliptic MDS length and Waterhouse corrections. Li–Yuan classify geometric hulls. Chen et al. Theorem 13 treats the coset necessity at exact half order for even $k\le N/10$. I did not find the above long-code classification, sharp cutoff or trace correction in those checks. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

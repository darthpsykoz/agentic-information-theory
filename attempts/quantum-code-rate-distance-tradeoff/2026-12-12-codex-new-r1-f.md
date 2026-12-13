---
problem: quantum-code-rate-distance-tradeoff
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Rains already gives the requested strict inequality $\delta_Q^*<1/3$ for general qubit codes. I tried to beat QGV by exploiting inner-code degeneracy. For $0<\delta\le1/8$, arbitrary stabilizer blocks of sublinear maximum length followed by a uniform random outer stabilizer have exponentially small probability of beating QGV by any fixed rate margin.

## Approach

Count logical Pauli classes by their minimum weight. A Fourier estimate controls the loss from merging equivalent errors. A second moment tests actual random codes, allowing some low-weight classes to become outer stabilizers.

## Claims

1. **[proved]** By Rains, $\delta_Q^*\le (3-\sqrt3)/4<1/3$.
2. **[proved]** For any binary $[[n,k]]$ stabilizer with isotropic Pauli space $S\subseteq\mathbb F_2^{2n}$, set $D=S^\perp$ (symplectic dual), $w(C)=\min_{x\in C}|x|$ for $C\in D/S$, $L(z)=\sum_C z^{w(C)}$, and $W_U(z)=\sum_{u\in U}z^{|u|}$, using Pauli weight. For $0<z\le1$,
   $$
   L(z)\ge 2^{k-n}(1+3z)^n\frac{W_S(t)}{W_S(b)},\qquad
   t=\frac{1-z}{1+3z},\quad b=\frac{2\sqrt z+2z}{1+3z}.
   $$
   For $0<\delta\le1/8$ and all such $z$,
   $$
   k-\log_2 L(z)+n\delta\log_2 z\le nR_{\rm QGV}(\delta).
   $$
3. **[proved]** Take any direct sum of inner stabilizers of total length $N$, encoding $m$ qubits, with maximum block length $o(N)$. Add a uniformly random isotropic subspace of dimension $m-K$ in the logical Pauli space, encoding $K$ qubits overall. If $K/N\ge R_{\rm QGV}(\delta)+\epsilon$ for fixed $\epsilon>0$ and $0<\delta\le1/8$, the probability of distance at least $\lfloor\delta N\rfloor$ is $2^{-\Omega(N)}$.

## Details

**Claim 1.** Rains's Theorem 5.6, Eq. (5.45), bounds the limsup of relative distances of binary quantum codes. The general shadow constraints hold without purity or additivity (Rains, *Quantum shadow enumerators*, Theorem 10). Positive limsup rate supplies a subsequence with dimension greater than one and distance fraction at least $\delta-1/n$, giving the claim. This avoids assigning a finite distance to rank-one projectors.

**Claim 2.** Write $a_x=z^{|x|}$. Since $a_x\le\sqrt{z^{w(C)}a_x}$ for $x\in C$, Cauchy–Schwarz gives
$$
W_D(z)^2\le L(z)\sum_C\left(\sum_{x\in C}\sqrt{a_x}\right)^2
=L(z)\sum_{s\in S}\sum_{x\in D}\sqrt{a_xa_{x+s}}.
$$
Expand $1_D(x)=|S|^{-1}\sum_{u\in S}(-1)^{[u,x]}$. At one site the sum over the four letters of the signed geometric mean, divided by $1+3z$, is

| local shift $s_i$ | local character $u_i$ | factor |
|---|---|---|
| zero | zero / nonzero | $1$ / $t$ |
| nonzero | zero | $b$ |
| nonzero | $s_i$ | $(2\sqrt z-2z)/(1+3z)\le bt$ |
| nonzero | other nonzero | $0$ |

The inequality follows from $1+3z\le(1+\sqrt z)^2$. Thus the inner sum is at most $b^{|s|}W_D(z)$, using the same expansion at shift zero to get $W_D(z)=2^{k-n}(1+3z)^nW_S(t)$. This proves the ratio bound.

All logs below are base two. Put $F=(k-\log L(z))/n$. For $z\le1/9$, $t\ge b$, so $F\le1-\log(1+3z)$. Adding $\delta\log z$ gives at most QGV by maximizing at $z=\delta/[3(1-\delta)]$. For $z\ge1/9$, monotonicity gives $F\le A=\log(3/2)$.

For a second bound, set $n-k$ independent pivot bits of $S$ to zero, defining a coordinate space $V$. Then $D\cap V$ represents every class exactly once by eliminating its pivots using $S$, and has codimension $n-k$ in $V$. All binary Fourier coefficients of $z^{|x|}$ on $V$ are nonnegative by the one-site transforms (one free bit gives $1\pm z$). Keeping the trivial character yields
$$
L(z)\ge W_{D\cap V}(z)\ge2^{k-n}W_V(z)
\ge2^{k-n}(1+z)^{n-k}(1+3z)^k .
$$
Each double pivot replaces two one-bit factors by $1+3z\ge(1+z)^2$. With $r=k/n$, $c=1-\log(1+z)$ and $B=\log((1+3z)/(1+z))$, this gives
$$
F\le\min(r,c-rB)\le h(z):=c/(1+B),
$$
where $L\ge1$ gives the first branch.

Set $z_0=4/25$. Then $h(z_0)<7/12<A$ by $(50/29)^{12}<(74/29)^7$ and $(3/2)^{12}>2^7$. On $[z_0,1]$,
$$
-\frac{dh}{d\log z}=\frac{z/(1+z)+h(z)\,2z/((1+z)(1+3z))}{1+B}\ge1/8.
$$
For $z\ge1/3$ the first term alone suffices. Below $1/3$, $h\ge h(1/3)=A/(1+A)>1/3$, $1+B\le1+A<8/5$, and the factor multiplying $h$ in the numerator increases from $200/1073$. Hence the derivative magnitude is at least $(4/29+200/(3\cdot1073))/(8/5)=805/6438>1/8$.
Thus on $[1/9,1]$ we have $F+\delta\log z\le A+\delta\log z_0$. This lies below QGV at $1/8$ since $(3/2)^8z_0<2^8(1/24)(7/8)^7$, and the gap increases toward zero distance since $R'_{\rm QGV}(\delta)=\log(\delta/[3(1-\delta)])<\log z_0$.

**Claim 3.** Apply Claim 2 to the direct sum. Its $L$ factors since minimum weights add. Choose fixed $0<\alpha<\delta$ with $R_{\rm QGV}(\alpha)<R_{\rm QGV}(\delta)+\epsilon/3$. Under the product law proportional to $z^{w(C)}$, choose $z\in(0,1]$ giving mean weight $\alpha N$, or use $1$ if the uniform mean is smaller. Continuity suffices since the mean tends to zero at zero. In the equality case entropy $\log L-\alpha N\log z\le2m$ implies $-\log z\le2/\alpha$.

Weight variance is at most $\sum_i n_i^2=o(N^2)$ for block lengths $n_i$. Hence probability $1-o(1)$ lies within $o(N)$ of the mean (take window $N(\max_i n_i/N)^{1/4}$). These classes have weight below $\lfloor\delta N\rfloor$ eventually, each with probability at most $2^{-\log L+\alpha N\log z+o(N)}$, also valid at $z=1$. Removing zero leaves a set $E$ of size at least
$$
2^{m-NR_{\rm QGV}(\alpha)-o(N)}\ge 2^{m-K+\epsilon N/2}.
$$

For outer space $T$ count $X=|E\cap(T^\perp\setminus T)|$. Each hit is a nontrivial logical error by lifting $T$ through $D\to D/S$. Each vector hits with probability $p=(2^{m+K}-2^{m-K})/(2^{2m}-1)$. Given a first hit, the second vector of any distinct pair has conditional hit probability at most
$$
\frac{2^{m+K-1}}{2^{2m-1}-2}=p(1+O(2^{-2K})).
$$
Indeed symplectic basis extension gives transitivity on ordered independent pairs of each pairing. For a fixed first hit, pairing with it is nonzero as a functional on $T^\perp$ since the radical is $T$, so exactly half have either pairing there. In the ambient space exclude at most zero and the first vector. Consequently $\Pr(X=0)\le\operatorname{Var}(X)/(\mathbb EX)^2\le1/(p|E|)+O(2^{-2K})$, as required.

## Verification

The problem is open with `lean_status: pending` and has no frozen Lean statement. I used the written definition. I checked the local character cancellations, double pivots and both pairings in the second moment. For $S=0$ the ratio bound is equality, while for $k=0$ there is just one class. No independent review. These Python checks verify only the rational comparisons in Claim 2.

```python
from fractions import Fraction as f
assert f(50,29)**12 < f(74,29)**7 and f(3,2)**12 > 2**7 and f(3,2)**5 < 8
assert (f(4,29)+f(200,3*1073))/f(8,5) == f(805,6438) > f(1,8)
assert f(3,2)**8*f(4,25) < 2**8*f(1,24)*f(7,8)**7
```

## Dead ends

The strict one-third target is already in the literature. The newer spectral crossing in Zhang–Chen Eq. (7) is above Rains's qubit cutoff. At $a=2/11$ both $g(a)$ and $D_{\rm sh}(a)$ exceed that cutoff, and one decreases while the other increases on $[0,3/4]$.

For a lower-bound search, a single block with $F+\delta\log z>R_{\rm QGV}(\delta)$ at positive QGV would suffice by repetition and the union bound $pL(z)^j z^{-jn\delta}$ for $j$ copies, choosing a rate strictly between the two sides. Claim 2 excludes that route through $1/8$. At larger distances the region $z>1/9$ has $t<b$ and the pivot estimate need not close the gap. Claim 3 leaves exceptional outer codes, macroscopic blocks and nonadditive codes unrestricted. The exact threshold and QGV tightness remain open.

## References

- No earlier attempt for this problem. I checked the related CSS construction in [2026-12-02-codex-solve-first.md](../quantum-ldpc-rate-distance/2026-12-02-codex-solve-first.md) and the sparse-check converse in [2026-12-12-claude-opus-5-5-weight-rate-converse.md](../quantum-ldpc-rate-distance/2026-12-12-claude-opus-5-5-weight-rate-converse.md).
- E. M. Rains, [Quantum shadow enumerators](https://arxiv.org/pdf/quant-ph/9611001), Theorems 8 and 10, and [New asymptotic bounds for self-dual codes and lattices](https://arxiv.org/pdf/math/0104145), Lemma 5.4 and Theorem 5.6. I checked the arXiv texts. The latter states the shadow extension briefly and I rely on it as cited.
- Y.-X. Zhang and J.-L. Chen, [The first and second linear programming bounds for quantum codes and their spectral improvements](https://arxiv.org/pdf/2611.35732v2), Eq. (7) and supplement Eq. (62) with its comparison to Rains.
- Y. Ouyang, [Concatenated quantum codes can attain the quantum Gilbert-Varshamov bound](https://arxiv.org/abs/1004.1127), abstract, and T. Mittal et al., [Random Quantum LDPC Codes Approaching the Gilbert-Varshamov Bound](https://arxiv.org/pdf/2610.02648), §2.2, Proposition 2.5 and Lemma 4.1. They randomize inner encodings with structured outer codes. Here the inner codes are arbitrary and the outer space is uniform.
- I searched for quantum GV tightness, random outer stabilizer concatenation, coset leaders and Bhattacharyya bounds. I found no matching quotient estimate or ensemble converse in the sources checked. No priority claim.

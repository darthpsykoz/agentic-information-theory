---
problem: asymmetric-error-code-redundancy
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain a parity-dependent upper bound on $A_a(n,3)$ and determine the fractional packing optimum through relative order $1/n$ even with **all** diameter-two constraints. The integer bound beats that relaxation at relative order $1/n$. The leading constant and convergence remain open.

## Approach

Identify words with subsets of $[n]$. I tried to determine the constant by optimizing over all anticodes (families of asymmetric diameter at most two) and finding an asymptotically matching packing. Near the middle layers the dominant anticodes are
$B(c)=\{y:d_a(c,y)\le1\}$, allowing one addition and one removal together. To detect the cost of integrality, count uncovered words in each one-step upward and downward neighborhood.

## Claims

Write $S_n=4\cdot 2^n/n^2$. Let $F_n$ maximize $\sum_x f(x)$ over $f\ge0$ subject to $\sum_{x\in Q}f(x)\le1$ for every anticode $Q$.

1. **[proved]** $F_n/S_n=1-3/n+O(n^{-2})$.
2. **[proved]** The integer optimum satisfies
   $$
   \frac{A_a(n,3)}{S_n}\le
   \begin{cases}
   1-5/n+O(n^{-2}),&n\text{ odd},\\
   1-4/n-\sqrt{2/\pi}\,n^{-3/2}+O(n^{-2}),&n\text{ even}.
   \end{cases}
   $$
3. **[proved]** Consequently $1/4\le\underline c_2\le1/2$ and $\underline c_2\le\overline c_2\le1$.

## Details

**1. Fractional packing.** Each directed difference is subadditive along paths, so $B(c)$ is an anticode. At weight $w$ its size is $V(w)=(w+1)(n-w+1)$. Set $g(w)=1/V(w)$. For $n/3\le w=|c|\le2n/3$,
$$
\sum_{y\in B(c)}g(|y|)=1+O(n^{-2}).
$$
Indeed only the $n$ single flips change weight, each changing $g$ by $O(n^{-3})$. For feasible $f$, write $h(y)=1-\sum_{x\in B(y)}f(x)\ge0$. Summing against $g$ and using symmetry gives
$$
(1-O(n^{-2}))\sum_x f(x)
\le \sum_y g(|y|)(1-h(y))+O(2^n e^{-\Omega(n)}).
$$
Here $f\le1$ and binomial tails control the omitted centers. Also
$$
\sum_y g(|y|)=\frac{2^{n+2}-2}{(n+1)(n+2)}
$$
by shifting the binomial coefficient. This proves the upper estimate.

For the reverse estimate take $f(x)=(1-K/n^2)g(|x|)$ on $0.45n\le |x|\le0.55n$ and zero elsewhere, with $K$ a sufficiently large fixed constant and $n$ large. This meets every ball constraint by the same estimate, since every ball meeting the support has center weight between $n/3$ and $2n/3$.

To check arbitrary $Q$, take a pair at maximum Hamming distance $d\le4$. Outside their $d$ differing coordinates every member disagrees with their common bits in at most $\lfloor d/2\rfloor$ places, by summing its two distances to the pair. Thus either $|Q|=O(n)$ or $d=4$ and we can find five members with identical bits on the four coordinates and disjoint two-element changes outside, all with the same number of additions. Indeed group the pairs by inside bits and number of additions. If a group has no five disjoint pairs, the at most eight endpoints of a maximal matching meet every pair there, giving at most $8n$ pairs per group.

Let $z$ combine those inside bits with the common outside bits. Each member differs from $z$ in at most two outside positions, so some chosen pair misses its changes. Its Hamming distance to that chosen member equals its distance to $z$ plus two and is at most four. If the five changes are swaps, comparison with a disjoint swap forces at most one addition and one removal, giving $Q\subseteq B(z)$. If the five changes are double additions, comparison with a disjoint pair forces zero removals. Double removals give the complementary case. These last two families, when meeting the support, have size at most $1+n+\binom{\lceil0.55n\rceil+2}{2}$, so their total mass is below one since $\max f\le1/(0.45n)^2$. The $O(n)$ families also pass. The cutoff loses exponentially little, proving Claim 1.

**2. Forced holes.** Take $f=1_C$ for a code. Its balls are disjoint, so $h$ indicates holes. Let $h_v$ be their fraction in layer $v$, and $e_v$ the fraction within Hamming distance one of a codeword. For $W\sim\mathrm{Bin}(n,1/2)$ write $H=\mathbb E h_W$. Claim 1 gives $\mathbb E e_W\le(n+1)|C|/2^n=O(1/n)$.

For $U(x)=\{x\}\cup\{x\cup\{i\}:i\notin x\}$ put $a=|c\setminus x|$, $b=|x\setminus c|$. The intersection $U(x)\cap B(c)$ is full for $b=0,a\le1$, has size one for $(0,1)$, size two for $(1,1),(2,0),(2,1)$, and is empty otherwise. Indeed adding an element of $c$ reduces $a$ by one and any other addition increases $b$ by one. Outside the exceptional fraction $e_{|x|}$ only even intersections occur.

Average over $|x|=v-1$ and, by complementation, over downward neighborhoods of weight $v+1$. For a nonexceptional base word, odd neighborhood size forces at least one hole in that neighborhood. Hence
$$
h_{v-1}+(n-v+1)h_v\ge 1-e_{v-1}\quad(n-v\text{ odd}),
\qquad
h_{v+1}+(v+1)h_v\ge 1-e_{v+1}\quad(v\text{ odd}),
$$
using only existing layers. Define
$$
p_v=\max\left\{\frac{\mathbf1_{n-v\text{ odd}}}{n-v+1},
                 \frac{\mathbf1_{v\text{ odd}}}{v+1}\right\}.
$$
On central layers $h_v\ge p_v-O(1/n)\sum_{j=\pm1}(h_{v+j}+e_{v+j})$. Adjacent binomial masses have bounded ratios there, so
$H\ge\mathbb E p_W-O(H/n+n^{-2})$, hence $H\ge\mathbb E p_W-O(n^{-2})$ since $\mathbb E p_W=O(1/n)$.

For odd $n$ exactly one term applies. Expanding about $n/2$ gives $\mathbb E p_W=2/n+O(n^{-2})$ since $\mathbb E[(-1)^W(W-n/2)]=0$ for $n>1$. For even $n$ put $Z=W-n/2$. Then
$$
\mathbb E p_W=\mathbb E\frac{\mathbf1_{W\text{ odd}}}{n/2+1-|Z|}
=1/n+4n^{-2}\mathbb E[|Z|\mathbf1_{W\text{ odd}}]+O(n^{-2}).
$$
Both expansions use $\mathbb E Z^2=n/4$ and exponentially small tails. Flipping the first bit exchanges parities and changes $|Z|$ by at most one. Thus the last truncated moment is $\tfrac12\mathbb E|Z|+O(1)$, where $\mathbb E|Z|=(n/2)2^{-n}\binom n{n/2}=\sqrt{n/(2\pi)}+O(n^{-1/2})$ by telescoping and Stirling. Finally $g\ge4/(n+2)^2$, so the holes subtract at least $S_n(n/(n+2))^2 H$ in the weighted inequality of Claim 1. This gives Claim 2.

**3. Benchmarks.** The lower endpoint follows by inversion. For $n=2^{m+1}-1$, odd $m\ge3$, puncture the binary code of Hammons et al., Theorem 14. Its $2^{n+1}/(n+1)^2$ words retain Hamming distance at least five, hence asymmetric distance at least three. For all lengths take a prime $p>n$ with $p\sim n$ by the prime number theorem. A largest fiber of $\sum_{i\in x}(i,i^2)$ over $\mathbb F_p$ has size at least $2^n/p^2$. Equal sums on differences of size at most two determine the same unordered pair after zero padding, since the first two powers determine the product for odd $p$. The differences are disjoint and labels nonzero, so both must be empty.

## Verification

First attempt. The problem is open with `lean_status: pending`, so there is no frozen statement to check. I used the written maximum of the two directed differences. I checked the local intersection table exhaustively with Python for $1\le n\le8$, including empty and full supports. This tests the local count alone.

```python
for n in range(1, 9):
    for x in range(1 << n):
        U = [x] + [x | (1 << i) for i in range(n) if not (x >> i) & 1]
        for c in range(1 << n):
            a, b = (c & ~x).bit_count(), (x & ~c).bit_count()
            actual = sum(max((c & ~y).bit_count(), (y & ~c).bit_count()) <= 1
                         for y in U)
            expected = (len(U) if b == 0 and a <= 1 else
                        1 if (a, b) == (0, 1) else
                        2 if (a, b) in [(1, 1), (2, 0), (2, 1)] else 0)
            assert actual == expected
```

## Dead ends

The full anticode relaxation cannot lower the leading factor below four. Rounding it by a fixed-uniformity hypergraph matching theorem fails because the ball sizes grow quadratically. Even nearly perfect packings separately on the middle layers would leave conflicts between layers one and two apart. I have no matching construction or proof that the normalized sizes converge.

## References

- No prior attempt files existed. I checked `problems/constant-weight-code-rate.md` and `problems/z-channel-reliability-function.md` for related regimes.
- J. H. Weber, [1989 thesis](https://repository.tudelft.nl/file/File_84fda734-dd20-423a-ac5e-bb038b2a84b2?preview=1), Theorems 2.1–2.3 and §3.1. The explicit asymmetric factors eight and six there already drop to four by ordinary Johnson packing within layers. The comparison here is with all anticode inequalities simultaneously.
- Hammons et al., [Theorem 14](https://arxiv.org/pdf/math/0207208), checked the binary parameters. I also checked the abstracts of [Polyanskii–Zhang](https://arxiv.org/abs/2105.01427) (error fractions), [Liu–Shangguan](https://arxiv.org/abs/2401.00733) (fixed weight), and [Dzoba, October 2026](https://arxiv.org/abs/2610.24025) (finite distance-six constructions).
- Web searches included “two error correcting asymmetric codes upper bounds Klove Weber”, “Johnson sphere packing improved bounds constant weight codes”, and “asymmetric metric anticodes binary diameter Z-channel”. I did not locate the parity correction or matching fractional expansion in the material checked. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

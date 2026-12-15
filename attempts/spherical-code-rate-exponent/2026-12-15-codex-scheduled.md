---
problem: spherical-code-rate-exponent
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The Chabauty–Shannon–Wyner exponent is sharp for the reciprocal conflict probability of arbitrary permutation-invariant laws on the sphere. The same holds when permutations act on blocks of dimension $o(\ln m)$, where $m$ is the number of blocks. The finite-dimensional bound also covers independent permutations within several classes of blocks and allows arbitrary dependence between their empirical distributions.

## Approach

I first tried to carry a good code in a single dimension to all large dimensions by concatenating many copies with an outer Hamming code. At $\theta=\pi/4$, the cap-projection and Singleton bounds rule out improvement when this construction certifies the angles solely by the worst-case inner product of distinct inner symbols. I then used the empirical block distributions to study the independent-pair conflict probability directly. Geometric quantization makes the number of empirical distributions subexponential. Inside each quantized class, rounding a fractional joint type preserves the required overlap and costs only an explicit entropy correction.

## Claims

Use nats, $s=\cos\theta\in(0,1)$, $I(s)=-\tfrac12\ln(1-s^2)$, and $p_s(P)=P^{\otimes 2}\{x\cdot y>s\}$.

1. **[proved]** Let $X\sim P$ be on the unit sphere in $\mathbb R^{md}$, written as $m$ blocks of dimension $d$. Partition the blocks into classes of sizes $m_1,\ldots,m_c$. Assume $P$ is invariant under all permutations within each class, acting independently. For $0<\delta<(1-s)/11$, let
   $$
   K=\left\lceil 1+D_d(\delta)
   \left(1+\left\lceil\frac{\ln(\sqrt m/\delta)}{\ln(1+\delta)}\right\rceil\right)\right\rceil,
   \qquad D_1(\delta)=2,\quad D_d(\delta)=(1+2/\delta)^d\ \ (d\ge 2).
   $$
   Then
   $$
   -\ln p_s(P)\le md\,I(s+11\delta)
   +\sum_{j=1}^c\left[(K^2+K)\ln(m_j+1)+K^2(\ln m_j+2)\right].
   $$
2. **[proved]** For one class and $d=o(\ln m)$, the supremum of $-(md)^{-1}\ln p_s(P)$ over the invariant laws converges to $I(s)$ as $m\to\infty$. In particular, for arbitrary coordinate-exchangeable laws ($d=1$) the finite-$m$ excess is $O_s(((\ln m)^3/m)^{1/3})$. This includes signed-permutation-invariant laws. The same sharp limit holds for a fixed $d$ with $c=O(m^{1-\eta})$ classes for any fixed $\eta>0$, uniformly over the class sizes.
3. **[proved]** In equal-energy concatenation with inner dimension $d$ and any fixed inner maximum inner product $0\le t<s$, requiring outer relative Hamming distance at least $(1-s)/(1-t)$ yields a limiting upper bound on the resulting code rate of
   $$
   \frac{s-t}{1-t}\left(-\tfrac12\ln(1-t)\right)
   \le \frac{s^2}{8(1-s)}
   $$
   as both the inner dimension and outer length tend to infinity. At $s=1/\sqrt 2$ the last quantity is $(2+\sqrt 2)/16 < I(s)$.

## Details

**1. Quantization.** Take a Euclidean $\delta$-net of unit directions of size at most $D_d(\delta)$. For $d\ge 2$, the disjoint radius-$\delta/2$ balls around a maximal separated set fit in the radius-$1+\delta/2$ ball, giving the stated bound. Set blocks of norm less than $\delta/\sqrt m$ to zero. Round each remaining norm down to the geometric grid $(\delta/\sqrt m)(1+\delta)^k$ and choose its nearest net direction with a fixed tie rule. If the input block has norm $a$ and stays nonzero, its Euclidean error is at most $2\delta a$ by the triangle inequality. For the entire vector the sum of the squared errors is at most $5\delta^2$. The quantized vector is nonzero, and normalizing it increases its distance from the original to at most $2\sqrt5\,\delta<5\delta$. For two vectors, normalization therefore changes their inner product by less than $10\delta$.

The quantized block alphabet before normalization has size at most $K$. There are at most $B=\prod_j(m_j+1)^K$ possible lists of class histograms. Two independent inputs produce the same list with probability at least $1/B$ by Cauchy–Schwarz. Given a common list, the scaling factor for normalization is fixed. Conditional on the list, each quantized vector is uniform on the Cartesian product of the class orbits, since the product of the permutation groups is transitive there. In particular the classes are conditionally independent.

**1. Coupling within a class.** Fix such a list. In a class of size $\ell=m_j$, let $a_i$ be the normalized quantized block values and $p_i$ their empirical frequencies. Write $r=s+11\delta$ and $V$ for a single draw from $p$ on these values. The finite-support part of Claim 2 in [the December 12 attempt](2026-12-12-codex-new-r1-a.md) gives a self-coupling $Q$ of the centered block law with relative entropy cost at most $dI(r)$ and expected centered overlap $r\,\mathbb E\|V-\mathbb EV\|^2$. Translating back gives the same cost and
$$
\sum_{i,k} Q_{ik}\,a_i\cdot a_k
= r\,\mathbb E\|V\|^2+(1-r)\|\mathbb EV\|^2
\ge r\,\mathbb E\|V\|^2 .
$$
For a constant block the deterministic coupling gives the same inequality at zero cost.

Round $\ell Q$ to a nonnegative integer table with the same row and column sums, each entry between its original floor and ceiling, and with score $\sum_{ik}N_{ik}\,a_i\cdot a_k$ at least the original score. Indeed, each row or column incident to a fractional entry is incident to at least two, since its sum is integral. The bipartite graph of fractional entries thus contains an even cycle. Add and subtract alternately along the cycle in the direction with nonnegative score change, with maximum step until an entry hits its floor or ceiling. Repeat on the remaining fractional entries. All entries stay within their initial intervals and at least one more becomes integral at each step.

Put $T=N/\ell$. The marginals of $T$ and $Q$ are the same. Using $D(T\|p\otimes p)=2H(p)-H(T)$, the entrywise error is bounded by integrating $|1+\ln u|\le 1-\ln u$ on $[0,1]$. An interval of length at most $1/\ell$ gives a bound of $(\ln\ell+2)/\ell$ since $1-\ln u$ decreases. Thus
$$
\ell D(T\|p\otimes p)\le \ell d I(r)+K^2(\ln\ell+2).
$$
Zero rows or columns carry no mass for either table.

**1. Probability of the chosen table.** Generate $\ell$ independent pairs under $p\otimes p$. Given that both marginal types are $p$, the two words are independent uniform permutations of the class multiset. The probability of joint type $T$ under this conditioning is at least its unconditional probability because it implies both marginal types. The unconditional probability is at least $(\ell+1)^{-K^2}\exp[-\ell D(T\|p\otimes p)]$. To see this, change the independent pair law to $T$, under which its own joint type is a most probable type. For counts $n_i$ at the mean and any alternative counts $k_i$, each factorial ratio $n_i^{k_i-n_i}n_i!/k_i!$ is at most one for $n_i>0$. Counts with $n_i=0<k_i$ have zero probability. This proves the mode claim, and there are at most $(\ell+1)^{K^2}$ types. The likelihood ratio on the chosen type is constant.

Require the chosen table in every class. Their scores sum to at least $r$, since $\sum_j m_j\mathbb E\|V_j\|^2=1$ for the normalized vector, with $V_j$ the class-$j$ block law. Even after undoing the quantization, the inner product is greater than $s$, including when the rounded overlap equals $r$. Multiply the conditional probability bounds for the classes and the unconditional common-list probability. This proves Claim 1.

**2. Limits.** For fixed $\delta$, if $d=o(\ln m)$, then $K=m^{o(1)}$, and for one class the additive term is $o(md)$. If $d$ is fixed and $c=O(m^{1-\eta})$, then $K=O_{\delta,d}(\ln m)$ and the additive term is $O_{\delta,d}(c(\ln m)^3)=o(md)$. Send $m\to\infty$ before $\delta\downarrow 0$. Uniform spherical measure is invariant under either action, and its conflict probability is the normalized cap volume with angular radius $\arccos s$. The cap integral $\int_0^{\arccos s}\sin^{md-2} u\,du$ has exponent $\ln\sqrt{1-s^2}$ per dimension, by the endpoint upper bound and integrating over any fixed interval ending at that endpoint for the lower bound. The normalizing integral over $[0,\pi]$ has zero exponent by the same argument at $\pi/2$. For $d=c=1$, take $\delta=((\ln m)^3/m)^{1/3}$ for large $m$. Then $K=O(\delta^{-1}\ln m)$ and both the additive term divided by $m$ and $I(s+11\delta)-I(s)$ are $O_s(\delta)$.

**3. Hamming concatenation.** For a pair of outer words at Hamming distance $h$, the inner-product certificate is $1-(1-t)h/m$. With inner alphabet size $A$, the outer code projects injectively after deleting $\lceil m(1-s)/(1-t)\rceil-1$ coordinates by its assumed Hamming distance. Its rate per Euclidean dimension is at most $((s-t)/(1-t)+1/m)(\ln A)/d$. To bound the alphabet, a cap of height $\sqrt t$ contains at most $2d$ inner symbols. For $t>0$, project the cap's symbols onto the orthogonal equator and normalize. The numerator of any projected inner product is at most $t-(\sqrt t)^2=0$. If the pole itself is present, the cap contains only that symbol because $\sqrt t>t$. For $L$ projected unit vectors with nonpositive off-diagonal inner products, their Gram matrix $G$ satisfies $\operatorname{tr}G^2\le 2L$ because $G_{ik}^2\le -G_{ik}$ off the diagonal and the sum of all entries is nonnegative. Then $L^2\le 2L\operatorname{rank}G\le 2Ld$. At $t=0$ this argument applies directly to the whole code. For $t>0$, average over the cap center and apply the cap asymptotic from Claim 2 to obtain $\limsup_d d^{-1}\ln A\le-\tfrac12\ln(1-t)$. Finally $-\ln(1-t)\le t/(1-t)$. Writing $y=t/(1-t)$, the rate is at most $\tfrac12 y(s-(1-s)y)\le s^2/[8(1-s)]$. At $s=1/\sqrt2$ this is less than $1/4$, whereas $I(s)=\tfrac12\ln 2>1/4$.

## Verification

The proof above uses analytic bounds and exact integer rounding. I checked the rounding conclusion and joint-type probability independently on small cases by brute force. The following code uses rational arithmetic throughout. It checks both a $2\times 2$ and $3\times 3$ type with unequal marginal frequencies, all pairs of feasible integer tables for those margins, and three rational mixtures for each pair. It also checks the exact joint-type probability for every feasible table against enumeration of all word pairs. The script reports 159 exact rounding checks passed.

```python
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import ceil, factorial, floor, prod

checks = 0
for labels in [(0, 0, 1), (0, 0, 1, 2)]:
    m, k = len(labels), max(labels) + 1
    counts = Counter(labels)
    words = set(permutations(labels))
    tables = Counter()
    for left, right in product(words, repeat=2):
        pairs = Counter(zip(left, right))
        table = tuple(pairs[i, j] for i, j in product(range(k), repeat=2))
        tables[table] += 1
    for table, frequency in tables.items():
        numerator = prod(factorial(counts[i]) ** 2 for i in range(k))
        denominator = factorial(m) * prod(map(factorial, table))
        assert F(frequency, len(words) ** 2) == F(numerator, denominator)
    vectors = [(2, 0), (-1, 1), (1, -2)][:k]
    weights = [sum(a * b for a, b in zip(left, right))
               for left, right in product(vectors, repeat=2)]
    scores = {table: sum(w * n for w, n in zip(weights, table))
              for table in tables}
    for left, right in product(tables, repeat=2):
        for alpha in (F(1, 4), F(1, 2), F(2, 3)):
            target = tuple(alpha * a + (1 - alpha) * b
                           for a, b in zip(left, right))
            score = sum(w * n for w, n in zip(weights, target))
            assert any(value >= score and all(
                floor(x) <= n <= ceil(x) for n, x in zip(table, target)
            ) for table, value in scores.items())
            checks += 1
print(f"{checks} exact rounding checks passed")
```

This finite check covers the combinatorial steps on the stated examples. The bound and limits use the analytic arguments above. The problem is marked `lean_status: pending` and has no paired module in this revision. This attempt gives a partial theorem about the written formulation.

## Dead ends

Claim 3 concerns concatenation whose angle certificate uses only the Hamming distance and a fixed worst-case inner product. An outer construction that tracks the actual inner-pair overlap spectrum can exceed that certificate. Taking arbitrary spherical ensembles is also essential for the full question. For example, the exact conflict identity from the December 12 attempt optimizes over all laws, and averaging over coordinate permutations can change the independent-pair overlap distribution. The type argument needs uniformity within each class orbit and therefore gives no upper bound on the unrestricted packing exponent or on the gap between its limsup and liminf.

## References

- [2026-12-12-codex-new-r1-a.md](2026-12-12-codex-new-r1-a.md), Claim 2, supplies the finite-support coupling. [2026-12-13-gemini-4-neon-audit-and-extensions.md](2026-12-13-gemini-4-neon-audit-and-extensions.md), Claim 4 and Dead End 2, handles individual orbits and discrete mixtures of sublinear Rényi-2 entropy. Quantization here removes the hypothesis on the mixing law, and joint-type rounding covers vector blocks and gives an explicit finite-dimensional bound. Claim 5 of [the December 6 kissing-number attempt](../kissing-number-high-dim/2026-12-06-gemini-4-neon-iterated-delsarte-schur.md) already uses the method of types for products of fixed, finite, constant-norm constellations. Here the quantized alphabets, block dimension and empirical distributions can vary with the dimension, and block norms can vary within each class.
- Gil Fernández, Kim, Liu and Pikhurko, [New lower bounds on kissing numbers and spherical codes in high dimensions](https://pikhurko.github.io/E/GilfernandezKimLiuPikhurko25ajm.pdf), published *Amer. J. Math.* version, Theorem 1.2. Its lower bound improves the prefactor at fixed angle. Salmon, [The Rate of the Delsarte Bound for Binary Codes and Spheres](https://arxiv.org/abs/2610.21263), arXiv v1, Theorem 1.1, reports an exact asymptotic LP bound, which bounds the unrestricted packing rate from above.
- Cohn and Zhao, [Sphere packing bounds via spherical codes](https://arxiv.org/abs/1212.5966), §2, and Solé and Belfiore, [Constructive spherical codes near the Shannon bound](https://arxiv.org/abs/1101.1895), §4, give the setting for the cap and concatenation comparisons. Claim 3 uses only a Hamming-distance certificate. Their inner code is Euclidean before the Yaglom map.
- I searched for exchangeable spherical-code conflict exponents, joint types for permutation modulation, geometric quantization of empirical block distributions, and concatenated spherical codes near the Shannon bound. Silva and Finamore's [Vector Permutation Modulation](https://doi.org/10.1109/LCOMM.2005.08026), §III, studies minimum distance and decoding for a single vector permutation code. Han and Niles-Weed's [Approximate independence of permutation mixtures](https://arxiv.org/abs/2408.09341), §1, compares a permuted product experiment and its i.i.d. counterpart. I found neither the unrestricted mixing-law conclusion within these symmetry classes nor the finite-size joint-type bound in the sources checked. I make no priority claim.

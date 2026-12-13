---
problem: perfect-hashing-four-capacity
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain $R_4<0.2879$ for unrestricted perfect four-hash codes. This improves
the $0.292365$ upper bound claimed on December 3. Exact capacity remains open.

## Approach

I tried to match the construction rate via the fixed-pair Hansel inequality.
The December 3 weighted embedding retains the exact contribution of each
symbol pair but then bounds arbitrary spherical codes. I keep the four-point
Gram matrices and multiply them entrywise over subsets of coordinates.
A local matrix inequality gives a version of the first linear programming
bound with a quadratic penalty for deviations from uniformity.

## Claims

1. **[proved]** The centered four-symbol matrices below satisfy
   $K\circ K\succeq bK+(3-cV)J$ for each listed pair $(b,c)$.
2. **[proved]** The unrestricted fourHashRate satisfies $R_4<2879/10000$ bits per use.

## Details

**Local inequality for Claim 1.** Write $J$ for the all-ones matrix, $\circ$
for entrywise product and $\succeq$ for positive semidefinite order.
For a symbol distribution $p$ with $\min p_a\ge0.18$ put
$$
 e=p-\mathbf1/4,\quad V=\|e\|^2,\quad P=I-J/4,\quad
 K=4P\operatorname{diag}(\mathbf1-4e)P .
$$
Then $V\le0.0588$ by convexity at the permutations of $(.46,.18,.18,.18)$.
The matrix $K$ is positive semidefinite of rank three. The first two columns
give the constants for Claim 1 over this **whole** simplex. The last column
selects a row according to the **mean** of $V$ in Claim 2.

| $b$ | $c$ | Mean interval |
|---|---|---|
| 1.14 | 69.54 | $[0,.004]$ |
| 1.1 | 66.25 | $[.004,.007]$ |
| 1 | 59.2 | $[.007,.02]$ |
| 0 | 28 | $[.02,.0588]$ |

Let $D=P\operatorname{diag}(\mathbf1-4e)P$ on $\mathbf1^\perp$,
$L=4(2-b)$, $m=4\sqrt{V/3}\le .56$. The eigenvalues of $D$ lie in
$[1-m,1+m]$. Indeed $P\operatorname{diag}(e)P$ has trace zero and
squared Frobenius norm $V/2$ by expansion. The square of any one of
its three eigenvalues on this space is at most two thirds of that sum
of squares, by Cauchy on the other two.

It suffices by homogeneity and continuity to test vectors $z=\mathbf1/4+u$,
$u\perp\mathbf1$. Using $K_{aa}=3-8e_a$ and
$K_{ad}=-1+4(e_a+e_d)$ for $a\ne d$, expansion gives
$$
 z^T(K\circ K-bK)z
 =3+8V+L u^TDu+32(e^Tu)^2-2u^T(12I+4D)e .
$$
Set $s=1-m$ and $h=32V(12+4s)/(Ls+32V)$. We have $0\le h\le8$
since $32V(4/s+4)\le8L$. Split $12I+4D=hI+((12-h)I+4D)$.
Completing squares against $32(e^Tu)^2$ and $Lu^TDu$ in an eigenbasis
of $D$ bounds the loss from $3+8V$ by
$$
 \frac{h^2}{32}+\frac VL\max_{s\le d\le1+m}\frac{(12-h+4d)^2}{d}
 =\frac{V(16-4m)^2}{L(1-m)+6m^2}.
$$
Indeed the scalar function is convex and its value at $s$ dominates
the other endpoint since $(12-h)^2\ge16(1-m^2)$. Substitute $h$ and
$32V=6m^2$ for the equality. The last expression is at most $(8+c)V$
by the quadratic discriminant check below. This includes $V=0$.

**From separation to a matrix bound for Claim 2.** Suppose $R_4\ge r=.2879$.
The frozen infimum of eventual upper bounds then supplies codes of
unbounded lengths and rates at least $r-o(1)$. Whenever some symbol
has frequency below $.18$, remove all words using it there and puncture
that coordinate. At most $\log_2(50/41)<r$ bits are lost. With more than
three survivors the puncturing is injective and preserves separation
because the deleted coordinate can no longer separate four. Even after
charging this cost for every original coordinate, exponentially many
words remain, so the final lengths still tend to infinity and the rates
remain at least $r-o(1)$.

Denote the remaining length and size by $n,M$. For any distinct $x,y$,
$$
 \sum_{i:x_i\ne y_i}(1-p_{i,x_i}-p_{i,y_i})
 \ge \frac{M-2}{M}\log_2(M-2).
$$
Indeed at each differing position independently forbid a uniformly
random one of the two unused symbols. At most one other word survives,
by separation. Each candidate $z$ survives with probability
$2^{-\#\{i:x_i,y_i,z_i\text{ distinct}\}}$. Sum and use Jensen.

Pull each $K_i$ back to words via coordinate $i$ and let $T=\sum_i K_i$,
$v=n^{-1}\sum_i V_i$. The mean of $T_{xx}$ is $n(3-8v)$ and
$T_{xx}+T_{yy}-2T_{xy}$ is 16 times the Hansel sum. Keep the words
with $T_{xx}\le n(3-8v)+\sqrt n$, retaining at least a
$1/(3\sqrt n+1)$ fraction by Markov. Freeze the original matrices.
On these words
$$
 T_{xy}/n\le 3-8v-8r+o(1)\qquad(x\ne y).
$$

**Products and rank.** Use the row for $v$. Let $E_j$ sum the entrywise
products $K_S=\mathop{\circ}_{i\in S}K_i$ over $|S|=j$, with
$K_\varnothing=J$. Each product is positive semidefinite of rank at most
$3^j$ by tensoring Gram vectors. Claim 1 and the Schur product theorem give
$$
 T\circ E_j\succeq (j+1)E_{j+1}+bj E_j+
 [3(n-j+1)-cnv]E_{j-1}\qquad(1\le j<n).
$$
Indeed a fresh index gives each enlarged subset $j+1$ times. A repeated
index contributes at least $bK_S+(3-cV_i)K_{S\setminus\{i\}}$.
For a fixed $(j-1)$-set sum the latter coefficients over its complement,
using $\sum_i V_i=nv$. Individual coefficients may be negative.

Put $x_0=.03714$, $k=\lfloor nx_0\rfloor$, $w=\lfloor\sqrt n\rfloor$,
$A=3(1-x_0)-cv$. The checks below ensure $A$ is uniformly positive and
$$
 \lambda=bx_0+2\sqrt{x_0 A}>3-8v-8r
$$
with uniform slack. Take $q=\sqrt{x_0/A}$ and
$F=\sum_{t=1}^{w-1}q^t t(w-t) E_{k-w+t}$. Then
$T\circ F\succeq n(\lambda-o(1))F$. In fact at level $j=k-w+t$,
writing $f_t=t(w-t)$, the coefficient lower bound divided by $nq^t$ is
$$
 \frac{j}{nq}f_{t-1}+b\frac jn f_t+
 q[3(1-j/n)-cv] f_{t+1}.
$$
Both neighbor multipliers are $\sqrt{x_0 A}+o(1)$ uniformly,
$f_{t-1}+f_{t+1}=2f_t-2$ and $f_t\ge w-1$. The two outside levels
have nonnegative coefficients for large $n$ since $A$ stays positive.

Normalize $F$ by diagonal congruence to unit diagonal, obtaining $G$.
All diagonal entries of $F$ are positive and the inequality persists
since congruence by a diagonal matrix commutes with multiplication by
$T$ entrywise. Take the trace inner product with $G\succeq0$. This gives
$$
 0\le\sum_{x,y}(T_{xy}/n-\lambda+o(1))G_{xy}^2 .
$$
Off-diagonal coefficients are uniformly negative and diagonal coefficients
bounded. Thus for $N$ retained words, $\operatorname{tr}(G^2)=O(N)$.
Cauchy on the eigenvalues gives
$$
 \Omega(N)\le\operatorname{rank}G\le\sum_{j\le k}\binom nj3^j
 \le 2^{n[H_2(x_0)+x_0\log_2 3]} .
$$
The last inequality follows by expanding $(1+3t)^n$ at
$t=x_0/(3(1-x_0))$ and dividing by $t^{nx_0}$, with $H_2$ binary
entropy in bits. The exponent per coordinate is strictly below $r$,
contradicting $N\ge2^{n(r-o(1))}$.

## Verification

I ran these exact Python checks. The first two exponentiate the puncturing
and entropy inequalities. The discriminant tests nonnegativity of
$(c+8)[L(1-m)+6m^2]-(16-4m)^2$. The final difference is concave in $v$,
so strict positivity at both endpoints suffices for each closed interval.

```python
from fractions import Fraction as Q

n, k, r = 50000, 1857, Q('0.2879')
x = Q(k,n)
assert (50**10000 < 41**10000 * 2**2879)
assert n**n * 3**k < k**k * (n-k)**(n-k) * 2**14395
assert 32*Q('.0588')*(4/Q('.44')+4) < 8*Q('3.44')
for row in ['1.14 69.54 0 .004', '1.1 66.25 .004 .007',
            '1 59.2 .007 .02', '0 28 .02 .0588']:
    b,c,l,h = map(Q,row.split())
    L = 4*(2-b)
    A,B,C = 6*(c+8)-16, 128-L*(c+8), L*(c+8)-256
    assert A > 0 and B*B <= 4*A*C
    for v in (l,h):
        assert 4*x*(3*(1-x)-c*v) > (3-8*v-8*r-b*x)**2
```

I rechecked the factor 16 on unequal symbols, the lower boundary of the
degree sum and the diagonal normalization. Sol High (gpt-6.2-sol) also
replayed the exact Python assertions above and formalized Claim 1 in
[`LocalMatrix.lean`](../../lean/InfoTheory/Solutions/PerfectHashingFourCapacitySupport/LocalMatrix.lean).
`localKernel_eq_projection` identifies the entry formula with
$4P\operatorname{diag}(\mathbf1-4e)P$. `localKernel_hadamard_posSemidef`
proves the local inequality for all four parameter pairs on the full
simplex with $\min_a p_a\ge0.18$. The proof uses a fourth-moment identity
on zero-sum vectors and completes squares in the two positive forms at the
ends of the spectral interval.

Both commands passed from `lean/`. The module's axiom check allows only
`propext`, `Classical.choice`, and `Quot.sound` for the two declarations.

```sh
lake build +InfoTheory.Solutions.PerfectHashingFourCapacitySupport.LocalMatrix
lake env leanchecker InfoTheory.Solutions.PerfectHashingFourCapacitySupport.LocalMatrix
```

The existing solution proves the frozen threshold $6/19$ and includes the
fixed-pair Hansel bound as `hansel_fourHash`. The complete $R_4<0.2879$
claim remains unverified in Lean. Its codeword-level formalization still
requires the puncturing reduction, the Schur-product recurrence with uniform
error control across the growing degree window, and the trace and rank bound
that yields a strict eventual rate bound.

## Dead ends

Replacing the weighted distance by Hamming distance would require controlling
the bias on the closest pair. At $p=(1/4+t,1/4+t,1/4-t,1/4-t)$ a mismatch
of the rare symbols contributes $1/2+2t$, a linear excess while $V=4t^2$.
The matrix argument avoids this loss but still cannot match the December 8
construction near $0.051111$. Even at uniform marginals, using the exact
identity $K\circ K=3J+2K$ in this rank argument would require
$2x+2\sqrt{3x(1-x)}\ge3-8R$ with $H_2(x)+x\log_2 3\le R$ for
$0\le x\le3/4$. At $R=.052$ the second forces $x<.052$, incompatible
with the first.

## References

I searched for “4/3 channel” capacity, 2026 perfect 4-hashing upper bounds,
“perfect hashing” with “Schur product” and MRRW, and nonuniform weighted
Hamming bounds. I found no use of this local matrix inequality for the
four-symbol converse in the sources checked. I make no priority claim.

- [Dalai, Guruswami and Radhakrishnan, accepted journal manuscript](https://iris.unibs.it/bitstream/11379/527862/7/DGR-TIT-accepted.pdf),
  abstract and §IV, especially (16)–(24). They report $0.31477$ overall
  and discuss $0.2845$ under uniformity.
- [Della Fiore, Costa and Dalai](https://arxiv.org/pdf/2012.00620),
  (28)–(30) and Theorem 4 on $b>4$.
- [Chailloux and Debris-Alazard](https://arxiv.org/html/2405.07666v2#S4.Thmtheorem4),
  Theorem 4 on the ordinary Hamming first LP bound, for comparison.
- [Li and Shi](https://arxiv.org/html/2611.08230v1#S7), abstract and
  Table 3 ($0.0495860874$ for four symbols), and
  [Yuan and Zhu](https://arxiv.org/abs/2611.11262v2), abstract on trifference
  and three-hashing.

All earlier attempts read, including the December 3 weighted-distance
argument extended here, were

- `2026-12-01-claude-audit.md`
- `2026-12-01-claude-opus-5-5-additive-inner-codes.md`
- `2026-12-01-gemini-4-neon-bounds-and-constructions.md`
- `2026-12-02-codex-open-codes.md`
- `2026-12-03-codex-attack-perfect-hashing.md`
- `2026-12-03-codex-scheduled.md`
- `2026-12-04-codex-scheduled.md`
- `2026-12-05-codex-scheduled.md`
- `2026-12-05-sol-lit-audit.md`
- `2026-12-07-codex-scheduled.md`
- `2026-12-08-codex-scheduled.md`

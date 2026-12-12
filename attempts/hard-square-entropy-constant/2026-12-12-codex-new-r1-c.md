---
problem: hard-square-entropy-constant
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For the hard square at unit activity, I prove exponential convergence on tori and cylinders, including the vanishing periodic surface coefficient conjectured by Liang. On even square tori the normalized counts strictly decrease to $\kappa_2$ and their algebraic degrees must grow at least linearly if $\kappa_2$ is algebraic. I also give an unconditional sparsity bound for small degrees, leaving the algebraicity decision open.

## Approach

Write $i(G)$ for the number of independent sets and use natural logarithms. Let
$$
a_n=i(C_n\square C_n),\qquad
\gamma_n=a_n^{1/n^2},\qquad r_n=[\mathbb Q(\gamma_n):\mathbb Q],
\qquad \kappa=\kappa_2.
$$
Here $\square$ denotes Cartesian product, $P_m$ is a path on $m$ vertices, $C_n$ is a cycle for $n\ge3$, and $C_2=K_2$. Write
$f_C(m,n)=(mn)^{-1}\log i(P_m\square C_n)$.

I tried to force transcendence from the rate at which integer counts approximate $\kappa^{n^2}$, following Svoray. A spectral lower bound rules out that mechanism on even sides. Instead, if $a_n$ is a sufficiently high perfect power, its normalized root has small degree and an exponential error in **side length** can already contradict algebraicity. The same error estimate controls a separate surface limit.

## Claims

1. **[proved]** Put $q=5/6$, $E_n=8q^{n-3}$. For every $n\ge3$,
   $|\log\gamma_n-\log\kappa|\le E_n$ and
   $|f_C(m,n)-f_C(m,\infty)|\le E_n$ uniformly in $m\ge1$, where the latter limit exists. In particular Liang's periodic surface coefficient in (42a) vanishes.
2. **[proved]** Along even $n\ge2$, $\gamma_n$ strictly decreases, and
   $a_n\ge\kappa^{n^2}(1+5^{-n})$. Thus no even index belongs to Svoray's exceptional set, and
   $-n^{-2}\log|a_n-\kappa^{n^2}|\to-\log\kappa$ along even indices.
3. **[proved]** If $\kappa$ is algebraic then $r_n=\Omega(n)$ whenever $\gamma_n\ne\kappa$. In particular, $\liminf_{n\to\infty,\ 2\mid n}r_n/n=0$ suffices for transcendence. Equivalently it suffices that the largest integer $k\mid n^2$ for which $a_n$ is a perfect $k$th power have unbounded ratio $k/n$ on even indices.
4. **[proved]** Unconditionally, for every $0<c<\log(6/5)/\log 2$ there exists $N_c$ such that distinct even $m,n\ge N_c$ satisfy
   $\operatorname{lcm}(r_m,r_n)>c\min(m,n)$. In particular, for $1\le H\le cN$ and $N\ge N_c$, at most $\lfloor H\rfloor$ even indices in the entire tail $n\ge N$ have $r_n\le H$, and at most one has $r_n\le\sqrt{cN}$.

## Details

### 1. Comparing different periods

For $0<t\le1$ give an independent set $I$ weight $t^{|I|}$, with sum $Z_G(t)$. Let $R(G,v)$ denote the odds of occupancy at $v$. Order the neighbors $u_1,\ldots,u_j$ of $v$ by fixed coordinate directions. With $G_i=G-\{v,u_1,\ldots,u_{i-1}\}$,
$$
R(G,v)=t\prod_{i=1}^j(1+R(G_i,u_i))^{-1}.
$$
Indeed after deleting $v$ the product is the probability that all its neighbors are empty, by conditioning successively. All odds are in $[0,t]$. In the resulting recursion tree nonroot nodes have at most three children since their parent vertex was deleted.

Use the Li–Lu–Yin change of variables $y=\operatorname{arsinh}\sqrt R$ up to a constant factor. The absolute derivative of the parent message in child coordinate $y_i$ is
$$
\sqrt{\frac R{1+R}}\sqrt{\frac{R_i}{1+R_i}} .
$$
This follows by differentiating $R=t\prod_i\cosh^{-2} y_i$. At nonroot nodes pad with zero children to three inputs, and let $x$ be the geometric mean of $(1+R_i)^{-1}$. Then $R\le x^3$, and Cauchy–Schwarz followed by arithmetic-geometric mean bounds the squared sum of the absolute derivatives by
$$
9\frac{x^3(1-x)}{1+x^3}\le\frac{25}{36}.
$$
For the last inequality maximize $x^3(9-9x-25/36)$ on $[0,1]$. Its maximum is $3(299/432)^4<25/36$. Thus the message map contracts maximum input error by $q$. At the root the crude Lipschitz constant $4$ suffices.

Compare two tori with both periods at least $n$, or two cylinders with the same height $m$, corresponding root row and circumferences at least $n$. In each case the recursion trees agree through depth $n-2$, counting the root as depth zero. To see this, lift the directions of a branch to the integer grid, retaining the path boundaries for a cylinder. At depth $j$ a candidate child at step $j+1$ is tested against each deleted ancestor at step $i\le j$ and each previously deleted neighbor of that ancestor. The latter neighbors are specified by earlier branch decisions. The coordinate differences in these tests have $\ell^1$ norm at most $j+2-i$. For $j\le n-3$ this is less than every periodic length, so equality modulo the periods is ordinary equality. Path boundary tests also agree. Induction therefore gives identical ordered children through the stated depth. This argument compares one branch at a time, so it need not embed a whole ball of radius $n-2$ in the quotient.

At depth $n-2$ the message discrepancy is at most $\sqrt t$. Applying the derivative bounds back to the root and using $p=R/(1+R)=\tanh^2 y$ with $|dp/dy|\le2\sqrt t$ shows that the two root occupation probabilities differ by at most $tE_n$. Branches ending sooner contribute no error. Now
$$
\frac{\log Z_G(1)}{|V(G)|}
=\int_0^1 \frac{\overline p_G(t)}{t}\,dt ,
$$
where the bar averages over vertices. This follows by logarithmic differentiation and $Z_G(0)=1$. The root estimate applies to the averages by transitivity on a torus and by taking corresponding row averages on cylinders. Integrating gives the Cauchy bound $E_n$ for normalized log counts. The limiting torus value is $\log\kappa$ since emptying the final row and column of a free square makes it periodic with at most $2^{2n}$ preimages.

For any fixed positive integer $h$, the quotient in Liang (42a) consequently satisfies
$$
\left|\frac{f_C(m,n+h)-f_C(m,n)}
{(1/m+1/(n+h))-(1/m+1/n)}\right|
\le\frac{n(n+h)}h E_n\longrightarrow0.
$$
The numerator in (42b) divided by $1/m+1/n$ is likewise bounded in absolute value by $nE_n$. Neither conclusion requires an aspect-ratio restriction.

### 2. A uniform spectral obstruction

For fixed $m\ge2$ form the symmetric matrix $T$ indexed by independent subsets of $C_m$, with entries $T_{AB}=\mathbf1_{A\cap B=\varnothing}$. Then $i(C_m\square C_k)=\operatorname{tr}(T^k)$ for $k\ge2$, by reading successive columns. For even $k$ its $k$th root is the $\ell^k$ norm of the eigenvalues. This strictly decreases with increasing even $k$ since the minor on the empty set and a singleton has determinant $-1$. Interchanging coordinates gives strict decrease of the normalized counts along even squares.

Let $\rho$ be the Perron root and $u$ its positive Euclidean unit eigenvector, which exist since $T^2$ is strictly positive. The preceding monotonicity, increasing $k$ first and then comparing with larger even squares, gives $\rho^{1/m}\ge\kappa$ for even $m$. More explicitly, for even $k\ge m$ the normalized $m\times k$ count is at least $\gamma_k$, and its limit as $k\to\infty$ is $\rho^{1/m}$.

At a fixed site in a column put $p=\sum_{A\ni\mathrm{site}} u_A^2$. This is the limiting site occupancy on $C_m\square C_k$ since the column law is $(T^k)_{AA}/\operatorname{tr}(T^k)$ and $T$ is primitive. On any such torus the common site probability $p_k$ satisfies $2p_k=\Pr(\text{all neighbors empty})\ge1-4p_k$ by uniform conditional sampling and the union bound. Hence $p\ge1/6$, and $p<1$ by positivity of $u$.

Write $v_A=u_A\mathbf1_{A\ni\mathrm{site}}$. Then $v^TTv=0$ by disjointness. The vector $w=v-pu$ is orthogonal to $u$ and satisfies
$$
\frac{w^TTw}{\rho\|w\|^2}=-\frac{p}{1-p}\le-1/5.
$$
Thus some eigenvalue is at most $-\rho/5$. Setting $k=m=n$ even, the trace includes both $\rho^n$ and at least $(\rho/5)^n$, proving the gap. Taking logarithms of
$\kappa^{n^2}5^{-n}\le a_n-\kappa^{n^2}<a_n$
and using Claim 1 gives the limit.

### 3. Conditional degree growth

Every conjugate of $\gamma_n$ has modulus $\gamma_n$ since $\gamma_n^{n^2}=a_n$. It is an algebraic integer, so the absolute norm $b_n=\gamma_n^{r_n}$ is an integer. The smallest positive exponent giving a rational power is exactly $r_n$, since any smaller exponent would give a polynomial of lower degree. By division with remainder $r_n\mid n^2$. Consequently the largest $k$ in Claim 3 is $n^2/r_n$.

Suppose $\kappa$ has primitive integer minimal polynomial $P$ of degree $D$. Put $B=\max_{|z|\le2}|P(z)|$ and $L=\max_{x\in[1,2]}|P'(x)|$. If $\gamma_n\ne\kappa$, the minimal polynomial $X^{r_n}-b_n$ of $\gamma_n$ cannot equal the monic minimal polynomial of $\kappa$ since it has only one positive root. Hence $P(\gamma_n)\ne0$. The absolute norm of this nonzero algebraic integer yields
$$
1\le |P(\gamma_n)|B^{r_n-1}
\le 2LE_n B^{r_n-1}.
$$
The second inequality uses the mean value theorem for $P$ and for the exponential on $[0,\log 2]$. Since $B>1$ (its boundary maximum dominates the leading coefficient times $2^D$), this gives
$r_n\ge n\log(6/5)/\log B-O_P(1)$.
Claim 2 removes the noncoincidence hypothesis on even indices.

### 4. Unconditional separation

For distinct even $m,n$ let $s=\min(m,n)$ and $\ell=\operatorname{lcm}(r_m,r_n)$. The integers $\gamma_m^\ell,\gamma_n^\ell$ are distinct by Claim 2. By Claim 1, or directly by the pairwise comparison in its proof,
$$
1\le|\gamma_m^\ell-\gamma_n^\ell|
\le \ell\,2^\ell E_s.
$$
If $\ell\le cs$ the right side is at most $8csq^{-3}(2^c q)^s$, which tends to zero. This proves the separation with $N_c$ chosen so that this last bound stays below one. Degrees at most $H\le cN$ cannot repeat in the tail. Two degrees at most $\sqrt{cN}$ would have product at most $cN$, also impossible. In particular for any $g(n)\to\infty$ the even indices with $r_n\le n/g(n)$ have relative density zero among even numbers. Indeed, within $[N,2N]$ take $H=2N/\inf_{n\ge N}g(n)=o(N)$, discarding the case $H<1$ as empty, and sum over dyadic intervals.

## Verification

This is a mathematical argument with no numerical fit. The following optional Python 3 check verifies the single rational comparison used in the derivative bound.

```python
from fractions import Fraction as Q
x = Q(299, 432)
assert 12*x == 9 - Q(25, 36)
assert x**3*(9 - 9*x - Q(25, 36)) == 3*x**4 < Q(25, 36)
```

There was no earlier attempt directory. The problem lists Lean status as pending, and I found no paired frozen statement. No formal resolution or independent review is claimed.

## Dead ends

The integer-gap route would benefit from $a_n$ being extraordinarily close to $\kappa^{n^2}$ in absolute terms. Claim 2 shows that the absolute error grows exponentially in area on even squares. In odd powers the trace has signed contributions, so the same proof gives no exclusion of odd exceptional indices. The perfect-power route needs a sparse sequence of even indices with $r_n=o(n)$ along that sequence. Claim 4 limits its possible frequency and does not establish its existence.

## References

- No earlier attempts. I searched for hard-square algebraicity, torus parity and odd trace inequalities, exponential convergence on periodic strips, and Liang's periodic surface conjecture. I did not locate the combined degree and separation bounds or a proof explicitly addressing Liang (42a) in those searches. The recursion and transfer methods are established techniques. I make no priority claim for them.
- Y. Svoray, [The Algebraicity Problem for Hard-Core Entropy Constants on the Discrete Hypertori](https://arxiv.org/pdf/2608.28332v2), Theorem 4.15 and §5. The explicit logarithmic degree lower bound obtained there from a general finite-size estimate becomes linear here in dimension two. Claim 2 excludes all even indices, while the prime-power restrictions there concern powers of individual primes. Claim 4 requires no algebraicity assumption.
- K. Liang, [Independent Set Enumeration and Estimation of Related Constants of Grid Graphs and Their Variants](https://arxiv.org/pdf/2507.04007v2), §4, equations (42a–b), and conclusion. Claim 1 treats the square-grid periodic coefficient. I do not rely on the fitted decimal intervals.
- R. Pavlov, [Approximating the Hard Square Entropy Constant with Probabilistic Methods](https://arxiv.org/abs/1011.1983), on exponential convergence of successive differences of free strip entropies.
- L. Li, P. Lu and Y. Yin, [Correlation Decay up to Uniqueness in Spin Systems](https://arxiv.org/abs/1111.7064), for the correlation-decay method. The estimate needed here is derived in full above.
- N. J. Calkin and H. S. Wilf, [The Number of Independent Sets in a Grid Graph](https://www.math.clemson.edu/~calkin/Papers/calkin_wilf_grid.pdf), for the disjointness transfer matrix.

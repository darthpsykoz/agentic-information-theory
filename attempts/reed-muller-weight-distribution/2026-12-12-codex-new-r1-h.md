---
problem: reed-muller-weight-distribution
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

The proposed constant-rate limit fails at every sufficiently small positive relative weight, already by the construction of Kaufman–Lovett–Porat [K]. I obtain the exact limiting exponent by matching Samorodnitsky's upper bound [S]. It also gives the maximum list exponent and the individual weight exponent on the admissible lattice.

## Approach

MacWilliams positivity forces exponentially many words near each point of the strictly concave part of the upper bound. Independent polynomials on parallel subcubes then interpolate to zero. To prescribe the weight exactly, reserve a small fraction of the cube for corrections of successive 2-adic valuations.

## Claims

Write $N=2^m$, $r=r_m$, $C=\mathrm{RM}(r,m)$, $R_m=k(r,m)/N\to R\in(0,1)$. All logs are binary. Set
$$
a=1-2^{R-1},\qquad b=-\log(2^{1-R}-1),\qquad
F(x)=\begin{cases}
bx & 0\le x\le a,\\
h(x)+R-1 & a\le x\le 1/2.
\end{cases}
$$

1. **[proved]** For every $0<x\le1/2$, both $A_{\le\lfloor xN\rfloor}$ and the maximum number of words of $C$ in any Hamming ball of radius $\lfloor xN\rfloor$ are $2^{N(F(x)+o(1))}$. The proposed exponent is strictly too small precisely on $(0,a)$.
2. **[proved]** If $w_m/N\to x\in(0,1)$ and $D_m=2^{\lceil m/r\rceil-1}$ divides $w_m$ eventually, then $A_{w_m}=2^{N(F(\min(x,1-x))+o(1))}$. For large $m$, weights outside this lattice have count zero.

## Details

**1. Direct disproof.** The binomial dimension formula gives $r/m\to1/2$ by the law of large numbers. For fixed nonnegative integers $t,u$, $\mathrm{RM}(r-u,m-t)$ still has limiting rate $R$. Coupling the binomial sums by adding $t$ bits changes the relevant probability by at most $(t+u+1)$ times the largest atom of $\mathrm{Bin}(m-t,1/2)$, hence by $o(1)$.
Choose a fixed positive integer $k$ with $h(2^{-k})<1-R$. The words
$$
x_1\cdots x_{k-1}\big(x_k+q(x_{k+1},\ldots,x_m)\big),
\qquad q\in\mathrm{RM}(r-k+1,m-k),
$$
are distinct and have weight $2^{-k}N$ by toggling $x_k$ [K, Lemma 15]. Their normalized log count tends to $2^{-k}R>0$ where the prediction is zero.

**Upper bound and central weights.** Extend $F$ symmetrically to $[0,1]$. Since $h'(a)=b$ and $h(a)-ab=-\log(1-a)=1-R$, this is concave and strictly increasing up to $1/2$. Strict concavity of $h$ gives the asserted strict discrepancy below $a$.
By [S, Proposition 1.4], uniformly in $j$,
$$
A_j\le 2^{N(F(j/N)+o(1))}.
$$
Indeed invertible affine substitutions preserve degree and act doubly transitively. Use the first bound there up to relative weight $1-2^{R_m-1}$, then the binomial bound and $\binom Nj\le 2^{Nh(j/N)}$, reflecting above half. The pieces join continuously, so replacing $R_m$ by $R$ costs $o(1)$ uniformly in the exponent.

For $0<z\le1$ and any center $y$, character orthogonality gives
$$
Z_y(z)=\sum_{c\in C}z^{|c+y|}
=2^{k(r,m)-N}(1+z)^N
\sum_{v\in C^\perp}(-1)^{v\cdot y}
\left(\frac{1-z}{1+z}\right)^{|v|}.
$$
Thus $Z_y\le Z_0$ and $Z_0\ge 2^{k(r,m)-N}(1+z)^N$. For $0<x\le1/2$ take $z=2^{-F'(x)}$. The tangent inequality gives
$$
|C\cap B(y,\lfloor xN\rfloor)|\le z^{-xN}Z_0(z)
\le (N+1)2^{N(F(x)+o(1))}.
$$

For $a<p<1/2$ put $z=p/(1-p)$. The continuous function $F(t)+t\log z$ has **unique** maximum at $p$, of value $R-1+\log(1+z)$. A largest term $A_jz^j$ in $Z_0$ is at least $2^{k(r,m)-N}(1+z)^N/(N+1)$. The uniform upper bound and strict gap outside every neighborhood of $p$ force $j/N\to p$, hence $N^{-1}\log A_j\to F(p)$. Taking $p\uparrow x$ gives the cumulative lower bound for $a<x\le1/2$, including the floor.

**Interpolation.** Fix $0<x\le a$, $a<p<1/2$ and a dyadic $\lambda=L/2^t\le x/p$. On $L$ distinct prefixes of length $t$ place independent words of $\mathrm{RM}(r-t,m-t)$ of relative weight at most $p$, using zero elsewhere. Multiplication by the corresponding degree-$t$ prefix indicators and addition gives an injection into $C$ of relative weight at most $x$. For fixed $t$ the central result gives liminf at least $\lambda F(p)$. Let $\lambda\uparrow x/p$, then $p\downarrow a$, obtaining $xF(a)/a=bx$. The zero center supplies the list lower bound.

**2. Exact weights.** Eventually $D_m$ is two if $2r\ge m$ and four otherwise. In the integer expansion of an XOR of monomials, each product of $\ell$ distinct terms has coefficient $(-2)^{\ell-1}$ and weight divisible by $2^{\max(0,m-\ell r)}$. This proves necessity. Complementation lets us replace $w_m$ by $\min(w_m,N-w_m)$ and assume $x\le1/2$. The upper bound follows from [S].

Fix $\epsilon=2^{-s}<\min(x,1/16)$. Partition into blocks by the first $2s$ bits. Reserve the union of the two cylinders where the first or the second group of $s$ bits is all ones. Outside that union reserve another $\epsilon N$ points for small corrections and $8\epsilon N$ for multiples of $2^{m-r}$, all in whole blocks. The remaining fraction is $B=1-11\epsilon+\epsilon^2$.

In every remaining block independently place a word of $\mathrm{RM}(r-2s,m-2s)$ of relative weight in $(x-\epsilon,x]$. By Claim 1 and strict increase, subtracting the two cumulative counts gives $2^{BN(F(x)+o(1))}$ choices overall. The deficit to $w_m$, divided by $N$, lies between $(1-B)x+o(1)$ and $(1-B)x+B\epsilon+o(1)$. Thus it is bounded away from zero and below $8\epsilon$ for large $m$. The absolute deficit is divisible by $D_m$.

Put $d=m-r$. Use the following disjoint supports for independent corrections.

- If $2r\ge m$, split all variables into two nearly equal sets, each containing its respective group of $s$ prefix bits. The XOR of the two products over these sets has degree at most $r$ and is supported in the reserved cylinders. Its weight is $2^{\lfloor m/2\rfloor}+2^{\lceil m/2\rceil}-2$, congruent to two modulo four.
- For each $2\le j<d$ take a separate subblock in the small correction region by fixing $L=2s+\lceil\log m\rceil$ initial bits in total. There are enough even within one block. Leave $j-2$ free variables unused and partition the other $m-L-j+2$ free variables into three nearly equal groups. Inside this subblock use the XOR of the three group products, extended by zero via its prefix indicator. Since $d/m\to1/2$, all group sizes $u_i$ lie between $m/7$ and $m/3+1$ eventually, so $L+\max_i u_i\le r$. The weight is
$$
2^{j-2}\left(\sum_{i=1}^3 2^{\sum_{k\ne i}u_k}-2\sum_{i=1}^3 2^{u_i}+4\right).
$$
The parenthesis is $4\bmod 8$ for large $m$. Each such weight is at most $3N2^{-m/7}$, so all corrections together weigh $o(N)$.

Starting at $j=\log D_m$, subtract the correction of valuation $j$ precisely when the current deficit has bit $j$ set, through $d-1$. The remaining deficit is positive, divisible by $2^d$, and below $8\epsilon N$. Fill it with disjoint degree-$r$ prefix indicators in the last reserve, since each length-$2s$ prefix block partitions into length-$r$ prefix blocks of size $2^d$. Adding the chosen words preserves the original choices on the main blocks. Letting $s\to\infty$ after the liminf proves Claim 2.

## Verification

First attempt. The problem has `lean_status: pending` and no paired frozen statement. This is a mathematical solution claim only. I checked the moving rate, the junction $x=a$, half weight, and the change of divisibility at $2r=m$. The fixed-degree and finite enumerator questions remain outside the result. No numerical evidence or independent review is claimed.

## Dead ends

At $p=a$ the tilted exponent is constant on $[0,a]$, so positivity alone cannot locate any particular low weight. Also, restricting to prefix blocks can force divisibility by four even when the full code permits weights congruent to two modulo four. The two cylinders avoid imposing a common prefix on the two products.

## References

- No earlier file in `attempts/reed-muller-weight-distribution/`. Related files checked include `attempts/reed-muller-covering-radius/2026-12-12-codex-new-r1-c.md` (integer product expansion) and `attempts/reed-muller-capacity-general-dmc/2026-12-12-codex-parallel-r1-b.md` (gluing intersecting restrictions).
- [K] Kaufman, Lovett and Porat, [Weight Distribution and List-Decoding Size of Reed–Muller Codes](https://conference.iiis.tsinghua.edu.cn/ICS2010/content/paper/Paper_33.pdf), ICS 2010, Lemma 15 and proof. Only the finite construction is used.
- [S] Samorodnitsky, [An improved bound on $\ell_q$ norms of noisy functions](https://arxiv.org/pdf/2010.02721), Proposition 1.4. Also checked [On some properties of random and pseudorandom codes](https://arxiv.org/pdf/2206.05135), Proposition 1.3 and Corollary 1.5 on noisy norms and undetected errors.
- Searched for constant-rate Reed–Muller weight distribution, tight lower bounds, Samorodnitsky and weight spectra through 2026. Checked the abstracts of [Khoruzhii, Gelß and Pokutta](https://arxiv.org/pdf/2607.02365) on $\mathrm{RM}(3,11)$ and [Lou and Wang](https://arxiv.org/pdf/2610.36687) on $\mathrm{RM}(m-7,m)$. Neither regime has limiting rate in $(0,1)$. The matching lower bounds above go beyond the upper estimate in [S]. I make no priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

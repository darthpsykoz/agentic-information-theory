---
problem: explicit-gilbert-varshamov-binary
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain a randomized low-rate construction with one deterministic binary inner map and a full Garcia–Stichtenoth outer code with random coordinate multipliers. It reduces the outer alphabet in Maeda–Kondo's §6.3 question from exponential to polynomial in the inverse low-rate parameter, retaining their balance, seed-length and decoding orders. I also give a threshold for this exponential-moment argument. Deterministic selection of the multipliers remains open.

## Approach

I tried to choose the multipliers one at a time by conditional expectations. The initial expectation simplifies because a nonzero symbol becomes uniform on nonzero symbols. Expanding over forced zero coordinates then uses the outer **dual** distance for typical sets and the **primal** distance for the tail. The same simplification fails after conditioning on a long prefix, but it eliminates the random outer subspace altogether.

## Claims

Write $h=H_2$, use base-two logs, and put $A=\sqrt{2/\ln 2}$. For small fixed rational $x>0$ set
$$
R=x^2,\qquad \delta=h^{-1}(1-x^2-x^4)\in(0,1/2),\qquad
b=1-2\delta.
$$
Fix constants $c>A$, $p>0$. Take $k$ the least even integer at least $p\log(1/x)$, $Q=2^k$, $m=\lceil k/(cx)\rceil$, $r=k/m$, and $D=p(1-A/c)$.

1. **[proved]** If $D\ge3$ (for example $p=4,c=8$), there are binary linear concatenations of lengths $N=mn\to\infty$ and rates tending to $R$, with outer alphabet $Q=\Theta(x^{-p})$. One deterministic inner map suffices for all $n$. With independent uniform nonzero outer multipliers, every nonzero word has weight in $[\delta N,(1-\delta)N]$ except with probability at most $2^{-x^4N/2}$ for sufficiently large $n$. The seed description uses $rN$ bits and sampling takes $O(xN)$ fair bits in expectation. Construction takes expected polynomial time and decoding takes polynomial time in $N$ for fixed parameters. Every seed allows unique correction of a fraction $1/4-O(\sqrt x)$ of errors.
2. **[proved]** For $p>2$ and $1<D<3$, on the same full outer codes, no injective binary linear inner map makes the averaged lower-tail Chernoff sum over nonzero messages less than one for large $n$, even optimizing the common tilt. This limits the proof method only.

## Details

### Outer count for both claims

Use the one-point codes in [1, §4.2] at outer rate $u=x^2/r$. At tower length $n$ and genus $g$, take $K=\lfloor un\rfloor$ and pole degree $\mu=K+g-1$. Here $g/n\to(\sqrt Q-1)^{-1}=o_x(x)$ in the successive limits $n\to\infty$, $x\downarrow0$, since $p>2$ in both claims. Thus $2g-1\le\mu<n$ eventually. The dimension is $K$, distance at least $n-\mu$ and dual distance at least $K-g+1$. The binary rate $rK/n$ tends to $x^2$.

For a binary linear injection $F:\mathbb F_Q\to\mathbb F_2^m$, take $0<s<1$, $z=(1-s)/(1+s)$ and define
$$
U=(1+s)^{-m},\quad Z=Q^{-1}\sum_a z^{\mathrm{wt}(F(a))},\quad
M=(QZ-1)/(Q-1).
$$
If $G$ is the $k\times m$ matrix of $F$, expanding $z^{y}=(1+s)^{-1}(1+s(-1)^y)$ for each bit gives
$$
Z/U=1+E_s,\qquad E_s=\sum_{0\ne v\in\ker G}s^{\mathrm{wt}(v)}.
$$
In particular $Z\ge U$. For $s=b+O(x^2)$, Taylor expansion of $1-h((1-b)/2)$ gives $b=\sqrt{2\ln 2}\,x+O(x^3)$, so
$$
(QU)^{-1}=2^{-k+m\log(1+s)}=\Theta(x^D).
$$
The rounding changes the exponent by $O(1)$, since $x\log(1/x)=o(1)$.

Let $W_f$ be the binary weight after scaling and encoding outer word $f$. For each nonzero outer symbol the expected factor is $M$, and for zero it is one. Expand the product of $M+(1-M)\mathbf{1}_{f_i=0}$ over coordinates. For a specified set of $j\le K-g$ zeros the number of nonzero words vanishing there is exactly $Q^{K-j}-1$ by dual distance. For larger $j\le\mu$ it is at most $Q^{K+g-j}$ by projecting the shortened code onto $\mu-j+1$ remaining coordinates, injectively by distance. For $j>\mu$ it is zero.

Consequently, with $J\sim\mathrm{Bin}(n,(1-M)/(QZ))$ using $Z=M+(1-M)/Q$,
$$
(1-Q^{-K/2})\Pr(J\le\lfloor K/2\rfloor)
\le \frac{\sum_{f\ne0}\mathbb E z^{W_f}}{Q^K Z^n}
\le 1+Q^g\Pr(J>K-g).
$$
Here $K/2\le K-g$ eventually. The binomial parameter is $O(x^D)$ while $K/n\sim x/c$ in the successive limits. For $D>1$ both omitted tails are at most $2^{-\Omega(nx\log(1/x))}$ by $\Pr(J\ge j)\le(e\mathbb E J/j)^j$. This absorbs $Q^g$ since $g\log Q/n=o_x(x\log(1/x))$ eventually. The ratio therefore tends to one uniformly in $F$ for fixed small $x$.

### Claim 1. Inner selection and balance

Choose rational $s\in[b-x^4,b]$ of $O(\log(1/x))$ bits, obtainable by bisection to this tolerance with slack (the entropy derivative in $b$ is $\Theta(x)$ there). Start with independent uniform columns of $G$. Minimize by conditional expectations the nonnegative potential
$$
E_s+\#\{a\ne0:\mathrm{wt}(F(a))<m(1/2-\sqrt r)\}.
$$
Initially its expectation is at most
$$
\frac{(1+s)^m-1}{Q}+Qe^{-2mr}=O(x^3).
$$
Indeed every nonzero $v$ maps to zero with probability $1/Q$, and every nonzero input has binomial weight, giving the second term by Hoeffding. The latter is $Q^{1-2/\ln 2}$ and $p>3$. For each candidate next column evaluate $E_s$ in expectation via $Z/U-1$ and the count via binomial tails on the unchosen bits for each nonzero input. This takes polynomial time in $Q,m$ with rational arithmetic. Choosing a minimizing column never increases the conditional expectation. The final count is zero, forcing injectivity and inner relative distance at least $1/2-\sqrt r$.

For the upper tail count zeros instead of ones in each binary word. The nonzero-symbol moment for this count is at most $M+(1-z^m)/(Q-1)$, since complementing the bits replaces $s$ by $-s$ in the kernel sum and the zero input contributes $z^m$ instead of one. At zero symbols bound the factor by one. Thus use the same upper count with $M'=\min(1,M+1/(Q-1))$ and $Z'=M'+(1-M')/Q\le Z+1/Q$. Its binomial parameter can only decrease.

For either tail multiply by $z^{-\delta N}$. The normalized log of the sum of the two bounds is at most
$$
rK/n-\log(1+s)-\delta\log z
+\frac{\log(1+E_s+1/(QU))}{m}+o_n(1).
$$
The two tilt terms at $s=b$ sum to $-(x^2+x^4)$, with zero derivative and bounded second derivative nearby. The tilt loss is $O(x^8)$ and the moment penalty is $O(x^3/m)=o(x^4)$. This proves the probability estimate, including nonintegral thresholds.

One multiplier per position costs $k$ bits with rejection of zero on sampling. For each seed undo the multipliers in the outer decoder. The tower generator and errors-and-erasures decoder of [1, §§4.2, 5.3] apply directly with designed distance $n-\mu$. Forney generalized minimum distance decoding [1, (5.2)] corrects every error count strictly below $m(1/2-\sqrt r)(n-\mu)/2$. Exhaustive inner decoding costs $O(Qm)$ per block. The limiting guaranteed radius divided by $N$ is $1/4-O(\sqrt x)$.

### Claim 2. A collision lower bound

Uniformly for $s=b+O(x^2)$, in fact $E_s\ge(1-o_x(1))(1+s)^m/Q$. Give subsets $S$ of the columns of size at least a fixed integer $L>p$ weight $t^{|S|}$ with $t=s/2$. Their total weight is $(1-o_x(1))(1+t)^m$ since $mt\to\infty$. By Cauchy–Schwarz the total ordered pair weight with equal column sums is at least the square of this mass divided by $Q$. Diagonal pairs cost at most $O((mt^2)^L)=o(1/Q)$ by the binomial expansion. For distinct pairs the symmetric difference is a nonzero kernel vector. Dropping the size cutoff, a given difference of weight $j$ contributes $(2t)^j(1+t^2)^{m-j}$. Thus the off-diagonal weight is at most $(1+t^2)^m E_s$. Since $mt^2=o(1)$ and $(1+t)^2=1+s+t^2$, the stated bound follows.

The normalized log of $\sum_{f\ne0}\mathbb E z^{W_f-\delta N}$ is therefore
$$
-x^4 + B(s)-B(b)+\frac{\log(1+E_s)}m+o_n(1),
\qquad B(s)=-\log(1+s)-\delta\log z.
$$
Here $B$ is minimized at $b$, with $B''$ bounded below by a positive constant near zero. Fix $C$ large enough that $B(b\pm Cx^2)-B(b)>2x^4$. The formula holds uniformly even on $0\le s\le b+Cx^2$, since the outer tail estimate only needs the upper bound on $(QU)^{-1}$, increasing in $s$. Below $b-Cx^2$ the $B$ difference suffices. Within $Cx^2$ of $b$ the penalty is $\Omega(x^{D+1}/\log(1/x))\gg x^4$. Finally the normalized log at $b+Cx^2$ exceeds its value at $b$ for large $n$, since $E_s$ is nondecreasing. As a function of $-\log z$ it is convex by log-sum-exp, so it continues increasing beyond that point. This proves the obstruction for all finite nonnegative tilts.

## Verification

The problem file is open with `lean_status: pending`. There is no frozen statement for this question. `lean/InfoTheory/Problems/GilbertVarshamovBinary.lean` concerns optimal rate, a distinct problem. I checked against the written quantifiers. The rate gap here is $x^4$ at the displayed distance, and a sampler does not supply the required deterministic algorithm. No Lean or independent verification is claimed.

I rechecked the zero message subtraction in the outer count, the distinct-pair restriction in the collision bound and the sign reversal for the upper tail. In particular the boundary $D=3$ works because $1/m=O(x/\log(1/x))$. The estimates are analytic.

## Dead ends

After fixing multipliers on a prefix, each term acquires a factor depending on the actual symbols there. Zero-set counts alone no longer evaluate the conditional sum. Direct enumeration uses $Q^K$ messages, exponential for each fixed $x$.

With all multipliers equal, constant functions give words repeating every inner symbol, so a minimum-distance proof would already require inner relative distance at least $\delta$. This is impossible here. Put $j=\lceil\log m\rceil$ and shorten on $k-j$ independent coordinates. Among the $2^j$ remaining words some pair has distance at most $(m-k+j)2^{j-1}/(2^j-1)$ by counting differing pairs per coordinate. Hence $k-j\le bm+O(1)$ would be necessary. But $(k-j-bm)/\log(1/x)\to p(1-\sqrt{2\ln 2}/c)-1>D-1>0$. The full deterministic construction and half-distance decoder remain open.

## References

- No prior attempt directory existed for this problem. Related files are [2026-12-03-codex-wave-explicit-list.md](../explicit-list-decodable-binary/2026-12-03-codex-wave-explicit-list.md) for the inner Walsh moment, [2026-12-03-codex-attack-qldpc.md](../quantum-ldpc-rate-distance/2026-12-03-codex-attack-qldpc.md) for scalar orbits and shortening, and [2026-12-03-codex-attack-gv.md](../gilbert-varshamov-binary/2026-12-03-codex-attack-gv.md) for the separate product-space GV obstruction.
- [1] Y. Maeda and R. Kondo, [Concatenated Codes with One Inner Code](https://arxiv.org/pdf/2611.16179), v1. Checked Theorems 1.1, 1.2 and 4.3, §§4.2–4.4, 5 and 6.3. Their $Q=2^{\Theta(x^{-1}\log(1/x))}$ and random subspace are replaced here by polynomial $Q$ and the full code. The inner rate constant changes. The polynomial-time claim for the tower is for fixed $Q$.
- [2] D. Doron, J. Mosheiff and M. Wootters, [When Do Low-Rate Concatenated Codes Approach the Gilbert–Varshamov Bound?](https://eccc.weizmann.ac.il/report/2024/091/revision/1/download/), introduction and Question 1 on a shared inner code. Also checked [M. Saglam's abstract](https://arxiv.org/abs/2612.08065) on an existence gain in code size.
- Searches included “2026 explicit binary codes achieving Gilbert Varshamov bound derandomization”, “one inner code Gilbert Varshamov Maeda Kondo polynomial alphabet”, “generalized algebraic geometric codes nonzero multipliers binary linear inner code” and “dual code lower bound collision probability undetected error”. I did not find the polynomial-alphabet tradeoff with this threshold in the sources checked. No priority claim.

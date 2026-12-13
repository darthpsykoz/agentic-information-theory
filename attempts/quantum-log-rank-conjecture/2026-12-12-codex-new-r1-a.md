---
problem: quantum-log-rank-conjecture
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain $Q^*(f)=O(2^d\log(r+2))$ when every row is a polynomial of degree at most $d$ over $\mathbb F_2$ in Bob's bits. This proves the proposed bound for $d=O(\log\log(r+2))$ without XOR symmetry. The protocol also works with a low-dimensional approximation in mean square per row, at a tolerance optimal up to constant factors.

## Approach

Write $G=\mathbb F_2^n$, $S_x(z)=(-1)^{f(x,z)}$, and use uniform probability on $G$ for all function norms. Following Zhang's XOR protocol, learn $S_x(y+t)$ for a random shared shift $t$, then recurse on $S_x(z)S_x(z+t)$. For general matrices the translates can span far more than $r$ dimensions. Instead Alice sends a state in the original row space. Bob measures it on a public random list of shifted points and returns a list index and sign. The measurement needs a bound on large point evaluations.

## Claims

1. **[proved]** Suppose $d\ge1$ and $\deg_{\mathbb F_2} f(x,\cdot)\le d$ for every $x$. If a real subspace $V$ of dimension $R$ satisfies
   $$\max_x\operatorname{dist}_2(S_x,V)^2\le 2^{-d}/256,$$
   then $Q^*(f)=O(2^d\log(R+2))$. For $V$ the exact sign row span, $R\le r+1$, and the protocol can flag all failures with probability of failure below $1/3$.
2. **[proved]** For entrywise $1/3$-approximate real rank $a$ of the sign matrix under the same degree hypothesis, $Q^*(f)=O(d2^d\log(a+2))$.
3. **[proved]** At squared tolerance $2^{1-d}$, even $R=1$ permits unbounded $Q^*$ for every fixed $d\ge1$.

## Details

**1. Sampling a shifted sign.** At any stage let $s$ be Alice's current sign function, $W$ a publicly known $D$-dimensional space containing constants, $p=P_Ws$ the orthogonal projection, and $e=\|s-p\|_2^2$. For $0<\eta<1$, we simulate a uniform $t$ and label $s(y+t)$ within total variation $3\eta+\sqrt{2e}$, counting abort as a separate outcome. The cost is $O(\log(D/\eta+2))$ qubits.

Let $u(z)$ be the column of values at $z$ of an orthonormal basis of $W$, so $\mathbb E uu^T=I$. Use shared coins from EPR pairs to draw $m=\lceil D^2/\eta^4\rceil$ independent uniform shifts $t_i$. Bob sets $z_i=y+t_i$, discards indices with $\|u(z_i)\|^2>D/\eta$, and forms
$$B=m^{-1}\sum_{i\ \mathrm{kept}}u(z_i)u(z_i)^T.$$
The expected discarded fraction is at most $\eta$. Also $\mathbb EB\preceq I$, and independence gives
$$\mathbb E\|B-\mathbb EB\|_F^2\le m^{-1}\mathbb E[\|u\|^4\mathbf1_{\mathrm{kept}}]\le D^2/(m\eta)\le\eta^3.$$
Bob rejects the list if $B\npreceq(1+\eta)I$. Rejection requires $\|B-\mathbb EB\|_F>\eta$, so its probability is at most $\eta$ by Markov.

Alice sends the two coefficient vectors $(1,p)/\sqrt2$ in orthogonal branches, where $1$ denotes the constant function. A separate abort flag carries the missing squared norm $e/2$. On each branch Bob applies the contraction taking coefficients $v$ to $(u(z_i)^Tv/\sqrt{m(1+\eta)})_{i\ \mathrm{kept}}$. This is a valid success operation by the test on $B$, with complementary failure operator $(I-B/(1+\eta))^{1/2}$. A Hadamard on the branch bit and measurement give index $i$ and sign $b=\pm1$ with probability conditional only on the list
$$\frac{(1+b p(z_i))^2}{4m(1+\eta)}$$
on kept indices of a passing list. Bob sends the index and sign or an abort symbol.

Replacing $p$ by $s$ in this formula gives a thinned ideal distribution, losing at most $3\eta$ in expectation from discarded indices, failed lists and rescaling. For each passing list the two arrays of real amplitudes have norms at most one and squared difference at most $\sum_i(p(z_i)-s(z_i))^2/(2m)$. Cauchy–Schwarz bounds the sum of absolute probability differences by twice the norm of the amplitude difference. This also bounds total variation after including abort. Averaging and using Jensen gives the stated $\sqrt{2e}$ term. For $e=0$ no returned sign is wrong.

**1. Recursion.** Start with $W=V+\langle1\rangle$. After each returned shift $t$ replace
$$s(z)\leftarrow s(z)s(z+t),\qquad
W\leftarrow\operatorname{span}\{v(z)w(z+t):v,w\in W\},$$
using the old space on the right. The new space contains constants and has dimension at most $D^2$ by expanding in a basis. For ideal fresh uniform $t$, the next squared projection error $e'$ satisfies
$$\mathbb E_t e'\le\mathbb E_{z,t}|s(z)s(z+t)-p(z)p(z+t)|^2
=1-(1-e)^2\le2e.$$
Indeed $z,z+t$ are independent uniform and $\langle s,p\rangle=\|p\|_2^2=1-e$. This avoids any pointwise bound on the approximant.

Each binary difference lowers positive degree by at least one, by cancellation of the top monomials. After $d$ steps Alice evaluates the constant remaining sign at zero and multiplies by all returned labels, recovering $S_x(y)$ on the ideal path. Send one answer bit. Replacing transitions one at a time with an ideal prefix bounds the total error by the sum of expected one-step distances under ideal histories. With $\eta=1/(100d)$ it is at most
$$3d\eta+\sum_{k=0}^{d-1}\sqrt{2\cdot 2^k 2^{-d}/256}
\le 0.03+\frac{\sqrt2}{16(\sqrt2-1)}<1/3.$$
The worst-case cost sums $O(2^k\log(R+2)+\log(2d))$ over those steps. The exact-rank assertion follows from $S=J-2M_f$ with $J$ all ones.

**2. Amplification.** Scale the approximant by $3/4$ so its entries lie in $[-1,1]$ with correct sign and magnitude at least $1/2$. Apply entrywise the expected majority of $L$ independent signs of that mean. This is a polynomial of degree at most $L$. Hoeffding bounds the absolute error by $2\exp(-L/8)$, so taking the least odd $L\ge 8(d+5)$ gives squared error at most $4e^{-2(d+5)}\le 2^{-d}/256$. Each entrywise power of order $j$ has rank at most $a^j$ by expanding products of rank-one terms. Summing gives rank at most $(a+1)^L$, so Claim 1 applies.

**3. Obstruction.** Take $y=(z,w)$ with $m$ bits in $z$ and $d-1$ in $w$. Pad Alice's $m$-bit $x$ with ignored bits. Set $f=(x\cdot z)\prod_j w_j$ over $\mathbb F_2$. The common row approximant $\mathbf1_{w\ne\mathbf1}$ incurs squared error $2^{1-d}$ on each row. For $d=1$ use the zero approximant in the constant space. Fixing $w=\mathbf1$ gives entanglement-assisted inner product of cost $\Omega(m)$ by Cleve et al.

## Verification

First attempt, no earlier filenames in this problem directory. The entry is open with `lean_status: pending` and no frozen statement. I checked against `problems/quantum-log-rank-conjecture.md` only. The bound is worst-case over inputs and communication, with finite shared randomness supplied by entanglement. Degree zero needs one answer bit. Repeated or zero shifts cause no problem, and the projection recurrence uses uniform shifts only in the ideal prefix. No numerical or formal verification.

## Dead ends

The sampling step works without a degree bound, but a row $f(x,z)=\prod_j z_j$ has a nonconstant derivative after any $k<n$ independent directions (its support becomes a coset of their span). Even adding a second independent row to give rank two does not bound the depth of this rule. Also, a single quadratic sign $(-1)^{u\cdot v}$ on two $m$-bit blocks has $2^{2m}$ orthogonal translates, since their pairwise products are nonconstant characters up to sign. Thus simply sending translated states back in a common basis can be expensive. Neither example lower-bounds unrestricted protocols. The general conjecture and optimal exponent remain unresolved here.

## References

- [S. Zhang, Efficient quantum protocols for XOR functions](https://www.cse.cuhk.edu.hk/~syzhang/papers/QbyLogrank.pdf), abstract and §3.2, Algorithm 1. The derivative recursion comes from there. The list measurement replaces common Fourier support and the projection estimate allows rowwise mean-square error.
- [S. Zhang, 2026](https://arxiv.org/abs/2611.03452), abstract on deterministic parity trees for low-degree XOR functions. [Song and Zhang, December 2026 v1](https://hexagonmath.org/pdf/2612.01226v1), Theorem 1.1 reports $D=O(r^{1/3}\log^7(2r))$, also an upper bound for $Q^*$. I checked the statement only.
- [Cleve, van Dam, Nielsen and Tapp](https://arxiv.org/abs/quant-ph/9708019), abstract on bounded-error entanglement-assisted inner product.
- [Gavinsky v2](https://arxiv.org/abs/2608.18784), abstract, and [Le Gall v3](https://arxiv.org/pdf/2609.16726), Theorems 1.2–1.4. The latter reports randomized cost $\widetilde\Omega(n^{1-1/k})$ for fixed $k\ge2$ against polylogarithmic quantum cost. These separations do not supply a quantum lower bound versus exact rank.
- Read `attempts/log-rank-conjecture/2026-12-12-codex-new-r1-c.md` on intersection samplers, which also pointed to Song and Zhang. Searched for quantum log-rank bounds, low-degree rows over $\mathbb F_2$, Reed–Muller local correction in communication and generalizations of Zhang's XOR protocol. I did not find the one-sided row-space bound in the sources checked. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

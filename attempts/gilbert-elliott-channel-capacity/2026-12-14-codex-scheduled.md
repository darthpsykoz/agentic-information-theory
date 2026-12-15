---
problem: gilbert-elliott-channel-capacity
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I obtain a class exclusion for the full Gilbert–Elliott family. Its capacity satisfies **no algebraic partial differential equation in the four channel parameters**. This excludes finite formulas built even from arbitrary analytic functions of three arguments and analytic functions of four arguments satisfying any one algebraic PDE. In particular it covers the Gauss hypergeometric function with all its parameters varying. The result concerns identities on open sets. Individual values remain open.

## Approach

The two December 12 attempts use a renewal face. The subsequent [hidden Markov preprint](https://www.gokhanmergen.com/agentic-information-theory/papers/hidden-markov-transcendence.html) leaves the four-variable PDE question open. I use a different limit in which the two symbol matrices become simultaneously diagonal. A filter moment of order $m$ introduces a divisor $D_m=0$. A vector field tangent to this divisor defeats a test using only the highest normal derivatives. The key is that the residue itself has double poles at intersections with earlier divisors, and the same field crosses those intersections transversely.

## Claims

1. **[proved]** On every nonempty open subset of $0<b,g<1$, $0<p_G<p_B<1/2$, all mixed partials of $C_{\rm GE}$, including the function itself, are algebraically independent over $\mathbb C(b,g,p_G,p_B)$. The same holds for the entropy rate of the noise.
2. **[proved]** Neither function on such a set can be obtained in finitely many steps from coordinates and complex constants by arithmetic, algebraic adjunctions, arbitrary analytic functions of at most three previously built arguments, and analytic functions of four such arguments satisfying a nonzero polynomial relation among finitely many of their partials over the rational functions of their arguments. Use local analytic branches throughout.

## Details

### A chart for the observation law

All entropies below are in nats. Put $d=1-a$, $w=aq+dr$ and work near $(a,q,r)=(4/5,1/2,3/4)$ with $t>0$ sufficiently small. Use symmetric matrices
$$
 A_0=a\,{\rm diag}(1,q),\qquad
 A_1=d\begin{pmatrix}1&\sqrt t\\ \sqrt t&r\end{pmatrix},\qquad T=A_0+A_1.
$$
Write $v=(1,\sqrt t\,c)^\top$ for the Perron vector of $T$ with eigenvalue $\rho$. Then
$$
 \rho=1+dtc,\qquad (\rho-w)c=d.
$$
Both $\rho,c$ are analytic near zero with $\rho(0)=1$. Assign a word $e_1\ldots e_n$ probability
$$
 \frac{v^\top A_{e_1}\cdots A_{e_n}v}{\rho^n v^\top v}.
$$
These probabilities are stationary and consistent by the eigenvector equations.

Here is an explicit identification with the channel. Diagonalize $T^{-1/2}A_1T^{-1/2}$ in an orthonormal basis, with eigenvalues $p_G<p_B$. They tend to $d,dr/w$, respectively, strictly ordered in $(0,1/2)$. In that basis write $U$ for $T/\rho$ and $z$ for the unit Perron vector. The off-diagonal of $U$ is nonzero since otherwise $A_1$ would commute with $T$, impossible for $t>0$ and $q\ne1$. Choose signs to make it positive and $z>0$. The diagonal entries are positive by positive definiteness. Then
$$
 P={\rm diag}(z)^{-1}U\,{\rm diag}(z)
$$
is a strictly positive stochastic matrix with stationary weights $z_i^2$. Its off-diagonals are $b,g$. Indeed, in this basis $A_e/\rho=U^{1/2}E_eU^{1/2}$ where $E_1={\rm diag}(p_G,p_B)$ and $E_0=I-E_1$. Multiplying and using $U^{1/2}z=z$ gives exactly the hidden Markov word probabilities.

This analytic algebraic change has an analytic algebraic inverse locally. Recover $z$ from the stationary weights, hence $U$ and the two normalized matrices above. In the ordered eigenbasis of the normalized matrix $A_0/\rho$ take the ratio of its smaller eigenvalue to its larger one to recover $q$. Divide both matrices by the sum of their first diagonal entries. The first entries now give $a,d$, and the second diagonal entry and squared off-diagonal of the rescaled $A_1/\rho$ give $dr,d^2t$. The eigenvalues used for basis selection are simple. This proves full rank on the chart.

### An analytic expansion through the degenerate limit

A row proportional to $(1,\sqrt t\,x)$ updates by
$$
 f_0(x)=qx,\qquad f_1(x)=\frac{1+rx}{1+tx},
 \qquad l_0(x)=a,\qquad l_1(x)=d(1+tx),
$$
where $l_e$ is the multiplier of its first entry. Start at $x=c$. With $h(x)=1+tcx$ the next-symbol probabilities are $l_e(x)h(f_e(x))/(\rho h(x))$.

For clarity, analyticity at $t=0$ follows directly here. Shrink a complex parameter neighborhood of the indicated center and $t=0$ so both maps send $|x|\le 8$ strictly into itself, with derivative bounded by a common $\theta<1$. At the center the image radii are bounded by 4 and 7, the derivative bounds are $1/2,3/4$, and $c=4/9$. The word weights extend analytically by the update formulas, so both consistency identities continue to hold. For any analytic test function $\phi$ on a neighborhood of this disk, the word average of $\phi(x_n)$ converges locally uniformly, where $x_n$ results from $n$ successive updates. Indeed the sum of absolute word weights of length $n$ is at most $K L^n$ by telescoping the $h$ factors, with $L=\sup_x (|a|+|d(1+tx)|)/|\rho|$ as close to 1 as desired. By stationarity compare length $n+1$ with its length-$n$ suffix. The arguments differ by at most $16\theta^n$, so the differences of the averages are summable for $\theta L<1$. This also works for jointly analytic parameter-dependent tests. The limiting functional $\nu$ is analytic and has mass one. Conditioning on one more symbol and passing to the limit gives stationarity for the displayed probabilities. The same geometric estimate bounds $|\nu(\phi)|$ by a constant times $\sup|\phi|+\sup|\phi'|$ on the disk.

Set $L_t\phi=\nu(\phi/h)/\nu(1/h)$, well-defined near $t=0$. Thus
$$
 \rho L_t\phi=L_t\left(\sum_e l_e\,\phi\circ f_e\right).
$$
Write $M_k=L_t(x^k)$, so $M_0=1$ and $M_1=c$ by the equation for $x$. For real parameters take the limiting expectation of minus the log next-symbol probability. This gives the noise entropy rate by convergence of the conditional entropies. Stationarity cancels $\log h(x)-\log h(f_e(x))$. The only state-dependent term left is $-\log(1+tx)$ on symbol one, weighted by its conditional probability. Using $1/\nu(1/h)=L_t h=1+tc^2$ gives
$$
 H=\log\rho-\pi_0\log a-\pi_1\log d-\frac{F}{\rho(1+tc^2)},\qquad
 F=d L_t\left[(1+tx+tc(1+rx))\log(1+tx)\right],
$$
where $\pi_e$ are the one-symbol probabilities, algebraic by the word formula. We prove independence first for $F$.

### The principal part of a Taylor coefficient

Write $F=\sum_{m\ge0}F_m t^m$, $D_k=1-aq^k-dr^k$, and $u_k=M_k(0)$. For $k\ge1$ the exact recurrence is
$$
 (\rho-aq^k)M_k
 =d\sum_{i=0}^k\binom ki r^i
        \sum_{\ell\ge0}\binom{1-k}{\ell}t^\ell M_{i+\ell}.
$$
The expansion is legitimate by uniform convergence with one $x$ derivative on the disk for small $t$. In particular
$$
 u_0=1,\qquad D_k u_k=B_k,\qquad
 B_k=d\sum_{i<k}\binom ki r^i u_i.
$$
All $[t^n]M_k$ with $k\ge1$ are rational in $a,q,r$ with denominators supported on $D_1,\ldots,D_{k+n}$. Indeed solve in increasing $k+n$, breaking ties by increasing $n$. The term $(i,\ell)=(k,0)$ moves to the left, and the coefficients of $\rho,c$ require only $D_1$ by their equations. Thus $F_m$ for $m\ge1$ has denominators supported on $D_1,\ldots,D_m$ since every $t^n$ term in the test for $F$ has degree at most $n$ in $x$. Also $F_0=0$. The $D_i$ are distinct irreducibles, being linear in $a$ with coprime coefficients $1-r^i$ and $r^i-q^i$.

For $m\ge2$ I get the identity modulo functions regular at the generic point of $D_m=0$
$$
 F_m\equiv \frac{(-1)^m B_m^2}{m(m-1)D_m}. \tag{1}
$$
To see it, put $W_k=[t^{m-k}]M_k$, $1\le k\le m$. Then $W_m=B_m/D_m$, $W_1$ is regular, and for $2\le k<m$
$$
 W_k\equiv \frac{dr^k}{D_k}\sum_{l=k+1}^m
      (-1)^{l-k}\binom{l-2}{k-2}W_l.
$$
Only $i=k$ in the recurrence can reach total index $m$. Similarly
$$
 F_m\equiv \sum_{k=2}^m
 \frac{(-1)^k d(1+kr u_1)}{k(k-1)} W_k
$$
by taking the degree-$k$ coefficient of the order-$k$ test. Eliminate $W_k$ in increasing order. Its coefficient at elimination is $(-1)^k B_k/[k(k-1)]$. Indeed the initial coefficient accounts for $i=0,1$ in $B_k$, and eliminating $W_i$ for $2\le i<k$ adds precisely the $i$ term since $B_i/D_i=u_i$ and
$$
 \frac{\binom{k-2}{i-2}}{i(i-1)}=\frac{\binom ki}{k(k-1)}.
$$
This gives (1).

### Linearizing an alleged relation

Use $Q=q\partial_q$, $R=r\partial_r$, $E=t\partial_t$ and $\partial_a$. Passing to Euler derivatives is an invertible triangular change over the rational functions. Suppose a nonzero polynomial $P$ in finitely many distinct derivative variables with coefficients polynomial in $a,q,r,t$ vanishes on substitution of the derivatives of $F$. An identity on any open part of the chart continues to the expansion at zero, and comparison in $t$ gives identities of rational functions. Choose $P$ of least total degree in the derivative variables. At least one partial of $P$ with respect to those variables survives substitution, by minimality and characteristic zero.

Let $s$ be the lowest $t$-order of these substituted partials. Replace $F$ by its truncation below $m>s$. The partials are unchanged modulo $t^m$, and terms quadratic in the tail start at $2m>m+s$. At $t^{m+s}$ we therefore get
$$
 \mathcal L_m F_m=-[t^{m+s}]P(F_{<m}).
$$
Here $\mathcal L_m$ is a fixed nonzero differential operator family in $a,q,r$ with coefficients rational in $a,q,r$ and polynomial in $m$. Each derivative variable contributes its substituted partial's $t^s$ coefficient times its operator with $E$ replaced by $m$. Distinct powers of $m$ for the same spatial derivative cannot cancel identically. The right side is regular at $D_m$ by the denominator bound.

### A tangent derivative and a second pole

Introduce
$$
 V_m=\partial_a-\frac{Q}{ma}+\frac{R}{md}.
$$
It kills both $aq^m$ and $dr^m$, hence $D_m$. Write the operator with left coefficients in the basis $Q^i R^l V_m^h$. This is invertible by the triangular change of first derivatives (the three fields commute). After multiplying the identity by a common polynomial denominator we have polynomial coefficients $A_{ilh}(a,q,r,m)$, not all zero, and the right side remains regular at $D_m$.

Take $k$ maximal with some $i+l=k$ occurring. Multiply the equation by $D_m^{k+1}$ and restrict to $D_m=0$. By (1), all $k$ derivatives in $Q,R$ must hit the denominator to attain this order. Cancelling the common factor $(-1)^m k!m^k/[m(m-1)]$ yields on this surface
$$
 \sum_h P_h(a,q,r,m,dr^m)\,V_m^h(B_m^2)=0,\qquad
 P_h(a,q,r,m,y)=\sum_{i+l=k} A_{ilh}(a,q,r,m)(1-y)^i y^l. \tag{2}
$$
A homogeneous polynomial of degree $k$ in two variables is determined by its restriction to their sum equal to one. Hence some $P_h$ is nonzero as a polynomial. Let $H_*$ be the largest such $h$.

We show that the leading coefficient in (2) is nonzero along a curve on which $B_m$ has a simple pole and $V_m$ is transverse. All arguments here concern rational identities over $\mathbb C$, so points outside the probability region are available.

First fix any integer $j\ge2$ and let $m=j+L$ for a prime $L>j$. For a primitive $L$-th root $\zeta$, take the point
$$
 r=0,\qquad q=\zeta,\qquad a=\zeta^{-j}.
$$
There $D_j=D_m=0$, $ad\ne0$, and all other $D_i$ with $1\le i<m$ are nonzero. The Jacobian of $(D_j,D_m)$ in $(a,q)$ is nonsingular since the two rows are $(-\zeta^j,-i/\zeta)$ for $i=j,m$. Thus their common locus is locally a smooth curve with parameter $r$. On it
$$
 V_m D_j=-(1-j/m)(q^j-r^j)
$$
is nonzero near this point. The field is tangent to $D_m=0$ throughout.

On $D_m=0$, $B_m$ has at most a simple pole along this curve by the triangular recursion for $u_i$. In fact $B_j=d$ at the base point, and along the curve $D_j u_j=B_j$ while $D_j u_i=0$ for $i<j$. For $j<i<m$, the restrictions $D_j u_i$ are analytic and $O(r^j)$ by induction through the nonzero $D_i$. Consequently on the curve
$$
 D_j B_m=d\binom mj r^j B_j+O(r^{2j+1}).
$$
The leading coefficient is nonzero. Thus at generic points of the curve $B_m^2$ has a double pole in $D_j$ on the surface. Each application of $V_m$ raises its order by exactly one by transversality.

It remains essential to choose the curve so that the polynomial $P_{H_*}$ does not disappear there. Write its lowest $y$ term as $y^e$ times a nonzero polynomial in $a,q,r,m$, and in that polynomial take the lowest $r$ term $r^f S(a,q,m)$. Choose $j\ge2$ larger than $\deg_q S$. Then $S(q^{-j},q,m)$ is a nonzero Laurent polynomial in $q$ with polynomial coefficients in $m$, because distinct pairs of exponents of $a,q$ yield distinct powers. For large primes $L$ it stays nonzero at $m=j+L$, and its exponent span is bounded independently of $L$. Some primitive $L$-th root $\zeta$ therefore gives a nonzero value, by the ordinary polynomial root bound after clearing negative powers. Choose such an $L$ with $m>f,s$ and $L>j$. On this curve, after $y=dr^m$, the coefficient at order $me+f$ is
$$
 (1-\zeta^{-j})^e S(\zeta^{-j},\zeta,m)\ne0.
$$
Higher $y$ terms start strictly later. Thus the $H_*$ term in (2) has pole order $2+H_*$ along the curve, strictly greater than every other term, a contradiction. This proves independence for $F$.

### Returning to capacity and excluding formulas

Here are details of the derivative count used twice below. For an analytic function of four variables with one nonzero algebraic PDE, the field generated by its partials of total order at most $N$ has transcendence degree $O(N^3)$ over the rational function field. Order derivative indices by total degree then lexicographically. Choose a relation minimizing the greatest index $\alpha$ and then the degree in that variable. Its partial derivative in the leading variable survives by minimality. For every nonzero multi-index $\beta$, differentiating by $\beta$ now expresses the derivative at $\alpha+\beta$ rationally in earlier ones, since only putting all derivatives on a leading factor reaches that index. The derivative at $\alpha$ itself is algebraic over earlier ones. Outside $\alpha+\mathbb N^4$ at least one coordinate is bounded, giving the count. All field arguments use meromorphic germs, so a nonzero denominator need not be nonzero everywhere.

By Han–Marcus Theorem 1.1, $H$ is real analytic throughout the connected open domain of Claim 1. The pair chain $(S,E)$ has strictly positive transition entries $P_{ij}\Pr(E'=e\mid S'=j)$. Any rational-coefficient relation after clearing denominators would therefore hold on the chart. The derivative count would carry over there by the chain rule, since the chart has open image and algebraic coordinates whose derivatives remain algebraic. The formula for $F$ in terms of $H$ adds only algebraic functions and three logarithms of algebraic functions, whose positive-order derivatives are algebraic. This would give $O(N^3)$ for $F$, contradicting the $\binom{N+4}4$ independent derivatives just established. The identity $C_{\rm GE}=1-H/\log 2$ gives Claim 1.

For Claim 2 count derivatives of all intermediate functions together over the original rational function field. Arithmetic adds nothing. An algebraic adjunction adds no transcendence degree, by implicit differentiation of a separable minimal polynomial over the preceding field. A step with at most three arguments adds at most $\binom{N+3}3$ outer derivatives by the chain rule. For a four-argument step of full generic rank, substitution preserves the outer germ identities and nonzero denominators by local invertibility, so the count above applies. At lower generic rank $s$, restrict to a neighborhood of constant rank. Select $s$ independent argument components and complete them to local coordinates. In these coordinates the other components have zero derivatives in all complementary directions by the rank condition. Hence the whole step is locally an analytic function of just those $s$ previously built arguments. Such restrictions can be made for all finitely many steps, complexifying the germs first. The total is $O(N^3)$, impossible by Claim 1.

For example, the regular Gauss hypergeometric germ $Y={}_2F_1(A,B;C;z)$ qualifies with all four inputs variable. Its defining series has successive coefficient ratio $(n+A)(n+B)/((n+C)(n+1))$, giving $z(1-z)Y_{zz}+[C-(A+B+1)z]Y_z-ABY=0$ and the same relation on continuation. Bivariate special functions such as a variable-order polylogarithm need no differential equation at all for Claim 2.

## Verification

The problem is marked `lean_status: pending` and has no paired statement in the fetched tree. This is an unrefereed mathematical attempt at the class-exclusion alternative. No formal resolution is claimed.

Run `python3 attempts/gilbert-elliott-channel-capacity/code/scheduled_double_poles.py` from the root. The [checker](code/scheduled_double_poles.py) first compares direct hidden-state probabilities with the chart for every binary word through length 12 at $(b,g,p_G,p_B)=(10/87,1/3,3/14,39/116)$ and $(a,q,r,t)=(77/101,1/2,3/4,5/128)$, using exact fractions. It then propagates the singular part of the original moment recurrence at $q=1/2,r=2,a=(1-r^m)/(q^m-r^m)$ for $2\le m\le40$. It confirms (1) in exact fractions at all 39 points. It separately finds transverse collisions with $D_j B_m\ne0$ modulo 1009 for all 182 pairs $5\le m\le30$, $2\le j<m/2$. These are finite checks of the algebra. They do not prove independence or evaluate physical channel capacities.

## Dead ends

Allowing the ratio $q$ to vary in the earlier face series $\Psi=\sum_{k\ge0}(-z)^k/(1-cq^k)$ cannot give three-variable independence. In fact $(q\partial_q)\Psi=(z\partial_z)(c\partial_c)\Psi$ termwise. Even a three-variable result on a face would leave normal derivatives uncontrolled. In the new chart a similar trap appears in the first pole test since $V_m D_m=0$. Testing the residue at a second divisor is what eliminates that possibility.

The result permits exceptional subfamilies such as $b+g=1$ (iid noise). It does not address isolated nontrivial values or arbitrary four-argument analytic primitives.

## References

- Earlier attempts `2026-12-12-codex-new-r1-d.md` and `2026-12-12-claude-opus-5-5-referee-transcendence.md` supply the renewal curve, fixed-ratio Lambert expansion, and derivative-count strategy. The [December 13 preprint](https://www.gokhanmergen.com/agentic-information-theory/papers/hidden-markov-transcendence.html), Table I and conclusion, gives the stronger prior comparison of generic surfaces and exclusion including unary analytic and binary differentially algebraic functions. The improvement here is independence in the ambient four variables, which covers arbitrary ternary functions and the parametric examples above.
- M. Mushkin and I. Bar-David, [Capacity and Coding for the Gilbert–Elliott Channels](https://web.mit.edu/6.441/www/reading/IT-V35-N6.pdf), IEEE Trans. Inf. Theory, 1989, Prop. 4, (2.29) and Appendix IV, for the capacity identity.
- G. Han and B. Marcus, [Analyticity of Entropy Rate of Hidden Markov Chains](https://arxiv.org/pdf/math/0507235), v4, Thm. 1.1, for interior analyticity. The degenerating matrix chart uses its own convergence proof.
- A. Ostrowski, [On Dirichlet Series and Algebraic Differential Equations](https://arxiv.org/pdf/2211.02088), English translation, introduction and discussion of Theorems 3–4, for the precedent of excluding analytic superpositions via derivative relations.
- Searched for “Gilbert Elliott channel capacity entropy rate 2026 closed form differential algebraic PDE”, “entropy rate hidden Markov chains differential transcendence PDE superposition” and “Gilbert PDE entropy rate transcendence four variables”. I found the above preprint and no prior four-variable result in the material checked. No broader priority claim.

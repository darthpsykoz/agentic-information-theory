---
problem: coded-caching-subpacketization
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

At every fixed cache budget $\gamma$, any rate strictly above $c_0=(1-\gamma)/\gamma$ admits $F=K^{O(\log\log K)}$. At $c_0$ a random-walk entropy bound forces exponential $F$ and gives the exact minimum at half cache for even $K\ge16$. Polynomial $F$ with fixed positive rate slack remains open.

## Approach

Join row $x$ to symbol $y$ with color $i$ when column $i$ contains $y$ in row $x$. Each column is an induced matching of size $F-Z$ on the same bipartite graph. Conversely such a decomposition gives a PDA after dropping isolated symbols. Indeed an extra edge between two endpoints of a matching is exactly a forbidden nonstar cross cell.

Thus the direct target is polynomially many linear-size induced matchings on polynomially many vertices. In the reverse direction, a graph on $n$ vertices with $K$ induced matchings of size $\rho n$ gives $F=n$, rate at most one and cache $1-2\rho$ by taking its bipartite double cover (both orientations of each edge). This requires enough matchings for every large $K$ with $n\le K^{O(1)}$. I tried compressing the modular shifts used for such graphs, then studied the entropy cost of moving along their edges.

## Claims

1. **[proved]** Write $p=(F-Z)/F$, $q=(F-Z)/S$, $B=2+K(1-p-q)$. For any sequence with $K\to\infty$, $p\to r\in(0,1)$ and $p+q\to1$,
   $$
   B\ge1,\qquad \liminf \frac{B\log_2(F+S)}K\ge h_2(r),
   $$
   where $h_2$ is binary entropy.
2. **[proved]** For $Z/F\le\gamma$ and $S/F\le c_0+\epsilon_K$ with $\epsilon_K\ge0$ tending to zero,
   $$
   \log_2 F\ \ge
   \frac{(h_2(\gamma)-o(1))K}{2+K\gamma\epsilon_K/(c_0+\epsilon_K)}.
   $$
   In particular $F^*_{1/2,1}(K)=2^{K/2-1}$ for even $K\ge16$, and $\log_2 F^*_{1/2,1}(K)=K/2+O(1)$ in general. Any graph on $N$ vertices decomposed into $K\ge16$ induced matchings of size $N/4$ satisfies $K\le2\log_2 N+2$, without regularity.
3. **[proved]** For every fixed $0<\gamma<1$ and $c>c_0$, $F^*_{\gamma,c}(K)\le K^{O_{\gamma,c}(\log\log K)}$ for all sufficiently large $K$. Thus a stretched-exponential lower bound cannot hold throughout the constant-rate regime.

## Details

**Claim 1.** Use natural logs in the proof. Let $n=F+S$, $m=K(F-Z)$, $M=m/n$, $a=F/n=q/(p+q)$, $b=1-a$. Write $d_v$ for degree, $\ell$ for the row indicator, and $z_i$ for the indicator of incidence to color $i$ on rows and of **nonincidence** on symbols. Across an edge $xy$ of color $i$ the incident color sets intersect exactly in $i$. Thus $z_i(x)=1,z_i(y)=0$ for row $x$, symbol $y$, and the Hamming distance is
$$
D_{xy}=K+2-d_x-d_y\ge1.
$$
With $\bar d_v=Kp$ on rows and $Kq$ on symbols, summing gives
$$
\sum_{xy} D_{xy}+\sum_v(d_v-\bar d_v)^2=mB.
$$
Hence $1\le B=o(K)$ and $M/K\to r(1-r)$.

Run the continuous-time walk with unit rate along each incident edge from a uniform vertex $X_0$. Write $P_t=e^{-tL}$ for its transition matrix, $L$ the unnormalized Laplacian. Uniform measure is stationary and reversible. Use its inner product, so $\mathcal E(f)=\langle f,Lf\rangle=n^{-1}\sum_{xy}(f(x)-f(y))^2$. Put
$$
U(t)=\sum_i\Pr(z_i(X_t)=1,z_i(X_0)=0)
     =\sum_i\langle z_i,(I-P_t)z_i\rangle .
$$
The reverse mismatch has the same sum. Each bit has mean $ap+b(1-q)\to r$. For $V=\sum_i\operatorname{Var}(z_i)\sim Kr(1-r)$, spectral decomposition of the centered bits and concavity of $1-e^{-t\lambda}$ give
$$
U(t)\le V(1-e^{-tMB/V}),
$$
since their total energy is $\sum D_{xy}/n\le MB$.

We need the mismatch sums restricted to the side of $X_t$. Denote the $1,0$ sum restricted to rows by $A$, the $0,1$ sum restricted to symbols by $C$. Uniformly in $t$,
$$
A=aU+o(K),\qquad C=bU+o(K).
$$
Indeed $A=\langle\ell,g\rangle$ for $g=\sum_i z_i P_t(1-z_i)$ (pointwise products). We have $0\le g\le K$ and $\mathcal E(g)\le4KMB$ by Cauchy–Schwarz, the product difference bound for factors in $[0,1]$, and energy contraction of $P_t$. Also $L\ell=K(p+q)(\ell-a)+e$ where $e$ is the signed degree deviation and $\|e\|_2^2\le MB$. Thus
$$
K(p+q)|\langle\ell-a,g\rangle|
\le \sqrt{M\mathcal E(g)}+K\sqrt{MB}=o(K^2).
$$
Complementing the bits and switching sides gives the other estimate.

Let $H(t)=H(X_t\mid X_0)$ in nats. For $t>0$, differentiating each starting distribution $f=P_t(w,\cdot)$ yields
$$
H'(t)=\frac1n\sum_w\sum_{xy}(f(x)-f(y))\log(f(x)/f(y)).
$$
Edges outside the starting component contribute zero. Group the terms by the starting bit $z_i(w)$ for the edge's color $i$. For bit one the row and symbol masses (sums of $f(x)/n,f(y)/n$) are $M-A,C$ because each incident color occurs once. For bit zero they are $A,M-C$. Applying log-sum in both directions gives
$$
H'(t)\ge (M-A-C)\log\frac{(M-A)(M-C)}{AC}.
$$
Use limits for zero masses. For fixed $s>0$ put $t=s/B$, $u=e^{-s}$. Then $U/M\le1-u+o(1)$. The right side decreases in each of $A,C$ while $A+C<M$, so
$$
\liminf \frac{H'(s/B)}K\ge
r(1-r)u\log\frac{(r+(1-r)u)(1-r+ru)}{r(1-r)(1-u)^2}.
$$
The right side is the $s$ derivative of
$(1-r)h(r(1-u))+r h((1-r)(1-u))$ for binary entropy $h$ in nats. It integrates to $h(r)$ on $(0,\infty)$. Since $H'\ge0$ and $H\le\log n$, Fatou's lemma after rescaling gives Claim 1.

**Claim 2.** We have $p\ge1-\gamma$, $q\ge p/(c_0+\epsilon_K)$ and $p+q\le1+1/K$. These force $p\to1-\gamma$, $q\to\gamma$ and give the displayed upper estimate on $B$ in the denominator. Apply Claim 1 and $\log_2(F+S)=\log_2 F+O(1)$. Fixed $c<c_0$ is eventually infeasible by the same inequalities.

For the upper bound take $j=\lceil K/2\rceil\ge2$, rows the even-parity words and symbols the odd-parity words in $\{0,1\}^j$. Column $(i,b')$ sends every row with bit $i$ equal to $b'$ to its bit-$i$ flip, leaving other cells starred. Each bit is balanced by toggling it together with another bit. A common output for distinct columns requires different flip positions, so each input fails the other's bit test. Keep any $K$ columns and discard unused symbols. This gives $F=2^{j-1}$.

**Finite refinement.** Consider any bipartite union of $K\ge16$ edge-disjoint induced matchings with $M=m/n=K/4$, allowing isolates and unequal matching sizes. The edge identity and entropy derivative above use only inducedness and the matching property. Put $\sigma=2\ell-1$, $f_i=2z_i-1$, $w=n^{-1}\sum_v(d_v-K/2)^2$. Then
$$
\sum_i f_i=(L-KI)\sigma,\qquad
\sum_i\mathcal E(f_i)=4\sum_{xy}D_{xy}/n=2K-4w.
$$
Here $L\sigma=2d_v\sigma$ pointwise. Set $\rho=1-(A+C)/M$. This is the mean signed agreement of the starting and current bits over current incident colors, weighted by incidence. Since incidence equals $(1+\sigma f_i)/2$, expanding gives
$$
K\rho=\sum_i\langle f_i,P_t f_i\rangle+
\langle\sigma,P_t(L-KI)\sigma\rangle.
$$
The first term is at least $K\exp(-(2-4w/K)t)$ by spectral Jensen. For the second, the spectral distribution of $\sigma$ has mean $K$ and variance $4w$. Subtract $e^{-Kt}$ from the exponential inside the spectral average, which does not change the term. For $\lambda\ge0$,
$$
|e^{-t\lambda}-e^{-tK}|\le|\lambda-K|\min(t,1/K)
$$
by the derivative bound and the maximal absolute secant slope from $K$ (at zero by convexity). Thus for $u=e^{-2t}$,
$$
\rho\ge u+(4w/K)(tu-\min(t,1/K)).
$$
In the entropy derivative orient each edge from the endpoint agreeing with the starting bit to the other. The two total masses are $M(1+\rho)=2M-A-C$ and $M(1-\rho)=A+C$, respectively. Log-sum gives $H'\ge(K/2)\phi(\rho)$ with $\phi(x)=x\log((1+x)/(1-x))$. This function is convex on $(-1,1)$ and increasing for $x>0$. Use its tangent at $u$ and integrate. Indeed
$$
\int_0^\infty\phi(u)\,dt=\log 2,\qquad
\int_0^\infty tu\phi'(u)\,dt=(\log 2)/2
$$
by substitution and integration by parts. Also $\phi'(u)=\log\coth t+1/\sinh(2t)\le2/\sinh(2t)$ by $\operatorname{arctanh} u\le u/(1-u^2)$. Splitting at $1/K$ gives
$$
\int_0^\infty\min(t,1/K)\phi'(u)\,dt
\le(1+\log\coth(1/K))/K
\le(1+\log(2K))/K<(\log 2)/2
$$
for $K\ge16$ (use $\coth x\le1+1/x$). Hence the integrated coefficient of $w$ is positive. We obtain $\log n\ge(K/2)\log 2$.

The graph assertion follows by taking the double cover with $n=2N$. For a half-cache, rate-at-most-one PDA, pad the symbol side with isolates to $F$ vertices. For even $K$ delete arbitrary edges until exactly $KF/2$ remain, possible since $F-Z\ge F/2$. Every remaining color is still an induced matching. Thus $n=2F$ and $M=K/4$, proving the exact lower bound even for odd $F$. For odd $K\ge17$ first delete one column and use the even case.

**Claim 3.** Choose a large fixed integer $l$, $h=\lfloor\gamma l\rfloor$, $A_0=\{0,\ldots,l-h-1\}$ and $C_0=\{l-h+1,\ldots,l-2\}$. Take $h\ge3$ and $(l-h)/(h-2)<c$. Choose $K$ sign vectors $v$ of length $d=\lceil 8l^2\ln(2K)\rceil$ with $|\langle v,w\rangle|<d/l$ for distinct columns. Independent random signs work by the union bound with pair failure probability at most $2e^{-d/(2l^2)}$ (exponential moments using $\cosh t\le e^{t^2/2}$).

Set $G=(\mathbb Z/(ld))^d$. Bin the residue $v\cdot x$ by its quotient on division by $d$ using representatives $0,\ldots,ld-1$. For row $(x,i)\in G\times C_0$ and column $v$, if the bin is $j\in A_0$ output
$$
(y,j)=(x+(i-j)v,j)\in G\times A_0,
$$
and otherwise place a star. The $v$-bin of $y$ is exactly $i$, recovering $i$ and then $x$ from the output in that column. For every other column $w$, the $w$-residue changes by cyclic distance less than $d$. If $y$ is also an output in $w$, its $w$-bin belongs to $C_0$, so the $w$-bin of $x$ cannot belong to $A_0$ because of the empty bin on either side. This proves both cross stars and excludes same-row repetitions.

Each projection is uniform since a sign is a unit. Hence $Z/F=h/l\le\gamma$, $S/F\le(l-h)/(h-2)$ after removing unused symbols, and $F=(h-2)(ld)^d$ as required.

## Verification

First attempt. Status was open and the directory absent. With `lean_status: pending` there is no paired frozen statement. I checked only the written PDA problem. `CodedCachingExactTradeoff.lean` and `attempts/coded-caching-exact-tradeoff/2026-12-03-codex-attack-caching.md` concern a different optimization. The high-cache example in `hypotheses/demand-private-coded-caching-subpacketization-barrier.md` has cache tending to one.

I rechecked the edge identity including the shared color, the two directed masses in log-sum, disconnected components, cyclic wraparound and odd $K$. On the full bit-flip example $B=2$ and the leading bound is attained. No numerical evidence or formal verification is used.

## Dead ends

Keeping the modulus fixed in the sign construction would give polynomial size. But a fixed number of residue values obstructs even separating self from cross products modulo a fixed prime $P$. If every cross product avoids $d\bmod P$, the polynomials $1-(v\cdot X-d)^{P-1}$ evaluate to the identity on the columns over $\mathbb F_P$, forcing $K\le\binom{d+P-1}{P-1}$. A cross product equal to the self product would move the other projection by the full intended shift. This only obstructs that separation test. On the converse side, fixed excess rate allows $B=\Theta(K)$, so the side estimate can lose order $K$ and even the entropy scale $K/B$ can be constant.

## References

No prior filenames for this problem. I searched for polynomial and quasipolynomial constant-rate coded caching, fixed-subpacketization converses, linear-size and lopsided induced matchings, and the Fox–Huang–Sudakov $n/4$ bound with entropy or random walks. I found no matching entropy converse in the following checks. No priority claim.

- [Fox, Huang and Sudakov, Theorem 1.3, §3 and concluding remarks](https://people.math.ethz.ch/~sudakovb/linear-induced-matchings.pdf). Claim 2 improves their general leading constant 6 to 2 and gives their suggested additive bound for $K\ge16$. Their regular case and hypercube examples are benchmarks.
- [Kapralov, thesis §3.6, Lemmas 48–49](https://theory.epfl.ch/kapralov/papers/thesis.pdf) and [Assadi, Jiang and Xiang, Definition 3.1, Theorem 1 and Appendix B](https://arxiv.org/pdf/2607.14644). Claim 3 adapts their projection and shift method. The graph growth scale is known. The row and symbol copies implement unequal side sizes with explicit cache and rate for every large $K$.
- [Cheng, Huang, Wu and Wang, introduction and conclusion](https://arxiv.org/pdf/2510.22145) describe an ordered-subset converse. [Duc, Shao and Xing, Theorem 1.4 and §4](https://arxiv.org/pdf/2002.11383) allow the cache ratio to vary in their polynomial near-optimal comparison.
- [Pratt, Theorem 1.3 and Lemma 2.1](https://arxiv.org/pdf/2502.02455) relate polynomial growth for ordered and ordinary induced matchings. [An Unconditional Space-Approximation Lower Bound for Semi-Streaming Matching, §2](https://arxiv.org/pdf/2610.36577) records the linear-size matching construction used in streaming.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

---
problem: explicit-list-decodable-binary
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The December 8 attempt left one question open: what happens if multilevel concatenation is combined with multi-threshold list recovery? This file answers it for the natural successive decoder with nested random inner codes.

- **Level formula.** Write $u=h^{-1}(1-\cdot)$. A level that occupies inner-rate interval $[b,e]$ and carries binary rate $R$ is safe at radius $p$ exactly when
  $$Q(R;b,e)=R\int_{b+R}^{e}\frac{u(x)}{(x-b)^2}\,dx>p .$$
- **The architecture's rate.** Its rate $M(p)$ is the supremum of $\sum_k R_k$ over partitions of $[0,1]$ into such levels.
- **Main result.** $M(p)$ is strictly larger than the Blokh–Zyablov (BZ) rate at **every** radius $p\in(0,1/2)$. The single-outer-code multi-pass limit $R_P$ of the earlier attempts beat BZ only on $[0.11,1/2)$.
- **Upper bounds.** The following holds, so the combination stays strictly below capacity:
  $$M(p)\le c(p)-2p\,(c(p)-R_P(p))<c(p).$$
  At radius $1/2-\varepsilon$ it still reaches only $(1/4+o(1))$ of capacity, so adding levels does not move the high-noise barrier.
- **Numerics.** Numerically the optimal profile has two phases: infinitely many thin BZ levels at the bottom, then one thick multi-pass level at the top. Splitting stops paying above $p^*\approx0.2766$.
- **Reduction.** Explicit outer codes that are list-recoverable in polynomial time at capacity, from input lists of size $q^{\lambda}$, would give explicit binary codes beating BZ at every radius.

The stated problem (rate $1-h(p)-\varepsilon$) is not resolved.

## Approach

Earlier attempts each give an exact limit for one decoding architecture:

- [`2026-12-03-codex-attack-explicit-list.md`](2026-12-03-codex-attack-explicit-list.md): one outer code with several hard list-recovery passes. Its limit is $P(R)$, and $R_P$ is the inverse.
- [`2026-12-12-codex-scheduled.md`](2026-12-12-codex-scheduled.md): successive multilevel decoding with local lists of size $2^{o(m)}$. Its limit is BZ in the infinite-depth limit, and the file proves a converse.
- [`2026-12-08-claude-opus-5-5-multipass-vs-bz.md`](2026-12-08-claude-opus-5-5-multipass-vs-bz.md): shows $R_P>R_{BZ}$ only on $[0.11,1/2)$. Its Dead Ends list the combination of the two architectures as open: "I did not find a clean limit formula".

The codex-scheduled converse charges exponential local lists only through the loose term $\sum_j\log\ell_j/m$. That leaves room above BZ, and this file shows the room is real.

The key observation is that the per-level analysis decouples. An adversary defeats a successive decoder by defeating **one** level. So each level must be safe on its own, and the rate is a maximum over partitions of a sum of per-level optima.

**Notation.**
- $h$ is binary entropy, $c(t)=1-h(t)$, and $u=c^{-1}$ maps $[0,1]\to[0,1/2]$.
- $f(x)=1-p/u(x)$.
- $R_{BZ}(p)=\int_0^{c(p)}f(x)\,dx$ is the BZ integral form (Guruswami–Rudra 2009, eq. (3)).
- $R_P(p)=\sup\{R:P(R)>p\}$, where $P(R)=R\int_R^1u(x)x^{-2}dx$.

## Claims

**The architecture $\mathcal M$.** It has the following ingredients.

- **Partition and rates.** A partition $0=x_0<x_1<\dots<x_s\le1$ (widths $d_k=x_k-x_{k-1}$) and level rates $R_k\in[0,d_k)$.
- **Inner code.** An $\mathbb F_2$-linear inner map $G:\mathbb F_2^{x_sm}\to\mathbb F_2^m$. Row $k$ carries $d_km$ input bits, and $A_k=G(\text{rows }1..k)$ has rate $x_k$.
- **Outer codes.** Outer code $k$ is over the alphabet $\mathbb F_2^{d_km}$, with binary rate $R_k$.
- **Decoding order.** Decoding runs in the order $k=s,s-1,\dots,1$ and branches over all candidates. At level $k$ the rows above $k$ are known on the branch.
- **Passes.** Level $k$ runs a constant number of passes. Pass $(k,t)$ forms the local list
  $$\{\text{row-}k\text{ part of }v:\ v\in\mathbb F_2^{x_km},\ \Delta(Gv+\text{known part},y_i)\le tm\}$$
  in each block $i$. It then runs list recovery of outer code $k$ at the capacity agreement threshold for that list size.
- **Special cases.** One level with $x_1=1$ is the multi-pass architecture of the December 3 and December 8 files. One pass per level with $t<u(x_k)$ is GR09 multilevel concatenation.

1. **[proved]** (Level formula.) For $0\le b<e\le1$ and $0<R<e-b$, the cheapest block-noise profile that makes every pass of a level $[b,e]$ with rate $R$ fail, as computed in Claim 2, has mean relative error
   $$\int_0^{1/2}\Bigl(1-\frac{R}{\min(c(t),e)-b}\Bigr)_+dt\;=\;Q(R;b,e)=R\int_{R}^{e-b}\frac{u(b+y)}{y^2}\,dy .$$
   - $Q$ is continuous and strictly decreasing in $R$, and non-decreasing in $e$.
   - $Q(R;b,e)\le Q(R;0,1)=P(R)$.
   - $Q(R;b,e)\le u(b+R)(1-R/(e-b))$.

   Define $R^*(b,e)=\sup\{R:Q(R;b,e)>p\}$ (or $0$) and
   $$M(p)=\sup_{s,\ 0=x_0<\dots<x_s\le1}\ \sum_{k=1}^sR^*(x_{k-1},x_k).$$

2. **[sketch]** (Combinatorial achievability.) Every rate below $M(p)$ is achieved by $\mathcal M$ with:
   - $m=\Theta(\log N)$;
   - an inner code found deterministically in time $2^{O(m)}$;
   - random outer codes;
   - constantly many passes;
   - a successive list decoder that keeps every codeword within binary radius $pmN$ and has total list size $2^{o(mN)}$.

   If the outer codes are random **nonlinear** codes, the outer output lists can be taken polynomial in $N$.

3. **[proved]** ($\mathcal M$ beats BZ everywhere.) For every $p\in(0,1/2)$, $M(p)>R_{BZ}(p)$. Explicitly, put $\kappa=1/\log_2((1-p)/p)$. Then for all small $\delta>0$,
   $$M(p)\ \ge\ R_{BZ}(p)+\Bigl(\frac{\kappa}{4p}-o(1)\Bigr)\delta^2 .$$
   The profile achieving this has BZ thin levels on $[0,c(p)-\delta]$ and one thick level $[c(p)-\delta,1]$. Trivially $M(p)\ge R_P(p)$ as well (one level $[0,1]$).

4. **[proved]** (Strictly below capacity.)
   $$M(p)\le c(p)-2p\bigl(c(p)-R_P(p)\bigr)<c(p),$$
   using $R_P(p)<c(p)$ from the attack file.

5. **[proved]** (High noise: still a quarter of capacity.) As $\varepsilon\to0$,
   $$M(1/2-\varepsilon)=R_P(1/2-\varepsilon)+O(\varepsilon^3)\sim\frac{\varepsilon^2}{2\ln2}\sim\frac14\,c(1/2-\varepsilon).$$

6. **[heuristic — floating-point numerics]** (Shape of the optimum and values.)
   - A DP over all grid partitions of mesh $1/30$, at 8 radii in $[0.01,0.45]$, always selects thin levels of width $1/30$ at the bottom and one thick level ending at $1$.
   - The two-phase value $M_2(p)=\max_b[\int_0^bf+R^*(b,1)]$ is tabulated below.
   - $M_2(p)>R_P(p)$ exactly when $p<p^*\approx0.2766$, the root of $\phi'(0)=(1-2p)+\partial_bR^*(0,1)$.
   - For $p\ge p^*$ the DP returns the single level $[0,1]$.

7. **[proved]** (Reduction.) Fix $p$, a partition and rates as in Claim 2. Suppose that for each level $k$ there is an explicit outer family over $\mathbb F_{2^{d_km}}$, with $m=\Theta(\log N)$, having:
   - binary rate $\ge R_k$;
   - a polynomial-time encoder;
   - a polynomial-time algorithm for each pass. Given arbitrary input lists of size at most $q_k^{\lambda}$, it outputs a polynomial-size list containing every codeword that agrees with the lists on at least $\bigl(\tfrac{R_k}{d_k(1-\lambda)}+\eta\bigr)N$ positions.

   Then the concatenated binary code is list-decodable in polynomial time at radius $p$ with polynomial list size. Its rate is $\sum_kR_k$, which can be taken above $R_{BZ}(p)$ at every $p$ by Claim 3. Combinatorially such outer codes exist with polynomial output lists (Claim 2). Explicitly, no known family meets this at $\lambda>0$ constant (see Dead ends).

8. **[conjectural]** $M(p)$ is the exact limit of $\mathcal M$: no choice of inner code (linear or not) and outer codes does better with this successive pass structure. I believe the codex-scheduled entropy-decrement converse can be extended with exponential local lists, replacing the term $\sum_j\log\ell_j/m$ by the per-pass rate accounting of Claim 1. I have not done it.

## Details

### Claim 1

**The local list at pass $(k,t)$.** Let $b=x_{k-1}$ and $e=x_k$. The local list has size at most $2^{m(e-c(t)+o(1))}$ when $c(t)\le e$ (Claim 2 constructs such inner codes), and $O(1)$ when $c(t)>e$. In the alphabet $\mathbb F_2^{(e-b)m}$ this list has relative size $q_k^{\lambda}$ with
$$1-\lambda=\frac{\min(c(t),e)-b}{e-b}.$$

**The agreement threshold.** The list-recovery capacity relation, eq. (1) of the attack file, requires agreement fraction
$$g/N\ \ge\ \frac{R/(e-b)}{1-\lambda}=\frac{R}{\min(c(t),e)-b}$$
(take $+o(1)$ for achievability).

**Fraction of blocks covered.** Let $F(t)$ be the fraction of blocks whose relative error is at most $t$. The pass sees the true row-$k$ symbol on at least $NF(t)$ blocks. All passes fail exactly when $F(t)<R/(\min(c(t),e)-b)$ for every pass $t$. With a continuum of passes, the cheapest such profile sets $F$ equal to the bound, capped at $1$. Its mean is $\int_0^{1/2}(1-F)\,dt$, which is the first expression.

**Change of variables.** Substitute $x=c(t)$, so $dt=-u'(x)\,dx$. The integrand vanishes when $c(t)\le b+R$. On $x\ge e$ it equals $1-R/(e-b)$ and contributes $(1-R/(e-b))\,u(e)$. On $[b+R,e]$, integrate by parts:
$$\int_{b+R}^e\Bigl(1-\frac{R}{x-b}\Bigr)(-u'(x))\,dx=-\Bigl(1-\frac{R}{e-b}\Bigr)u(e)+R\int_{b+R}^e\frac{u(x)}{(x-b)^2}dx .$$
The boundary term at $b+R$ vanishes. Adding the two pieces gives $Q$.

**Consistency checks.**
- $b=0$, $e=1$ gives $P(R)$ (Dec 8, Claim 1).
- As $e-b=d\to0$ with $R=rd$, $Q\to u(b)(1-r)$. This is the GR09 level condition $r<1-p/u(b)$.

**Properties of $Q$.**
- *Monotonicity in $R$:* the first form has an integrand that is non-increasing in $R$, and strictly decreasing on a set of positive measure.
- *Monotonicity in $e$:* the second form has a non-negative integrand on an interval that grows with $e$.
- *$Q(R;b,e)\le Q(R;0,1)$:* use $u(b+y)\le u(y)$ ($u$ is decreasing) together with monotonicity in $e$.
- *The last bound:* $u(b+y)\le u(b+R)$ for $y\ge R$, and $R\int_R^d y^{-2}dy=1-R/d$.

### Claim 2 (sketch)

Fix the partition, rates with $Q(R_k;x_{k-1},x_k)>p$, and some slack. Shrinking $x_s$ to $\min(x_s,1-\eta)$ changes $R^*$ continuously, so assume $x_s<1$.

**Inner code.**
- Take $G$ with i.i.d. uniform generator columns $g_1,\dots,g_{x_sm}$, ordered row $1$ first.
- For each $t$ in a finite mesh, let $D_t$ be the span of the first $\lfloor(c(t)-\delta)m\rfloor$ generators.
- **Ball bound for $D_t$.** A set of more than $2^{J-1}$ message vectors of $D_t$ whose images lie in one radius-$tm$ ball contains $J$ linearly independent messages. Their images are independent and uniform. A union bound over $2^m$ centres and $2^{(c(t)-\delta)mJ}$ tuples gives failure probability at most $2^{m(1-\delta J+o(1))}$. This is $o(1)$ for $J>1/\delta$; the argument is that of [`2026-12-02-codex-open-codes.md`](2026-12-02-codex-open-codes.md), Claim 1.
- **Consequence for $A_k$.** Write messages of $A_k$ as $(v',v'')$ with $v'$ the $D_t$ part. For every $k$ with $x_k\ge c(t)-\delta$, each ball of radius $tm$ contains at most $2^{J-1}\cdot2^{x_km-\lfloor(c(t)-\delta)m\rfloor}$ messages of $A_k$.
- **Constant lists below $u(x_k)$.** Apply the same argument with $D=A_k$ itself at radii $t<u(x_k)$ (mesh points below $u(x_k)-\delta'$). It gives constant lists.
- **Injectivity.** $G$ is injective with probability $1-2^{-\Omega(m)}$.
- **Derandomization.** Since $m=\Theta(\log N)$, conditional expectations over the generator columns, as in codex-scheduled §2, fix $G$ in time $2^{O(m)}=\mathrm{poly}(N)$.

**Outer code $k$.**
- Take a random $\mathbb F_{q_k}$-linear code ($q_k=2^{d_km}$) of rate $r_k=R_k/d_k$.
- With $m=\lfloor\tfrac12\log_2N\rfloor$, the list sizes are at most $q_k\le\sqrt N$.
- The argument of the attack file, Claim 2, gives list bounds $q_k^{O(q_k)}=2^{o(mN)}$ at every threshold $g\ge(r_k/(1-\lambda)+\eta)N$.
- **Nonlinear variant.** For random nonlinear outer codes, the usual union bound gives output $O(\ell/\eta)$. Over at most $q^{\ell N}$ list tuples, $(L+1)$ codewords match with probability at most $(2^N(\ell/q)^{g})^{L+1}$. The exponent is negative once $(L+1)\eta(1-\lambda)>\ell$. This is polynomial in $N$.

**Covering.** Fix a codeword within distance $pmN$ and consider the branch on which the rows above $k$ are correct.
- If every pass of level $k$ fails, then $F(t_j)<g_j/N$ at every mesh point.
- Since $F$ is non-decreasing, the mean block error is at least the lower Riemann sum $\sum_j(t_j-t_{j-1})(1-g_j/N)_+$. As the mesh, $\delta$ and $\eta$ go to zero, this sum tends to $Q(R_k;x_{k-1},x_k)>p$.
- That contradicts the radius. So the true row is in some pass's output, and the true branch survives every level.

**List size.** There are $s$ levels, each with $O(1)$ passes and lists of size $2^{o(mN)}$ (or $\mathrm{poly}(N)$), so the product is $2^{o(mN)}$ (or $\mathrm{poly}(N)$).

**Why [sketch].** Every ingredient is proved in the cited files. The assembly with nested prefix subspaces and per-level meshes is written out here only at the level above. I have not checked the $o(\cdot)$ bookkeeping line by line.

### Claim 3

**Thin levels.** For any level, $Q(R;b',e')\ge u(e')(1-R/d)$, because $u(b'+y)\ge u(e')$ on the range of integration. So $R=d(f(e')-\eta)$ is safe, and $R^*(b',e')\ge d\,f(e')$. Partitions of $[0,b]$ with mesh $\to0$ give right Riemann sums tending to $\int_0^bf$. Hence, for any $b\in[0,c(p)]$,
$$M(p)\ \ge\ \int_0^bf+R^*(b,1).$$

**Convexity of $u$.** We have $u'=-1/h'(u)$ and $u''=h''(u)u'/h'(u)^2>0$. So $u$ is convex and $|u'|$ is decreasing in $x$.

**Gain from the thick level.** Let $b=c(p)-\delta$ and $\kappa=|u'(c(p))|=1/\log_2((1-p)/p)$.
- By the tangent line at $c(p)$, $u(b+y)\ge p+\kappa(\delta-y)$ for all $y$.
- Dropping the non-negative part $y>\delta$:
  $$Q(R;b,1)\ \ge\ R\int_R^\delta\frac{p+\kappa(\delta-y)}{y^2}dy=p-\frac{pR}{\delta}+\kappa(\delta-R)-\kappa R\ln\frac{\delta}{R}.$$
- With $R=\theta\delta^2$ and $\theta=3\kappa/(4p)$, this gives $Q-p\ge\kappa\delta/4-O(\delta^2\log(1/\delta))>0$ for small $\delta$.
- So $R^*(b,1)\ge\tfrac{3\kappa}{4p}\delta^2$.

**Loss from the missing thin levels.** On $[b,c(p)]$ we have $u\ge p$, so $f=(u-p)/u\le(u-p)/p$. By convexity, $u-p$ lies below its chord, so
$$\int_b^{c(p)}f\le\frac{(u(b)-p)\,\delta}{2p}\le\frac{\kappa_b\,\delta^2}{2p},\qquad \kappa_b=|u'(b)|\to\kappa .$$

**Net gain.** $M(p)-R_{BZ}(p)\ge R^*(b,1)-\int_b^{c(p)}f\ge(\tfrac{3\kappa}4-\tfrac{\kappa_b}2)\tfrac{\delta^2}{p}=(\tfrac{\kappa}{4p}-o(1))\delta^2$.

Taking $\theta\uparrow\kappa/p$ improves the constant to $\kappa/(2p)$. The gain is linear in the extra rate $R^*$ but quadratic in the BZ loss. The thick level beats the BZ tail near $c(p)$ for the same reason that list recovery with large lists beats a hard threshold close to the inner-code radius.

### Claim 4

Take any partition and let $K$ be the last level with $x_{K-1}<c(p)$.

- **Levels above $K$.** They have $x_{k-1}\ge c(p)$. Then $Q\le u(x_{k-1}+R)<p$, so $R^*=0$.
- **Levels below $K$.** By the last bound in Claim 1, $p<Q\le\tfrac12(1-R_k/d_k)$, so $R_k<(1-2p)d_k$. These levels lie in $[0,x_{K-1}]$, so together they contribute at most $(1-2p)x_{K-1}$.
- **Level $K$, bound 1.** $Q>p$ forces $u(x_{K-1}+R_K)>p$, so $R_K<c(p)-x_{K-1}$.
- **Level $K$, bound 2.** $Q(R;b,e)\le P(R)$ gives $R_K\le R_P(p)$.

Write $b=x_{K-1}$. Then
$$\sum_kR_k\le(1-2p)b+\min(R_P,c-b).$$
This piecewise-linear function of $b$ peaks at $b=c-R_P$, with value $c-2p(c-R_P)$. The inequality $R_P(p)<c(p)$ is in the attack file (Claim 2 there: $P(R)<u(R)$).

### Claim 5

By Claim 4, $M\le(1-2p)c(p)+2pR_P\le R_P+(1-2p)c(p)$. At $p=1/2-\varepsilon$ the last term is $2\varepsilon\,c(1/2-\varepsilon)=O(\varepsilon^3)$, by the bound (B) of the Dec 8 file. Together with $M\ge R_P$ and Dec 8 Claims 3–4 ($R_P(1/2-\varepsilon)\sim\varepsilon^2/(2\ln2)$, while capacity is $\sim2\varepsilon^2/\ln2$), this gives the claim.

### Claim 6 (numerics)

`code/multilevel_multipass_float.py` (library) and `code/multilevel_multipass_table.py` (driver; output in `code/multilevel_multipass_table.log`).

- **Method.** $u$ is tabulated on $2\cdot10^5$ log-spaced points and interpolated. $Q$ uses a $2000$-point geometric trapezoid rule, and $R^*$ uses 50 bisection steps.
- **DP.** Exhaustive over grid partitions with mesh $1/30$ and $1/60$.
- **Two-phase value.** $M_2$ maximizes $\phi(b)=\int_0^bf+R^*(b,1)$ over a 200-point grid, then refines by ternary search.

| $p$ | $M_2$ | $b^*$ | $R_{BZ}$ | $R_P$ | cap | $M_2/$cap | $R_{BZ}/$cap |
|---|---|---|---|---|---|---|---|
| 0.0001 | 0.992616 | 0.9974 | 0.992526 | 0.955833 | 0.998527 | 0.9941 | 0.9940 |
| 0.001 | 0.956038 | 0.9802 | 0.955357 | 0.875689 | 0.988592 | 0.9671 | 0.9664 |
| 0.01 | 0.782495 | 0.8645 | 0.777947 | 0.670222 | 0.919207 | 0.8513 | 0.8463 |
| 0.05 | 0.460183 | 0.5458 | 0.445595 | 0.397310 | 0.713603 | 0.6449 | 0.6244 |
| 0.10 | 0.274032 | 0.2949 | 0.252406 | 0.249570 | 0.531004 | 0.5161 | 0.4753 |
| 0.15 | 0.170099 | 0.1338 | 0.144952 | 0.162658 | 0.390160 | 0.4360 | 0.3715 |
| 0.20 | 0.106548 | 0.0409 | 0.080803 | 0.105219 | 0.278072 | 0.3832 | 0.2906 |
| 0.25 | 0.065726 | 0.0037 | 0.042255 | 0.065684 | 0.188722 | 0.3483 | 0.2239 |
| 0.30 | 0.038333 | 0 | 0.019839 | 0.038333 | 0.118709 | 0.3229 | 0.1671 |
| 0.40 | 0.008205 | 0 | 0.002152 | 0.008205 | 0.029049 | 0.2825 | 0.0741 |
| 0.49 | 0.000073 | 0 | 0.000002 | 0.000073 | 0.000289 | 0.2533 | 0.0067 |

**Observations.**
- **Improvement over $\max(R_{BZ},R_P)$:**
  - $+3.3\%$ at $p=0.05$;
  - $+8.6\%$ at $p=0.10$ (where BZ and $R_P$ nearly tie);
  - $+4.6\%$ at $p=0.15$;
  - $+1.3\%$ at $p=0.20$.
- **Low noise.** The redundancy $1-M_2$ is about $2\%$ smaller than $1-R_{BZ}$. The ratio $(1-M_2)/(1-R_{BZ})$ is $0.988$ at $p=10^{-4}$ and $0.971$ at $p=0.1$. So the improvement is a constant factor, not an order of magnitude.
- **Split slope.** $\phi'(0)=0.186$, $0.096$, $0.035$, $-0.032$ at $p=0.1$, $0.2$, $0.25$, $0.3$. Its root is at $p^*\approx0.27658$. A forward difference with step $10^{-4}$ gives $0.092$ at $p=0.2$ and $-0.036$ at $p=0.3$, which matches in sign and roughly in size.
- **DP structure (logged, mesh $1/30$).**
  - $p=0.05$: $0.45589$, with 16 thin levels and the top level $[0.533,1]$.
  - $p=0.1$: $0.27112$, top level $[0.267,1]$.
  - $p=0.2$: $0.10588$, one thin level and top $[0.033,1]$.
  - $p=0.3$: $0.03833$, the single level $[0,1]$.
  - An interactive run at mesh $1/60$ gave $0.45798$ at $p=0.05$ (33 levels) and the single level at $p=0.3$. Both values lie below the thin limit $M_2$, as expected for finite levels.

None of these numbers is certified. Claims 3–5 do not depend on them.

## Verification

- Claims 1, 3, 4 and 5 are elementary calculus, with every step written above. Claim 1's closed form reduces to Dec 8 Claim 1 at $(b,e)=(0,1)$, which that file checked against quadrature at seven rates. The code computes $R_P$ through $Q(\cdot;0,1)$ and reproduces Dec 8's $R_P$ table (0.670 / 0.397 / 0.250 / 0.163 / 0.105 / 0.0383 / 0.0082) and BZ values (0.778 / 0.446 / 0.252 / 0.145 / 0.081 / 0.0198 / 0.00215).
- Claim 3's lower bound is analytic. It is consistent with the table: $M_2-R_{BZ}>0$ at all 14 radii.
- Claim 2 is a sketch assembled from the attack file's Claim 2, the open-codes file's Claim 1, and the codex-scheduled construction.
- **No Lean.** The claims are statements about integrals of $h^{-1}$. The repository's Lean base has no such calculus, so a faithful formalization was not attempted. No formal resolution is claimed.
- **Novelty check.**
  - Searches: "explicit binary list-decodable codes beyond Blokh-Zyablov bound efficient list decoding multilevel concatenation list recovery"; "list recovery capacity input list size ... large input lists linear codes output list size". Results: only GR09 and its thesis chapter for binary explicit trade-offs; Li–Shagrithaya (arXiv:2502.13877, APPROX/RANDOM 2025) for list recovery of linear codes.
  - **Li–Shagrithaya, details.** They show random linear codes over alphabets $q\ge\ell^{\Omega(1/\varepsilon)}$ are list-recoverable to capacity with output $(\ell/\varepsilon)^{O(\ell/\varepsilon)}$. They also show that linear codes need $L\ge\ell^{\Omega(R/\varepsilon)}$. Both statements are from the abstract and search summary; I did not read the proofs.
  - **What the Li–Shagrithaya results imply here.** The lower bound $\ell^{\Omega(R/\varepsilon)}$ is still polynomial when $\ell=\mathrm{poly}(N)$. So Claim 7's polynomial-output target is not excluded for linear outer codes. Their alphabet condition does not cover $\ell=q^{\lambda}$, though.
  - Earlier files: the earlier repository files (Dec 3, Dec 8, Dec 12) contain neither the combined formula nor the comparison.
  - I found no source that analyses multilevel concatenation with exponential-size local lists at each level.

## Dead ends

- **Explicit outer codes for Claim 7.** The obstruction recorded in Dec 8 (Claim 9 and Dead ends) applies unchanged. Folded RS, multiplicity and subspace-design codes list-recover at capacity only when $q\ge\ell^{\Omega(1/\varepsilon)}$. Here $\ell=q^{\lambda}$ with constant $\lambda>0$ on the thick level. GS-type RS list recovery needs agreement $\sqrt{\ell R}$. Whatever beats BZ in Claim 3 sits entirely on the thick level, which needs exactly this regime. Thin levels need only constant lists, which is why GR09 is explicit.
- **Approaching capacity by more levels.** Claim 4 shows that no partition helps beyond $c(p)-2p(c(p)-R_P(p))$. Claim 5 shows that at high noise the multilevel part adds only $O(\varepsilon^3)$. The quarter-capacity barrier of the single-outer architecture is robust to multilevel nesting. Any route to capacity must change something more basic: soft information across levels, adaptive level order (left open in codex-scheduled), or non-successive joint decoding.
- **Thick levels in the middle.** The DP never chose a thick level below the top. A thick level $[b,e]$ with $e<1$ wastes the inner rate above $e$ at the passes where $c(t)>e$, because there $\min(c(t),e)$ caps the effective rate. I did not prove that a single top thick level is optimal; Claim 6 is numerical only.

## References

- Prior attempts:
  - [`2026-12-02-codex-open-codes.md`](2026-12-02-codex-open-codes.md): independent-tuple list bound, used in Claim 2.
  - [`2026-12-03-codex-attack-explicit-list.md`](2026-12-03-codex-attack-explicit-list.md): $P(R)$, eq. (1), covering argument and random outer list recovery.
  - [`2026-12-03-codex-wave-explicit-list.md`](2026-12-03-codex-wave-explicit-list.md).
  - [`2026-12-06-claude-opus-5-5-literature-and-advice.md`](2026-12-06-claude-opus-5-5-literature-and-advice.md).
  - [`2026-12-08-claude-opus-5-5-multipass-vs-bz.md`](2026-12-08-claude-opus-5-5-multipass-vs-bz.md): closed form of $P$, high-noise constants, bound (B), open combination question.
  - [`2026-12-12-codex-scheduled.md`](2026-12-12-codex-scheduled.md): multilevel converse for small lists and the explicit construction.
- V. Guruswami and A. Rudra, "Better binary list-decodable codes via multilevel concatenation," *IEEE Trans. Inf. Theory*, 55(1):19–26, 2009, eqs. (2)–(3). [Author copy](https://www.cs.cmu.edu/~venkatg/pubs/papers/BZ-ld.pdf).
- R. Li and N. Shagrithaya, "Near-optimal list-recovery of linear code families," APPROX/RANDOM 2025, [arXiv:2502.13877](https://arxiv.org/abs/2502.13877) (abstract only).

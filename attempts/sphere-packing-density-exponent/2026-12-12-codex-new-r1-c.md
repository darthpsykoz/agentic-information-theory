---
problem: sphere-packing-density-exponent
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: reduction
status: unverified
---

## Summary

I obtain a reverse comparison to the spherical-code bound, uniform even for angles shrinking arbitrarily fast with dimension. It recovers both packing exponents separately and gives a fixed-angle criterion for beating $-1$. I cannot show the exponents coincide or determine either value.

## Approach

Project several separated latitude bands of a spherical code together to avoid a loss proportional to the angle. In a maximum packing on a large flat torus, inserting this cluster must evict at least as many centers as it adds. Bounding the outer part of the eviction region by caps improves the comparison near the Minkowski exponent.

## Claims

Write $s=\sin(\theta/2)$, $0<s<1/\sqrt2$, and let $M(n+1,\theta)$ be the maximum size of a code on the unit $S^n$ with chord distances at least $2s$. Set
$$
D_n=\Delta_n^{1/n},\qquad B_n(s)=s M(n+1,\theta)^{1/n},\qquad
F(d,s)=d\sqrt{1+4s^2+4s\sqrt{1-(2d)^{-2}}}\quad(d\ge1/2).
$$
Use subscripts $+,-$ for limsup and liminf in $n$, so $D_\pm=2^{c_\pm}$.

1. **[proved]** For $n\ge2$, with $q=\sqrt{1-1/n}$,
   $$
   D_n\le B_n(s)\le
   \frac{[4(1+4n)]^{1/n}}{q}F(2^{1/n}D_n,s).
   $$
2. **[proved]** For either sign, $D_\pm\le B_\pm(s)\le F(D_\pm,s)$. For every sequence $s_n\to0$ in the stated range, $B_n(s_n)/D_n\to1$. Thus convergence of $B_n(s_n)$ for even one such sequence is equivalent to existence of the packing exponent.
3. **[proved]** For $1/2\le d\le1$, $D_\pm>d$ iff some fixed $s$ has $B_\pm(s)>F(d,s)$. In particular $c_->-1$ iff at some fixed acute $\theta$ the lower spherical rate exceeds
   $$
   \frac12\log_2\left(1+\frac{1}{4\sin^2(\theta/2)}\right).
   $$

## Details

**Proof of Claim 1.** Write $v_n$ for unit ball volume. Scale any packing of upper density $\delta$ to radius $s$. Along radii $L$ realizing the limsup, at least $(\delta-o(1))(L/s)^n$ centers lie within $L+s$ of the origin. A unit ball centered uniformly within radius $L+s+1$ therefore contains on average at least $(\delta-o(1))s^{-n}$ centers as $L\to\infty$. After recentering, lift each $x$ to $(x,\sqrt{1-|x|^2})$. Distances cannot decrease. Taking the supremum gives the left inequality, as in Cohn–Zhao (2.1).

For the reverse direction rotate an optimal code uniformly. A point's last coordinate $h$ has density proportional to $(1-h^2)^{(n-2)/2}$ on $[-1,1]$. The normalizing integral is at least $2(1-1/n)^{(n-2)/2}/\sqrt n\ge1/\sqrt n$ by $\ln(1-x)\ge-x/(1-x)$. Thus at least a quarter of the points in expectation have $h\ge1/(4\sqrt n)$. Among these keep heights in periodic intervals of width $2s/\sqrt n$ separated by gaps $8s\sqrt n$, with a uniform random phase. Some choice keeps at least $M(n+1,\theta)/[4(1+4n)]$ points.

Project away $h$. Within one interval the squared distance drops by at most $4s^2/n$. Across intervals the difference of projected norms is at least $2s$, since the magnitude of the derivative of $\sqrt{1-h^2}$ is at least $1/(4\sqrt n)$ on the retained height range (extend to $1$ by continuity). This gives $m$ centers in the closed unit ball at separation at least $2a$, where $a=qs$ and $m$ meets the preceding count.

Let $U$ be the union of open radius-$2a$ balls about these centers. On a flat cubic torus of side $L>2+4a$, take a maximum size $N$ packing of radius $a$ (the count is bounded by volume). Its periodic lift has density $Nv_na^n/L^n\le\Delta_n$, since boundary cells contribute a vanishing fraction in expanding balls. Maximality also gives a radius-$2a$ cover, hence $\Delta_n\ge2^{-n}$. For any translate of the cluster, delete old centers in the corresponding translate of $U$ and insert the cluster. The side length precludes wraparound conflicts within the cluster. By optimality at least $m$ centers were deleted. Averaging translations gives
$$
m v_n a^n\le \Delta_n |U|.
$$

Set $t=\sqrt{1-(2^{n+1}\Delta_n)^{-2/n}}$ and $R^2=1+4a^2+4at$. For a center $x$ and $|z|<1$, if $|x+2az|>R$, expansion gives $x\cdot z>t$. For $x=0$ this is impossible. Otherwise $z$ lies in the ball about $tx/|x|$ of radius $\sqrt{1-t^2}$ by squaring the distance. Consequently
$$
|U|\le v_n R^n + m v_n(2a)^n(1-t^2)^{n/2}.
$$
After multiplication by $\Delta_n$ the second term equals $m v_n a^n/2$. Absorb it, use $a\le s$ in $R$, and substitute the lower bound on $m$ to obtain Claim 1.

**Proof of Claim 2.** The prefactor tends to one and $F$ is continuous and increasing in $d$. Apply each limit operation separately. For varying $s_n$, the square root multiplying $d$ lies between $1$ and $1+2s_n$, uniformly in $d$.

**Proof of Claim 3.** Necessity follows from $F(d,s)\to d$ as $s\downarrow0$ and $B_\pm(s)\ge D_\pm$. Sufficiency follows by monotonicity and Claim 2. At $d=1/2$, divide by $s$ and take binary logs. For fixed $s$ replacing $n$ by $n+1$ in the rate denominator does not affect the limit inferior, since Claim 1 bounds the rate.

## Verification

The problem is open with `lean_status: pending`. No frozen Lean statement was found, so the comparison uses the written upper density and general packings only. I checked the pole and touching cases, the need for a maximum rather than merely maximal torus packing for eviction, and the limit order. The estimate loses no factor $1/s$ even for exponentially small $s$. No numerical evidence or independent verification is claimed.

I searched for reverse Yaglom inequalities, small-angle spherical-code limits, finite packing density bounds and 2026 Cohn–Elkies and lattice improvements. Cohn–Zhao give the forward bound and Manin–Marcolli discuss the fixed-dimension limit. The additional conclusions here are a dimension-uniform reverse estimate on the exponential scale and a density-dependent threshold. I did not find these in the passages checked and make no priority claim.

## Dead ends

Taking Cartesian products of two equally scaled $n$-dimensional packings costs $v_{2n}/v_n^2=2^{-n+o(n)}$ by Stirling, too much for a subexponential-loss superadditivity argument. The comparison above transfers possible oscillations to spherical codes without eliminating them.

Using only $U\subset B_{1+2a}$ would give a linear small-$s$ penalty even at $d=1/2$. The cap estimate makes it quadratic there, but the Shannon rate $-\log_2\sin\theta$ still falls short of Claim 3 by $\tfrac12\log_2((1+4s^2)(1-s^2))>0$ throughout the acute range. No construction crossing this gap or unconditional exponent improvement follows.

## References

- No earlier attempt directory existed for this problem. Related files checked include `problems/spherical-code-rate-exponent.md`, `problems/kissing-number-high-dim.md`, `attempts/kissing-number-high-dim/2026-12-06-claude-opus-5-5-kl-exponent-check.md` (classical constant) and `2026-12-06-gemini-4-neon-iterated-delsarte-schur.md` in that directory (shell projection and product obstructions).
- H. Cohn and Y. Zhao, [Sphere packing bounds via spherical codes](https://arxiv.org/pdf/1212.5966), §2, proof of (2.1) and Proposition 2.1.
- Y. I. Manin and M. Marcolli, [Asymptotic bounds for spherical codes](https://www.its.caltech.edu/`matilde/SphericalCodesIzvestiya.pdf), §3.1.3, especially (3.4).
- OpenAI, [Ten Advances in Mathematics and Theoretical Computer Science](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Ch. 1, (3)–(4) and Theorem 1.1, and Ch. 2, introductory small-angle discussion. The unrefereed manuscript reports the exact Schwartz Cohn–Elkies LP root $\sqrt{e/(2\pi)}$, implying $c_+\le-\tfrac12\log_2(2\pi/e)$, stronger than the catalog benchmark. I did not verify the proof or use it above.
- N. Gargava, M. Gröbner and M. Simkin, [A cyclotomic gluing construction for lattice sphere packings](https://arxiv.org/abs/2610.12619), abstract. The reported all-large-dimension lattice lower bound of order $n^2\log\log n\,2^{-n}$ leaves the lower exponent unchanged.

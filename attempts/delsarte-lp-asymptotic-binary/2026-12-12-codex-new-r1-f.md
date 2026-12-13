---
problem: delsarte-lp-asymptotic-binary
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

Salmon's October preprint [S] already gives the requested limit and formula. Using its binary obstacle solution, I obtain a positive lower correction of order at least $n^{1/3}$ to the log LP value at every fixed interior distance, even with extra restrictions on the primal distribution. Both conclusions depend on unrefereed work.

## Approach

I matched the two finite programs by duality, then tried to quantify the limiting argument. Restricting to even distances makes a single peak suffice for Fourier inversion. Integrating its cubic expansion at tilt $n^{-1/3}$ gives a constant strictly below the half-mass threshold, leaving room to increase the rate.

## Claims

Write $s=1-2\delta$, $d=\lceil n\delta\rceil$, $0<\delta<1/2$. Use nats for $r(s)$. For modulus $0<k<1$ let $K,E$ be the integrals of $(1-k^2\sin^2 t)^{-1/2}$ and $(1-k^2\sin^2 t)^{1/2}$ on $[0,\pi/2]$, $q=1-k^2$, $K_c=K(\sqrt q)$ and $B=\tfrac14\ln k+qKK_c/(2\pi)$. Set
$$
(s,r(s),c)=
\begin{cases}
(2E/\pi,\tfrac12\ln2+B,1/k)&s>2/\pi,\\
(2/\pi,\tfrac12\ln2,1)&s=2/\pi,\\
(2(E-qK)/(\pi k),\tfrac12\ln2-B,k)&s<2/\pi.
\end{cases}
$$

1. **[proved]** By [S, Theorem 1.1], $\lim_n n^{-1}\log_2\mathrm{LP}(n,d)=r(s)/\ln2$.
2. **[proved]** Using [S, Theorem 4.8 and Lemma 4.13], with $a=a(s)>0$ defined below,
   $$
   \liminf_n\frac{\ln\mathrm{LP}(n,d)-nr(s)}{n^{1/3}}
   \ \ge\ r'(s)(2a)^{1/3}\ln\sqrt{3\pi/(2e)}>0.
   $$
   Every strictly smaller positive coefficient is achievable for all large $n$ by feasible distributions of mass $M$ supported on even indices with $A_i\le C M 2^{-n}\binom ni$ for $i>0$, for some fixed $C$ depending on $s$ and the coefficient.

## Details

**Claim 1.** Put $t_i=1-2i/n$, $\nu_i=2^{-n}\binom ni$, $P_j(t_i)=K_j(i)/\binom nj$. The zeroth constraint is redundant. Adding the remaining normalized moment constraints with multipliers $b_j\ge0$ to the objective gives the dual minimum $g(1)$ for $g=1+\sum_{j=1}^n b_jP_j$ satisfying $g(t_i)\le0$ for $i\ge d$. The singleton is primal feasible and $\sum_{j=0}^n\binom nj P_j(t_i)=2^n\mathbf1_{i=0}$ is dual feasible by the generating function. Strong duality identifies the value with [S, Definitions 2.1–2.2], including equality at the cutoff. Its (1.1) and Theorem 1.1 use exactly this ceiling and both limits.

**Claim 2, local expansion.** By [D], differentiation and Legendre's relation give $kB'=(E-K)K_c/\pi$, hence $r'(s)=K_c/2$ above $2/\pi$ and $kK_c/2$ below it. The two derivatives $ds/dk$ are $2(E-K)/(\pi k)<0$ and $2(K-E)/(\pi k^2)>0$, respectively. Continuity at the join and the common derivative limit $\pi/4$ give differentiability there.

Let $V_r$ be the largest subharmonic minorant of
$$
\min\{|\Re z|,r+\ln\max(|\cosh z|,|\sinh z|)\}.
$$
For $c\ne1$, [S, Definitions 4.2–4.3, Theorem 4.8 and proof of Lemma 4.13] gives that $V_{r(s)}(x+iy)$ for $x>0$ is even in $y$ and nonincreasing on $0\le y\le\pi/4$. Near zero on the right it is the real part of an odd analytic primitive $F_s$ vanishing at zero with $F_s'(0)=s$. Explicitly, writing $w=\sinh(2z)$, $L=\sqrt{c^2+w^2}$,
$$
F_s'(z)=\frac{2L}{\pi}\int_{\max(1,c)}^\infty
\frac{\sqrt{t^2-1}}{\sqrt{t^2-c^2}}\frac{dt}{t^2+w^2}
=\frac2\pi\int_0^\infty\frac{L f_c(u)}{u^2+L^2}\,du,
\quad f_c(u)=\sqrt{\max(0,1-1/(c^2+u^2))}.
$$
The first expression follows by multiplying [S, (4.3)] by $2\cosh(2z)$ and using (4.2), as in [BSC, Claim 2]. The second uses $u=\sqrt{t^2-c^2}$. Locally in $c>0$ the integrand is bounded by $O((1+u^2)^{-1})$ on a common small complex disk. Thus the Taylor coefficients are continuous through $c=1$ and remainders uniform. The potential itself varies by at most $|\Delta r|$ by translating minorants vertically, so the formulas and monotonicity extend to the join.

Define $a=[z^3]F_s$. For real $z$, substitution $u=Lv$ gives $F'_s(z)=(2/\pi)\int_0^\infty f_c(Lv)\,dv/(1+v^2)$. Since $L=c+2z^2/c+O(z^4)$, the integrand is nowhere smaller than its value at zero tilt, with increase at least a positive multiple of $z^2$ on any fixed compact interval of positive length with $cv>1$. Hence $3a>0$. In particular at $c=1$ the first integral gives $(2/\pi)\sqrt{1+w^2}\arctan(w)/w$ for the derivative, so $a=4/(9\pi)$.

**Claim 2, tail estimate.** Fix $h>0$, $s_n=s+hn^{-2/3}$, $M=\tfrac12\exp(nr(s_n))$ for large $n$. Take any dual polynomial as above with $b_j\ge0$ but no constraints on its values and with $g(1)<M$. Set $p_i=\mathbf1_{i\ \mathrm{even}}g(t_i)$, $T=\sum\nu_i|p_i|$. Since $(-1)^iP_j(t_i)=P_{n-j}(t_i)$, the coefficients of $p$ are nonnegative, sum to $g(1)$ and have constant term $(1+b_n)/2$. Thus $T\ge\sum_i\nu_i p_i=(1+b_n)/2\ge1/2$ by orthogonality and the positive mass is at least $T/2$.

For $H(z)=\sum_i\nu_i p_i e^{nt_i z}/T$, the triangle inequality gives $|H|\le e^{n|\Re z|}$. The transform of $P_j$ with weights $\nu_i$ is $\cosh^{n-j}z\sinh^j z$ by the binomial theorem. Since $g(1)/T\le 2M$, this gives the second obstacle bound $|H|\le e^{nr(s_n)}\max(|\cosh z|,|\sinh z|)^n$. Hence the subharmonic function $n^{-1}\ln|H|$ is at most $V_{r(s_n)}$.

The frequencies $n-2i$ for even $i$ differ by multiples of four. Invert on $[-\pi/4,\pi/4]$ and sum the geometric progression over even $i<d$, where $nt_i>ns$. For $x>0$,
$$
\frac1T\sum_{i<d}\nu_i|p_i|\le
\frac{2/\pi}{1-e^{-4x}}\int_{-\pi/4}^{\pi/4}
\exp\{n[V_{r(s_n)}(x+iy)-sx]\}\,dy.
$$
Take $x=\lambda n^{-1/3}$, $\lambda>0$. At $y=v n^{-1/3}$ the exponent tends to $h\lambda+a\lambda^3-3a\lambda v^2$. Indeed the real Taylor remainder after the cubic is $O(x(x^2+y^2)^2)$ by oddness and real coefficients. For small fixed $|y|\le\epsilon$ this bounds the exponent above by $O(1)-a\lambda v^2$ after shrinking $\epsilon$. Outside, monotonicity bounds it by the value at $\epsilon$, giving exponential decay in $n^{2/3}$. Gaussian integration therefore bounds the limiting upper tail fraction uniformly in $g$ by
$$
\frac{e^{h\lambda+a\lambda^3}}{2\sqrt{3\pi a\lambda^3}}.
$$
At $\lambda=(2a)^{-1/3}$ this is below $1/2$ whenever $h<(2a)^{1/3}\ln\sqrt{3\pi/(2e)}$.

**Claim 2, primal conclusion.** For such $h$, some fixed $\eta>0$ leaves at least $\eta T\ge\eta/2$ positive mass on even $i\ge d$. Impose the claimed boxes with $C=2/\eta$ and the even support. As in [BSC, Claim 1], maximizing each free coordinate in its box gives the exact dual objective
$$
g(1)+CM\sum_{i\ge d,\ i\ \mathrm{even}}\nu_i[g(t_i)]_+.
$$
The bounded primal contains the singleton. The objective is at least $M$ whether $g(1)\ge M$ or $g(1)<M$. Mixing with the singleton gives exact mass $M$, or any smaller mass $M'\ge1$ with the same relative caps since $(M'-1)/(M-1)\le M'/M$. Expand $nr(s_n)=nr(s)+hr'(s)n^{1/3}+o(n^{1/3})$ and let $h$ increase to the threshold.

## Verification

The catalog has `lean_status: pending` and no frozen statement. I checked the written LP, the parity projection including $j=n$, the strict inequality for $i<\lceil n\delta\rceil$ even when $n\delta$ is integral, the Fourier interval and geometric step, and the branch join. No numerical evidence, Lean verification or independent review. I rely on [S] without independently certifying the full preprint.

## Dead ends

Taking the supremum before inversion loses the Gaussian width $n^{-1/3}$. Keeping both peaks without parity projection doubles the displayed tail constant at $h=0$ to $2\sqrt{e/(6\pi)}>1/2$, which fails the mass test. I have no matching upper correction or sharp second term. This argument gives fractional spectra only and leaves the true code rate and stronger hierarchies unresolved.

## References

- No prior attempt for this problem. Related [BSC, 2026-12-12-codex-parallel-r1-b.md](../bsc-reliability-function/2026-12-12-codex-parallel-r1-b.md) gives capped feasibility at fixed slack and the derivative integral. [2026-12-03-codex-attack-gv.md](../gilbert-varshamov-binary/2026-12-03-codex-attack-gv.md) already cites the full rate.
- [S] Andrew Salmon, [The Rate of the Delsarte Bound for Binary Codes and Spheres](https://arxiv.org/pdf/2610.21263), v1. Checked (1.1), Theorem 1.1, Definitions 2.1–2.2, Theorems 3.3 and 3.8, (3.10), Definitions 4.1–4.3, Theorem 4.8, excerpts of the boundary and monotonicity arguments in §§4.2–4.3 and the start of §5.1. Also checked [Salmon's half-rate paper](https://arxiv.org/pdf/2609.03736), Theorem 3.4 and its fixed-slack Cauchy estimate.
- [D] NIST DLMF [§19.4](https://dlmf.nist.gov/19.4) and [§19.7](https://dlmf.nist.gov/19.7), derivative identities and Legendre's relation.
- Web searches included “2026 arxiv asymptotic Delsarte LP binary codes full solution Salmon honeycomb exact rate”, “Delsarte Salmon second order finite length asymptotics n^1/3 binary codes LP correction” and “2610.21263 finite length Delsarte bound rate second-order correction Airy”. I found no such positive correction in the sources checked. No priority claim.

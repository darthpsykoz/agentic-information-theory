---
problem: bsc-reliability-function
date: 2026-12-12
attempter: codex-parallel-r1-b
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

Assuming the binary Delsarte results of Salmon [S], I obtain the exact asymptotic Bhattacharyya energy of the full pair LP conjectured in the Dec 6 Gemini attempt. This lowers the start of the proved random-coding line from Burnashev's $R_2$ to $J(q)$ for sufficiently noisy BSCs, with a strictly positive fourth-order gain in $1/2-q$. The full conjecture remains open.

## Approach

I tried to force the Gallager converse by bounding the off-diagonal energy of every feasible spectrum. This would need to survive the small-crossover test in the Dec 3 GV reduction. Instead, duality and Salmon's concentration estimate give fractional spectra with a hard gap and simultaneous binomial upper bounds on **all** remaining shells. In the reverse direction I use Schwarz–Pick on the derivative of Salmon's potential to control the height of a hard-distance certificate below its cutoff.

## Claims

Use bits except for $\ln$. Put $z=2\sqrt{p(1-p)}$, $b=-\log_2 z$, $q=z/(1+z)$, $a=1-\log_2(1+z)$, $G(x)=bx+1-h_2(x)$, and $M=\lceil2^{nR}\rceil$. Write $J=\mathcal J$ of [S, (1.1)], $d_R=J^{-1}(R)$. Here $J$ is the continuous strictly decreasing hard-distance LP rate (see [S, Theorems 1.1, 4.8] and the Dec 2 wave3 attempt, §1). All claims use [S], an unrefereed preprint.

Let $t_i=1-2i/n$, $\nu_i=2^{-n}\binom ni$, $P_j(t_i)=K_j(i)/\binom nj$ for binary Krawtchouk polynomials. Feasibility means $A_0=1$, $A_i\ge0$, $\sum A_i=M$ and $\sum_i A_iP_j(t_i)\ge0$ for all $j$.

1. **[proved]** For $0<R<1$ and $0<d<d_R$, all large $n$ admit a feasible $A$ vanishing for $0<i<nd$ with $A_i\le 2M\nu_i$ for every $i>0$.
2. **[proved]** For every $0<R<1$, $0<z<1$,
   $$
   \lim_n -n^{-1}\log_2\min_A\tfrac12\sum_{i>0} A_i z^i
   = U:=G(\max\{q,d_R\})-R.
   $$
3. **[proved]** For $0<p<1/2$, let $k=2+\frac{3}{2b}\log_2[p^{1/3}(1-p)^{2/3}+p^{2/3}(1-p)^{1/3}]$.
   For $0<R<1-h_2(p)$ the liminf and limsup optimal average-error exponents satisfy $E_\pm(p,R)\le\max\{U,k(U+R)\}$. If $J(q)\le\min\{(1-k)a,R_{\rm crit}\}$, then $E_\pm=a-R$ on $[J(q),R_{\rm crit}]$. As $p\uparrow1/2$ this condition holds and
   $$
   R_2(p)-J(q)\sim (1/2-q)^4/\ln 2.
   $$

## Details

**Claim 1.** For $g=1+\sum_{j\ge1}c_jP_j$, $c_j\ge0$, put $L=\sum\nu_i|g(t_i)|\ge1$ and $r_g=n^{-1}\log_2(g(1)/L)$. For $0<r<1$ write $V=V_{r\ln 2}$ for [S, (3.10)], $W_r(\sigma)=V(\sigma)$ for real $\sigma\ge0$. The inputs from [S, Examples 2.8, 3.4, Theorem 4.8 and Lemma 4.13] are
$$
\sup_\eta V(\sigma+i\eta)=W_r(\sigma),\quad W_r(0)=0,\quad W_r'(0+)=1-2d_r.
$$
For $r_g\le r$, the normalized natural log modulus of $\sum_i\nu_i g(t_i)e^{n\lambda t_i}/L$ (log divided by $n$) is subharmonic and bounded by the obstacle
$\min\{|\Re\lambda|,r\ln2+\ln\max(|\cosh\lambda|,|\sinh\lambda|)\}$ by the triangle inequality and [S, (2.2)]. Thus Fourier coefficient extraction on $\lambda=\sigma+i\eta$, $0\le\eta\le\pi$, gives
$$
\nu_i|g(t_i)|\le L\exp(n[W_r(\sigma)-\sigma t_i]). \tag{1}
$$
In particular the total absolute mass on $i<nd$ is $o(L)$ exponentially for $d<d_r$, by taking a small fixed $\sigma>0$. This is uniform in $g$.

Maximize total mass with $A_0=1$, the indicated zeros and caps, and the moment inequalities. Finite LP duality gives the minimum over $g$ above of
$$
g(1)+2M\sum_{i\ge nd}\nu_i[g(t_i)]_+ .
$$
Indeed adding the moments with multipliers $c_j$ and maximizing each box variable gives this dual. The singleton is feasible and the boxes are bounded. If $g(1)<M$, choose $R<r<J(d)$ so $r_g\le r$ eventually. The sum is at least $(L+1)/2-o(L)$ since $\sum\nu_i g(t_i)=1$. Hence the objective is at least $M$ in either case. Mix with the singleton to obtain exact mass.

**Claim 2, analytic estimate.** For $r\ne1/2$ I show
$$
W_r(\sigma)\le\ln(\cosh\sigma+s\sinh\sigma),\qquad s=1-2d_r. \tag{2}
$$
The obstacle is 1-Lipschitz in the complex plane since the active logarithm has gradient norm $|\tanh\lambda|$ or $|\coth\lambda|$, respectively at most one on its active region. Translation of subharmonic minorants, subtracting the translation length, gives the same property for $V$.

In the half-strip $\Re\lambda>0$, $|\Im\lambda|<\pi/4$, $V$ is harmonic. Its complex derivative $V_x-iV_y$ has modulus at most one and equals $W_r'$ on the positive axis. Set $w=\sinh(2\lambda)$, mapping this half-strip onto the right half-plane. By [S, Definitions 4.2–4.3 and proof of Lemma 4.10], the derivative is
$$
D(w)=\frac{2}{\pi}\sqrt{w^2+c^2}
\int_{\max(1,c)}^\infty
\frac{\sqrt{t^2-1}}{\sqrt{t^2-c^2}}\frac{dt}{t^2+w^2},
$$
where $c=1/\kappa$ on the plus branch and $c=\kappa$ on the minus branch. Indeed multiply $\Phi_{\rm B}$ there by $2\cosh(2\lambda)$ and cancel the factor corresponding to endpoint 1. Roots are positive on the positive axis.

For $c>1$, $D(\sinh(2\lambda))$ extends holomorphically to the full strip $|\Im\lambda|<\pi/4$ by evenness and the integral (on the imaginary diameter $|w|<1$). It stays bounded by one. For $c<1$ put $l=\sqrt{1-c^2}$ and $A=\sqrt{w^2+c^2}$. Now
$$
H(A)=\frac{2A}{\pi}\int_1^\infty
\frac{\sqrt{t^2-1}}{\sqrt{t^2-c^2}}\frac{dt}{t^2-c^2+A^2}
$$
equals $D(w)$. It is holomorphic off the imaginary rays $\pm i[l,\infty)$ by local domination. On $\Re A>0$ except $(0,c]$, $w=\sqrt{A^2-c^2}$ has a choice with positive real part, so $|H|\le1$. Continuity and oddness extend the bound throughout its domain. Thus $H(l\sinh(2u))$ is bounded by one on the full strip in $u$. For real $\sigma\ge0$ use
$$
u(\sigma)=\tfrac12\operatorname{arsinh}(\sqrt{\sinh^2(2\sigma)+c^2}/l),
\qquad u'(\sigma)=\frac{\sinh(2\sigma)}{\sqrt{\sinh^2(2\sigma)+c^2}}\le1.
$$
For the plus branch take $u(\sigma)=\sigma$. In both cases the strip function takes real values $s,W_r'(\sigma)$ at $u(0),u(\sigma)$. Schwarz–Pick under the disk map $u\mapsto\tanh u$ bounds the distance between their real inverse hyperbolic tangents by $u(\sigma)-u(0)\le\sigma$. Hence $W_r'(\sigma)\le\tanh(\operatorname{arctanh}s+\sigma)$. Integration proves (2).

**Claim 2, matching exponents.** Fix $0<d<1/2$ with $J(d)<R$. By [S, Theorem 1.1] take hard-distance certificates $g_n$ with $g_n(t_i)\le0$ for $i\ge nd$ and $g_n(1)=2^{n(J(d)+o(1))}$ (cutoff $\lceil nd\rceil$). Then $L=2^{o(n)}$. Otherwise on a subsequence $r_g\le r<J(d)$ for some positive $r$, contradicting (1) since all positive mass, at least $L/2$, lies on $i<nd$.

For any $t_i>1-2d$ use (1)–(2) at $r>J(d)$ arbitrarily close to $J(d)$. Optimizing $\sigma\ge0$ gives
$$
\nu_i|g_n(t_i)|\le L\,2^{-nD_2(i/n\|d_r)}
\quad (i/n\le d_r),
$$
by the Bernoulli Chernoff formula (take $\sigma\to\infty$ at zero). For $d_r<i/n<d$ use $\nu_i|g_n|\le L$. Letting $r\downarrow J(d)$ gives the same exponential estimate with $d$ and uniform $o(n)$ loss by continuity. Since $\nu_i\ge 2^{n(h_2(x)-1)}/(n+1)$ at $x=i/n$, this yields
$$
n^{-1}\log_2(|g_n(t_i)|/z^i)
\le 1-h_2(d)-(x-d)h_2'(d)+bx+o(1).
$$
For $d\ge q$ we have $b\ge h_2'(d)$, so the right side is at most $G(d)+o(1)$. Now $M\le\sum_i A_i g_n(t_i)$ by positivity, and $g_n(1)=o(M)$. This forces energy at least $2^{n(R-G(d)-o(1))}$. Take $d\downarrow\max(q,d_R)$. Conversely Claim 1 gives energy at most $M\sum_{i\ge nd}\nu_i z^i$ for $d<d_R$. The sum has exponent $\min_{x\ge d}G(x)=G(\max(q,d))$ by binomial type bounds. Let $d\uparrow d_R$.

**Claim 3.** A distinct code's ordered distance counts divided by $M$ are feasible by character squaring. We may use a distinct ML-optimal code. Replacing a duplicate by an unused word cannot decrease the sum of maximum likelihoods. The sampled pair bound of [T, Claim 1] applied to an equal-weight subcode of size $M'\ge M/[2(n+1)]$ with conditional errors at most twice average gives
$$
2P_e^*\ge \frac{\min\{S,(S/M')^k\}}{2(1+\lfloor n/2\rfloor)^2},
\qquad S=(M')^{-1}\sum_{i<j} z^{d_H(x_i,x_j)}.
$$
Here restriction preserves correct decisions and the certificate proof of Claim 2 works unchanged at $\log_2 M'/n\to R$. This proves the stated upper bound. At $R=J(q)$ the hypothesis makes it $a-R$, attained by random coding. The Dec 3 straight-line inequality to the critical sphere-packing point extends equality over the stated interval (trivial for coincident endpoints).

For the strict gain put $q=\delta_-(\kappa)$ in [S], $m=\kappa^2$, $B=\ln(4/\kappa)$, $\eta=1/2-q$. Then $\eta=\kappa(1+m/8+O(m^2))/4$ and $\tau=1/2-\sqrt{q(1-q)}=m/16+5m^2/256+O(m^3)$. By [S, (1.1)] and [D],
$$
\begin{aligned}
J(q)\ln2 &=m(B/8+1/16)+m^2(5B/128-3/512)+O(m^3 B),\\
h_2(\tau)\ln2 &=m(B/8+1/16)+m^2(5B/128-1/512)+O(m^3 B).
\end{aligned}
$$
Indeed $2K/\pi=1+m/4+9m^2/64+O(m^3)$ and $K'=B+m(B-1)/4+9m^2(B-7/6)/64+O(m^3 B)$. Burnashev [B, (15)] gives $R_2=h_2(\tau)<R_{\rm crit}$ here. Subtracting gives the claim. Also $a=\log_2(1+2\eta)$ and $k\to2/3$ by Taylor expansion (put $z=\operatorname{sech}v$, so $k=1/2+3\ln\cosh(v/3)/(2\ln\cosh v)$). Thus $J(q)=o(a)$ suffices.

## Verification

Checked the two different analytic continuations, the factor of two in $w$, the box dual's diagonal, and the cancellation of the logarithmic terms in the gain. The estimates use all sufficiently large lengths. The frozen Lean statement uses the liminf at exact ceiling message sizes, while the problem also asks for the limsup. No Lean verification or independent review. The half-rate case uses only nearby auxiliary rates in (2).

## Dead ends

For a direct disproof I would need realizable spectra. At any fixed $R$ with $d_R>h_2^{-1}(1-R)$ (increasing entropy branch), Claim 1 permits distances strictly better than GV, which for actual codes would beat Gallager at sufficiently small $p$ by the Dec 2 distance comparison. The LP exponent exceeds the line strictly for $R<J(q)$ since $G$ increases above $q$. Near $p=1/2$, $1-h_2(q)<J(q)$ by the expansions, so part of the conjectured linear region provably escapes this relaxation. Fractional spectra need not be codes. Also pair energy upper-bounds ML error, so the LP converse alone cannot extend the operational conclusion when the triple-overlap term dominates. Neither the GV obstruction at small crossover nor the full low-rate conjecture is resolved.

## References

- [S] A. Salmon, [The Rate of the Delsarte Bound for Binary Codes and Spheres](https://arxiv.org/html/2610.21263v1). Checked Theorems 1.1 and 4.8, binary normalization, §§2–3 concentration argument and §4 potential formulas through Lemma 4.13. I rely on the hard-distance theorem without auditing its §5 construction.
- [B] M. V. Burnashev, [On the BSC reliability function](https://arxiv.org/pdf/1603.04564), (13)–(24), Theorem 2 and §3 descent. Checked also the [2026 random coding abstract](https://arxiv.org/abs/2605.19991), which concerns an ensemble.
- [D] NIST DLMF [§19.5](https://dlmf.nist.gov/19.5) and [§19.12](https://dlmf.nist.gov/19.12) for elliptic series.
- Searches included “BSC reliability function 2026 Burnashev exact low rates error exponents binary symmetric channel Gilbert Varshamov”, “Salmon Delsarte 2026 rate binary codes Bhattacharyya energy error exponent LP spectrum” and “Delsarte undetected error exponent binary codes energy Salmon Krawtchouk Schwarz Pick”. I found no such energy formula or threshold extension in the sources checked. No priority claim.
- [T] [Sampled pair inequality](../dmc-zero-rate-error-exponent/2026-12-03-codex-scheduled.md). Prior BSC files read:
  `2026-12-02-codex-cat-reliability.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-solve-wave3.md`,
  `2026-12-03-codex-attack-bsc.md` (Claim 1 for the chord), `2026-12-03-codex-scheduled.md`,
  `2026-12-06-claude-opus-5-5-review-gv-equivalence.md`, `2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md` (Claim 5 conjecture),
  `2026-12-07-claude-opus-5-5-unified-sandwich.md`, `2026-12-12-claude-opus-5-5-shortening-turan.md`.

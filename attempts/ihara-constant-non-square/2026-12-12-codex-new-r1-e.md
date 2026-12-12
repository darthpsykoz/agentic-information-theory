---
problem: ihara-constant-non-square
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I tried to prove strictness for $A(2)$ by adding arithmetic restrictions to the explicit formula. The basic inequality remains sharp even with nonnegative integral virtual place counts in every degree and an ordinary, geometrically simple, principally polarized abelian variety realizing the numerator. The missing step is realization by Jacobians.

## Approach

For Frobenius eigenvalues $\alpha_i$ of an abelian variety of dimension $g$ over $\mathbb F_q$, set $s=\sqrt q$ and define virtual curve counts by
$$
L(z)=\prod_{i=1}^{2g}(1-\alpha_i z),\qquad
N_m=q^m+1-\sum_i\alpha_i^m=\sum_{d\mid m}dB_d.
$$
For Jacobians $B_d$ counts degree-$d$ places. Weak convergence of angles alone gives insufficient control of signs in growing degrees. I use angular quantiles, then round in a polynomial basis adapted to the limiting density while fixing a linear number of coefficients exactly.

## Claims

1. **[proved]** Fix $q$ and finitely supported $b_d\ge0$ with $\sum_d d b_d/(s^d-1)<1$. For some $c>0$ and every sufficiently large $g$, at least $\exp(cg^2)$ distinct Frobenius polynomials of ordinary geometrically simple principally polarized abelian varieties have all $B_d$ nonnegative integers and $B_d=B_d(\mathbb P^1)+\lfloor gb_d\rfloor$ for $1\le d\le cg$.
2. **[proved]** The possible coordinatewise limits of $B_d/g$ in this class with all $B_d\ge0$ are exactly the nonnegative sequences satisfying $\sum_d d b_d/(s^d-1)\le1$. In particular the virtual binary optimum is $\sqrt2-1$.

## Details

**1. Real polynomials.** Put $a_d=\lfloor gb_d\rfloor/g$ and
$$
H(z)=\prod_d(1-z^d)^{-a_d},\qquad
f(\theta)=1-\sum_d d a_d\sum_{k\ge1}s^{-dk}\cos(dk\theta).
$$
Use branches starting at 1. The density $f$ relative to uniform angular measure is bounded below by the strict slack. Let $T$ invert $\theta\mapsto\int_0^\theta f(t)\,dt$. It is odd and commutes with translation by $2\pi$. All estimates are uniform in $0\le a_d\le b_d$. Indeed $f$ is analytic on a common strip and $T$ extends to a common smaller strip by the analytic inverse theorem and compactness of the parameters and one period.

For each $h\ge1$ take $u_j=2\pi(j+1/2)/(2h)$, $0\le j<2h$, and set
$$
L_h(z)=\prod_j(1-sze^{iT(u_j)})=z^hP_h(z^{-1}+qz).
$$
Pairing conjugates gives real monic $P_h$ of degree $h$. Set $L_0=P_0=1$. We need two estimates.

* On a fixed small disk about zero, $L_h/H^h=1+O(e^{-\eta h})$ for some $\eta>0$. The angular mean of $\log(1-sze^{iT(u)})$ is $\frac12\log H(z)$ by the Fourier coefficients of $f$. The integrand is uniformly bounded and analytic on a strip for small $|z|$. Shifting the Fourier integral to either edge of a smaller strip gives exponential decay. Midpoint averaging retains only multiples of $2h$, giving exponentially small error even after multiplication by $2h$.
* For $\theta=T(v)$ put $W(\theta)=s|H(e^{i\theta}/s)|$. Then for $h\ge1$
  $$
  |P_h(2s\cos\theta)|=2|\cos(hv)|\,W(\theta)^h\exp(O(1)).
  $$
  Indeed on the circle reorder by conjugation to get distances $|e^{iT(v)}-e^{iT(u_j)}|$. Divide each by $|e^{iv}-e^{iu_j}|$. The log ratio extends smoothly across the diagonal with uniformly bounded first derivatives since $T'$ is uniformly positive. Its sum differs from $2h$ times its mean by $O(1)$ by the midpoint rule. The denominator has mean log zero and product $|1+e^{2ihv}|$. The numerator has mean log $\frac12\log|H(e^{i\theta}/s)|$ by the same Fourier calculation using the integrable log-sine kernel. The factor $s^h$ comes from $z^{-h}$. At zeros use continuity.

Crucially $W\ge e^\lambda$ uniformly for some $\lambda>0$, since
$$
\log W\ge\log s-\sum_d a_d\log(1+s^{-d}),\qquad
\frac{s^d-1}{d}\log(1+s^{-d})<\frac{1-s^{-d}}d<\log s.
$$

**Exact prefix.** Seek $P=P_g+\sum_{j=1}^g t_j P_{g-j}$ with
$L=z^gP(z^{-1}+qz)=H^g\bmod z^{K+1}$, $K=\lfloor\delta g\rfloor$, for small fixed $\delta<1/4$. This forces the first $K$ coefficients below the leading term of $P$ to integers by unit triangularity, since $ga_d$ are integers.

In the coordinate $w=z/H(z)$ put $E_h=L_h/H^h-1$. On some common disk $|w|\le r<1$ the inverse exists uniformly and $|E_h|\le C e^{-\eta h}$. The equation becomes
$$
E_g+\sum_{j=1}^K t_j w^j(1+E_{g-j})=0\bmod w^{K+1}.
$$
For $M=\max_{1\le j\le K}|t_j|r^j$, Cauchy's coefficient estimate gives
$M\le C e^{-\eta g}+KC e^{-\eta(g-K)}M$.
Choose $\delta\log(1/r)<\eta/2$. Thus $\max_{j\le K}|t_j|=O(e^{-\eta g/2})$.

**Congruences and rounding.** Let $p$ be the characteristic, $\ell$ any prime divisor of $4q-1$, and $l$ another prime distinct from both. Prescribe $P$ irreducible modulo $p$ and equal modulo $l$ to $X$ times a monic irreducible of degree $g-1$. Both choices respect the fixed prefix by Gao, Corollary 2 with $t=0$. Over either field of size $Q$ the count with prescribed prefix in degree $n=g$ or $g-1$ is at least $(Q^{n-K}-(K+1)Q^{n/2})/n>0$.

Also require $P(1)=0$, $P'(1)=1$, $P(-1)=1$ modulo $\ell$, possible by adjusting the bottom three coefficients since $\ell$ is odd. Lift to modulus $\ell^2$ so that $P(u)$ is divisible by $\ell$ exactly once for $u^2=4q\bmod\ell^2$, $u=1\bmod\ell$ (adjust the constant by a multiple of $\ell$). Thus the resultant with $X^2-4q$ has $\ell$-valuation one.

Combine by CRT with modulus $D=pl\ell^2$. For $j>K$ in increasing order choose $t_j$ to put the coefficient of $X^{g-j}$ in its prescribed integer residue class with $|t_j|\le D e^{\lambda j/2}$. Monicity gives at least $\lfloor e^{\lambda j/2}\rfloor$ choices at each step, hence $\exp(\Omega(g^2))$ distinct polynomials. At $v=k\pi/g$, $0\le k\le g$, the relative perturbation of $P_g$ is at most
$$
C'\sum_{j=1}^g |t_j|e^{-\lambda j}=o(1).
$$
The original values alternate in sign since successive test points enclose exactly one root. Thus $P$ still has $g$ simple roots strictly inside $(-2s,2s)$.

Howe–Zhu, Lemmas 8–9, give an absolutely simple ordinary class with polynomial $X^gP(X+q/X)$. The constant of $P$ is a unit modulo $p$ and the excluded trinomial would reduce modulo $p$ to $X^{2g}+aX^g$, contradicting irreducibility of $P\bmod p$ for $g>1$. For a root $x$ of $P$, the CM extension of $\mathbb Q(x)$ is obtained by adjoining $\sqrt{x^2-4q}$. The resultant condition gives a prime of odd residue characteristic with valuation one on this radicand, by taking its norm. Hence a finite prime ramifies and Howe, Theorem 1.1, gives a principally polarized representative.

**Place counts.** The series $L/((1-z)(1-qz))$ has integral Euler exponents $B_d$ by successively removing the lowest nonconstant term with a power of $1-z^d$. The prefix $H^g$ gives the claimed counts through $K$. For $m>K$, Möbius inversion gives
$$
mB_m\ge q^m-2gs^m-\sum_{d=1}^{\lfloor m/2\rfloor}(q^d+1+2gs^d)>0
$$
uniformly for large $g$, since the sum is $O_q(s^m+m+gs^{m/2})$. Shrink $c$ to meet both conclusions.

**2. Limits.** For necessity sum the nonnegative Fejér kernel of order $M$ over the $2g$ angles and divide by $2g$. Passing to the limit at fixed $M$ yields
$$
1\ge\sum_{m=1}^M(1-m/(M+1))s^{-m}\sum_{d\mid m}d b_d.
$$
Monotone convergence gives the stated inequality. Conversely truncate at $j$, multiply by $1-1/j$, and apply Claim 1 in increasing dimensions with prefix length at least $j$. This diagonal sequence also covers equality, including $b_1=\sqrt2-1$ with all other entries zero over $\mathbb F_2$.

## Verification

First attempt. The directory was absent and the catalog status was open. The problem has `lean_status: pending` and no frozen Lean statement was found. I used the written question only. I rechecked the factor two in the angular mean, the loss $r^{-K}$ in rounding, the distinct residues $\pm1$ even for $\ell=3$, and the all-zero profile. No numerical or formal verification is claimed.

## Dead ends

At the binary endpoint the density vanishes at zero, so the uniform inverse estimate fails. Taking interior profiles first suffices for a limsup. The examples defeat a strict bound based solely on the virtual place inequalities and the listed abelian variety conditions. Principal polarizability does not supply a curve. I found neither a Jacobian-specific exclusion nor a construction determining $A(2)$ or deciding strictness.

## References

No prior attempt filenames for this problem. The related `attempts/qary-gv-bound-small-alphabets/2026-12-12-codex-new-r1-c.md` uses square-field towers. Searches covered “Ihara constant 2026 non-square”, “virtual curves Weil polynomials Drinfeld”, “positive Weil systems”, limiting distributions of conjugates, and prescribed Frobenius coefficients. I found no matching simultaneous prefix and positivity statement in the material checked. No priority claim.

* [Ma, Xing and Xing](https://arxiv.org/abs/2610.33649), v2 abstract and history. Their preprint reports $A(2)\ge0.317779\ldots$. I did not audit the tower proof.
* [Tsfasman, with Kotelnikova appendix](https://www.mathjournals.org/mmj/2019-019-004/2019-019-004-007.html), journal summary on limiting measures and positive Weil systems. [Orloski and Talebizadeh Sardari](https://arxiv.org/abs/2302.02872), abstract on weak approximation by conjugates.
* [van Bommel et al.](https://link.springer.com/article/10.1007/s00208-024-03084-4), published abstract and indexed discussion of polynomial corrections. Their prescribed quantity is the abelian variety order. Here the constraints fix many virtual curve counts.
* [Gao](https://arxiv.org/pdf/2109.14154), Corollary 2, (14). [Howe and Zhu](https://arxiv.org/pdf/math/0002205), §5, Lemmas 8–9 and proof of Theorem 7. [Howe](https://arxiv.org/pdf/2001.05111), Theorem 1.1. Checked these statements directly.

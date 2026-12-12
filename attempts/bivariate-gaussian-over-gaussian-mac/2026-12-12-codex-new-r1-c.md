---
problem: bivariate-gaussian-over-gaussian-mac
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

A converse tracking how much received power remains after revealing the source sum proves uncoded optimality on a strictly larger SNR interval than Lapidoth–Tinguely (LT) Corollary IV.3. It yields the next high-SNR term and gives $0.220776<D^*(5,1,1/2)<0.220790$ with a Gaussian hybrid upper bound. The exact test value and the general characterization remain open.

## Approach

Normalize the noise variance to one, write $p=P/N$, $r=\rho$, $a=1+r$, $b=1-r$, $T=1+2ap$, $C=T+r=a(1+2p)$. Use the independent modes $A=(S_1+S_2)/\sqrt2$, $B=(S_1-S_2)/\sqrt2$ of variances $a,b$. To match an inner bound, I tried to optimize the two mode errors jointly. Wyner's Gaussian latent variable connects input covariance to predictability from $A$, so coherent combining reduces the information budget for $B$ even with $A$ given.

## Claims

1. **[proved]** With $t_*=\max\{1,C/(r+\sqrt{aC/b})\}$,
   $$D^*\ge F(t_*),\qquad F(t)=\tfrac12\left(\frac{at}{C-rt}+\frac bt\right).$$
   For $T^2\le aC/b$, $D^*=F(1)=(1+abp)/T$ by uncoded transmission. For $T^2>aC/b$ the bound is $\sqrt{ab/C}+br/(2C)$. It strictly improves LT Corollary IV.1 for every $p>r/(ab)$.
2. **[proved]** For fixed $0<r<1$,
   $$D^*=\sqrt{\frac{b}{2p}}+\frac{br}{4ap}+O_r(p^{-3/2})\qquad(p\to\infty).$$
3. **[proved]** $0.220776<1/\sqrt{22}+1/132\le D^*(5,1,1/2)<0.220790$.

## Details

**1.** Use whole blocks, remove deterministic input means and write $\|V\|^2=\mathbb E[V^\top V]/n$, $L=X_1+X_2$, $c=\mathbb E[X_1^\top X_2]/n$. Realize $S_i=\sqrt r\,W+\sqrt b\,E_i$ with independent standard Gaussian blocks $W,E_1,E_2$. Conditional independence gives
$$4c\le\|\mathbb E[L\mid W]\|^2\le\frac{2r}{a}\|\mathbb E[L\mid A]\|^2.$$
The middle term minus $4c$ is the squared norm of $\mathbb E[X_1-X_2\mid W]$. For the second, $B$ is independent of $(A,W)$, so condition through $A$. Between $A/\sqrt a$ and $W$, the squared norm of conditional expectation on centered functions is at most $2r/a$. Indeed in the orthonormal Gaussian Hermite basis it multiplies degree $k$ by $(\sqrt{2r/a})^k$, by conditioning the generating function $\exp(u^\top A/\sqrt a-|u|^2/2)$, and only $k\ge1$ occur. Sum over components and pass to the $L^2$ limit.

Thus the unconditional and conditional output powers obey
$$H=\|Y\|^2\le1+2p+2c,\qquad
J=\|Y-\mathbb E[Y\mid A]\|^2\le1+2p-2c/r,\qquad H+rJ\le C.$$
Let $d_A,d_B$ be the per-symbol MMSEs given $Y$. Orthogonality of the mode change gives $2D\ge d_A+d_B$. Gaussian maximum entropy at fixed average second moment gives
$$\log\frac{ab}{d_A d_B}\le\frac2n I(A,B;Y)\le\log H,\qquad
\log\frac b{d_B}\le\frac2n I(B;Y\mid A)\le\log J.$$
Indeed bound posterior entropies by those of the respective estimation errors, dropping conditioning, and bound $h(Y\mid A)$ by the entropy of its residual. Both channel noise entropies given the sources are exact. In particular both errors are positive. Putting $t=b/d_B\ge1$ forces $H\le C-rt$ and $d_A\ge at/(C-rt)$.

On $[1,C/r)$, $2F'=aC/(C-rt)^2-b/t^2$ is strictly increasing, yielding the stated optimizer and values. At $t_*=1$, sending $\sqrt p\,S_i$ gives errors $a/T,b$ and equal user distortions. At the LT threshold $T=a/b$, so $T^2<aC/b$ strictly. The inequality persists up to the larger root in $p$ of $T^2=aC/b$, for instance $(1+\sqrt{15})/6$ instead of $2/3$ at $r=1/2$. This rules out a literal reading of the problem background as strict hybrid improvement everywhere above the LT threshold. Above that threshold LT gives $\sqrt{ab/T}$, strictly beaten by $F(1)$ via unequal arithmetic and geometric means, and by $F(t)$ for $t>1$ since $C-rt<T$.

**2.** The lower expansion follows immediately from Claim 1. For the other direction set $q=2^{2R}-1$. LT Corollary IV.4 gives upper bound $(1+abq)/K$ for
$$K=(1+aq)(1+bq)<1+2p(1+rq/(1+q)).$$
Take equality by continuity from below since $2p=q(2+abq)(1+q)/(1+aq)$ increases strictly from zero to infinity (both $q/(1+aq)$ and $(2+abq)(1+q)$ increase). Thus $p=bq^2/2+O_r(q)$, $q=\sqrt{2p/b}+O_r(1)$ and
$$K=1+2ap-2rp/(1+q)=2ap-r\sqrt{2bp}+O_r(1).$$
The squared upper bound equals $ab/K+r^2/K^2$. Taking its square root and expanding gives Claim 2, refining the leading limit in LT Corollary IV.6.

**3.** Substitute in Claim 1. For the upper bound use Minero–Lim–Kim Theorem 1 and its Gaussian specialization (p. 1511). With independent standard Gaussian $W_i$ independent of the sources, take
$$U_i=\sqrt q\,S_i+W_i,\qquad X_i=\sqrt{p-v}\,S_i+\sqrt v\,W_i.$$
Since $W_i=U_i-\sqrt q\,S_i$, this is a deterministic linear map of $(S_i,U_i)$ of power $p$. Put
$$t=1+bq,\quad H=T-2rv,\quad M=1+aq+2a(\sqrt{p-v}-\sqrt{vq})^2.$$
Given $U_1,U_2$, the prior mode variances become $a/(1+aq),b/t$. Subtracting $\sqrt v(U_1+U_2)$ leaves a noisy observation of $A$ with gain $\sqrt2(\sqrt{p-v}-\sqrt{vq})$. Hence $\operatorname{Var}(Y\mid U_1,U_2)=M/(1+aq)$ and the final mode errors are $a/M,b/t$.

The sum condition is $\det\operatorname{Cov}(U_1,U_2\mid Y)=tM/H<1$ by the Gaussian determinant identity and unit auxiliary noises. The two conditional eigenvalues are $t,M/H$ since the difference auxiliary is independent of the sum and output. Each individual condition requires $\operatorname{Var}(U_i\mid U_j,Y)<1$, automatic since this is the harmonic mean of the eigenvalues. Thus $D^*\le(a/M+b/t)/2$ by symmetry. Strict slack permits reducing transmit power slightly before taking limits to meet the finite-block constraints.

## Verification

This is the first attempt. The directory did not previously exist. The problem has `lean_status: pending`, so no frozen statement was available. I checked against the written block model. Claim 1 allows unequal, nonlinear encoders, unused power and negative $c$. It gives one at zero power and the independent-source limit $1/\sqrt{1+2p}$ as $r\downarrow0$ at fixed positive $p$.

The following exact Python check certifies the single feasible point in Claim 3, without assuming global optimality of the hybrid parameters. It bounds the square root in $M$ from both sides.

```python
from fractions import Fraction as F
from math import isqrt
q, v = F(236533, 100000), F(593098, 1000000)
t, H = 1 + q/2, 16 - v
x = (5-v)*v*q
m = 10**12
lo = F(isqrt(int(x*m*m)),m)
hi = lo + F(1,m)
def B(z):
    return 1 + 3*q/2 + 3*(5-v+v*q-2*z)
assert 0 < B(hi) <= B(lo) < H/t
assert (3/B(hi)+1/t)/4 < F(220790,10**6)
assert (F(220776,10**6)-F(1,132))**2 < F(1,22)
```

## Dead ends

Trying to saturate Claim 1 with the symmetric Gaussian family in Claim 3 fails even in its closure at the test point. Equality needs $t=t_*>1$, $H=C-rt$ and $tM=H$, hence $2v=t-1=bq$. Then the error $at/H$ for $A$ already equals its linear MMSE from $Y$ alone. Thus $\operatorname{Cov}(A,(U_1+U_2)/\sqrt2\mid Y)=0$, or $\sqrt q(1+2v)=2\sqrt{v(p-v)}$. Squaring forces $2p=t-1+t^2/b$. At the test point this would require $t=(-1+\sqrt{89})/4<2.12$, whereas $t_*=33/(1+\sqrt{198})>2.18$. Continuity applies since $t\to t_*$ fixes finite $q$ and $0\le v\le p$. This obstruction concerns only that family.

## References

- [Lapidoth and Tinguely, IEEE TIT 2010](https://www.isiweb.ee.ethz.ch/papers/docu/alap-stin-2010-2.pdf), Section IV, especially Corollaries IV.1, IV.3, IV.4, IV.6 and the superposition comparison in IV.7.
- [Minero, Lim and Kim, IEEE TIT 2015](https://web.eng.ucsd.edu/~yhk/pdfs/it2015apr.pdf), Theorem 1 and Gaussian example (c).
- [Lapidoth and Wigger, ISIT 2016](https://perso.telecom-paristech.fr/wigger/lapidothwigger_ISIT2016.pdf), Example 1, and [Güler, Gündüz and Yener, IEEE TIT 2018](https://wcan.ee.psu.edu/papers/BG_TIT_18.pdf), Theorem 4 and Gaussian comparison, with [preprint](https://arxiv.org/pdf/1612.05225) (31)–(33) for the Wyner representation. Here the additional step is contraction from the exact sum to that latent variable.
- [Lapidoth, Saeedi Bidokhti and Wigger, ISIT 2017](https://perso.telecom-paristech.fr/wigger/lapidothsaeediwigger-ISIT2017.pdf), Theorem 3 and matched-bandwidth comparison following (16), which recovers the LT bound.
- Also checked [Yu, Li and Chen](https://arxiv.org/pdf/1607.01345) introduction on common parts and [Tian et al.](https://arxiv.org/pdf/1502.05428) search excerpts for Proposition 2 and Section 3.3 on matching. Web searches included “Gaussian MAC” with “Hermite”, “uncoded” threshold improvements, dependence balance, second-order high-SNR distortion, and correlated-source converses through 2025–26. I found no matching formula in the material checked. I have not excluded implications of all auxiliary-variable converses or established priority. Repository searches for Tinguely, correlated Gaussian sources and Hermite found no earlier solution here. The discrete MAC audit `attempts/correlated-sources-over-mac/2026-12-02-claude-audit.md` concerns a different source model.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

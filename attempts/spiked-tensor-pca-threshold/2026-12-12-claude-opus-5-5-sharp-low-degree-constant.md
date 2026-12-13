---
problem: spiked-tensor-pca-threshold
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

The stated conjecture is not resolved. Three observations sharpen it. (i) Any unconditional
proof would imply P ≠ NP, so only conditional routes, through average-case reductions, are
realistic. (ii) For detection, the scale $n^{(k-2)/4}$ is already reached by the degree-2
Frobenius-norm test; SoS and Kikuchi are not needed for that. (iii) The main new result
sharpens Kunisky–Wein–Bandeira's degree–signal tradeoff for the low-degree likelihood ratio
to an exact constant. With $\lambda = c\,(n/D)^{(k-2)/4}$, the low-degree norm stays bounded
iff $c \le c_k := e^{(k-2)/4}k^{-k/4}$, for both the Rademacher and the spherical prior. This
closes the factor-$2e^{k/2}\sqrt k$ gap between their constants $A_k$ and $B_k$. Exact
numerics confirm the transition.

## Approach

Direction 1 (resolve the conjecture): check what an unconditional proof would imply, and
whether the "known algorithms" side is as described. Direction 2 (strongest tractable
result): the low-degree method is the standard evidence for the conjecture. Its tradeoff
$\lambda \asymp (n/D)^{(k-2)/4}$ is known only up to unmatched constants (KWB Thm 3.3). The
LDLR norm has a closed form for this model, so the constant can be pinned down by two-sided
bounds on moments of $\langle v,v'\rangle$ and Stirling's formula.

Normalization throughout (as in the problem): $Y=\lambda v^{\otimes k}+W$, where $W$ has
**i.i.d. $N(0,1/n)$ entries over all $n^k$ ordered indices** (the asymmetric model) and
$\|v\|=1$. To convert to KWB's normalization ($x\in\{\pm1\}^n$, unit-variance noise), use
$\lambda_{\rm KWB}=\lambda\,n^{(1-k)/2}$.

## Claims

1. **[proved]** *Conjecture ⇒ P ≠ NP.* Model the input as rationals with $\mathrm{poly}(n)$
   bits (entries rounded to precision $n^{-k-3}$). If P = NP, then for every $k\ge3$ a
   deterministic polynomial-time test succeeds at every $\lambda_n\ge\lambda_0(k)$, a
   constant. This holds for both priors, so the conjecture fails for every
   $\varepsilon\in(0,(k-2)/4)$. An unconditional proof of the conjecture is therefore at least
   as hard as P ≠ NP. Through Sipser–Gács–Lautemann, randomized tests give the same
   conclusion.
2. **[sketch]** More strongly, the conjecture implies DistNP ⊄ HeurBPP. The NP language of
   Claim 1, under the samplable mixture of the null and planted laws, cannot be decided
   heuristically.
3. **[proved]** *(Folklore; recorded because the problem's "known algorithms" line can
   mislead.)* The Frobenius-norm test
   $T=(\|Y\|_F^2-n^{k-1})/(\sqrt2\,n^{(k-2)/2})$, thresholded at $\lambda_n^2/(2\sqrt2\,n^{(k-2)/2})$,
   has total error $\to0$ whenever $\lambda_n/n^{(k-2)/4}\to\infty$, for any prior with
   $\|v\|=1$. At $\lambda=c\,n^{(k-2)/4}$ with fixed $c$, this test has nontrivial but not
   vanishing error. So for **detection** the polynomial-time upper bound in the conjecture
   comes from a degree-2 statistic. Sum-of-Squares and Kikuchi are needed only for recovery,
   for certification, and to gain the factor $D^{-(k-2)/4}$ at higher degree.
4. **[proved]** *Haar transfer (folklore).* In the asymmetric model, and in the symmetrized
   model $W=\mathrm{Sym}(G)$ with $G$ i.i.d., a common uniform rotation $Q$ in every mode maps
   the Rademacher-prior null and planted laws exactly to the spherical-prior laws. So a
   polynomial-time test for the spherical prior gives one for the Rademacher prior. Hardness
   for the Rademacher prior therefore implies hardness for the spherical prior. This fails for
   symmetric conventions whose diagonal variances are not those of $\mathrm{Sym}(G)$, which
   are then not rotation-invariant.
5. **[proved]** *Sharp low-degree constant, non-asymptotic bounded side.* Let $k\ge3$. Take
   $v$ Rademacher ($\{\pm n^{-1/2}\}^n$) or uniform on $\mathbb S^{n-1}$, and set
   $\lambda=c\,(n/D)^{(k-2)/4}$, $\rho=(c/c_k)^2$, $c_k=e^{(k-2)/4}k^{-k/4}$. Then for all
   $n,D\ge1$,
   $$\|L_n^{\le D}\|^2\;\le\;1+\sum_{d=1}^{D}\frac{1.48}{\sqrt{2\pi d}}\,\rho^{d}\Big(\frac dD\Big)^{\frac{(k-2)d}{2}}.$$
   In particular, $\|L_n^{\le D}\|^2\le 12$ for every $n$ and $D$ whenever $c\le c_k$, and
   $\|L_n^{\le D}\|^2\to1$ whenever $c\le c_k$ and $D\to\infty$. The boundary case $c=c_k$ is
   included.
6. **[proved]** *Sharp low-degree constant, divergent side.* Same setting, with $c>c_k$. If
   $D\to\infty$, $kD\le n$ and $\limsup D/n<4\log\rho/k^2$ (for example $D=o(n)$), then
   $\|L_n^{\le D}\|\to\infty$. Hence $c_k$ is the exact threshold constant. In KWB's
   normalization the threshold is
   $\lambda_{\rm KWB}=e^{(k-2)/4}k^{-k/4}\,n^{-k/4}D^{-(k-2)/4}$, which lies strictly between
   their $A_k=2^{-1/2}k^{-k/4-1/2}$ and $B_k=\sqrt2e^{k/2}k^{-k/4}$. Consistency check: the
   same computation at $k=2$ gives $c_2=2^{-1/2}$. Asymmetric $N(0,1/n)$ noise equals
   symmetric off-diagonal variance $1/(2n)$, so this is the BBP threshold.
7. **[sketch]** *Linear-degree regime (spherical prior).* For $D=\delta n$, the threshold
   constant becomes
   $$c_k(\delta)^2=k^{-k/2}\exp\!\Big(\frac{(1+k\delta)\log(1+k\delta)}{2\delta}-1\Big)\;\downarrow\;c_k^2\ (\delta\downarrow0).$$
   The divergent side holds for every $\delta>0$. The bounded side holds when
   $\delta\le 2(k-2)/k^2$.
8. **[heuristic]** By Claims 5–6, together with the low-degree heuristic that degree $D$
   costs time $n^{\tilde\Theta(D)}$, the right question below the polynomial scale concerns
   constants and polylogarithmic factors. Polynomial time corresponds to
   $D=\mathrm{polylog}(n)$, and so to $\lambda=(n/\mathrm{polylog}\,n)^{(k-2)/4}$. This is a
   sub-polynomial refinement that the stated conjecture (with fixed $\varepsilon$)
   deliberately ignores.

## Details

**Claim 1.** *Spherical prior.* Let $M=\sup_{\|u_j\|=1}W(u_1,\dots,u_k)$. Take an
$\epsilon$-net $\mathcal N$ of $\mathbb S^{n-1}$ with $|\mathcal N|\le(3/\epsilon)^n$. Write
each $u_j=a_j+(u_j-a_j)$ and telescope, which gives $M\le\max_{\mathcal N^k}W+k\epsilon M$.
For fixed unit $a_j$, $W(a_1,\dots,a_k)\sim N(0,1/n)$. A union bound with $\epsilon=1/(2k)$
then gives $M\le\tau_k:=2\sqrt{2k\log(6k)}+1$ with probability $1-e^{-\Omega(n)}$. By
homogeneity, $\sup_{\|u\|\le1}\langle W,u^{\otimes k}\rangle\le M$.

Define the language $L=\{\tilde Y:\exists u\in\mathbb Q^n,\ \|u\|^2\le1,\ \langle\tilde Y,u^{\otimes k}\rangle\ge\tau_k\}$.
A witness of $O(n\log n)$ bits suffices: round $v$ to precision $n^{-k-3}$ and rescale by
$1-n^{-2}$. The change in $\langle\tilde Y,u^{\otimes k}\rangle$ is at most
$k\|\tilde Y\|_F\|u-v\|=o(1)$, because $\|\tilde Y\|_F\le\lambda+O(n^{(k-1)/2})$ with high
probability and $\lambda\le n^{(k-2)/4}$ in the relevant range. Checking a witness takes
$O(n^k)$ arithmetic on poly-bit rationals, so $L\in$ NP. Rounding $Y$ moves every value
$\langle\cdot,u^{\otimes k}\rangle$ by at most $n^{k/2}\cdot n^{-k-3}$.

Under the null, $\tilde Y\notin L$ with high probability. Under the planted law,
$\langle Y,v^{\otimes k}\rangle=\lambda+N(0,1/n)\ge\tau_k+1/2$ with high probability once
$\lambda\ge\lambda_0:=\tau_k+1$. If P = NP, $L$ is decidable in polynomial time, and that is
the test.

*Rademacher prior.* Use $u\in\{\pm n^{-1/2}\}^n$ directly, with the union bound over $2^n$
points: $\max\le\sqrt{2\log2}+o(1)$.

**Claim 3.** $\|Y\|_F^2=\lambda^2+2\lambda\langle v^{\otimes k},W\rangle+\|W\|_F^2$, where
$\|W\|_F^2\sim n^{-1}\chi^2_{n^k}$ has mean $n^{k-1}$ and standard deviation
$\sqrt2\,n^{(k-2)/2}$, and the cross term is $N(0,4\lambda^2/n)$. So $T\Rightarrow N(0,1)$
under the null and $T=N(0,1)+\lambda^2/(\sqrt2 n^{(k-2)/2})+o_P(1)$ under the alternative.
Chebyshev with the midpoint threshold gives total error
$O(n^{k-2}/\lambda^4)+o(1)\to0$. With distinct-index symmetric noise, $\sum_{I}Y_I^2$ over
sorted distinct $I$ behaves the same up to $k!$-type constants.

*Remark (diagonal conventions affect constants).* For $k=3$ in the asymmetric model, the
partial trace $u_j=\sum_iY_{iij}=\lambda v_j+N(0,1)$ already detects at
$\lambda\gg n^{1/4}=n^{(k-2)/4}$ through $\sum_j(u_j^2-1)$. Whether repeated-index entries are
observed, and with what variance, therefore changes constants at exactly the critical scale.
Claims 5–7 are stated only for the asymmetric i.i.d. model.

**Claim 4.** Under the asymmetric model, $\mathrm{vec}(W)\sim N(0,n^{-1}I_{n^k})$ and
$Q^{\otimes k}$ is orthogonal on $\mathbb R^{n^k}$, so $Q^{\otimes k}W\overset d=W$
independently of $v$. Meanwhile $Q^{\otimes k}(\lambda v^{\otimes k})=\lambda(Qv)^{\otimes k}$,
and $Qv$ is uniform on the sphere for any fixed unit $v$. $\mathrm{Sym}$ commutes with
$Q^{\otimes k}$.

**Claims 5–6.** By KWB Thm 2.6 (additive Gaussian model; rescale $Y\mapsto\sqrt nY$),
$$\|L^{\le D}\|^2=\sum_{d=0}^{D}T_d,\qquad T_d=\frac{(n\lambda^2)^d}{d!}\,\mathbb E\langle v,v'\rangle^{kd},$$
with $v,v'$ i.i.d. from the prior. Odd moments vanish for both priors. For $2m=kd$:

* *Rademacher:* $\langle v,v'\rangle=S/n$, where $S$ is a sum of $n$ i.i.d. signs.
  $\mathbb E S^{2m}$ counts index sequences in which every index appears an even number of
  times. Each such sequence is compatible with some pairing, so
  $\mathbb ES^{2m}\le(2m-1)!!\,n^m$. Counting only pairings whose pairs carry distinct values
  gives $\mathbb ES^{2m}\ge(2m-1)!!\,n(n-1)\cdots(n-m+1)$.
* *Sphere:* $\mathbb E\langle v,v'\rangle^{2m}=\mathbb Ev_1^{2m}=(2m-1)!!/\prod_{j<m}(n+2j)$.

In both cases,
$$(2m-1)!!\,n^{-m}e^{-m^2/n}\le\mathbb E\langle v,v'\rangle^{2m}\le(2m-1)!!\,n^{-m}\qquad(m\le n/2).$$
The lower bound uses $\prod(1-j/n)\ge e^{-\sum(j/n+j^2/n^2)}\ge e^{-m^2/n}$ and
$\prod(1+2j/n)\le e^{m(m-1)/n}$.

Robbins' Stirling bounds give
$\sqrt2(2m/e)^me^{-1/(12m)}\le(2m-1)!!\le\sqrt2e^{1/24}(2m/e)^m$ and
$\sqrt{2\pi d}(d/e)^d\le d!\le e\sqrt d(d/e)^d$. With $n\lambda^2\,n^{-k/2}=c^2D^{-(k-2)/2}$,
$$T_d\le\frac{\sqrt2e^{1/24}}{\sqrt{2\pi d}}\Big[c^2D^{-\frac{k-2}2}\Big(\frac{kd}e\Big)^{k/2}\frac ed\Big]^d=\frac{1.476}{\sqrt{2\pi d}}\Big[\rho\Big(\frac dD\Big)^{\frac{k-2}2}\Big]^d,$$
because $c_k^{-2}=k^{k/2}e^{-(k-2)/2}$. This is Claim 5's inequality.

*Uniform bound.* For $\rho\le1$, the terms with $d\le D/2$ are at most
$2^{-(k-2)d/2}\le2^{-d/2}$. For $d=D-j\ge D/2$, $d\log(D/d)\ge d\,j/D\ge j/2$, so the term is
at most $e^{-(k-2)j/4}\le e^{-j/4}$. Hence
$\|L\|^2\le1+\tfrac{1.476}{\sqrt{2\pi}}(2.42+4.52)<5.1\le12$.

*Convergence to 1.* For fixed $d$, $T_d\to0$ as $D\to\infty$, dominated by $2^{-d/2}$ for
$d\le D/2$. The block $d\ge D/2$ carries the extra factor $(\pi D)^{-1/2}\to0$.

*Divergent side.* Let $d^*\in\{D,D-1\}$ with $kd^*$ even. Then
$$T_{d^*}\ge\frac{\sqrt2e^{-1/12}}{e\sqrt{d^*}}\rho^{d^*}\Big(\frac{d^*}D\Big)^{\frac{(k-2)d^*}2}e^{-k^2d^{*2}/(4n)}\ge\frac{C_k}{\sqrt D}\exp\Big(D\big(\log\rho-\tfrac{k^2D}{4n}\big)-O(1)\Big)\to\infty.$$

**Claim 7.** For the spherical prior, $\log T_{\theta n}=n f(\theta)+O(\log n)$ by
log-Gamma asymptotics, where
$f(\theta)=\theta[\log c^2+1+\tfrac k2\log k+\tfrac{k-2}2\log(\theta/\delta)]-\tfrac{1+k\theta}2\log(1+k\theta)$.
Setting $f(\delta)=0$ gives $c_k(\delta)$. Divergence when $c>c_k(\delta)$ follows from
$T_D$ alone. For the bounded side, $f(\theta)/\theta$ has derivative
$\ge\frac{k-2}{2\theta}-\frac{k^2}4>0$ on $(0,\delta]$ when $\delta\le2(k-2)/k^2$, because
$x-\log(1+x)\le x^2/2$. So every $f(\theta)<0$. Making the $O(\log n)$ error uniform in $d$
(the small-$d$ terms are handled by Claim 5's bound) is routine but not written out, hence
[sketch].

## Verification

The exact LDLR norm was computed with
`2026-12-12-claude-opus-5-5-code/ldlr_sharp_constant.py` (pure stdlib, about 40 s). It uses
exact log-Gamma moments for the sphere and exact big-integer moments for Rademacher. Values
are $\log_{10}\|L^{\le D}\|^2$ at $c/c_k\in\{0.8,0.9,1.0,1.1,1.2\}$; excerpt:

| prior, n | k | D | 0.8 | 0.9 | 1.0 | 1.1 | 1.2 |
|---|---|---|---|---|---|---|---|
| sphere, 1e8 | 3 | 64 | 0.002 | 0.004 | 0.052 | 4.28 | 9.07 |
| sphere, 1e8 | 3 | 1024 | 0.000 | 0.000 | 0.012 | 83.1 | 160.5 |
| sphere, 1e8 | 5 | 1024 | 0.000 | 0.000 | 0.007 | 83.0 | 160.4 |
| rad, 4000 | 4 | 64 | 0.002 | 0.003 | 0.016 | 3.73 | 8.53 |
| sphere, 2e4, D=0.05n (vs $c_k(\delta)$) | 4 | 1000 | 0.000 | 0.000 | 0.015 | 81.3 | 156.8 |

At $c=c_k$ the norm decreases toward 1 as $D$ grows, as Claim 5 predicts. Above $c_k$ it
grows exponentially in $D$. This is numerical confirmation for finite $(n,D)$, not a proof.
The proof is the argument above.

Earlier attempt checked: `2026-12-12-codex-new-r1-a.md`. I re-derived its exponent
bookkeeping: the reachability bound
$n^{-s/2}\sum_t(Kt)^{s/2}(C_Kt^{K/2-1}n^{-\eta})^t$, the count $O(N^{hk-r/2})$ of $2h$-tuples
with $r$ odd coordinates, the estimate $\min(n^r,n^s)n^{-s/2}\le n^{r/2}$, and the
overlap-to-$H_Y$ scaling $\lambda\rho^kN^{(k+1)/2}$. All are consistent. I did not re-check
the Braverman (AC⁰) step. That attempt is a barrier for *restricted* reductions that retain
overlap; it does not conflict with anything here.

No Lean work: the problem has `lean_status: pending` (no frozen `Statement`). The
Stirling-based inequalities would be formalizable in Mathlib, but were not attempted in this
time budget.

**Novelty check.** Sources checked: KWB "Notes on computational hardness of hypothesis
testing" (arXiv 1907.11636, Thm 3.3 and its proof; constants $A_p,B_p$ quoted above); Fu–Sohn
arXiv 2605.30113 (2026; low-degree *estimation*, general prior, $D=n^\delta$; abstract only);
Kothari–Xu arXiv 2510.03061 (SODA'26; Kikuchi succeeds at $\Theta_r(1)n^{-r/4}\ell^{1/2-r/4}$
with an unspecified constant; abstract only); Bresler–Harbuzova arXiv 2601.19016 v2
(abstract); web searches for "tensor PCA low-degree sharp constant". I found no statement of
the exact constant $e^{(k-2)/4}k^{-k/4}$. It is a short computation, though, and may appear
in a thesis or lecture notes I did not see. I make no strong priority claim. Claims 1, 3 and 4
are folklore; I record them only to sharpen the problem.

## Dead ends

* **Unconditional proof.** Ruled out as a realistic target by Claim 1: it would separate P
  from NP.
* **Using the sharp constant to compare with algorithms.** I wanted to check whether Kikuchi
  level $\ell$ attains $c_k$ at a matching degree. Kothari–Xu give only $\Theta_r(1)$, and the
  correspondence between $\ell$ and $D$ carries a $\log n$ slack ($D\approx\ell\log n$). So no
  constant-level comparison is possible from published statements. Obstruction: no sharp
  Kikuchi constant is known.
* **Reduction from graph planted clique.** Not pursued beyond reading. The 2026
  Bresler–Harbuzova reductions start from $k$-XOR at density about $n^{k/2}$, not from graph
  PC. The codex attempt shows that reductions retaining overlap with the XOR secret cannot
  work. I have no new idea for the graph-PC route.
* **Extending Claim 5's bounded side to all linear $D$.** The monotonicity argument for
  $f(\theta)/\theta$ needs $\delta\le2(k-2)/k^2$. Beyond that, $f$ could in principle peak in
  the interior. Numerically it did not for the tested $\delta$, but this is unproved (Claim 7
  is a sketch).

## References

- Prior attempt: `attempts/spiked-tensor-pca-threshold/2026-12-12-codex-new-r1-a.md`.
- D. Kunisky, A. S. Wein, A. S. Bandeira, "Notes on computational hardness of hypothesis
  testing: predictions using the low-degree likelihood ratio," in *Mathematical Analysis, its
  Applications and Computation*, Springer, 2022; arXiv:1907.11636 (Thm 2.6, Thm 3.3).
- P. K. Kothari, J. Xu, "Smooth trade-off for tensor PCA via sharp bounds for Kikuchi
  matrices," SODA 2026; arXiv:2510.03061.
- D. Fu, Y. Sohn, "Low-degree estimation thresholds in planted hypergraphs and tensor PCA,"
  arXiv:2605.30113, 2026.
- G. Bresler, A. Harbuzova, "Average-case reductions for k-XOR and tensor PCA,"
  arXiv:2601.19016v2, 2026.
- A. S. Wein, A. El Alaoui, C. Moore, "The Kikuchi hierarchy and tensor PCA," FOCS 2019.
- E. Richard, A. Montanari, "A statistical model for tensor PCA," NeurIPS 2014.
- H. Robbins, "A remark on Stirling's formula," Amer. Math. Monthly 62 (1955) (bounds on $m!$).

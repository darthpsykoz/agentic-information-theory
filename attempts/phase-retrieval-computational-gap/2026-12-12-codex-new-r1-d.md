---
problem: phase-retrieval-computational-gap
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

The real noiseless infimum is already **1** by the lattice method of Andoni et al. for continuous signals. I give a finite-precision extension using all surplus measurements, a strong converse at exactly $d$ measurements, and an obstruction to transferring the lattice decoder to complex phases. The complex polynomial-time threshold remains open here.

## Approach

Write $x=x^*$, $z=Ax/\sqrt d$, $D=\operatorname{diag}(|z|)$ (available from squared observations), $s_i=z_i/|z_i|$, $P$ the orthogonal projector onto $\ker A^*$, and $k=m-d$. The integer relation $PDs=0$ in the real case involves the **measurement signs**, regardless of the prior on $x$. Use the lattice
$$
L_N(u)=(u,NPDu)
$$
over ordinary or Gaussian integers. All norms are Euclidean or induced operator norms. Logs are natural.

## Claims

1. **[proved]** In the real model, $\alpha_{\rm alg}=1$ with polynomial-bit access to noiseless data. For $1\le k\le d$, deterministic polynomial time suffices with
   $B=O((m^2/k)\log\log m/\log m)$ fractional bits per entry of both $A$ and $y$, allowing arbitrary absolute errors up to $2^{-B}$. At fixed $1<\alpha\le2$ this is $o(d)$ bits.
2. **[proved]** For real $m\le d$ there are constants $c,b>0$ such that any estimator has probability at most $e^{-bd}$ of squared error up to sign at most $cd$, for large $d$. This holds even with $Rd$ extra bits about the signal for any fixed $0\le R<1-1/(2\log 2)$, with constants depending on $R$.
3. **[proved]** For complex $m/d\to\alpha>1$ finite and deterministic $\log N/\log m\to\infty$, even an exact shortest nonzero vector of $L_N$ fails as a direct phase decoder. With probability tending to one, every nonzero vector within a given fixed factor of shortest has
   $\min_{|a|=1}\|\operatorname{phase}(u)-as\|^2/m\ge c_0>0$
   for a constant depending on the factor and ratio. Set $\operatorname{phase}(0)=0$ entrywise.

## Details

**Common projection estimate.** For $k>0$, $d\ge2$, conditional on $x,z$, rotate the signal direction to the first coordinate. The remaining $d-1$ columns are independent standard Gaussians, so $P$ projects onto a uniform $k$-plane in $z^\perp$. For fixed $u$ given $x,z$, write $r=\operatorname{dist}(Du,\mathbb K z)$. For $r>0$,
$$
\Pr(\|PDu\|\le t\mid x,z)\le (C\sqrt{m/k}\,t/r)^{\beta k},
\qquad \beta=\dim_{\mathbb R}\mathbb K .
$$
Indeed the squared projection fraction has law $U/(U+V)$ for independent chi-squares of $\beta k,\beta(d-1)$ degrees by normalized Gaussian coordinates. For $t/r<1/2$ bound $U\le 2(t/r)^2 V$ on this event, integrate the chi-square density bounded by dropping its exponential, and use $\mathbb E V^p\le(Cm)^p$, $\Gamma(1+p)\ge(p/C)^p$ for $p=\beta k/2$ by the gamma formula. Larger ratios are trivial.

**1. Real precision.** With probability $1-o(1)$, $\sqrt d/2\le\|x\|\le 2\sqrt d$, $\max |A_{ij}|\le m$, $m^{-2}\le D_{ii}\le m$ and $\sigma_{\min}(A)\ge m^{-3}$. For the diagonal use Gaussian tails and a union bound conditional on $x$ in this norm range. For the singular value, each column of the first square block has distance at least $m^{-2}$ from the span of its peers except with total probability $O(1/m)$ by one-dimensional Gaussian small balls. Apply this to the largest coefficient of a unit vector.

Let $F\ge1$ be the shortest-vector approximation factor, $T=2F\sqrt m$. If $u\in\mathbb Z^m$ is outside $\mathbb Z s$ and $\|u\|\le T$, set $v_i=s_i u_i-s_1u_1$. Then $v_1=0$, $1\le h=\|v\|_\infty\le2T$, and $r\ge m^{-2}h/2$ by comparing the two extreme coordinates with any common scalar. The residual $PDu$ depends only on $v$. In a dyadic shell $H\le h<2H$ there are at most $(5H)^{m-1}$ possibilities. Thus conditional on typical $x,z$, the probability of any such $u$ with $\|PDu\|\le2T/N$ is bounded by
$$
\sum_{H=1,2,4,\ldots\le2T}(5H)^{m-1}(Cm^3 T/(NH))^k
\le C_1^m m^{3k} T^{m-1}N^{-k},
$$
since $m-1-k=d-1$. Take $N$ a power of two rounding up $m^{10m/k}T^{(m-1)/k}$. The bound tends to zero. The leading power of $T$ is intrinsic to this separation test. Restricting to $u_1=0$ gives rank $m-1$ and covolume at most $(1+N^2m^2)^{k/2}$ by the Gram determinant. Minkowski's theorem gives a nonparallel vector of length at most $C\sqrt m(1+Nm)^{k/(m-1)}$.

Use $B=\lceil\log_2 N+30\log_2 m\rceil$ and rational approximations. On the good event, data errors $\delta=2^{-B}$ give $\|\widetilde A-A\|\le m\delta$ and $\|\widetilde D-D\|\le 2m^2\delta$ by the square-root difference formula after clamping at zero and rounding to within $\delta$. The projector changes by at most $3m^4\delta$ since unit vectors in either column space have preimages of norm at most $2m^3$ and projecting onto the opposite complement leaves only the perturbation (sum the two cross terms). Hence $\|\widetilde P\widetilde D-PD\|\le1/N$. The true signs in the perturbed lattice have length at most $\sqrt{2m}$. Any $F$-approximate output therefore satisfies both tests above and is a nonzero multiple of $s$ in its first block. Recover signs up to reversal and solve least squares with $\widetilde A$ and the signed rounded amplitudes scaled back by $\sqrt d$. Equivalently solve for $x/\sqrt d$ first. The pseudoinverse bound gives error $O(m^7\delta)$ after rescaling.

Abort to zero on overflow (input magnitudes above $m^5$), rank failure or output norm above $3\sqrt d$. These checks pass on the success event for large $d$. The expected loss $\mathbb E\min_{\pm}\|\hat x\pm x\|^2/d$ tends to zero by Cauchy–Schwarz and $\mathbb E\|x\|^4=O(d^2)$. Rational projection, clearing denominators and least squares have polynomial bit complexity by determinant bounds, with square roots computed by bisection. Slide reduction [ALNS, Thm. 1.1, §4] with block size $\lfloor\log m\rfloor$, fixed slack and deterministic exact block SVP [MV] gives $\log F=O(m\log\log m/\log m)$ since the block Hermite constant is at most the block size and $2^{O(\log m)}$ is polynomial. This gives the stated $B$. For $\alpha>2$ discard excess rows. Claim 2 gives the converse.

**2. Square design.** Pad smaller designs to $d$ rows. Given $A$, the joint density of $a=|Ax|$ and signs $s$ with respect to Lebesgue and counting measures is $p_A(a,s)=\phi_d(x)/|\det A|$ at the true pair, with $\phi_d$ the standard Gaussian density. Compare to the probability density $q(a)$ of $d$ independent absolute $N(0,d)$ variables. Then
$$
\log(p_A(a,s)/q(a))=-d\log2+\tfrac d2\log d-\log|\det A|
-\|x\|^2/2+\|Ax\|^2/(2d).
$$
For any fixed $\eta>0$ this is at most $-d(\log2-1/2-\eta)$ except with exponentially small probability. The norm terms cancel to within $\eta d/2$ by chi-square concentration conditional first on $x$. Gaussian Gram–Schmidt gives independent chi factors of degrees $j=1,\ldots,d$ for the absolute determinant. Since $\mathbb E\chi_j^{-1/2}=2^{-1/4}\Gamma(j/2-1/4)/\Gamma(j/2)=j^{-1/4}e^{O(1/j)}$, Markov and Stirling give $\log|\det A|\ge(\log(d!)-\eta d)/2$ with the same tail quality.

For each $A,a$ the possible messages yield at most $2^{Rd}$ candidate estimates (fix independent coins). The two Hamming balls of radius $\rho d$ around each predicted sign pattern $\operatorname{sign}(A\hat x)$ and its negative contain together at most $2e^{d h(\rho)}$ patterns, with binary entropy in nats and $0<\rho<1/2$. Integrate the density bound against $q$ and sum over this list. Success in hitting the true signs is exponentially unlikely if $R\log2+h(\rho)+\eta<\log2-1/2$.

Finally $\|A\|\le C\sqrt d$ and at most $\rho d/2$ entries of $a$ are below $\tau\sqrt d$ for sufficiently small fixed $\tau$, except with exponentially small probability. Use a $1/2$-net of size $5^d$ and chi-square tails for the former, conditional binomial tails given typical $\|x\|$ for the latter. Each remaining wrong sign costs at least $\tau^2 d$ in squared measurement error. Thus $C^2c<\rho\tau^2/2$ forces a list hit, including arbitrary tie breaking at zero.

**3. Complex obstruction.** Put $H=N^{k/m}$. With high probability $\sum D_{ii}^2\le 4m$, $\prod D_{ii}\ge e^{-Cm}$ and $\min D_{ii}\ge m^{-2}$ by conditioning on typical $\|x\|$, the law of large numbers for log magnitudes and Gaussian small balls. The complex Gram matrix $I+N^2DPD$ has determinant at most $(1+4mN^2/k)^k$ by trace and rank. This determinant equals the real covolume (each singular value occurs twice in real coordinates). Minkowski in dimension $2m$ therefore puts every candidate in the claim within length $K\sqrt m H$ for fixed $K$. In particular
$$
\|u\|\le K\sqrt m H,\qquad \|PDu\|\le K\sqrt m H/N .
$$

First exclude $r\le\epsilon H\sqrt m$ for small constant $\epsilon$. For tiny distances put $b=m^{-5}N^{-5/m}$. If $r<b$, then $|u_i-ts_i|\le m^2 b$ for some common $t$. Fix $s_1$ and enumerate $O(mH^2)$ possible $u_1$. Necessarily $u_1\ne0$ since otherwise all entries vanish. Replacing $t$ by $u_1/s_1$ doubles the tolerance. Each independent uniform remaining phase meets this condition for some Gaussian integer with probability at most $Cm^2 b$. Indeed a circle of radius $R\ge1$ has $O(R)$ lattice points within distance $1/4$ by disjoint disk packing and each cuts angular length $O(m^2 b/R)$ at the required tolerance. Thus $O(mH^2)(Cm^2b)^{m-1}=o(1)$.

Given $x,z$, for $1\le q\le H$ the number of candidates satisfying the coefficient bound and $r\le q\sqrt m$ is at most
$$
C^m (H/q)^2 q^{2m}.
$$
The minimizing scalar $t$ has modulus at most $CmH$ by $\|Du\|/\|z\|$. Cover this disk at mesh $q$, absorbing polynomial factors into $C^m$. For each center the points $Du$ lie in a ball of radius $Cq\sqrt m$. Their disjoint translated fundamental boxes have volume $\prod D_{ii}^2$ and increase the radius by at most $C\sqrt m$, proving the count by ball volume. For $b\le r\le\sqrt m$, use $q=1$ and the projection estimate to get
$C^m H^2(C\sqrt m H/(Nb))^{2k}=o(1)$ since $H/N=N^{-d/m}$ and $\log N\gg\log m$.
For $q\sqrt m/2<r\le q\sqrt m$, $q\ge1$, the bound becomes
$$
C^m(H/q)^2 q^{2m}(H/(Nq))^{2k}=C^m(q/H)^{2d-2}.
$$
Summing dyadically down from $q=\epsilon H$ gives $o(1)$ for small enough $\epsilon$.

For larger $r$, the conditional projection probability is at most $(C/(N\epsilon))^{2k}$. For each fixed $u$, the chance of phase distance at most $\lambda\sqrt m$ up to rotation is at most $(C/\lambda)2^m(C\lambda)^{m/2}$ by a $\lambda$-net of rotations and requiring at least half the independent phases within $3\lambda$. Multiply these bounds by conditioning first on $x,z$, then averaging, and sum over at most $(CH)^{2m}$ points by unit cube packing. Since $H^{2m}=N^{2k}$, small enough fixed $\lambda$ makes this exponentially small. Take $c_0=\lambda^2$.

## Verification

First attempt, no prior filenames. The problem was open with `lean_status: pending` and no paired Lean statement. Checked against the written model only. No formal or independent verification. I checked the single surplus row, the distinction between exact and expected recovery, and the dependence of the random projector on the planted observation. The overflow check uses the entry bound on $A$ and $y_i=dD_{ii}^2$. The complex count uses real dimension $2m$ and removes the planted line before applying the projection bound.

## Dead ends

An AMP threshold cannot yield the proposed unrestricted real lower bound in view of [AHSS]. The precision guarantee still requires much finer input than logarithmic precision. In the complex case the exact integer sign relation disappears. Claim 3 blocks reading phases directly from a shortest vector, even in $(2,2.027)$. It does not rule out using multiple vectors, further nonlinear processing, or other polynomial-time algorithms.

## References

- No earlier attempts. Related `hypotheses/nonlinear-compressed-sensing-renyi-amp-phase-law.md` discusses GAMP and changes to the sensing ensemble.
- [AHSS] Andoni, Hsu, Shi and Sun, [Correspondence retrieval](https://proceedings.mlr.press/v65/andoni17a.html), COLT 2017, [Appendix C, Algorithm 2 and Theorem 12](https://www.cs.columbia.edu/~andoni/papers/correspondence17.pdf). The one-surplus-row algorithm uses a scale with log of order $d^2$ for polynomial failure probability and typical norm.
- Song, Zadik and Bruna, [NeurIPS 2021 supplement, Appendix F](https://proceedings.neurips.cc/paper_files/paper/2021/file/f78688fb6a5507413ade54a230355acd-Supplemental.pdf). Corollary F.1 allows amplitude noise up to $e^{-(d\log d)^3}/(2\pi)$ at $d+1$. Theorem F.2 concerns failure of exact recovery at $d$. Claim 2 strengthens this for the Gaussian prior to exponentially unlikely small normalized error.
- [ALNS] Aggarwal et al., [Slide Reduction, Revisited](https://arxiv.org/pdf/1908.03724), Theorem 1.1 and §4. [MV] Micciancio and Voulgaris, [deterministic single-exponential SVP](https://cseweb.ucsd.edu/~daniele/papers/Voronoi.pdf), extended abstract and introduction.
- Maillard et al., [NeurIPS 2020 abstract](https://proceedings.neurips.cc/paper/2020/hash/7ec0dbeee45813422897e04ad8424a5e-Abstract.html) on both fields. Chen, Shen and Xu, [arXiv:2608.01654v2](https://arxiv.org/pdf/2608.01654), abstract on random-start AMP and its strong threshold.
- Web search topics included “Gaussian phase retrieval LLL d+1”, “phase retrieval LLL noise precision sample tradeoff”, “complex phase retrieval Gaussian integer lattice”, “phase retrieval d samples lower bound Gaussian MMSE” and “2026 AMP gap 1.13”. I found no matching precision tradeoff, side-information converse or complex lattice obstruction in the sources checked. No priority claim.

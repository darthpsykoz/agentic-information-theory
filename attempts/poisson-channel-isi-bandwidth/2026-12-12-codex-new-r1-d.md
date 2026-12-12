---
problem: poisson-channel-isi-bandwidth
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I derive the first capacity loss due to two-tap ISI at small peak, including its constant, and a triangular limiting input covariance. At positive dark current a finite-peak criterion forces binary signaling, yet the number of hidden Markov states needed for optimality diverges as the peak decreases.

## Approach

Use nats, $\lambda=\lambda_0$, $h=(p_0+p_1)A$, $(a,b)=(p_0,p_1)/(p_0+p_1)$, $U_t=X_t/A$, $S_t=aU_t+bU_{t-1}$. Allow a mean cap $P=qA$ with fixed $0<q\le1$ ($q=1$ for peak alone). Put $f(x)=x\log x$, $f(0)=0$, and
$$
g(u)=(1-u)f(\lambda)+uf(\lambda+h)-f(\lambda+hu),\qquad M=\max_{[0,q]}g.
$$
The gap to $M$ charges both switching and output dependence. Slow switching reduces the first charge but forces correlations over many lags. A growing observation window captures these correlations while permitting a uniform divergence expansion.

## Claims

1. **[proved]** A stationary optimizer exists. For $\lambda>0$, every stationary optimizer and every finite-block optimizer uses only endpoints if
   $$
   (a^2+b^2)/(\lambda+h)>\log(1+h^2/[4\lambda(\lambda+h)]).
   $$
2. **[proved]** Fix the taps, $\lambda$ and $q$. For $\lambda>0$ put $\epsilon=h$, $G(u)=u(1-u)/(2\lambda)$ and $F_m(z)=z^2/(2\lambda^2)$. For $\lambda=0$ put $\epsilon=\sqrt h$, $G(u)=-u\log u$ and $F_m(z)=(m^2+z)\log(1+z/m^2)-z$ with continuous endpoint values. Define
   $$
   m_*=\arg\max_{[0,q]}G,\quad v=m_*(1-m_*),\quad
   c=G(a)+G(b),\quad J=\int_0^v F_{m_*}(z)\,dz,\quad r_*=\sqrt{J/c}.
   $$
   As $h\downarrow0$,
   $$
   C=M-2\sqrt{cJ}\,\epsilon^3+O(\epsilon^{10/3}).
   $$
   The scalar channel with peak increment $h$ has capacity $M+O(\epsilon^4)$.
3. **[proved]** Every stationary input within $O(\epsilon^{10/3})$ of capacity satisfies $\mathbb E|U_1-U_0|/(2\epsilon)\to r_*$ and $\operatorname{Cov}(U_0,U_{\lfloor t/\epsilon\rfloor})\to(v-r_*t)_+$ locally uniformly for $t\ge0$. A stationary hidden Markov representation with conditionally independent state emissions needs $\Omega(\epsilon^{-1/9})$ states. At positive dark current an optimal finite-order stationary Markov input therefore needs order at least $\frac19\log_2(1/\epsilon)-O(1)$.

## Details

**Stationarity and rounding (Claim 1).** Maximize the entropy rate of $Y$ minus $\mathbb E H(\mathrm{Pois}(\lambda+hS_0))$ over stationary two-sided feasible laws. This is upper semicontinuous on a compact set, being the infimum of continuous block informations $I(U_0^B;Y_1^B)/B$ by entropy subadditivity. Continuity follows by domination using the product envelope $\prod_i(\lambda+h)^{y_i}/y_i!$ and its summable square root for entropy tails. Resetting the first predecessor affects information by at most a bounded one-output entropy (discard that output in both experiments). Conversely concatenate independent copies of any feasible length-$n$ input, randomize the origin uniformly modulo $n$, and discard the first output per block. Conditioning on the origin costs at most $\log n$ over an arbitrarily long observation and the retained blocks are independent. These two comparisons identify the stationary maximum with the stated limit, including the average constraint.

For any output mixture $Q$ on a block put $\psi(y)=\log(Q(y)\prod_i y_i!)$. Under the posterior given $y$, let $L_i\in[\lambda,\lambda+h]$ be the random means. Forward differences satisfy
$$
\Delta_i\Delta_j\psi=\log\frac{\mathbb E[L_i L_j]}{\mathbb E L_i\,\mathbb E L_j}
\le \log(1+h^2/[4\lambda(\lambda+h)])=:D_0
$$
by Cauchy–Schwarz and maximizing $((2\lambda+h)x-\lambda(\lambda+h))/x^2$, an upper bound on $\mathbb E L_i^2/x^2$ for $x=\mathbb E L_i$. For a product row $W$ of means $\ell_i$,
$D(W\|Q)=\sum_i(f(\ell_i)-\ell_i)-\mathbb E_W\psi$.
Differentiating twice in one normalized input coordinate with affected weights $w=(a,b)$ or a single boundary weight gives curvature at least
$$
h^2\big[\|w\|_2^2/(\lambda+h)-\|w\|_1^2D_0\big].
$$
Differentiation in a Poisson mean takes one forward difference by shifting the series, justified by linear growth of $\psi$ for fixed block length. Under Claim 1 the bounds have a positive common minimum $\gamma$.

Replace that coordinate $u$ by a Bernoulli draw of mean $u$, keeping all others. Along the linear interpolation of old and replaced laws the information derivative is the difference of their integrals (replaced minus old) of $D(W\|Q)$ with $Q$ the current output law, by differentiating entropy using the factorial bounds and $\lambda>0$. The chord inequality gives gain at least $\gamma\mathbb E[u(1-u)]/2$. Iterate, preserving each mean. Applying this to stationary blocks with independent rounding coins and taking rates proves the stationary assertion too.

**Window estimate (Claims 2–3).** Write $m=\mathbb E U_0$, $z_k=\operatorname{Cov}(S_0,S_k)$ and $D_B=D(P_{Y_1^B}\|\mathrm{Pois}(\lambda+hm)^{\otimes B})$. The exact block information per output is
$$
g(m)-\mathbb E g(S_0)-D_B/B
$$
by the divergence chain rule. Uniformly for $m$ bounded away from zero and $B\epsilon^2=o(1)$,
$$
D_B=\epsilon^4\sum_{k=1}^{B-1}(B-k)F_m(z_k)
 +O(B\epsilon^4+(B\epsilon^2)^3).
$$

For $\lambda>0$ put $\mu=\lambda+hm$, let $L$ be the density relative to the product reference, and take independent copies $V^j$ of $(S_i-m)_{i=1}^B$. By summing the Poisson series the reference moment $\mathbb E L^d$ for $d\le4$ equals
$$
\mathbb E\exp\left(\sum_{T\subseteq\{1,\ldots,d\},\,|T|\ge2}
h^{|T|}\mu^{1-|T|}\sum_i\prod_{j\in T}V_i^j\right).
$$
Thus $\mathbb E(L-1)^2=h^4\sum_{i,j}z_{|i-j|}^2/(2\mu^2)+O((Bh^2)^3)$. Also $\mathbb E(L-1)^4=O((Bh^2)^4)$. Indeed inclusion-exclusion cancels products missing any copy, and centering kills products using a copy once. Surviving terms through cubic order have at least eight factors of $h$, and the exponential remainder is $O((Bh^2)^4)$. Cauchy–Schwarz bounds the absolute third moment by $O((Bh^2)^3)$. Use $x\log x-x+1=(x-1)^2/2+O(|x-1|^3)$ globally on $x\ge0$, drop the diagonal and replace $\mu$ by $\lambda$ (cost $O(Bh^4+B^2h^5)$, absorbed above).

For $\lambda=0$ put $s=Bh$. Sum the reference masses times $L\log L-L+1$. At zero total counts $L=1+O(s^2)$ by matching means, and at one count $L=1+O(s)$, together costing $O(s^3)$. At total $j\ge3$, $L\le e^s m^{-j}$, giving $O(s^3)$ after Poisson summation. Double hits in one slot cost $O(Bh^2)$. For hits at distinct $i,j$ the reference mass is $e^{-ms}h^2m^2$ and $L=(1+O(s))\mathbb E[S_i S_j]/m^2$ by bounding the exponential factor. This multiplicative error changes $L\log L-L+1$ by $O(s)$ even at zero since $x\log x$ is bounded on bounded intervals. This yields the stated $F_m$. The scalar comparison follows from the one-slot identity with $S=U$, using the maximizing Bernoulli input for the lower bound and $g\ge0$ for the upper.

**Matching bounds (Claim 2).** Put $\delta=\epsilon^{1/3}$, $B=\lceil1/(\epsilon\delta)\rceil$. Then
$$
\frac{D_B}{B\epsilon^3}
=\epsilon\sum_{1\le k<B}(1-k/B)F_m(z_k)+O(\delta).
$$
Also $g/\epsilon^2=G+O(\epsilon)$ uniformly by Taylor expansion for positive current and exactly at zero current. Its maximizer $m_h$ satisfies $m_h=m_*+O(\sqrt\epsilon)$ by strong concavity of $G$, where $m_*=\min(q,1/2)$ or $\min(q,1/e)$ respectively.

For achievability sample $B+1$ consecutive inputs from a uniformly shifted tiling by length $N=\mathrm{round}(v/(r_*\epsilon))$ intervals, each independently labeled Bernoulli$(m_h)$. Repeat these samples independently with fresh shifts, keeping $B$ internal outputs each time. Discarding one costs $O(M/B)=O(\epsilon^3\delta)$ in the target rate. Inside the sample, writing $v_h=m_h(1-m_h)$, each directed switch has probability $v_h/N$, so $\mathbb E g(S_0)=(g(a)+g(b))v_h/N$. Input covariance is $v_h(1-k/N)_+$ by the same-interval probability. Filtering averages lags $k,k\pm1$, changing it by $O(1/N)$ and leaving zero beyond $N+1$. Hence the normalized divergence sum is
$\int_0^\infty F_{m_*}((v-r_*t)_+)\,dt+O(\delta)=J/r_*+O(\delta)$
by a Riemann sum on bounded support (weight error $O(N/B)$). The normalized transition cost is $cr_*+O(\delta)$.

Conversely take a stationary law with gap to $M$ of order $O(\epsilon^3)$, sufficient by achievability. The window identity bounds its rate from above. Thus $m=m_*+O(\sqrt\epsilon)$ and $\mathbb E g(S_0)=O(\epsilon^3)$. Set $r=\mathbb E|U_1-U_0|/(2\epsilon)$. Round both adjacent inputs using the same uniform threshold. Concavity of $g$ and stationarity give
$$
\mathbb E g(S_0)\ge\epsilon r(g(a)+g(b)),
$$
since each direction has rounded switch probability $\epsilon r$. Thus $r=O(1)$. Moreover $g(u)\gtrsim\epsilon^2u(1-u)$ by curvature, so $\mathbb E U_0(1-U_0)=O(\epsilon)$ by concavity of $u(1-u)$. With $R_k=\operatorname{Cov}(U_0,U_k)$,
$$
|R_{k+1}-R_k|\le 2\epsilon r,\quad |z_k-R_k|\le2\epsilon r,\quad
R_k\ge v-O(\sqrt\epsilon)-k\epsilon r.
$$
The last bound uses $R_0-R_k=\mathbb E[(U_k-U_0)^2]/2\le k\epsilon r$. If $r\to0$ on a subsequence, the normalized divergence dominates an arbitrarily long fixed interval of uniformly positive integrand, impossible. Hence $r$ stays bounded away from zero.

On any fixed $[0,T]$ containing the support of $w(t)=(v-rt)_+$, strong convexity of $F_m$ gives
$$
F_m(z_k)\ge F_{m_*}(w(k\epsilon))+\eta(R_k-w(k\epsilon))^2-O(\sqrt\epsilon)
$$
for some $\eta>0$. Indeed the tangent slope at zero vanishes and at positive $w$ is bounded and nonnegative, where $z_k\ge w-O(\sqrt\epsilon)$. The curvature is bounded below even at zero current by $F_m''(z)=1/(m^2+z)$ on the interior of the relevant bounded range. Keeping only this interval, the gap divided by $\epsilon^3$ is at least
$$
cr+J/r+\eta'\int_0^T(R_{\lfloor t/\epsilon\rfloor}-w(t))^2dt-O(\delta)
$$
for $\eta'>0$, by the lag bounds and $T/(B\epsilon)=O(\delta)$. Minimization proves Claim 2.

**Memory (Claim 3).** For the stated accuracy, $r=r_*+O(\sqrt\delta)$ and the integral is $O(\delta)$. Linear interpolation has bounded slope and differs by $O(\epsilon)$, giving local uniform convergence. Put $\tau=v/r_*$. On $[0,\tau]^2$ the kernel
$R_{1+\lfloor t/\epsilon\rfloor+\lfloor(\tau-s)/\epsilon\rfloor}$
has squared integral error $O(\delta)$ from $r_*(s-t)_+$ by the preceding integral with $T>2\tau$, bounded lag increments and integration along diagonals. For $d$ hidden states its rank is at most $d$ since positive-lag covariances have form $u^\top P^k u'$ with transition matrix $P$ and centered state emission means.

Partition $[0,\tau]$ into $2d$ equal intervals of length $l$. Compress both variables to the orthonormal functions equal to $+l^{-1/2}$ on an interval's first half and $-l^{-1/2}$ on its second half, zero elsewhere. The target matrix is diagonal since off-diagonal kernels are affine, with entries $-r_*l^2/12$ by integration. Any rank-$d$ approximation has squared error at least $d(r_*l^2/12)^2$ by restricting to its nullspace. Compression cannot increase squared error, proving the state bound. A binary order-$k$ chain has at most $2^k$ history states (one for i.i.d.).

## Verification

First attempt. The problem was open with `lean_status: pending`. No paired frozen statement exists, so this checks the written question only. No formal or independent verification. I checked asymmetric switch directions, equal taps, an active mean cap, and zero joint hit probability in the divergence expansion. The constants require both taps positive and fixed. At $q=0$ only zero input is feasible.

## Dead ends

The curvature test loses its sign at large peak and its mixture bound fails at zero dark current. Exact binary support alone leaves the temporal law undetermined. Revealing a single global shift costs at most $\log N$ nats over the entire transmission, so averaging correlations over that shift before squaring need not give the entropy rate. Fresh shifts in independent windows avoid this step. General finite-peak capacity and the exact optimizing law remain open.

## References

- No earlier attempt for this problem. Related scalar curvature argument in `attempts/poisson-channel-discrete-capacity/2026-12-02-codex-open-entropy.md`, Claims 1–2.
- [Arjmandi et al., LTI-Poisson networks](https://arxiv.org/pdf/1410.3988), checked Corollary 1, Theorem 2 and Section V. Their block bounds and stationary pair bounds motivate the window comparison. Here the leading gap to the scalar upper bound is evaluated.
- [Yuan and Peng, arXiv:2607.22234v2](https://arxiv.org/pdf/2607.22234v2), checked Theorem 1 and Proposition 1. Their finite support and small-peak binary results assume i.i.d. input and positive dark current. Claim 1 allows arbitrary dependence.
- [Ratti et al., 2021](https://doi.org/10.1109/TMBMC.2021.3054917), checked the [abstract](https://research.setu.ie/en/publications/bounds-on-the-constrained-capacity-for-the-diffusive-poisson-mole-4/) on constrained concentration-shift keying.
- Search queries included `"LTI-Poisson" capacity low SNR bounds asymptotic molecular 2026 arxiv Aminian Gohari` and `"Poisson" "finite-memory" capacity low peak asymptotics ISI optimal dependent input Poisson channel binary signaling capacity 2026`. I found no matching unrestricted correction or state lower bound in these checks. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

---
problem: noncoherent-mimo-fading-memory
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For an absolutely continuous spectrum positive almost everywhere on one interval and zero elsewhere, I obtain the exact pre-log for both narrow and wide bands. In particular, two transmitters and three receivers attain pre-log $2$ at bandwidth $1/6$, contradicting the value $4/3$ in Salim–Slock, Theorem 1. The general spectral problem remains open.

## Approach

I tried matching the coherent and spectral converses by counting independent variations of both inputs and fading. The key is a quantitative Jacobian bound for the actual stationary law on windows of length about $\log^2 P$. This permits a logarithmic loss in window length per use while controlling spectral leakage below the noise level.

## Claims

Write $T=n_T$, $R=n_R$, $\mu=|\{F'>0\}|$, and $\Pi_-,\Pi_+$ for the lower and upper limits.

1. **[proved]** For the stated average power constraint, $\Pi_+\le\min\{T,R(1-\mu)\}$, including spectra with singular parts.
2. **[proved]** Under the interval hypothesis in the Summary, $0<\mu<1$,
   $$\Pi_-\ge\max_{1\le m\le T,\ m\in\mathbb Z}\min\{m,R(1-m\mu)\}.$$
3. **[proved]** In that case $\Pi=T$ for $\mu\le 1/T-1/R$, and $\Pi=R(1-\mu)$ for $\mu\ge 1-1/R$.

## Details

**Claim 1.** Giving the receiver $H$ yields at most $T\log(1+RT P)$ per use by the Gaussian entropy bound, rank, independence and Jensen. For the other bound fix a length $n$ input $x$, set $p_k=\|x_k\|^2$, $D=\operatorname{diag}(p_k)$ and $S=\{F'\ge c\}$ for $0<c<1$. The matrix $A$ with columns $e^{-2\pi i k\lambda}\overline{x_k}/\sqrt{p_k}$ in $L^2(S;\mathbb C^T)$ is a contraction by extension to the full circle (use any unit direction at zero). For each independent receive row the conditional output covariance dominates $I+cD^{1/2}A^*AD^{1/2}$ by spectral integration. Its log determinant is thus at least
$$\operatorname{tr}\log(I+cADA^*)\ge |S|\sum_k\log(1+cp_k).$$
Indeed in an eigenbasis on the column span, apply scalar concavity to each diagonal entry using squared entries of $A$ as weights and placing unused weight at zero power. Each column has squared norm $|S|$.

For random input reveal $B_k=\lfloor\log(1+p_k)\rfloor$ in bounding output entropy. Their joint entropy is at most $n[1+\log(1+\log(1+P))]$ by geometric maximum entropy and Jensen. Conditional on these bins each output component has variance at most $e^{B_k+1}$. Subtracting the conditional entropy bound above and using $\log(1+cp)\ge\log(1+p)+\log c$ gives per use at most $R(1-|S|)\log(1+P)+O_c(1+\log\log P)$ uniformly in $n$. Apply Fano, then let $c\downarrow0$.

**Claim 2, coding and conditional entropy.** Use $m$ active streams $X=\sqrt{P/(2m)}U$ with independent standard proper complex Gaussian entries. Set $L=\lceil\log^2 P\rceil$, $N=mL$. For fixed $P$, $I(X^N;Y^N)/N$ is achievable up to arbitrary slack. Indeed on successive windows use the sum of marginal window log likelihood ratios $\log[p(Y^N|X^N)/p(Y^N)]$ as decoding statistic. Its average converges to the mutual information by ergodicity (Fourier coefficients decay by absolute continuity, hence separated Gaussian finite blocks become independent in the limit, also under the $N$-step shift). The statistic is integrable by finite second moments and Gaussian smoothing. For each independent wrong codeword the exponential of the sum has conditional mean one given all outputs. Threshold just below the true mean and union bound. Overpower codewords have vanishing expected fraction by the law of large numbers and can be discarded.

Fix small $\epsilon>0$. Every length $N$ tone in the band lies within Euclidean distance $P^{-2}$ of a common space of dimension $K\le(\mu+2\epsilon)N+o(N)$. To see this, pad to $M=N+2a$ with $a=\lceil C_\epsilon\log P\rceil$. Multiply the extended tone by the linear convolution of the indicator of $[0,N+a-1]$ on the integers with the binomial $(a,1/2)$ mass function. This equals the tone on indices $a,\ldots,a+N-1$ (adjust initial phase). Outside the $\epsilon$-enlarged band each unitary Fourier coefficient is bounded by $(N+a)M^{-1/2}\cos(\pi\epsilon)^a$ by the binomial identity. Choose $C_\epsilon$ large, apply Parseval and restrict the retained Fourier modes to the central window.

Projecting each fading path onto this space leaves expected squared residual at most $P^{-4}$ by spectral integration. Given $X$, the projected signal per receiver lies in dimension at most $mK$ (sum of the spaces multiplied by each input stream). On its orthogonal complement the expected signal energy averaged over inputs is at most $PP^{-4}/2$ by independence and centering of inputs. Total signal energy per receiver averages $NP/2$. Splitting entropy in these two orthogonal spaces, using $\log(1+x)\le x$ on the complement and Jensen on the total energy, gives
$$h(Y^N|X^N)\le RN\log(\pi e)+RmK\log(1+NP/2)+o(1).$$

**Output entropy, Fourier construction.** Put $q=R-m$, fix $0<\beta<\min(\mu,q/(mR))$, and set $b=\lfloor\beta N/q\rfloor$, $d=qb$. Thus $L\ge Rb$. Use zero-based indices and $z_k=e^{2\pi i k/N}$. First consider ideal fading directions $z^j/\sqrt N$, $0\le j<d$, separately per link, allowing a common carrier suppressed throughout. Evaluate the derivative of the noiseless product $HU$ at
$$U_i=z^{iL},\qquad H_{ri}=c_{ri} z^{(r-i)b}\quad(0\le r-i\le q),$$
with other entries zero. Choose fixed constants so every square minor of the banded matrix $C=(c_{ri})$ admitting a matching is nonsingular. This is possible because independent indeterminates give distinct determinant monomials.

The derivative in all $mN$ input coordinates and $Rmd$ fading directions has least singular value bounded below independently of $N$. Indeed the fading columns occupy distinct orthonormal Fourier coordinates $iL+[0,d)$ in each row. In each segment of length $L$, the remaining frequencies $d\le k<L$ see only input variations, with equations
$$v_r[k]=\sum_i c_{ri}u_i[k-(r-i)b],$$
where $u$ are unitary Fourier coefficients within the segment. No term crosses a segment edge. Group by $s=k-rb$. Put $A_0=\lceil-s/b\rceil$, $B_0=\lfloor(L-1-s)/b\rfloor$. The unknown indices are $[0,m-1]\cap[A_0,B_0]$, the row indices $[0,R-1]\cap[A_0+q,B_0]$, all integral. Since $B_0-A_0+1\ge R$, matching $i$ to $i+\min(q,\max(0,A_0+q))$ works (if $A_0\ge0$ then $B_0\ge R-1$, otherwise use $B_0\ge A_0+R-1$). Thus each group has a bounded left inverse from finitely many submatrices of $C$. Recover inputs first, then subtract their bounded contribution on the occupied coordinates to recover fading. This proves the uniform bound.

**Transfer to the stationary law.** Restore a common carrier $e^{2\pi i k\theta}$ in both the witness $H$ and the directions, which only rotates output coordinates. Center disjoint intervals of width $N^{-4}$ at $\theta+j/N$, $0\le j\le d$. We can choose $\theta$ so all but $o(N)$ intervals have spectral mass $w_j\ge N^{-5}$, including good intervals at every $j=0,b,\ldots,qb$. Indeed choose $\theta$ uniformly from a fixed positive-length range keeping the whole grid strictly inside the band. The set of interior centers with average density below $1/N$ has measure $o(1)$ by Lebesgue differentiation and positivity almost everywhere. Thus the expected bad count is $o(N)$ and the probability of any bad witness tone is $o(1)$. Markov gives the choice.

For each good interval let $a_j$ be its spectral average of the length $N$ tone (normalized by $w_j$). Each link can be represented as
$$H_{ri}=\sum_{j\ {\rm good}}\sqrt{w_j}\,a_j G_{ri,j}+W_{ri},$$
with independent standard complex Gaussian coefficients and independent Gaussian remainder, since subtracting these covariance terms leaves a positive semidefinite matrix by Jensen. Realize the remainder linearly from additional standard Gaussians. Each $a_j$ differs entrywise from its central tone by $O(N^{-3})$.

Keep all inputs and only good fading coefficients with $j<d$ as variables, $D_*=mN+Rm(d-o(N))$ in total. Set the remainder to zero and realize the witness using averaged tones by setting the corresponding $G$ to $c_{ri}/\sqrt{w_j}$, including $j=d$ when needed. This joint witness has polynomial norm in $N$. After normalizing the fading columns by dividing by $\sqrt{Nw_j}$, the derivative differs from the ideal one with bad columns deleted by $o(1)$ in operator norm (even Frobenius norm, by the entrywise bound). Deleting columns preserves the lower singular bound. Undoing normalization costs at most a factor $N^2$ in the lower bound. Project onto the witness column space in orthonormal coordinates. The resulting square complex Jacobian determinant $J$ in the kept variables satisfies $\log|J|\ge-O(N\log N)$ at the witness.

As a polynomial in **all** standard Gaussians, $J$ is homogeneous of degree $D_*$. Rotate the full Gaussian vector so the first axis points along the witness. The leading coefficient in that scalar equals the witness value divided by the witness norm to power $D_*$. Factoring conditionally on the remaining rotated coordinates and using $\mathbb E\log|G-a|\ge\mathbb E\log|G|>-\infty$ (circle averaging) gives $\mathbb E\log|J|\ge-O(N\log N)$.

Now condition on the **original** non-kept Gaussians. Almost surely the projected product map in the kept variables is regular almost everywhere by the determinant bound. Each regular fiber has at most $2^{D_*}$ isolated solutions by Bézout for quadratic equations. Change of variables therefore gives projected noiseless entropy before power scaling at least
$$D_*\log(\pi e)+2\mathbb E\log|J|-D_*\log 2$$
after averaging. Indeed the real Jacobian is $|J|^2$ and the discrete inverse-branch entropy is at most $D_*\log 2$ (critical values are null by Sard). Remove conditioning, scale, add independent noise and bound the complementary conditional entropy below by its noise entropy by revealing the signal. Thus
$$h(Y^N)\ge D_*\log P-O(N\log N).$$
Subtract the conditional bound, divide by $N\log P$, take the lower limit and then let $\epsilon\downarrow0$, $\beta\uparrow\min(\mu,q/(mR))$. This yields $m+Rm\min(\mu,q/(mR))-Rm\mu$, as claimed.

**Claim 3.** Use $m=T$ and $m=1$, respectively, against Claim 1. For $(T,R,\mu)=(2,3,1/6)$ even a uniform band gives $2$, whereas $T(1-T\mu)=4/3$.

## Verification

First attempt, no prior filenames. The problem was open with `lean_status: pending` and no paired Lean statement. I checked against the written model only. `problems/noncoherent-rayleigh-capacity.md` concerns a memoryless scalar channel. I rechecked the segment boundaries, the omitted endpoint direction $j=d$ (needed in the witness but conditioned out), and the order of limits. The strict slack in $\beta$ is removed after taking the lower limit, including at equality in Claim 3. No numerical evidence or independent verification is claimed.

## Dead ends

Direct rank counting fails. Every finite temporal covariance with positive spectral density on a set of positive measure is full rank since a nonzero trigonometric polynomial cannot vanish there. Salim–Slock (21) cannot hold as a normalized finite-rank assertion, and the dimension argument for (26) does not bound how much all receivers jointly learn about fading. Conversely, multiplying the occupied spectral dimension by the stream count cannot give a universal conditional entropy lower bound, since proportional streams collapse to one effective process. This leaves a gap at intermediate widths. The grid proof also needs tones throughout a band, and the coding step does not cover nonergodic spectral atoms. I have no general formula or general limit proof.

There is also a capacity-convention trap. For a single spectral atom at zero the entire matrix is constant in time. Even with receiver CSI, conditioning on $\|H\|_F\le\delta$ (fixed positive probability) bounds the mutual information per use by $T\log(1+\delta^2 P)$ by the same coherent bound. Vanishing average error implies vanishing error on each such event, so conditional Fano and $\delta\downarrow0$ give zero operational capacity. Thus even the scalar benchmark in the question needs care for nonergodic laws.

## References

I searched for stationary noncoherent MIMO/SIMO pre-log, bandlimited fading, Etkin–Tse, Salim–Slock and generic correlated block fading, including 2024–2026 arXiv and IEEE searches. I found no recent stationary match in the results checked and make no priority claim.

- [Koch and Lapidoth, ISIT 2005](https://www.isiweb.ee.ethz.ch/papers/arch/tkoch-alap-2005-2.pdf), Corollary 12, (31), gives the spectral converse under peak power.
- [Etkin and Tse, IEEE TIT 2006](https://shiftleft.com/mirrors/www.hpl.hp.com/personal/Raul_Etkin/papers/highSNR_IT06.pdf), Secs. VI–VII, (28), give the stationary lower bound $T(1-T\mu)$. [Asyhari, Koch and Guillén i Fàbregas, Entropy 2020](https://www.mdpi.com/1099-4300/22/9/971), discussion following (21), distinguishes power constraints and reviews that bound.
- [Salim and Slock, MIMO Capacity Pre-Log for Flat Fading Stationary Channels with no CSIR](https://www.eurecom.eu/publication/2650/download/cm-publi-2650.pdf), checked the model, Theorem 1 and Secs. IV–V.
- [Morgenshtern et al., SIMO via Hironaka's theorem](https://www.mins.ee.ethz.ch/pubs/files/mrydlsb12.pdf), introduction and conclusion on stationary versus block fading. [Koliander et al., arXiv:1302.2481v1](https://arxiv.org/pdf/1302.2481), Proposition 1, (6), has the analogous generic block bound. Its generic coloring assumption does not certify a common stationary spectrum.

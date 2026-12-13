---
problem: gaussian-wiretap-helper-jammer
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

At arbitrary fixed positive powers I obtain the quadratic and cubic terms of secrecy capacity as the channel approaches reverse degradation with a strictly stronger eavesdropper. Independent, slightly mismatched discrete constellations attain the expansion and strictly beat every jointly Gaussian helper near the boundary on either side. Requiring secrecy even against the noiseless sum at Eve loses a fixed fraction of the leading term.

## Approach

Fix $|g|>1$, $g_H\ne0$, $P,P_H>0$. Vary $h_H$ and write
$$
J=(g_H/g)X_H,\quad Q=(g_H/g)^2P_H,\quad
d=gh_H/g_H-1,\quad \tau=1/|g|,\quad D=1-\tau^2.
$$
Bob sees $Y=X+(1+d)J+N$ and Eve sees $E=Z/g=X+J+\tau N'$ with standard Gaussian noises. At $d=0$ Eve can simulate Bob. I tried to attain the Sato converse by making the part of $J$ unpredictable from a coarse sum have the full linear prediction error. Independent Poisson counts have exactly linear conditional means given their sum. Large spacing protects the count sum, while a small spacing difference lets Bob learn more than Eve about the split.

## Claims

Put $V=PQ/(P+Q)$, $w=Q/(P+Q)$ and $C(x)=\tfrac12\log_2(1+x)$.

1. **[proved]** As $d\to0$ from either side, in bits per use,
   $$
   C_s=\frac{V}{2\ln 2}\left(\frac{d^2}{D}+
   \frac{2w\tau^2d^3}{D^2}\right)+O\big(d^4\ln(1/|d|)\big).
   $$
   This holds also for strong secrecy.
2. **[proved]** Replacing Eve by the noiseless observation $X+J$ gives capacity $C_0\le C(Vd^2)$, with $C_0=C(Vd^2)+O(d^4\ln(1/|d|))$. Thus $C_0/C_s\to D$. This restriction applies in particular to secure codes with discrete sums satisfying $H(X^n+J^n\mid E^n)=o(n)$ at each fixed $d$.
3. **[proved]** Restrict only the helper vector to be jointly Gaussian with arbitrary temporal covariance. Its capacity $C_G$ is zero for $d\ge0$. For $d=-u$, $u\downarrow0$, it matches the quadratic term but loses at cubic order,
   $$
   C_s-C_G=\frac{V(1-w)(1+\tau^2)}{4D^2\ln 2}u^3+o(u^3).
   $$

## Details

**Converses for 1 and 2.** For any $k$ with $|k|\tau<1$, couple Bob's noise as $k\tau N'+\sqrt{1-k^2\tau^2}\,G$ with fresh standard Gaussian $G$, independently across uses. This preserves reliability and leakage. Fano and weak secrecy give
$$
nR\le I(X^n,J^n;Y^n\mid E^n)+o(n)
\le nC\left(\frac{(1-k)^2P+(1+d-k)^2Q}{1-k^2\tau^2}\right)+o(n).
$$
Indeed subtract $kE^n$, drop conditioning in the positive entropy and use the Gaussian maximum entropy bound with the average variance. Independence kills centered cross terms, and conditioning on both inputs and Eve leaves only the fresh noise. This is a choice of coupling and estimator in Tang et al.'s Sato method. Take $k=1+wd$, admissible near zero. The numerator is $Vd^2$ and expanding the denominator gives Claim 1's upper bound with $O(d^4)$ remainder. Setting $\tau=0$ gives Claim 2's upper bound for every $d$. The extra leakage from revealing a discrete sum is at most its conditional entropy given Eve.

**Achievability for 1 and 2.** In this proof allow $\tau=0$ for Claim 2. Write $c=\tau^2/D$ and take
$$
r=1+cd,\quad L^2=256\ln(1/|d|),\quad m=\lceil L^2\rceil,\quad
\lambda=P/L^2,\quad \mu=Q/(rL)^2.
$$
For small nonzero $d$, draw independent counts $A,B$ with respective Poisson parameters $\lambda,\mu$, each conditioned to be at most $m$. Use $X=L(A-\mathbb EA)$ and $J=rL(B-\mathbb EB)$. Both powers have strict slack. For a truncated count $T$ of parameter $u<1$, $\mathbb ET=u\Pr(T<m)<u$ and $\mathbb ET(T-1)=u^2\Pr(T<m-1)\le(\mathbb ET)^2$ since $\Pr(T=m-1)\ge\Pr(T=m)$.

Use iid private helper draws. The standard wiretap random coding rate $I(A;Y)-I(A;E)$ is achievable in closure. Briefly, generate iid sender words with a uniform private index of rate $b>I(A;E)$ per message, decoding both indices at total rate below $I(A;Y)$ by the information density threshold test (LLN for the sent word and union bound for independent competitors). For each message, Jensen over unsent words bounds expected divergence to the product Eve marginal by
$\mathbb E\log_2(1+2^{\imath(A^n;E^n)-nb})$ up to index rounding, where $\imath$ is log likelihood ratio in bits. This tends to zero exponentially by $\ln(1+x)\le x^s/s$ for small $s>0$, since single-use information density is bounded above by $-\log_2\min_a\Pr(A=a)$ and the log base two moment of $2^{s\imath}$ has derivative $I(A;E)$ at zero. Averaged divergence bounds leakage. Power concentration and vanishing expected error and leakage give fixed public books. This argument also covers discrete noiseless Eve.

Undo deterministic offsets and put $S=A+B$. Bob observes $LS+t_Y LB+N$ with $t_Y=(1+d)r-1$. For $\tau>0$, Eve after scaling observes $LS/\tau+t_E LB+N'$ with $t_E=(r-1)/\tau$. For $\tau=0$ Eve sees $LS$ exactly and set $t_E=0$. Rounding to the nearest multiple of $L$ at Bob errs with probability at most $2e^{-L^2/32}$ since $|t_Y|m\le1/4$ eventually. Fano gives $H(S\mid Y)=o(d^4)$. Adding $S$ to both observations therefore gives
$$
I(A;Y)-I(A;E)\ge F(t_Y)-F(t_E)-o(d^4),\qquad
F(t)=I(B;tLB+N\mid S).
$$
Here $I(A;S)$ cancels and $A$ determines $B$ given $S$.

Let $U=L(B-\mathbb E[B\mid S])$. For $t=O(d)$,
$$
F(t)=\frac{t^2}{2\ln 2}\mathbb E U^2+O(d^4 L^2).
$$
Indeed the subtracted remainder in nats is the mean divergence of $N+tU$ given $S$ from standard normal, by the divergence chain rule. Bound it by mean chi-square divergence, equal by Gaussian integration to $\mathbb E e^{t^2UU'}-1$ for a conditionally independent copy $U'$ given $S$. The linear term vanishes and $t^2L^2m^2=o(1)$, so the bound is $O(t^4\mathbb E U^4)=O(d^4L^2)$ by conditional Jensen and $\mathbb EB^4=O(\mu)$.

For $S\le m$, $B$ given $S$ is binomial with success probability $\mu/(\lambda+\mu)$. Consequently
$$
\mathbb E U^2=L^2\frac{\lambda\mu}{\lambda+\mu}+o(d^4)
=\frac{PQ}{Pr^2+Q}+o(d^4).
$$
Indeed before truncation the sum is Poisson of mean $\lambda+\mu<1$ eventually. Its tail above $m$ even weighted by $1+S^2$ is $O(e^{-m})$ by the exponential moment. This bounds both the discarded contribution and the normalization error before multiplication by $L^2$, since $B\le S$.

Finally $t_Y=d/D+cd^2$ and $t_E=\tau d/D$, so $t_Y^2-t_E^2=d^2/D+2cd^3/D+O(d^4)$. Multiplying by $V(1-2c(1-w)d+O(d^2))$ proves both lower bounds. The blocklength limit precedes the gain limit.

**Claim 3.** Subtract known means and orthogonally diagonalize the covariance of $J^n$. In a coordinate with helper variance $q$ and sender variance $p$, Bob and Eve have noise variances $B=1+(1+d)^2q$ and $T=\tau^2+q$. Couple each noisier output as the cleaner one plus independent noise, independently across coordinates. Fano and secrecy bound rate by the average of
$$
[C(p/B)-C(p/T)]_+.
$$
Indeed $I(X^n;Y^n\mid E^n)$ is at most the sum of coordinate conditional informations by the chain rule and product channel. Each is zero for $B\ge T$, and otherwise is maximized at Gaussian input since linear prediction from Eve upper bounds Bob's conditional entropy with equality for Gaussian input. This proves the zero side.

For $d=-u$ only $q>0$ with $t=D/(uq)<2-u$ contribute. Charge each coordinate cost $W=w^2p+(1-w)^2q$, averaging at most $V$. Set $a=p/(p+q)$, $H=w^2a+(1-w)^2(1-a)$, and $f_a(x)=\ln(1+(1-a)x)-\ln(1+x)$. On those coordinates,
$$
\frac{2\ln 2}{W}[C(p/B)-C(p/T)]=
\frac{u}{D}\frac{t(1-a)}{H}
\left[f_a\big((t/D-2)u+u^2\big)-f_a(ctu)\right].
$$
After factoring out $u^2/D$, the leading term is $t(2-t)a(1-a)/H$. It has unique maximum one at $(t,a)=(1,1-w)$ on $[0,2]\times[0,1]$, since $H-a(1-a)=(a-1+w)^2$. The Taylor expansion is uniform there since $H$ stays positive. Thus the first correction to the maximum is the correction at that point, up to $o(u)$ (maximizers converge there by compactness, and the point is feasible). Using $f_a(x)=-ax+a(2-a)x^2/2+O(x^3)$ gives the factor
$$
1-\big[(1-w)/2+(1+w)c\big]u+o(u).
$$
The same point exhausts both budgets by using fraction $Qu/D$ of the coordinates at $q=D/u$, $p=Pq/Q$, with silence elsewhere. Independent Gaussian noise there and the scalar Gaussian wiretap code attain the difference in closure (round the active length down, use power slack and then take limits). The random coding proof above applies since Gaussian information densities have exponential moments near zero. Multiplying by $Vu^2/(2D\ln 2)$ and subtracting from Claim 1 yields Claim 3.

## Verification

First attempt. The problem is open with `lean_status: pending`. There is no paired frozen Lean statement, so I checked against the written model only. I checked signed rescaling, centering, truncation, the two cubic coefficients and the noiseless limit. No independent review or formal verification.

## Dead ends

The converse discards conditioning after subtraction. I cannot force equality for arbitrary gains. Taking $r=1$ makes Eve see only a noisy count sum and yields just the noiseless leading coefficient in this construction. The offset $cd$ recovers the missing factor. Fixed-variance iid Gaussian jamming gives zero locally, but extending this observation to Gaussian vectors fails for $d<0$ because a vanishing active fraction permits diverging variances. The estimates are not uniform as $|g|\downarrow1$. Exact capacity away from the boundary and an optimal helper law remain open here.

## References

- No prior file in `attempts/gaussian-wiretap-helper-jammer/`. Related `attempts/gaussian-mac-wiretap-channel/2026-12-12-codex-new-r1-g.md` treats the proportional sum and unequal-power limits and uses the random coding argument adapted above. Repository searches for helping jammers, cooperative jamming, Poisson splitting and near degradation found no matching expansion.
- Tang, Liu, Spasojević and Poor, [Interference Assisted Secret Communication](https://www.winlab.rutgers.edu/~xtang/work/papers/journal/IASC_final.pdf), author final, Theorems 2–3 and Lemma 3, also [arXiv](https://arxiv.org/pdf/0908.2397), (22) and (31)–(33). The contribution here is matching the local expansion of the converse by a discrete lower bound.
- He and Yener, [Providing Secrecy With Structured Codes](https://wcan.ee.psu.edu/papers/XH_TIT_2014.pdf), Remark 8 on the degrees-of-freedom discontinuity. Fritschek and Wunder, [Gaussian MAC and helper bounds](https://arxiv.org/pdf/1712.04274), §III-E on the equal-strength singularity and generalized degrees of freedom.
- Rana, Chou and Kim, [Helper-Assisted Coding for Gaussian Wiretap Channels](https://arxiv.org/pdf/2601.20678), 2026, abstract and Definition 1 on short codes with a public helper message. Searches for finite-SNR helper secrecy capacity, near-degraded gain perturbations, Sato tightness and Poisson alignment did not locate these fixed-power coefficients. No priority claim.

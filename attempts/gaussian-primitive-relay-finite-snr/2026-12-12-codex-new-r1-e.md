---
problem: gaussian-primitive-relay-finite-snr
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain a strict converse at the benchmark by analyzing near equality in the Gaussian transport bound. The explicit gap is tiny. Exact capacity remains open.

## Approach

I tried matching the El Gamal–Gohari–Nair (EGN) upper bound. Near equality forces the relay observation given the input and index to have nearly minimal transport correlation with a Gaussian. I split that coupling using a weak Gaussian observation, then use a second observation chosen to cancel a likelihood cross term. Together these would let the receiver extract more information than the relay observation can supply.

## Claims

1. **[proved]** At $S_{12}=S_{13}=1$, $C_0=1/2$, capacity in bits per use is at most
   $$\tfrac12\log_2(8/3)-10^{-18}/\ln 2.$$

## Details

**Proof of Claim 1.** Use nats, natural logs and whole $n$-vectors. Write $i=I/n$, $h_n=h/n$, $H_n=H/n$, $\langle U,V\rangle=\mathbb E[U^TV]/n$, $\|U\|_2^2=\langle U,U\rangle$. Normalize to $Z=X+N$ at the relay, $Y=X+N'$ at the destination with independent standard Gaussian noises, $|X|\le\sqrt n$ almost surely (Euclidean length), $J=f(Z)$, $H_n(J)\le c=\frac12\log 2$. Put
$$b=\tfrac12\log(8/3),\quad a=2/3,\quad \epsilon=10^{-18}.$$
Suppose $r=i(X;Y,J)\ge b-\epsilon$. We derive a contradiction uniformly in $n$, which suffices by Fano.

**Transport constraints.** Let $S=(X,J)$, $d=\exp(-2H_n(J|X))$, so $h_n(Z|S)=\frac12\log(2\pi\mathrm e d)$. Write $\sqrt k$ for the supremum of $\langle Z,G\rangle$ over couplings with $G$ standard Gaussian independent of $S$. Then
$$a-2\epsilon\le a\exp(-2\epsilon)\le d\le k\le 1.$$
Indeed $r\le 2c-H_n(J|X)$, and the conditional Gaussian transport inequality of Bai–Wu–Özgür gives $k\ge d$. In general for a vector $U$ given $F$, one can couple a standard Gaussian independent of $F$ with correlation at least $\exp(h_n(U|F))/\sqrt{2\pi\mathrm e}$ (suprema suffice). All conditional laws transported here have densities and finite second moments almost surely. For conditional Talagrand one can apply the same theorem to the centered, scaled variable and use $\exp(u)\ge 1+u$. Conditional transport costs are attained since joint laws with fixed two marginals sharing the conditioning variable form a weakly compact set and squared distance is lower semicontinuous. The upper bound uses $\langle Z,G\rangle=\langle N,G\rangle$.

For each coupling replace $Y$ by $Y'=X+G/\sqrt6+\sqrt{5/6}\,G'$ with fresh standard Gaussian $G'$. This preserves $(X,J,Y)$ in law with $Y'$ in place of $Y$. Since $Z$ determines $J$, we have $r\le i(X;Z,Y')$ for every coupling. Taking correlations to $\sqrt k$ gives
$$r\le c+\tfrac12\log\frac{10/9-\frac4{3\sqrt6}(\sqrt k-\sqrt a)}{5/6}$$
by bounding $h_n(Y'|Z)$ using $\|Y'-2Z/3\|_2^2\le 14/9-4\langle Z,G\rangle/(3\sqrt 6)$ and $h_n(Y'|X,Z)$ from below by conditioning also on $G$. At $k=a$ the right side is $b$. Thus $\sqrt k-\sqrt a\le (10/9)(3\sqrt6/4)(1-\exp(-2\epsilon))<5\epsilon$, giving
$$k\le a+10\epsilon,\qquad k-d\le\delta:=12\epsilon.$$
Also $r=i(X;J)+i(X;Y|J)$, $i(X;J)\le c+\frac12\log d\le b-c+8\epsilon$, and $i(X;Y|J)\le c$. Hence
$$i(X;Y|J)\ge c-9\epsilon,\qquad i(X;Z|J)\le 2c-b+\epsilon.$$

**Stability from a split coupling.** For $t>0$ take $A=\sqrt t Z+G_0$ with fresh standard Gaussian noise. Set $M=\mathbb E[Z|S,A]$, $m(t)=\|Z-M\|_2^2$, $L(t)=2i(Z;A|S)$. Vector I-MMSE gives $L'=m$, nonincreasing by degradation, with $L(0)=0$ and $m\le v=\|Z-\mathbb E[Z|S]\|_2^2\le1$. I use
$$k\ge t m(t)^2+d\exp(-L(t)).$$
To see this, couple $A_c=A-\mathbb E[A|S]$ to a standard Gaussian $G_1$ independent of $S$ by Gaussian Talagrand, conditionally on $S$. Then
$$\|A_c-G_1\|_2^2\le tv-L(t)\le t(v-m(t)),$$
since the first right side is twice the average relative entropy to standard Gaussian divided by $n$. Draw $G_1$ using only $(S,A)$ and independent randomness. Thus
$$\langle Z,G_1\rangle=\sqrt t\,v+\langle M-\mathbb E[Z|S],G_1-A_c\rangle\ge\sqrt t\,m(t).$$
Next couple $Z$ given $(S,A)$ with a standard Gaussian $G_2$ independent of $(S,A)$, using randomness independent of $G_1$ given $(S,A,Z)$. Its correlation can be taken at least $\sqrt{d\exp(-L(t))}$ by conditional transport, since $h_n(Z|S,A)=h_n(Z|S)-L(t)/2$. Given $S$, the two Gaussians are independent since $G_1$ and $G_2$ are independent given $(S,A)$ and the latter has constant conditional law. Optimizing a unit linear combination proves the inequality.

Consequently $t(L')^2\le\delta+dL$. Using $(L'-d)^2\ge0$ gives
$$ (L/\sqrt t)'\le d/(2\sqrt t)+\delta/(2dt^{3/2}).$$
Integrate from $t_0=\delta/d$ using $L(t_0)\le t_0$ to get $m(t)\le L(t)/t\le d+2\sqrt{\delta/(dt)}$ for $t\ge t_0$. Fix $t=10^{-6}$. Then $m(t)<a+10^{-5}$ since $d>3/5$. The average conditional divergence per coordinate from $Z|S,A$ to $\mathcal N(M,aI_n)$ is
$$\kappa=\tfrac12\big(m(t)/a-1+\log(a/d)+L(t)\big)<10^{-5},$$
using $L(t)\le t$ and $\log(a/d)\le2\epsilon$.

**Recovering the shift.** Let $w=1/12$, $q=a+w=3/4$, $B=Z+wX+\sqrt w\,G_3$ with fresh standard Gaussian $G_3$. Exactly
$$Z\perp X\mid B,J,A.$$
Indeed the factors from $(J,A)$ depend only on $Z$, and in
$-|z-x|^2/2-|b'-z-wx|^2/(2w)$ for $B=b'$ the $z^Tx$ terms cancel.

Compare to a reference law preserving $(S,A)$, replacing $Z|S,A$ by $\mathcal N(M,aI_n)$ and generating $B$ by the same rule. Given $(S,A,B)$ the reference posterior of $Z$ has mean $aB/q+wD/q$, $D=M-aX$, and covariance $(aw/q)I_n$. By the chain rule the average posterior divergence is at most $n\kappa$. Divergence to a Gaussian dominates squared mean error divided by twice its variance (tilt by a linear function). Therefore
$$\widehat D=\frac q w\left(\mathbb E[Z|B,J,A]-aB/q\right),\qquad
\|\widehat D-D\|_2\le\sqrt{2a\kappa q/w}.$$
Here the exact independence above removes $X$ from the actual posterior mean.

Couple $Z$ to $Z^*=M+\sqrt a\,G_4$ by conditional Talagrand given $(S,A)$ with $G_4$ standard independent of $(S,A)$ and $\|Z-Z^*\|_2\le\sqrt{2a\kappa}$. Use the same fresh $G_3$ on both sides. Then $T=(B-\widehat D)/\sqrt q$ satisfies
$$\|T-U\|_2\le(1+\sqrt{q/w})\sqrt{2a\kappa/q},\qquad
U=\sqrt q X+(\sqrt a\,G_4+\sqrt w\,G_3)/\sqrt q.$$
In particular $U$ is a genuine Gaussian channel given $(X,J)$.

**Information contradiction.** For the channel $U$, the log likelihood ratio $\ell(x,j,u)=\log(p(u|x,j)/p(u|j))$ is $2\sqrt{qn}$-Lipschitz in $u$ since its gradient is $\sqrt q(x-\mathbb E[X|U=u,J=j])$. Using the $U$ posterior at $T$ as a trial decoder gives $i(X;T|J)\ge\mathbb E\ell(X,J,T)/n$ by nonnegative posterior divergence. Thus
$$i(X;A,B|J)\ge i(X;U|J)-8\sqrt{2a\kappa}\,>\tfrac12\log(1+q)-9\epsilon-0.030.$$
For the last step, the average divergence per coordinate of $Y|J$ from $\mathcal N(0,2I_n)$ is at most $c-i(X;Y|J)$. Degrading by $\sqrt q$ and adding independent noise of variance $1-q$ contracts this divergence to the analogous one for $U|J$. More explicitly, the information deficit at SNR $s$ equals that divergence to variance $1+s$ plus $s(1-\|X\|_2^2)/(2(1+s))$, also nondecreasing in $s$.

Yet adjoining $Z$ gives
$$i(X;A,B|J)\le i(X;Z|J)+\tfrac12\log(1+w)\le\tfrac12\log(13/8)+\epsilon,$$
since given $Z$, $A$ is redundant and $B$ adds at most an SNR-$w$ observation. This contradicts $\frac12\log((7/4)/(13/8))=\frac12\log(14/13)\ge1/28>0.030+10\epsilon$.

## Verification

The problem was open with no attempt directory and `lean_status: pending`. There is no frozen statement to check. This is an unreviewed mathematical proof for the stated per-codeword constraint. I rechecked the likelihood cancellation, conditional couplings, gap constants and the direction of both divergence comparisons. All decimal inequalities are elementary rational bounds after squaring positive quantities or using the displayed log bounds. No numerical optimization or Lean verification.

## Dead ends

The single transport coupling gives exactly $b$ at $d=k=a$. A small transport deficit alone cannot justify replacing the conditional law by a Gaussian centered at its mean uniformly in dimension. For example, add an independent uniform sign times $\sqrt n$ in one coordinate to a standard Gaussian vector. Entropy increases by at most $\log 2$, and the sign contributes at most $1/\sqrt n$ to normalized correlation with any standard Gaussian, yet the second moment per coordinate doubles. The weak observation controls that replacement after conditioning, and the second observation makes the resulting shift estimable without knowing the message. The contradiction excludes equality but gives no matching achievable scheme.

## References

- No prior attempt for this problem. Related checks included `attempts/primitive-relay-channel-bsc/2026-12-12-codex-parallel-r1-c.md` (short-block stability for binary channels) and `hypotheses/relay-decoupling-obstruction-principle.md` (direct-link deficit).
- [El Gamal, Gohari and Nair, IEEE Trans. Inf. Theory, 2022](https://www-isl.stanford.edu/~abbas/papers/A%20Strengthened%20Cutset%20Upper%20Bound%20on%20the%20Capacity%20of%20the%20Relay%20Channel%20and%20Applications.pdf), published Proposition 2, (29), and Lemma 1 equating it to Wu–Barnes–Özgür.
- [Bai, Wu and Özgür](https://arxiv.org/pdf/2008.10249), (12), Theorems 2.1 and 2.3 and Section IV, especially Lemma 4.1 and Proposition 4.1. The extra term from splitting the coupling and the posterior comparison are the proposed improvement.
- [Guo, Shamai and Verdú](https://arxiv.org/pdf/cs/0412108), vector I-MMSE, Theorem 2, applied at each value of the finite $S$.
- Searches included “Gaussian primitive relay improved upper bound 2026 finite SNR”, “Gaussian primitive relay transport strict upper bound stability” and “orthogonal receiver components Gohari Nair 2026”. I checked [EGN's author version, §3.1](https://chandra.ie.cuhk.edu.hk/pub/papers/NIT/Prim-Rel-LB.pdf) on randomized power control and the [Guo–Draper–Yu 2026 abstract](https://arxiv.org/abs/2606.22313) on correlated noises. I found no strict benchmark converse in the checked material. No priority claim.

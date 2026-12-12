---
problem: compute-and-forward-mac-capacity
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain a strict upper bound below the single-user cut for every finite $P>0$,
including the entire low-SNR range. The bound holds for mutual information
at each blocklength. Exact computation capacity remains open.

## Approach

A code near the cut must make each noisy individual input nearly Gaussian.
Increase one gain and decrease the other by the same amount, then swap them.
Given the desired sum, the average output entropy can grow only quadratically.
Yet its entropy above the noise floor must cover the information the output
carries about the stronger user without the sum. For nearly Gaussian noisy inputs that
lower bound grows linearly. No decoder is required to work at the perturbed gains.

## Claims

Use nats, $C(x)=\frac12\ln(1+x)$, $B=1+P$. For $0<t<1$ set
$a=1+t$, $b=1-t$, $r=1-b^2$, and require $a^2\le b^2 B$. Put
$$
L=C\left(\frac{a^2P}{1+b^2P}\right)-C\left(\frac P{1+P}\right)-Pt^2,
\qquad \gamma=\frac{L}{1+4a^2/r}.
$$

1. **[proved]** Every code in the question satisfies
   $I(U;Y^n)/n\le C(P)-\gamma$. Hence
   $C_{\rm comp}(P)\le (C(P)-\gamma)/\ln 2$ in bits per use.
2. **[proved]** Taking $t=\min\{P/(2P+4),1/(2P+3)\}$ gives $\gamma>0$
   for every $P>0$. At $P=1$ this gives
   $C_{\rm comp}(1)\le \frac12-\frac{11}{207\ln 2}
   (\frac12\ln(220/183)-1/36)$.

## Details

**Claim 1.** Suppress block superscripts. Center each input by subtracting its
mean, which only translates outputs. Write $P_i=E\|X_i\|^2/n\le P$,
$G_v=N(0,vI_n)$, and use independent Gaussian noises unless coupled explicitly.
Let $T_i=X_i+Z_i$ with $Z_i\sim G_1$, $Y=X_1+X_2+Z$ with $Z\sim G_1$,
and $\delta=C(P)-I(U;Y)/n$. Revealing the other message makes $U$ equivalent
to $W_i$ and is independent of $U$. Thus $I(U;Y)\le h(T_i)-h(Z)$, giving
$$
d_i+\frac{P-P_i}{2B}=\frac{h(G_B)-h(T_i)}n\le\delta,\qquad
d_i=\frac1n D(T_i\|G_B).
$$
Here a random vector in a divergence denotes its law. Write $W_2$ for
quadratic Wasserstein distance when applied to a pair of laws.

Write $Y_\pm=Y\pm t(X_1-X_2)$ and $F(Q)=(h(Q|U)-h(Z))/n$.
Maximum entropy gives $F(Y)\le C(2P)-C(P)+\delta$.
For each $u$ the density $p_u$ of $Y|U=u$ is a mixture of unit Gaussians,
so $\ln p_u(y)+\|y\|^2/2$ is convex by the log-sum-exp formula.
Bound each conditional entropy by cross entropy against $p_u$ and use
midpoint convexity at the coupled $Y_\pm$. This gives
$$
\frac{F(Y_+)+F(Y_-)}2
\le F(Y)+\frac{t^2}{2n}E\|X_1-X_2\|^2
\le F(Y)+Pt^2.
$$
Conversely, independence of $W_1$ and $U$ gives
$$
nF(Y_+)=I(W_1;Y_+|U)\ge I(W_1;Y_+)=h(Y_+)-h(bX_2+Z).
$$
The equality on the left uses that $(U,W_1)$ determines both messages.
The same holds for $Y_-$ with users exchanged.

**Entropy estimate for the perturbed output.** Let $V=1+(a^2+b^2)P$.
I show
$$
\frac{h(G_V)-h(Y_+)}n\le \frac{4a^2}{r}\delta.
$$
The issue is that $a>1$, so $aX_1+Z$ alone need not be nearly Gaussian.

For $s_1=1$, $s_2=a^2/b^2$, split a reference $G_B$ vector as
$L_i+N_i$ with independent laws $G_{B-s_i},G_{s_i}$ (allow a point mass
at zero). Given the actual $T_i$, sample $L_i$ by the reference conditional
law given the sum. The resulting joint divergence from the reference pair
$(L_i,L_i+N_i)$ is $nd_i$. Let $c_i=D(L_i\|G_{B-s_i})/n$ under this
new law. By the chain rule the mean conditional divergence of $T_i|L_i$
from $N(L_i,s_i I_n)$ is $n(d_i-c_i)$. Consequently, writing
$T_i^*=L_i+N_i$ for the new marginal of $L_i$ plus fresh independent
$G_{s_i}$ noise, Gaussian Talagrand transport gives
$$
W_2^2(T_i,T_i^*)\le 2ns_i(d_i-c_i).
$$
Indeed one can couple conditionally at each $L_i$ and average the squared
cost (equivalently integrate the quadratic transport dual inequality).

Set $A=aX_1+bT_2$, so $Y_+$ has law $A+G_r$ with independent noise.
Compare the following laws using independent summands in each expression.
$$
aX_1+bT_2 \ \longrightarrow\ aX_1+bT_2^*
\ \stackrel{d}{=}\ aT_1+bL_2
\ \longrightarrow\ A^*=aT_1^*+bL_2 .
$$
The middle equality uses $b^2s_2=a^2$. Keeping the unchanged summand
identical across each arrow bounds the two transport distances by
$bW_2(T_2,T_2^*)$ and $aW_2(T_1,T_1^*)$. By the triangle inequality and
$(x+y)^2\le 2(x^2+y^2)$,
$$
W_2^2(A,A^*)\le 4na^2\sum_i(d_i-c_i).
$$
Also $D(A^*\|G_{V-r})\le n(c_1+c_2)$ by data processing from the two
independent $L_i$ and the fresh noise in $T_1^*$, since
$a^2 B+b^2(B-s_2)=V-r$.

For clarity, couple $A,A^*$ optimally. Compare the joint law of
$(A^*,A+G_r)$ to a reference with first marginal $G_{V-r}$ and second
coordinate equal to the first plus independent $G_r$. Conditioning on
$A^*$ and using convexity of divergence for the mixture of Gaussian shifts,
then dropping the first coordinate, gives
$$
D(Y_+\|G_V)\le D(A^*\|G_{V-r})+\frac{W_2^2(A,A^*)}{2r}
\le \frac{2na^2}{r}(d_1+d_2).
$$
To get the entropy deficit per dimension add
$[a^2(P-P_1)+b^2(P-P_2)]/(2V)$ to the normalized divergence.
Since $V\ge B$ and $2a^2/r\ge a^2$, the individual deficit inequalities
give the announced estimate.

Now $h(bX_2+Z)\le h(G_{1+b^2P})$. Applying the estimate in both orders
and combining with the midpoint inequality gives
$$
C\left(\frac{a^2P}{1+b^2P}\right)-\frac{4a^2}r\delta
\le C(2P)-C(P)+\delta+Pt^2.
$$
This is $\delta\ge\gamma$. Fano gives
$(1-P_e)k\ln p\le n(C(P)-\gamma)+\ln 2$, uniformly in the field and
message dimension, proving the operational conclusion.

**Claim 2.** The proposed $t$ satisfies
$b^2 B-a^2=P-(2P+4)t+Pt^2\ge0$. Since $a^2+b^2\ge2$,
$$
L\ge -\tfrac12\ln(1-rP/B)-Pt^2
\ge \frac{Pt}{B}\left(1-(P+3/2)t\right)\ge\frac{Pt}{2B}>0.
$$
At $P=1$, $t=1/6$, $r=11/36$ and $1+4a^2/r=207/11$,
giving the stated expression by substitution.

## Verification

The problem is open with `lean_status: pending`. No paired frozen statement
exists, so this is a paper argument against the written model only.
I checked the variance budget in the middle distributional equality,
the direction of both cross-entropy and conditioning bounds, and the unused
power term. Centering needs only the implied average power bound. The proof
includes noninjective encoders and $p=2$. No numerical evidence is used.

## Dead ends

The unperturbed lower bound $nF(Y)\ge I(W_1;Y)$ only recovers the cut.
Splitting the unit noise into independent parts to Gaussianize both inputs
at the perturbed gains would require variance $a^2+b^2>1$. The successive
comparisons above reuse the Gaussian component and reserve $r$ for smoothing.
The estimate loses a factor of order $1/r$ and does not match either known
achievable rate in general.

## References

- No prior attempt directory existed. I checked `problems/two-way-relay-channel-capacity.md`
  (causal feedback changes the model), and the gain comparisons in
  `attempts/gaussian-interference-channel/2026-12-02-codex-open-network.md`
  and `attempts/gaussian-interference-channel/2026-12-12-codex-parallel-r1-d.md`.
- Nazer and Gastpar, [Compute-and-Forward](https://arxiv.org/pdf/0908.2119v3),
  Theorems 2 and 14, especially (144). Claim 1 improves the latter real
  Gaussian upper bound for the symmetric two-user sum.
- Polyanskiy and Wu, [Wasserstein continuity of entropy and outer bounds for
  interference channels](https://arxiv.org/pdf/1504.04419), introduction
  and (5) for Gaussian transport. I use conditional transport and a final
  Gaussian shift divergence bound.
- I searched for Gaussian MAC modulo-sum computation capacity, low-SNR
  compute-and-forward converses, strict cut-set bounds and two-way relaying.
  I checked the abstract of Sen, Lim and Kim on [random homologous
  codes](https://arxiv.org/abs/1805.03338v2) and the abstract and Theorems
  1–2 of Razavikia et al. on [hierarchical constellations](https://arxiv.org/pdf/2601.12050v1)
  (2026). These concern restricted ensembles and a modulation scheme with
  large-user asymptotics, respectively. I found no equivalent unrestricted
  two-user strict converse in these checks. Priority is unverified.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

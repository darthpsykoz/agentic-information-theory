---
problem: two-way-relay-channel-capacity
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain a strict converse below the symmetric cut for every finite $S>0$
with causal encoding at all three nodes. The explicit separation is small.
I do not determine the exact capacity at any positive SNR.

## Approach

Near the cut, both downlinks have little entropy left for relay noise once
the messages are given. Yet conditioning on the entire network transcript
must create substantial dependence between the messages. I show that weak
Gaussian observations of the individual inputs detect this dependence.
Adding one such observation to the uplink yields a linear entropy gain
where a symmetric perturbation argument allows only quadratic growth.

## Claims

Use nats, $C(x)=\tfrac12\ln(1+x)$, $c=C(S)$, $b=1+S$. Define
$$
G(x)=2(c-x)-C(2S+2\sqrt{2bSx}),\qquad
F(x)=2x+\sqrt{2x(4x+2\ln 2)}.
$$
For $0<d\le4S$ put
$$
v=1+db,\qquad u=(1-d)^2+\frac d b [1+(1+d)^2 S].
$$

1. **[proved]** For $x=c-C_{\rm sym}(S)\ln 2$ and every such $d$ and
   integer $m\ge1$,
   $$
   \frac{G(x)-b/(md)}{2m}
   \le x+\tfrac12\ln((1+d)u)+\frac{Sd^2}{2v}+2F(2x).
   $$
2. **[proved]** Consequently $C_{\rm sym}(S)<c/\ln 2$ for every finite
   $S>0$. In particular $C_{\rm sym}(1)\le 1/2-10^{-16}/\ln 2$.

## Details

**Claim 1.** Work first with any length-$n$ code. Write $M=(M_A,M_B)$,
$D=(Y_A^n,Y_B^n)$ ordered by time, $Y=Y_R^n$, $Z=Z_R^n$,
$H=(Y,D)$, and $X_j=X_j^n$ for $j=A,B$. Let $h_0=\tfrac12\ln(2\pi e)$.
For distinct terminals $j,k$ define the code deficit
$$
x=c-\min_{j\ne k} I(M_j;Y_k^n\mid M_k)/n.
$$
Given $M,Z$, each downlink pair is a past-dependent translation of
two fresh noises. Thus $h(D|M,Z)=2nh_0$ and likewise each individual
downlink has entropy at least $nh_0$ given $M$ (condition additionally
on $Z$ and the other downlink noise sequence). By maximum entropy and
the relay power bound, $h(Y_k^n)\le n(h_0+c)$. Subtracting the
information about the other message gives
$nh_0\le h(Y_k^n|M)\le n(h_0+x)$. Hence $x\ge0$ and
$$
n\eta:=I(Z;D|M)=h(D|M)-2nh_0\le 2nx.
$$

**Dependence forced by the cuts.** Write
$L(Q|U)=\sum_i h(Q_i|Q^{i-1},D^{i-1},U)$, omitting constant $U$.
The downlink entropies in the chronological expansion of $h(H|U)$
sum to $2nh_0$ for $U$ any subset of messages. Thus
$$
n(c-x)\le I(M_j;H|M_k)=L(Y|M_k)-nh_0.
$$
Given the conditioning history and $M_k$, $X_{k,i}$ is known.
Subtract it, then subtract the conditional mean of $X_{j,i}$.
Gaussian maximal entropy and Jensen give
$c-x\le C(S-p)$, where
$p=n^{-1}\sum_i E[E(X_{j,i}|Y^{i-1},D^{i-1},M_k)^2]$.
Thus $p\le b(1-\exp(-2x))\le2bx$ and
$|E\langle X_A,X_B\rangle|/n\le\sqrt{2bSx}$ by projection.
Consequently $I(M;H)=L(Y)-nh_0\le nC(2S+2\sqrt{2bSx})$.
Subtracting this from the sum of the two conditional informations and
using message independence yields
$$
I(M_A;M_B|H)\ge nG(x).
$$

**Probes of the posterior.** Take $T_j=\sqrt{d/b}\,X_j+N_j$ with
$N_A,N_B$ independent standard Gaussian vectors independent of the code.
Set $J_j=I(M;T_j|H)$. Give $m$ independent noise copies of each probe,
collectively $P$. Then
$$
nG(x)\le I(M;P|H)+I(M_A;M_B|H,P)
\le m(J_A+J_B)+nb/(md).
$$
Indeed $I(M_A;M_B|H)\le I(M_A;P,M_B|H)$, and the probes are
conditionally independent given $M,H$, so their joint information
is at most the sum of their individual informations given $H$.
For the last term, at
fixed $H,P$ the posterior $q$ of the messages has log mass
$$
f(M_A)+g(M_B)-\langle X_A,X_B\rangle.
$$
Indeed the chronological Gaussian likelihood has uplink factor
$\exp(-\|Y-X_A-X_B\|^2/2)$ up to normalization. The relay's downlink
factor depends only on $H$, and the probe factors separate since $D$
is fixed. For $r=q_A q_B$ the sum of the two KL divergences between
$q,r$ is $(E_q-E_r)\ln q$, exactly minus the trace of the cross
covariance of the inputs under $q$. This bounds $D_{\rm KL}(q\|r)$
above by half the sum of the two conditional squared estimation errors
using posterior means. Averaged over $H,P$ each error is at most
$nb/(md)$ by simply rescaling and averaging the corresponding probes.

**Causal entropy lower bound.** Define
$W_j=Y+\sqrt{db}\,T_j=Y+dX_j+\sqrt{db}\,N_j$.
The triangular change from $(Y,T_j)$ to $(W_j,T_j)$ has determinant one.
In the chronological expansion for either pair together with $D$,
the downlink terms still sum to $2nh_0$ since the pair's past recovers
$Y^{i-1}$ and current downlink noises are independent of the past
and current pair. Writing $L((W_j,T_j))$ for the vector process and
using $h(T_j|H)=nh_0+J_j$ gives
$$
L(Y)+nh_0+J_j=L((W_j,T_j))
\le L(W_j)+\sum_i h(T_{j,i}|W_{j,i}).
$$
The last sum is at most $nh_0+(n/2)\ln u$ since
$$
T_j-\sqrt{d/b}\,W_j=(1-d)N_j-\sqrt{d/b}\,(dX_j+X_k+Z)
$$
has mean square per coordinate at most $u$ by causality and Cauchy–Schwarz.
Also $L(W_j|M_j)\le n(h_0+c)+ (n/2)\ln(1+d)$ by removing the known
$(1+d)X_{j,i}$ at each step, leaving power at most $S+v=b(1+d)$.
For $W_j$ alone the downlink terms need not equal noise entropies.
Instead the chain rule gives
$$
I(M_j;W_j,D)=L(W_j)-L(W_j|M_j)
+\sum_i I(M_j;D_i|W_j^i,D^{i-1}).
$$

Given $M$, $h(W_j,D|M)\ge 2nh_0+n(h_0+\tfrac12\ln v)$.
Indeed given $D,M$ the random part is $Z+\sqrt{db}N_j$, whose
information about $D$ given $M$ is at most $n\eta$ by data processing,
cancelling the excess in $h(D|M)$. Moreover
$I(M_k;W_j,D|M_j)\ge n(c-x)$. Adding these bounds and using
$h(Y,D)=L(Y)+2nh_0$ gives
$$
h(W_j/\sqrt v|D)-h(Y|D)
\ge J_j-nx-\tfrac n2\ln((1+d)u).
$$

**Replacing the noise.** In each of $Y,W_j/\sqrt v$ write the vector as
$U=A+Q$ with $A$ the signal part determined by $M,D$ and $Q$ marginally
standard Gaussian. Replace $Q$ by independent standard Gaussian $Q'$
to get $U'$, keeping the original joint law of $M,D$. Then
$$
|h(U|D)-h(U'|D)|\le nF(\eta).
$$
Here are details to account for feedback. The mean conditional divergence
of $Q$ given $M,D$ from standard Gaussian is at most $n\eta$ by data
processing from $Z$. Thus the conditional output divergence averaged
over $D$ is at most $n\eta$, and conditional Gaussian Talagrand transport
given $M,D$ couples the outputs with $E\|U-U'\|^2\le2n\eta$.

Let $q_D$ denote the fresh density given $D$, and $s=\nabla\ln q_D$.
This Gaussian mixture has $\ln q_D(y)+\|y\|^2/2$ convex by log-sum-exp,
and $s(U')=-E[Q'|U',D]$ by differentiation. Hence
$E\exp(\|s(U')\|^2/4)\le 2^{n/2}$ by Jensen. The divergence variational
inequality gives $E\|s(U)\|^2\le n(4\eta+2\ln 2)$, also valid for $U'$.
The convex tangent inequality based at either endpoint and Cauchy–Schwarz
bound $|E[\ln q_D(U)-\ln q_D(U')]|$ by
$n\sqrt{2\eta(4\eta+2\ln 2)}+n\eta$. Converting cross entropy to
entropy costs at most another $n\eta$, as asserted.

**Midpoint upper bound.** The two fresh normalized outputs can be coupled as
$$
a(X_A+X_B)+Q'\ \pm\ \frac{d}{2\sqrt v}(X_A-X_B),
\qquad a=(1+d/2)/\sqrt v\le1.
$$
Bound each conditional entropy by cross entropy against the conditional
density of the midpoint given $D$. The same log-sum-exp convexity bounds
the average by the midpoint entropy plus
$d^2 E\|X_A-X_B\|^2/(8v)\le nSd^2/(2v)$.
The midpoint entropy is at most $h(X_A+X_B+Q'|D)$ by Gaussian
degradation (subtract the common noise entropy and compare mutual
informations). Replacing noise back on both sides costs at most
$2nF(2x)$. Combining with the causal lower bounds and the probe
inequality proves Claim 1 for code deficits.

Fano gives $I(M_j;Y_k^n|M_k)\ge(1-P_e)\ln|\mathcal M_j|-\ln 2$.
The inequality persists for larger deficits by monotonicity, hence
passes by continuity to the smaller of any two achievable rates,
then to the closure and symmetric supremum.

**Claim 2.** At $x=0$, $G(0)=\tfrac12\ln(b^2/(1+2S))>0$.
Choose $m=\lceil 2b/(dG(0))\rceil$. The left side is at least
$G(0)/(4m)$, of order $d$ as $d\downarrow0$. The right side is
$O_S(d^2)$ since $u=1-d+O_S(d^2)$. This excludes zero.
At $S=1$, take $d=1/2000$, $m=80000$, $x=10^{-16}$.
Using $\ln(4/3)\ge1/4$ and $C'\le1/2$ gives $G(x)>0.12$,
so the left side exceeds $0.07/160000$. On the right,
$(1+d)u=1+d^2+5d^3/2+d^4/2$, hence the log term is below
$1.26\cdot10^{-7}$, the power term at most $1.25\cdot10^{-7}$,
and $2F(2x)<6\cdot10^{-8}$ using $\ln 2<1$. This violates Claim 1.

## Verification

The problem is open with `lean_status: pending`. There is no paired frozen
Lean statement. This unverified argument addresses the written model only.
I checked the chronological factorization with both noisy feedback paths,
the sign of the posterior covariance identity, and both directions of
the entropy replacement estimate. All moment bounds use average power.
No decoder is required to operate at altered gains. The positive gap
argument needs fixed $S>0$ and gives no uniform separation as $S\to0$
or $S\to\infty$. The example uses elementary inequalities only.

## Dead ends

Decoding both messages at the relay would impose a sum constraint that
exchange does not require. Applying the Gaussian sum converse directly
also fails. The terminal vectors need not be independent, and the two
downlink records together can reveal information about one message even
if each alone reveals little. Keeping both records in the chronological
entropy expansion avoids assuming either independence. The probe estimate
and transport losses leave a large gap to achievable rates, so this
method does not give an exact formula.

## References

- No prior attempt directory existed. I adapted the midpoint idea from
  `attempts/compute-and-forward-mac-capacity/2026-12-12-codex-new-r1-a.md`.
  The posterior and causal entropy arguments here allow adaptive inputs
  and do not prescribe a relay function.
- Nam, Chung and Lee, [Capacity of the Gaussian Two-way Relay Channel to
  within 1/2 Bit](https://arxiv.org/pdf/0902.2438), §§II–IV, (3) and
  Theorem 1. Claim 2 strictly improves the symmetric upper bound (3)
  even under the question's expected power constraints.
- Polyanskiy and Wu, [Wasserstein continuity of entropy and outer bounds
  for interference channels](https://arxiv.org/pdf/1504.04419), (5)
  for Gaussian transport and Propositions 1–2 for related score estimates.
- I searched for Gaussian TWRC strict cut-set converses, adaptive full-duplex
  outer bounds, and 2025–26 lattice and computation results. I checked
  Ghasemi-Goojani and Behroozi [abstract and Theorems 9–12](https://arxiv.org/pdf/1301.6291)
  on achievable gaps, El Gamal, Gohari and Nair
  [abstract](https://arxiv.org/pdf/2101.11139) on one-way relaying,
  and Razavikia et al. [2026 abstract](https://arxiv.org/pdf/2601.12050v1)
  on hierarchical constellations for many-user computation. I found no
  equivalent strict adaptive TWRC converse in these checks. Priority is
  unverified.

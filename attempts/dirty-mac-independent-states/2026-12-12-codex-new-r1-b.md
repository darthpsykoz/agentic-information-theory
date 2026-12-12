---
problem: dirty-mac-independent-states
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

The single-user upper bound is strictly loose at every positive finite symmetric
SNR. A converse using two perturbed outputs puts capacity within $0.0781$ bit
of the time-shared lattice rate and determines the first correction to the
high-SNR logarithm. The exact finite-SNR function remains open.

## Approach

I tried to match the single-user bound by examining equality in both state
estimation converses. Their minimum has a corner at equal powers. Perturb
only the input gains in opposite directions. Each perturbed conditional
entropy must rise linearly from the putative equality value, whereas Gaussian
smoothing permits only quadratic growth on average.

## Claims

Normalize $N>0$ to one, write $p=P/N$, $q=Q/N$, $c(x)=\tfrac12\ln(1+x)$,
and measure rates in nats, so $R(p)=(\ln 2)C_\infty(P,N)$.

1. **[proved]** The liminf is a limit. For every $0\le t\le1$,
   $$R(p)\le c(p(1-t)^2)+pt^2.$$
   In particular $R(p)\le c(p)-p/[2(1+p)(3+2p)]$ and $R(p)\le p/3$.
2. **[proved]** For the upper concave envelope $L(p)$ of
   $[\tfrac12\ln(p+1/2)]^+$, one has
   $$0\le R(p)-L(p)<0.0781\ln 2.$$
   For $p\ge5/3$ the gap is at most $1/[2(p+1)(2p+1)]$. Hence
   $R(p)=\tfrac12\ln p+1/(4p)+O(p^{-2})$.
3. **[proved]** With unequal normalized powers $0<p\le s$ and both state
   variances $q\to\infty$, the limiting sum rate is strictly below $c(p)$
   whenever $\sqrt{s}-\sqrt p<\sqrt p/(1+p)$.

## Details

**Claim 1.** First, capacity is nonincreasing in each state variance. On
the smaller-state channel simulate a larger variance by adding an independent
Gaussian vector of the missing variance to the local state before encoding,
and adding that same vector to the received block before decoding. Averaged
over shifts this reproduces the original error and powers. For fixed
$\epsilon>0$, Markov's inequality gives probability at least
$\epsilon/(1+\epsilon)$ that the affected encoder's expected power is at
most $1+\epsilon$ times its budget (automatic for zero budget). The other
power is unchanged. Fix a shift in this event with error at most
$(1+\epsilon)/\epsilon$ times the original error. Pad with $\lceil n\epsilon\rceil$
silent uses and let $\epsilon$ decrease after taking achievable rates.
This proves monotonicity and existence of the limit.

For the converse allow powers $p_1,p_2>0$ and put $x_i=\sqrt{p_i}$.
Center $X_i$ by its unconditional vector mean, which translates the output
and cannot increase power. Write $M=(M_1,M_2)$, $A_i=X_i/x_i$ and
$$Y_u=S_1+S_2+u_1A_1+u_2A_2+Z,\qquad Y=Y_x.$$
Here vectors have length $n$, $Z$ is standard Gaussian, and
$E\|A_i\|^2\le n$. For any fixed $u$ and either index $i$, with $j\ne i$,
$$
\frac1n h(Y_u\mid M,S_j)
=\frac1n h(S_i+u_iA_i+Z\mid M)
\ge \tfrac12\ln(2\pi e q)-c(u_i^2).
$$
Indeed the entropy on the right of the equality is
$h(S_i)+h(Z)-h(S_i\mid S_i+u_iA_i+Z,M)$ before division by $n$.
The observation itself estimates $S_i$ with mean squared error averaged
over coordinates at most $1+u_i^2$, giving the bound by Gaussian maximum
entropy. Also $Y_u/2$ estimates $S_j$ with root mean square error at
most $\sqrt{q/2}+(|u_1|+|u_2|+1)/2$ by Minkowski. Thus
$I(S_j;Y_u\mid M)/n\ge\tfrac12\ln 2-o(1)$ as $q\to\infty$.
Writing $H_q=\tfrac12\ln(2\pi e\,2q)$ gives
$$
h(Y_u\mid M)/n\ge H_q-c(u_i^2)-o(1),\qquad h(Y)/n\le H_q+o(1).
$$
The latter uses root second moment at most $\sqrt{2q}+x_1+x_2+1$.
Both errors are uniform in blocklength and code.

Take any finite random choice of $u$ independent of everything with
$E_u u=x$, and choose an index $i(u)$ for each point. For each message
pair $m$, the density $f_m$ of $Y\mid m$ is a unit Gaussian mixture.
Consequently $\ln f_m(y)+\|y\|^2/2$ is convex by Hölder's inequality
applied to the mixture of exponentials of affine functions. Couple all
outputs using the same states, messages and noise. Jensen's inequality
and the cross-entropy bound give
$$
E_u h(Y_u\mid M)
\le E_u E[-\ln f_M(Y_u)]
\le h(Y\mid M)+\tfrac12 E_u E\|Y_u-Y\|^2
\le h(Y\mid M)+\tfrac n2 E_u\|u-x\|^2 .
$$
The last step uses independence and centering of the two inputs. All
cross entropies are finite since Jensen on the Gaussian mixture bounds
negative log density above by a quadratic for each $m$. Combining and
applying Fano only at $Y$, then taking $q\to\infty$, bounds the limiting
sum rate by
$$
E_u\left[c(u_{i(u)}^2)+\tfrac12\|u-x\|^2\right]. \tag{*}
$$
For equal powers use the two permutations of $\sqrt p(1-t,1+t)$ with
equal weights and select the smaller coordinate. In fact for finite $q>0$
the two root second moment bounds above give the same converse with an
additive $2\ln(1+(2\sqrt p+1)/\sqrt{2q})$ in nats. Tangency of $c$ at $p$
with $t=1/(3+2p)$ gives the strict improvement, and $c(z)\le z/2$
with $t=1/3$ gives the linear bound. Zero power forces zero rate.

**Claim 2.** Achievability of $L$ is (51) of Philosof et al. below.
For $p\ge5/3$ put $t=1/(2p+2)$ and use $\ln z\le z-1$ to get
$$
R(p)-\tfrac12\ln(p+1/2)
\le \frac{1/2-2pt+pt^2}{2p+1}+pt^2
=\frac{1}{2(p+1)(2p+1)}\le\frac9{208}.
$$
For $0\le p\le5/3$ time sharing gives $L(p)\ge mp$ with
$m=(3/10)\ln(13/6)$. Put $t=3/13$, $a=100/169$, $r=151/250$.
Since $m>t^2+ra/2$, Claim 1 gives
$$
R(p)-L(p)\le\tfrac12[\ln(1+ap)-rap]
\le\tfrac12[\ln(1/r)+r-1],
$$
maximizing at $1+ap=1/r$. The rational checks below finish both ranges.
The high-SNR expansion follows by squeezing against the unshared lattice rate.

**Claim 3.** Write $x=(b,d)=(\sqrt p,\sqrt s)$, $g=b/(1+p)$.
In (*) put mass $\lambda$ at $v=(b+g,b)$ selecting user 2, and the
remaining mass at $(x-\lambda v)/(1-\lambda)$ selecting user 1.
At $\lambda=0$ the bound equals $c(p)$. Its right derivative is
$-g^2+(g^2+(d-b)^2)/2$, negative under the stated condition. This
leaves room before the known sufficient condition $d-b\ge1/b$ for
equality in the lattice result.

## Verification

The problem is open with `lean_status: pending`. There is no frozen Lean
statement, so these arguments address the written model only. I checked
that the estimation step retains the half-bit contribution of the second
state, that no independence between an input and its own state is used,
and that the perturbed outputs need no decoder or power feasibility.
The following exact Python checks use the positive series for
$2\operatorname{atanh}((z-1)/(z+1))$ with a geometric tail for $z>1$.

```python
from fractions import Fraction as F

def bounds(z):
    u = (z-1)/(z+1)
    s = 2*sum(u**(2*k+1)/(2*k+1) for k in range(8))
    return s, s + 2*u**17/(17*(1-u*u))

r = F(151, 250)
assert F(3, 10)*bounds(F(13, 6))[0] > (9+50*r)/169
assert max(F(9, 208), (bounds(1/r)[1]+r-1)/2) < F(781, 10000)*bounds(F(2))[0]
```

## Dead ends

The unperturbed two estimation bounds give only $c(p)$. The perturbation
still loses the divergence from each perturbed conditional output to the
original one in the cross-entropy step. At low SNR the optimized bound has
slope $1/3$ in nats (minimize $(1-t)^2/2+t^2$ using uniform Taylor
expansion), above the lattice slope. A modulo reduction also loses the
integer carry, which can contain information given the residue even for
large periods. I obtained no exact positive finite-SNR value or evaluable
single-letter formula.

## References

- No prior attempt directory existed. I adapted the Gaussian mixture
  midpoint inequality from
  `attempts/compute-and-forward-mac-capacity/2026-12-12-codex-new-r1-a.md`.
  I also checked the related perturbation in
  `attempts/two-way-relay-channel-capacity/2026-12-12-codex-new-r1-a.md`
  and the different common-state model in
  `attempts/mac-noncausal-common-state/2026-12-02-gemini-4-neon-cpm-outer-bound-and-switch-mac.md`.
- Philosof, Zamir, Erez and Khisti, [Lattice Strategies for the Dirty Multiple
  Access Channel](https://arxiv.org/pdf/0904.1892v1), Corollary 2 (18),
  Theorem 3, (49)–(54) and Lemma 2 (58). I checked the [journal abstract and
  metadata](https://cris.tau.ac.il/en/publications/lattice-strategies-for-the-dirty-multiple-access-channel/).
  Equation numbers refer to arXiv. The comparison improves their symmetric
  $0.167$-bit guarantee. Their abstract says Gaussian Costa binning rates
  vanish, in tension with the positive formula in the problem's pitfalls.
- Zhu and Gastpar, [Gaussian Multiple Access via Compute-and-Forward](https://arxiv.org/pdf/1407.8463v2),
  discussion after Theorem 6 and Sec. V-B on finite-state gains.
  I checked the high-SNR scope of [The Dirty MIMO Multiple-Access Channel](https://arxiv.org/pdf/1510.08018)
  and Ghadi and López-Martínez, [RIS-Aided Communications over Dirty MAC](https://arxiv.org/pdf/2208.07026v1),
  (6) and Theorem 1. The latter takes a triangular region as its starting
  point and supplies no independent proof of symmetric real achievability.
- Web searches included “doubly dirty MAC Gaussian outer bound 2025 2026”,
  “dirty multiple access channel stronger converse”, torus/Wasserstein
  formulations, state variance monotonicity and RIS fading variants.
  I found no matching strict converse in those checks. Priority is unverified.

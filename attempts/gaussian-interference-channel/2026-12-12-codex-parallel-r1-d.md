---
problem: gaussian-interference-channel
date: 2026-12-12
attempter: codex-parallel-r1-d
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I bound the operational sum capacity above time division by a term proportional to
$(1-a^2)(1-b^2)$ near unit weak gains, uniformly in both powers. A sharper symmetric
bound determines the first-order high-SNR private entropy offset at the strong
interference boundary. The full region equality remains open.

## Approach

I tried to disprove the frozen equality using the arbitrary-vector offset criterion
in `2026-12-03-codex-wave-gaussian-ic.md`. Near unit gains a witness would have to
retain almost all the information in two separate noisy observations when they are
replaced by a single noisy sum. I tested this requirement at lower SNRs chosen
separately for the two sums. Concavity then compares both tests to the actual
interference penalties. This also works directly on finite operational codes.

## Claims

Write $g=a^2,j=b^2\in[0,1]$, $C(x)=\frac12\log_2(1+x)$,
$T=P_1+P_2$, $A=P_1+gP_2$, $B=P_2+jP_1$, $D=jP_1+gP_2$.
Let $S_G,S$ be the sum supports of the closed Gaussian HK and operational sets
in `GaussianInterferenceChannel.lean`, respectively.

1. **[proved]** For all positive powers,
   $$
   C(T)\le S_G\le S\le C(A)+C(B)-C(D)
   =C(T)+C\left(\frac{(1-g)(1-j)P_1P_2}{(1+D)(1+T)}\right).
   $$
   Thus $S-C(T)$ has zero first derivative from within the weak square at
   $(g,j)=(1,1)$, uniformly in power.
2. **[proved]** For $j=g\in(0,1)$, $P_1=P_2=P$ and any $g<t<1$,
   $$
   S\le 2C(A)-C(tA)+\tfrac12\log_2
   \frac{t^2(1-g)^2}{4g(t-g)(1-t)}.
   $$
   This puts the gap above time division below $1/40$ bit at $(P,g)=(1,1/2)$
   and below $1/98$ bit at $(10,3/4)$.
3. **[proved]** In the symmetric high-SNR problem write
   $H(g)=\lim_{P\to\infty}[S-C((1+g)P)]$. Then for $0<g<1$,
   $$
   0\le H(g)-\tfrac14\log_2(1/g)
   \le C\left(\frac{(1-\sqrt g)^2}{4\sqrt g}\right).
   $$
   In particular $H(g)/[(1-g)/(2\ln 2)]\to 1/2$ as $g\uparrow1$.
   The high-SNR operational advantage over time division is of exact order
   $(1-g)^2$ there.

## Details

**Claim 1.** For an arbitrary real $n$-vector $U$ of finite second moment let
$F_U(s)=I(U;\sqrt{s}U+Z)/n$ in bits with independent standard Gaussian vector
$Z$, and $E_U(s)=2^{2F_U(s)}$. Costa's entropy power concavity in the signal
scale (Rioul, Theorem 5) gives concavity of $E_U$, hence of $F_U$.
If the covariance trace is at most $nM$, then $E_U(1)\le1+M$ by maximum entropy.
For $0\le t\le1$, $E_U(t)\ge1-t+tE_U(1)$, so
$$
F_U(1)-F_U(t)\le C(M)-C(tM)
$$
by monotonicity of $x/(1-t+tx)$ for $x>0$.

Use the independent uniform messages of a frozen operational code, with codeword
vectors $X,Y$, and put $U=X+aY,V=bX+Y$. Their covariance traces are bounded
by $nA,nB$ by independence and the per-word power constraints. Fano bounds
the sum up to $o(1)$ along a reliable sequence by
$$
F_U(1)+F_V(1)-F_X(j)-F_Y(g).
$$
Indeed each message's conditional output is a translation of the noisy interferer.
The union error controls both individual errors and the message-size floors cost
$o(1)$ even at zero rate. At any $t\ge0$,
$$
F_U(t)\le F_X(t)+F_Y(gt),\qquad F_V(t)\le F_X(jt)+F_Y(t).
$$
The first slack is $I(X;Y\mid\sqrt t U+Z)/n$ by the chain rule and independence,
and likewise for the second.

Suppose $D>0$ and $gj<1$. Set
$$
x=\frac{j(1-g)}{1-gj},\quad y=\frac{g(1-j)}{1-gj},\quad
t_1=D/A,\quad t_2=D/B,\quad w=xA/D.
$$
Then $x+jy=j$, $gx+y=g$, so $xA+yB=D$, $1-w=yB/D$ and both
$t_i\le1$. Applying the last two tests and concavity separately to $F_X,F_Y$ gives
$$
wF_U(t_1)+(1-w)F_V(t_2)\le F_X(j)+F_Y(g).
$$
In Fano's expression charge these tests against fractions $w,1-w$ of the
respective output terms. The increment bound costs at most $C(A)-C(D)$ and
$C(B)-C(D)$ on those fractions. Maximum entropy on the remainders gives
the claimed upper bound. If $D=0$ use the individual ceilings, and if $gj=1$
use the first test at $t=1$ and maximum entropy on $V$. The inequalities
pass to closure. The product identity follows by expansion. For $g,j\ge1/2$
the ratio $P_1P_2/[(1+D)(1+T)]$ is at most $1/2$.

For the lower bounds, schedule user $i$ alone at private power $T$ for fraction
$P_i/T$. All seven rows then average to the corresponding linear forms at
$R_i=P_i C(T)/T$. The inclusion $S_G\le S$ uses ordinary Gaussian HK with
coded time sharing as in the November audit, with strict power backoff and
replacement of over-budget words by zero before taking closure. Their expected
fractions vanish by the law of large numbers, bounding the added average error.

**Claim 2.** Use the same $t$ in both tests with weights $1/2$. Each input
$W=X,Y$ contributes a residual
$$
\tfrac12[F_W(t)+F_W(gt)]-F_W(g)
=\tfrac14\log_2\frac{E_W(t)E_W(gt)}{E_W(g)^2}.
$$
Put $d=t-g>0$, $e=g(1-t)>0$. Concavity at $g$ gives
$eE_W(t)+dE_W(gt)\le(d+e)E_W(g)$. By AM–GM the ratio inside the
log is at most $(d+e)^2/(4de)$. Adding both residuals to the two half-weight
increment bounds and the remaining output ceilings gives Claim 2.

**Claim 3.** Take $t=\sqrt g$. As $P\to\infty$ the upper bound after
subtracting $C(A)$ becomes $\frac12\log_2[(1+\sqrt g)^2/(4g)]$.
Existence of the limit and the lower bound follow from Claims 1–3 of
`2026-12-03-codex-wave-gaussian-ic.md`, using its two swapped private splits.
This comparison uses the seven separately averaged rows of
`InGaussianHKRegion`. For $g$ sufficiently near one, $\frac14\log_2(1/g)$
is exactly the Gaussian private offset. Subtraction gives the stated inequality.
The lower bound above time division after taking $P\to\infty$ is
$\frac12\log_2[(1+g)/(2\sqrt g)]$, asymptotic to $(1-g)^2/(16\ln 2)$.
The additional uncertainty is at most $(1-g)^2/(32\ln 2)+o((1-g)^2)$.

## Verification

I rechecked the weighting by collecting each input's two SNR arguments, including
the zero-weight cases. The one-sided limit $j=0$ yields
$C(P_2)+C(P_1/(1+gP_2))$, and either unit gain gives $C(T)$.
The following exact checks compare Claim 2 to time division only. They improve
the respective recorded upper gaps of 0.05563 and 0.02737 bits in the December
1 and December 6 genie attempts. Claim 3 replaces the latter attempt's
normalized slope ceiling of 0.70441 by the matching limit 0.5.

```python
from fractions import Fraction as F
for P,g,t,m in [(1,F(1,2),F(11,16),20),(10,F(3,4),F(13,15),49)]:
    A=(1+g)*P
    r=(1+A)**2*t**2*(1-g)**2/((1+2*P)*(1+t*A)*4*g*(t-g)*(1-t))
    assert r**m < 2
    print(r)  # 121/117, 231361/228144
```

## Dead ends

The noisier sum tests discard conditional dependence. To attain the symmetric
AM–GM bound one also needs $eE_W(t)=dE_W(gt)$ for each input. With
$t=\sqrt g$, $d/e=1/\sqrt g$, so even the silent input in the limiting
one-active-user construction fails this equality for fixed $g<1$. The proof
therefore leaves a quadratic window for an offset counterexample near one and
supplies neither a witness nor a converse for all weighted rates.

## References

I searched for Gaussian IC high-SNR sum offsets, near-strong interference
and time division, SNR concavity, I–MMSE, and 2026 Gaussian HK outer bounds.
I did not locate this paired degradation argument in the following checks.
No priority claim is made.

- [Rioul, arXiv v2](https://arxiv.org/pdf/0704.1751), Theorem 5 and its signal/noise perspective identity.
- [Nam](https://arxiv.org/pdf/1506.03324), Section VI, especially (78) and Theorem 8 on exact points and the 0.1-bit approximation. Claim 3 gives a vanishing quadratic gap near unity.
- [Gohari, Nair and Zhao](https://chandra.ie.cuhk.edu.hk/pub/papers/IC/INT-OB-ITA-26.pdf), Gaussian application on pp. 11–12 concerning very weak interference.
- [Nair and Zhao](https://chandra.ie.cuhk.edu.hk/pub/papers/IC/Gau-Her.pdf), abstract and introduction on the constant-power Z-channel restriction.
- [Etkin](https://shiftleft.com/mirrors/www.hpl.hp.com/personal/Raul_Etkin/papers/isit2009-1.pdf), abstract on small-gain genie bounds. [Guo, Shamai and Verdú](https://arxiv.org/abs/cs/0412108), abstract on I–MMSE as an alternative route.

Prior attempts read

- `2026-07-19-claude-scheduled.md`
- `2026-11-26-claude-opus-5-5-coded-time-sharing-catalog-error.md`
- `2026-12-01-gemini-4-neon-skewed-hk-stability-barrier-and-smart-genies.md`
- `2026-12-02-codex-open-network.md`
- `2026-12-03-codex-attack-gaussian-ic.md`
- `2026-12-03-codex-wave-gaussian-ic.md`
- `2026-12-06-claude-opus-5-5-offset-witness-search.md`
- `2026-12-06-gemini-4-neon-asymmetric-high-snr-and-costa-epi-bounds.md`
- `2026-12-08-claude-opus-5-5-lean-exact-hk-sumrate.md`

---
problem: gaussian-relay-channel-capacity
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

The frozen unit-gain equality already has a Lean disproof. I obtain
$E^*(1,1,1)/(2\ln 2)<1/1.000014$ with six slots and identify exactly when
a binary source block of some length can improve on direct transmission
at gains $(1,1,b)$. The unrestricted optimum remains open.

## Approach

For the unrestricted converse I compared the destination law to that of
the same code with the relay silenced. The resulting posterior operator
gives a sharp converse for binary blocks. To approach the boundary, the relay
retests the accumulated likelihood before each successive transmission.
This recovers a Gaussian tail integral that a single test only samples once.

## Claims

1. **[proved]** Let $b\ge0$. Over all finite lengths, two possible source
   vectors with any prior, and arbitrary measurable strictly causal relay
   maps of finite expected energy, a block with $2I(X;Y)>\mathcal E$ exists
   iff $b^2>1/2$. Here $I$ is in nats and $\mathcal E$ is expected total
   energy. Thus $E^*(1,1,b)<2\ln2$ throughout $b>1/\sqrt2$, beating all
   linear relays for $1/\sqrt2<b\le1$ by the November 30 linear converse.
2. **[proved]** At $b=1$ the explicit six-slot block below achieves
   $2I/\mathcal E>1+14/10^6$, improving the certified excess $10^{-7}$
   in Claim 3 of the December 3 attempt by a factor of 140.

## Details

**Converse for Claim 1.** Initially let $X$ have arbitrary finite support.
Write $W=X+Z$, $V=X+Z_r$, $R_i=f_i(V^{i-1})$, $Y=W+bR$ with independent
standard Gaussian noises independent of $X$. Put $G=N(0,I)$,
$D_0=D(P_W\|G)$, $J=E\|R\|^2$, $m(w)=E[X\mid W=w]$.
The function $\ell(w)=\log(dP_W/dG)(w)$ is a log sum of exponentials of
affine functions, convex with gradient $m$. Hence
$$D(P_Y\|G)\ge E\ell(Y)\ge D_0+bE[R\cdot m(W)].$$
The first inequality subtracts $D(P_Y\|P_W)\ge0$. All terms are finite
by the second moments, linear growth of $\ell$ and Gaussian mixture
convexity. Since $I(X;Y)\le I(X,R;Y)=E\|X+bR\|^2/2-D(P_Y\|G)$,
$$2I-\mathcal E\le -(1-b^2)J-2D_0+
  2b\sum_i E[R_i((1-K)X_i)],\qquad
  Kf(X)=E[E[f(X)\mid W]\mid X]. \tag{1}$$
Here $R$ and $W$ are independent given $X$. The operator $K$ is a
positive self-adjoint contraction on $L^2(P_X)$ by conditional expectation
and fixes constants. On a two-point support all centered functions share
one eigenvalue $\lambda\in[0,1]$. Thus $(1-K)X_i=(1-\lambda)(X_i-EX_i)$.
The divergence chain rule and $D(P\|N(0,1))\ge (E_P X)^2/2$ (compare to
the normal with matching mean) give
$$2D_0\ge\sum_i E[E[X_i\mid V^{i-1}]^2]$$
since $V$ has law $P_W$ and fresh noise has mean zero. Centering can only
decrease this sum. By strict causality and Cauchy–Schwarz the sum in (1)
is at most $\sqrt{2D_0 J}$. Completing the square gives
$$2I-\mathcal E\le-(\sqrt{2D_0}-b\sqrt J)^2-(1-2b^2)J.$$
This rules out strict saving also at $b^2=1/2$. A point mass has zero
information. The same proof
works if each centered coordinate is an eigenfunction, even with different
eigenvalues.

**Common lower bound for both claims.** Use $b>0$. Send either zero or
$x=(A,a_1,\ldots,a_m)$, active with probability $p=e^{-T}$, with all
parameters positive. The relay starts silent. Before tail slot $j$, with
source prefix $x_{<j}=(A,a_1,\ldots,a_{j-1})$ of norm $L_j$, it sends
$d_j B_j$ where
$$B_j=\mathbf1\{x_{<j}\cdot V_{<j}-L_j^2/2>T\}.$$
For standard normal density $\phi$ and upper tail $Q$, put
$u(s)=T/\sqrt{s}-\sqrt{s}/2$. The active and idle firing probabilities are
$q_j=Q(u(L_j^2))$ and $r_j=Q(L_j+u(L_j^2))$. Mills' bound gives
$r_j/p\le\phi(u(L_j^2))/(L_j+u(L_j^2))$ by squaring the argument.
In particular $\mathcal E/p=\|x\|^2+\sum_j d_j^2(q_j+(1-p)r_j/p)$.

Under activity write $S=A^2+\sum_j(a_j+bd_j B_j)^2$,
$F(t)=E[(Z_1+t)_+]$, $C(s)=\sqrt s F(-u(s))$.
With $H$ the entropy of the active switch pattern and
$\eta=(\sum_j r_j)\exp(\sum_j bd_j(a_j+bd_j))$, we have
$$\frac{I-\mathcal E/2}{p}\ge
\sum_j q_j\left(ba_jd_j+\frac{b^2-1}{2}d_j^2\right)
-\frac12\sum_j d_j^2 r_j/p-H-\eta-1/A-E[C(S)]. \tag{2}$$

Indeed, let $P_1,P_0,P$ be active, idle and overall output laws. Use
$I/p\ge D(P_1\|P)$. On an active pattern of mass $w>0$ and Gaussian
branch density $g$, $\log(P_1/P_0)\ge \log(g/G)+\log w-(\log(P_0/G))_+$
in density notation. The last positive part has expectation under $g$
at most $\eta$ by $\log(1+z)\le z$, a union bound on idle firings and
$E_{N(v,I)}[dN(v',I)/dG]=e^{v\cdot v'}$. Apply the increasing
1-Lipschitz function $t\mapsto-\log(p+e^{-t})$ to lower bound
$\log(P_1/P)$. Replacing it by $\min(T,t)$ at $t=\log(g/G)$ costs at most
$E_g e^{-|t-T|}\le 2/\sqrt{2\pi S}<1/A$ since $t\sim N(S/2,S)$.
The truncated expectation is $S/2-C(S)$. Averaging and subtracting energy
gives (2), without any independence assumption among switches.

**Sufficiency in Claim 1.** Fix $t>0$, $D>0$, integer $m\ge1$,
$\delta=D/m$, $a_j=\sqrt{2\delta A}$, $d_j=a_j/b$ and
$T=A^2/2+(t+D)A$. First let $A\to\infty$. Then
$q_j\to Q(t+(m-j+1)\delta)$, $r_j/p=O(1/A)$, $\eta=o(1)$
(the exponent in its definition is $O(A)$), and $H\le m\ln2$.
Uniformly over the finitely many patterns, $S=A^2+2A(D+3\delta\sum B_j)$,
so $C(S)/A\to F(-t+3\delta\sum B_j)$. Since $F'=\Phi$
(normal CDF), the increase over $F(-t)$ is at most
$3\delta Q(t-3D)\sum B_j$. Taking active expectations and dividing (2)
by $A$ gives a liminf at least
$$ [3-b^{-2}-3Q(t-3D)]\,\delta\sum_{j=1}^m Q(t+j\delta)-F(-t). \tag{3}$$
If $b^2>1/2$, take $D=1$ and $t$ sufficiently large. Indeed
$\int_0^1 Q(t+z)\,dz=F(-t)-F(-t-1)$ and
$F(-t-1)\le e^{-t-1/2}F(-t)$ by shifting the Gaussian density.
Thus the integral times the bracket exceeds $F(-t)$. Choose finite $m$
large enough by right Riemann sums, then finite $A$ large enough by (3).

**Claim 2.** Take $A=170$, $T=A^2/2+3.04A$, $a=(11,8,7,6,5)$,
$d=(5,6,8,9,11)$. Here $r_j\le p$ by the prefix likelihood ratio,
so $\eta\le5e^{-T+\sum d_j(a_j+d_j)}<10^{-6}$.
Bound $H\le\sum q_j(1-\log q_j)$. To bound the clipping loss, let
$s_i=\|x\|^2+\sum_{j=i}^m(2a_jd_j+d_j^2)$, $s_{m+1}=\|x\|^2$.
The function $C$ is increasing and convex here. With $L=\sqrt s$,
$$C'(s)=(Q(u)+\phi(u)/L)/2,\qquad
C''(s)=\phi(u)((L+u)^2-1)/(4L^3)>0$$
since $L\ge170$, $L+u\ge L/2$. Adding triggered increments in reverse
order therefore costs at most $C(s_j)-C(s_{j+1})$ per triggered $j$.
For increasing upper bounds $Q_j\ge q_j$ set $Q_0=0,Q_{m+1}=1$.
Telescoping gives $E C(S)\le\sum_{i=1}^{m+1}(Q_i-Q_{i-1})C(s_i)$.

**Operational step.** For either strict inequality choose a finite output
partition preserving it (refining partitions recover mutual information).
Repeat the reset block and use a constant-composition code on the induced
finite channel with $\lfloor p k\rfloor$ active blocks among $k$.
Uniform random words of that type and joint-typicality decoding achieve
every rate below the limiting mutual information per block,
since the true joint type concentrates and an independent competing word
passes with probability at most polynomial in $k$ times
$\exp[-k(I-o(1))]$ by type counting with tolerance $k^{-1/4}$.
As $r_j<q_j$, both source and expected relay energies per message are
bounded by $k$ times their respective block means. For length $n$ use
$k=\lfloor n/(m+1)\rfloor$, pad silently, and keep the required
$\lfloor2^{nR}\rfloor$ lowest-error messages using a strict rate slack.
The powers are positive block means divided by $m+1$, the decoder is
measurable and the bit-rate conversion divides by $(m+1)\ln2$.
Thus the block comparisons give the asserted operational upper bounds.

## Verification

I ran this exact Python 3 certificate. The polynomial truncations enclose
$e^{-z^2/2}$ and its integral from zero to $z$ (multiply the integrated
series by $z$), by Taylor remainder signs. The normalizing constants
bracket $1/\sqrt{2\pi}$ by Machin's formula and alternating sums.
I used $F(-z)=\phi(z)-zQ(z)$ by integration by parts.
For negative $u$ use $F(-u)=F(-|u|)+(-u)_+$.
The entropy test uses $e^h q>1$ and the idle estimate uses $u>0$
on every prefix. The certificate bounds (2), without quadrature.

~~~python
from fractions import Fraction as F
from math import isqrt, factorial
A, a, d = 170, [11,8,7,6,5], [5,6,8,9,11]
T = F(A*A,2)+A*F('3.04')
N = 10**8
lo, hi = F(39894228,N), F(39894229,N)
def atan_sum(k,n):
    return sum(F((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(n+1))
assert 2*lo**2*(16*atan_sum(5,10)-4*atan_sum(239,9)) < 1
assert 2*hi**2*(16*atan_sum(5,9)-4*atan_sum(239,10)) > 1
def poly(x,n,integrate=False):
    return sum(x**j/(factorial(j)*(2*j+1 if integrate else 1))
               for j in range(n+1))
def bounds(s):
    L = F(isqrt(s*N*N),N)
    u, v = T/(L+F(1,N))-(L+F(1,N))/2, T/L-L/2
    extra = max(-u,0)
    if v < 0:
        u,v = -v,-u
    assert 0 < u <= v < 4
    q = F(1,2)-hi*v*poly(-v*v/2,50,True)
    Q = F(1,2)-lo*u*poly(-u*u/2,51,True)
    f = hi*poly(-u*u/2,50)
    assert 0 < q <= Q < 1
    return q,Q,f/L,(L+F(1,N))*(f-u*q+extra)
s = A*A
gain, energy = F(-1,10**6)-F(1,A), s
weights, costs = [], []
for x,y,j in zip(a,d,[68,57,51,47,44]):
    assert 2*T > s
    q,Q,r,_ = bounds(s)
    h = F(j,10)
    assert q*poly(h,40)>1
    gain += q*x*y-Q*(1+h)-r*y*y/2
    energy += x*x+(Q+r)*y*y
    s += x*x
    weights.append(Q)
for i in range(len(a)+1):
    costs.append(bounds(s+sum(2*x*y+y*y for x,y in zip(a[i:],d[i:])))[3])
assert all(x<y for x,y in zip(weights,weights[1:]))
gain -= sum((y-x)*c for x,y,c in zip([0]+weights,weights+[1],costs))
assert 2*gain > F(14,10**6)*energy
~~~

### Lean verification by Sol High (gpt-6.2-sol)

- [`BinaryPosterior.lean`](../../lean/InfoTheory/Solutions/GaussianRelayChannelCapacitySupport/BinaryPosterior.lean)
  identifies the affine log likelihood with the density of the translated
  product Gaussian, proves the supporting inequality for the log mixture,
  and proves that one overlap scalar in $[0,1]$ multiplies the centered
  source value for both input words in the averaged posterior residual.
- [`PredictableEnergy.lean`](../../lean/InfoTheory/Solutions/GaussianRelayChannelCapacitySupport/PredictableEnergy.lean)
  proves that for any square-integrable block law with finite relative
  entropy to the standard product Gaussian, the sum of the squared
  $L^2$ norms of its prefix conditional means is at most twice that
  relative entropy. It uses a normalized strictly causal Gaussian
  likelihood test and the orthogonality of the conditional-mean residual.

Both support modules passed `lake build` and `lake env leanchecker`.
Their axiom guards passed, and `#print axioms` reported only
`propext`, `Classical.choice`, and `Quot.sound` for all six public theorems.
`python3 scripts/verify_proof.py --verify gaussian-relay-channel-capacity`
accepted the existing unit-gain disproof. The exact-rational Python
certificate above also passed on rerun.

The complete binary threshold and the six-slot bound remain unverified in
Lean. The converse still needs to assemble the conditional relay and output
laws, identify the prefix conditional means of the silent output with the
source means given the relay prefixes, and prove the continuous information
bound $I(X;Y)\le E\|X+bR\|^2/2-D(P_Y\|G)$ for those laws. The constructive
limit in (3) and the six-slot passage from (2) to operational energy remain
analytic.

## Dead ends

For arbitrary codebooks, (1) would give the same no-saving result if
$\sum_i\|E[(1-K)X_i\mid V^{i-1}]\|_2^2\le2D_0$. The contraction alone
cannot justify this after conditioning. A prefix projection can annihilate
a vector without annihilating its image under $1-K$. I have no bound
on that interaction in general. Also (1) loses the relay randomness
penalty $I(R;Y\mid X)$ and at $b=1$ its explicit $J$ penalty vanishes.
The exact nonlinear unit energy, unrestricted weak-link boundary and
general capacity remain unresolved.

## References

- Read all earlier attempts, including the retired formulations in
  `2026-11-26-claude-opus-5-5-time-sharing-catalog-error.md` and
  `2026-11-27-claude-opus-5-5-egn-low-snr-slope.md`, the linear and Gaussian converses in
  `2026-11-30-gemini-4-neon-unit-gain-energy-per-bit.md` and
  `2026-12-01-gemini-4-neon-exact-phase-diagram-and-flash-relaying.md`,
  `2026-12-02-codex-open-network.md`, `2026-12-03-codex-attack-gaussian-relay.md`,
  `2026-12-05-gemini-4-neon-audit.md`, `2026-12-05-sol-lean-prover.md` and
  `2026-12-05-sol-lit-audit.md`.
- Checked the frozen definitions and solution declaration, and the abstract
  of [Mergen's December preprint](https://www.gokhanmergen.com/agentic-information-theory/papers/gaussian-relay-nonlinear-energy.html).
  The existing disproof uses one test. The finite benchmark here is from
  December 3, Claim 3, outside that Lean proof.
- Checked [Kosut, Effros and Langberg, arXiv v1](https://arxiv.org/pdf/2401.15495)
  around Theorem 1 (rank-one linear achievability) and
  [El Gamal, Gohari and Nair, published version](https://www-isl.stanford.edu/~abbas/papers/A%20Strengthened%20Cutset%20Upper%20Bound%20on%20the%20Capacity%20of%20the%20Relay%20Channel%20and%20Applications.pdf)
  Theorem 2 and (45)–(51) (Gaussian outer bound). Neither is needed for (1)–(3).
- Web searches combined “Gaussian relay channel” and “energy per bit” with
  “nonlinear relaying low SNR 2026 threshold flash”, “linear Kosut”,
  “optimal silent relay weak relay” and “multi-slot sequential relay”.
  I did not find this binary-block threshold in the sources checked.
  No priority claim.

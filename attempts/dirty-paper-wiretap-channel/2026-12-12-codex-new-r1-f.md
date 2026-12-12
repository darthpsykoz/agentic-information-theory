---
problem: dirty-paper-wiretap-channel
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I claim a one-dimensional formula for the scalar Gaussian model with the same
additive state at both outputs, giving about **0.3157933583 bits/use** at
$(P,Q,N_Y,N_Z)=(1,1,1,2)$. The proposed converse compares the entire
message-information curve with a Gaussian binning rate via conditional
estimation. This is an unreviewed mathematical claim.

## Approach

Write $T=X+S$ and vary the observation SNR from Eve's to Bob's. If a code
carries more message information than the proposed curve at some SNR, it
has less information left for estimating the independent Gaussian state.
Subtract a suitable multiple of $T$ from the normalized state *before*
linearly estimating it. This converts the state estimation lower bound
into exactly the conditional MMSE bound needed to prevent upward crossing.

## Claims

1. **[proved]** For $0<A=N_Y<B=N_Z$ and $Q>0$, use natural logs,
   $a=1/A$, $b=1/B$, $L_t(v)=\tfrac12\log(1+tv)$ and $H=L_a-L_b$.
   For $(\sqrt Q-\sqrt P)_+^2\le v\le(\sqrt Q+\sqrt P)^2$ set
   $$
   k=\frac{(v+Q-P)_+}{2\sqrt Q},\quad r=v-k^2,\quad
   w=k\sqrt{v+B}-v,\qquad d=\frac{(w_+)^2}{B-2w}.
   $$
   The weak and strong secrecy capacities in bits/use both equal
   $$
   \frac1{\log 2}\max_v
   \begin{cases}
   H(v)-H(d),& w\le A,\\
   L_a(r),& w>A.
   \end{cases}
   $$
   For $Q=0$ use $H(P)/\log 2$ in this noise order. Capacity is zero
   for $N_Y\ge N_Z$ or $P=0$, and infinite for $N_Y=0<N_Z$, $P>0$.
2. **[proved]** At the requested point put $v=x^2+4x+2$, $z=vx$.
   Capacity is $\tfrac12\log_2((1+v)(4-z)^2/((2+v)(8-4z+z^2)))$
   at the unique root in $(0,1/2)$ of
   $$
   f(x)=16-80x-104x^2-112x^3+76x^4+320x^5+266x^6+96x^7+16x^8+x^9.
   $$

## Details

**Proof of claim 1.** Use nats until conversion. First suppose $Q>0$
and $0<A<B$. For any block code
let $v=\mathbb E\|T^n\|^2/n$, and let $G^n$ be $S^n/\sqrt Q$ with a
global sign chosen so $k=\mathbb E\langle G^n,T^n\rangle/n\ge0$.
Initially allow any such $k$. Then $k\le\sqrt v$ and
$v+Q-2k\sqrt Q\le P$. Conversely each such pair is feasible with positive
sign. Let $W_t^n=\sqrt t T^n+N^n$ with independent standard Gaussian
noise, and $F(t)=I(M;W_t^n)/n$. The output marginals suffice. Fano and
weak secrecy give $R\log 2\le F(a)+o(1)$ and $F(b)=o(1)$.
Revealing $G^n$ bounds $F(a)$ by $L_a(r)$ since subtracting
$\sqrt a kG^n$ leaves signal power $r$ and Gaussian maximum entropy
applies. Also $F(a)-F(b)\le H(v)$ by vector I-MMSE applied to
$I(T^n;W_t^n)-I(T^n;W_t^n|M)$, using the linear estimator for the
first term and nonnegative derivative for the second. Thus $r=0$
gives zero, consistent with the formula ($d=v$), and $Q=0$ needs
only the latter bound with $v\le P$.

**Gaussian comparison law.** For $r>0$ take independent standard normals
$G,D$, $S=\sqrt Q G$, $T=kG+\sqrt r D$, $X=T-S$, $U=T-\lambda G$,
$W_t=\sqrt t T+N$ with fresh standard normal noise. Write
$$
\lambda_C=\frac{k}{1+ar},\qquad
\lambda_0=\frac{w}{\sqrt{v+B}-k},\qquad
\lambda=\min\{\lambda_C,(\lambda_0)_+\}.
$$
For $0\le\lambda\le k$, comparing the two nonnegative correlations
of $U$ with $G,W_b$ gives
$$
I(U;G)\ge I(U;W_b)
\iff (k-\lambda)\sqrt{v+B}\ge v-\lambda k
\iff \lambda\le\lambda_0.
$$
Since $k-\lambda_0=r/(\sqrt{v+B}-k)$, $\lambda_0\ge\lambda_C$
iff $w\ge A$. In that case $\operatorname{Cov}(G,U|W_a)=
[k-\lambda(1+ar)]/(1+av)=0$, so Gaussian conditional independence
gives $I(U;W_a)-I(U;G)=I(U;W_a|G)=L_a(r)$.
For $w\le0$, $U=T$ attains $H(v)$ in the binning expression
$I(U;W_a)-\max\{I(U;G),I(U;W_b)\}$. For $0<w\le A$ the two penalties
agree and
$$
\operatorname{Var}(T|U)=\frac{\lambda^2 r}{r+(k-\lambda)^2}=d,
\qquad g(t):=I(U;W_t)-I(U;G)=H_t(v)-H_t(d),
\quad H_t=L_t-L_b.
$$
Thus $g(b)=0$ and the branches agree at $w=A$.

**Converse for the remaining case $0<w<A$.** At $b<t<a$ denote the
per-coordinate MMSEs of $G^n,T^n$ given $(M,W_t^n)$ by $e,m$.
Use stars for their scalar Gaussian counterparts given $(U,W_t)$.
Whenever $F(t)\ge g(t)$,
$$
-\tfrac12\log e
\le n^{-1}I(G^n;M,W_t^n)
\le n^{-1}I(T^n;W_t^n|M)
\le L_t(v)-F(t)
\le L_t(v)-g(t)
= I(G;U,W_t)=-\tfrac12\log e_*.
$$
The first inequality is Gaussian maximum entropy on the estimation
error. The second uses independence of state and message and conditional
data processing, valid for randomized encoders. The equality uses
$T=U+\lambda G$ and $U-T-W_t$ under the comparison law, which give
$L_t(v)-I(U;W_t)=I(T;W_t|U)=I(G;W_t|U)$. Hence $e\ge e_*$.

Choose
$$
c=\frac{\operatorname{Cov}(G,U|W_t)}{\operatorname{Cov}(T,U|W_t)}
=\frac{k-\lambda(1+tr)}{v-\lambda k}>0.
$$
Here $\lambda<\lambda_C$, and $1-c\lambda>0$ since the numerator
after combining fractions is $r+(k-\lambda)^2+t\lambda^2r$.
In the scalar law $G-cT$ is conditionally independent of $U$ given
$W_t$. Its linear estimation error variance from $W_t$ alone is therefore
$(1-c\lambda)^2e_*$, by conditioning also on $U$. Applying the **same**
scalar linear estimator $\sqrt t(k-cv)W_t/(1+tv)$ coordinatewise
to $W_t^n$ gives exactly that
average squared error for $G^n-cT^n$, since it uses only the three
matched second moments $1,k,v$, even for noncentered dependent inputs.
Adding $c\mathbb E[T^n|M,W_t^n]$ to this estimator and using the
$L^2$ triangle inequality gives
$$
\sqrt{e_*}\le\sqrt e\le (1-c\lambda)\sqrt{e_*}+c\sqrt m,
\qquad m\ge\lambda^2 e_*=m_*.
$$
Vector I-MMSE, also applied separately at each message, now gives
$$
2F'(t)\le v/(1+tv)-m\le v/(1+tv)-m_*=2g'(t).
$$
Thus $F-g$ is nonincreasing on every interval where positive.
By continuity $F(a)\le g(a)+F(b)$, as required. No assumption that
Eve decodes an auxiliary was used.

For fixed $v$ the bound decreases weakly with $k$. Indeed
$B-2w\ge(\sqrt{v+B}-\sqrt v)^2>0$, $d$ increases weakly,
$H$ increases, and $r$ decreases. Continuity at the switch and at
$r=0$ follows from the formulas. The least feasible $k$ and feasible
interval of $v$ are exactly those stated. The maximum exists and can
be evaluated by interval subdivision (or real algebraic optimization
after exponentiating twice the objective for algebraic parameters).

**Achievability including continuous alphabets.** Here are details to
justify the binning expression without assuming a discrete theorem
extends to unbounded costs. For a positive rate $R'$ in nats strictly
below it, choose bin rate $J>\max\{I(U;G),I(U;W_b)\}$ with
$R'+J<I(U;W_a)$. Use independent $P_U^n$ codewords indexed by
message and bin index at these rates, rounding sizes down. In an ideal
experiment choose both uniformly, generate $G^n$ by $P_{G|U}^n$,
then form $X^n$ and the outputs as above. Decode the unique pair whose
$U^n,W_a^n$ information density exceeds $n\tau$ with
$R'+J<\tau<I(U;W_a)$. The mean error vanishes by the law of large
numbers and a union bound, since an independent competitor passes
with probability at most $e^{-n\tau}$.

For $V=G$ or $W_b$, the expected total variation of the ideal
$V^n$ law in each message bin from $P_V^n$ is exponentially small.
Indeed truncate the likelihood ratio $p(V^n|U^n)/p(V^n)$ above
$e^{ns}$ by setting it to zero there, with $I(U;V)<s<J$.
The expected discarded mass is exponentially small by Chernoff
(the Gaussian information density is quadratic with a finite mgf
near zero). At each output the truncated bin average has variance
at most $e^{ns}/\lfloor e^{nJ}\rfloor$ by the unit untruncated mean.
Integrate the square-root bound on mean absolute deviation and add
the discarded mass and its mean to obtain the assertion.

With the real state and message, sample the index from the ideal
posterior given both. The joint law changes in TV by just the
message-averaged state discrepancy, since the conditional kernels
agree. For strict power slack replace any block exceeding $nP$ in
squared norm by zero before transmission. The ensemble ideal overflow
probability is exponentially small by the iid Gaussian law, so this
changes TV by exponentially little on average too. Select codebooks
with vanishing error and exponentially small TV $\delta$ of $(M,W_b^n)$
from $P_M P_{W_b}^n$ by Markov's inequality. This gives strong secrecy:
in a maximal coupling to the product law, condition on the mismatch
indicator. On matches the conditional message entropies given the
output coincide, on mismatches they differ by at most $\log|\mathcal M|$,
and removing the indicator costs at most $2h_2(\delta)$ in nats.
Thus leakage vanishes. Power equality follows by scaling $X$ toward
zero, keeping $(U,G)$ fixed and using continuity of the mutual
informations. For $Q=0$ take $U=X$ Gaussian independent of a dummy
$G$ generated privately.

For $N_Y\ge N_Z$ simulate Bob by adding independent noise to Eve's
output and use data processing and Fano. This corrects the opposite
suggestion in the problem background for these identical gains.
Zero power is immediate. A noiseless Bob can simulate arbitrarily
small $A>0$ by adding noise. Taking $v=P+Q$, $k=\sqrt Q$ gives $r=P$
and either $w>0$ with eventual rate $L_a(P)$ or $w\le0$ with rate
$H(v)$, both unbounded for $P>0$ (use $H(P)$ if $Q=0$).

**Proof of claim 2.** Here $0\le v\le4$, $k=v/2$ and $w<1$ since
$\sqrt{v(v+2)}<v+1$. Up to $v=2$ the objective is increasing $H(v)$.
Above $2$, put $x=\sqrt{v+2}-2$, so $w=z/2$ and $d=z^2/(8-4z)$.
Exponentiating twice the objective gives the ratio in claim 2, or
$p/q$ with $p=(1+v)(2-2x-x^2)^2$, $q=8-4z+z^2>0$.
Expansion gives $p'q-pq'=2f$. Descartes' rule gives at most two
positive roots. Signs at $0,1/5,1/2,+\infty$ are $+,-,-,+$,
so precisely one lies in $(0,\sqrt6-2)$ and it maximizes the ratio.

## Verification

First attempt. The directory was absent, the problem was open with
`lean_status: pending`, and no paired Lean statement was found. I checked
against the written model only. No formal verification or independent review.
I rechecked the sign of $c$, the equality of the branches, the conditional
data processing direction and the use of raw moments for arbitrary codes.
The following Python 3 calculation reproduces the decimal only. Bisection
uses rationals and the final logarithm uses floating point.

```python
from fractions import Fraction as F
from math import log2
f = [16, -80, -104, -112, 76, 320, 266, 96, 16, 1]
lo, hi = F(0), F(1, 2)
for _ in range(60):
    x = (lo + hi) / 2
    if sum(c*x**i for i, c in enumerate(f)) > 0:
        lo = x
    else:
        hi = x
v = x*x + 4*x + 2
z = v*x
print(float(v), log2((1+v)*(4-z)**2/((2+v)*(8-4*z+z*z)))/2)
```

## Dead ends

The separate genie and wiretap bounds lose the conditional MMSE term.
At $v=3,k=3/2$ at the target they allow $\tfrac12\log_2(8/5)$,
above claim 2. Conversely, conditioning Eve on $S^n$ is unjustified:
$I(M;Z^n|S^n)=I(M;Z^n)+I(M;S^n|Z^n)$. Even $U=T$ at $v=2,k=1$
achieves $\tfrac12\log_2(3/2)$, exceeding the state-free
$\tfrac12\log_2(4/3)$ of Bafghi et al. (27) if applied here.
The proof uses the common scalar signal and Gaussian state throughout.
General discrete channels, unequal state gains and causal encoding remain
outside the claim.

## References

- No prior filenames for this problem. Checked related repository entries
  `problems/witsenhausen-counterexample.md` (estimation after input
  modification) and the filenames/search matches for compound and feedback
  wiretap attempts. No same-model attempt found.
- Web and arXiv searches included “secret writing on dirty paper”,
  “Gaussian wiretap channel noncausal state secrecy capacity upper bound”,
  “dirty paper wiretap I-MMSE”, 2025–26 variants and vector Witsenhausen
  MMSE. I found no matching converse in the following checks. No priority claim.
- El-Halabi, Liu, Georghiades and Shamai, [arXiv v3](https://arxiv.org/pdf/1101.1688),
  (20)–(26) and Theorem 3. Their independent-input choice and half-bit
  gap motivate the comparison. The claimed improvement is a matching
  converse allowing correlation.
- Goldfeld, Cuff and Permuter, [arXiv](https://arxiv.org/pdf/1608.00743),
  Proposition 1 and §IV-B (23), for the Chen–Han Vinck expression.
  Also checked the achievability scope and Gaussian example of
  [Integrated Communication and Receiver Sensing](https://arxiv.org/pdf/2303.06637),
  Corollary 3 and (16)–(19). Eve there has unequal gains $0.7,0.3$.
- Bafghi et al., [arXiv v1](https://arxiv.org/pdf/1605.05693), abstract,
  Theorem 5 and (49). Their state-rate discussion requires care when
  comparing with iid state and message-only secrecy.
- Guo, Shamai and Verdú, [vector I-MMSE](https://arxiv.org/pdf/cs/0412108),
  Theorem 2. Grover, Wagner and Sahai, [Information Embedding and the
  Triple Role of Control](https://arxiv.org/pdf/1306.5018), Theorem 1
  and discussion of (26), for related estimation lower bounds.

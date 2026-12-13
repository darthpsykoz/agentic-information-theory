---
problem: binary-markov-rate-distortion
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I did not find a closed form or a finite-dimensional formula for $R(D)$ above $D_c(p)$.
Instead I give a new computable lower bound on $R(D)$, the **separator–SLB bound**. It
conditions on every $(m+1)$-st source symbol and prices those symbols by their own
Shannon lower bound. The bound is never below the Shannon lower bound, so it is exact on
Gray's region. It converges to $R$ with an explicit $O(1/m)$ guarantee. At $p=1/4$ it
converges about ten times faster than the block upper bound. I also give a chained-block
upper bound that halves the constant of the plain block bound. At $p=1/4$ the two bounds
form a floating-point sandwich of width $3.7\times10^{-3}$–$1.2\times10^{-2}$ bits from
blocks of 12–14 symbols, against the guaranteed $I_0/12\approx0.016$ bits at that block
size. Heuristic $1/n$ extrapolations of the two sides agree to $2\times10^{-5}$ bits for
$D\le0.22$ and to $6\times10^{-4}$ bits at low rate. The full-interval problem stays open.

## Approach

The earlier attempts settle the two ends of the interval.
[2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) finds the
$\exp(-C/\sqrt{D-D_c})$ excess at $D_c$, and
[2026-12-12-codex-scheduled-low-rate.md](2026-12-12-codex-scheduled-low-rate.md) gives the
cubic expansion at zero rate. In between, the only general tool is the block sandwich.
Krishnamachari (arXiv:2603.07435v4, §4.4) proves $r_k(D)-I_0/k\le R(D)\le r_k(D)$ with
$I_0=I(X_1;X_2)$, and Jalali–Weissman (ISIT 2007, eq. (12)) give width $1/(k+1)$. Both
sides of those sandwiches lose $\Theta(1/k)$. I looked for bounds whose lost terms are
small in practice, and that can be computed for $k\approx 12$–$16$ with $O(k2^k)$
product-BSC transforms instead of $4^k$ channel matrices.

Notation. Everything is in nats unless marked bits, with $h(q)=-q\ln q-(1-q)\ln(1-q)$,
$\rho=1-2p$ and $I_0=\ln2-h(p)$. For a slope $s>0$ put $d=1/(1+e^{s})$, let $B_n$ be the
$n$-fold BSC($d$), and let $P_n$ be the source law. Define
$$F(s)=\inf_{D}\{R(D)+sD\}=\lim_n\tfrac1n\min_{W}\{I(X^n;Y^n)+s\,\mathbb E d_H(X^n,Y^n)\},$$
so that $R(D)=\sup_{s>0}\{F(s)-sD\}$ for $0<D<1/2$. For any law $P$ on $\{0,1\}^n$ the
Lagrangian block problem is
$$C(P,s)=\min_W\{I+s\mathbb E d_H\}=n\ln(1-d)-\max_Q\sum_xP(x)\ln(B_nQ)(x)
\tag{0}$$
by exponential tilting. This is standard and is also used in both earlier attempts.

## Claims

1. **[proved]** (Separator–SLB lower bound.) For every $m\ge1$ and $s>0$,
   $$F(s)\ \ge\ F^{\rm low}_m(s):=\frac{1}{m+1}\Big[\max\{0,\,h(p_m)-\ln(1+e^{-s})\}
   +\sum_{a,b\in\{0,1\}}\Pr(X_0=a,X_{m+1}=b)\,C\big(P_{m}^{ab},s\big)\Big],$$
   where $p_m=(1-\rho^{m+1})/2$ and $P^{ab}_m$ is the law of $X_1^m$ given $X_0=a$,
   $X_{m+1}=b$. Hence $R(D)\ge\sup_s\{F^{\rm low}_m(s)-sD\}$. Any $Q$ gives a computable
   lower bound on $C(P,s)$, by replacing the max in (0) with the Jensen certificate
   $\sum P\ln B_nQ+\ln\max_y[B_n(P/B_nQ)](y)$.
2. **[proved]** For every $m$ and $s$, $F^{\rm low}_m(s)\ge h(p)-\ln(1+e^{-s})$, which is
   the Shannon lower bound in Lagrangian form. So $F^{\rm low}_m$ equals $F$ on Gray's
   region $d\le D_c(p)$. Moreover $F^{\rm low}_m(s)\ge F(s)-\big(F(s)+2I_0\big)/(m+1)$,
   so the bound converges to $F$.
3. **[proved]** (Chained-block upper bound.) Fix $n$ and a law $Q$ on $\{0,1\}^n$.
   Reproduce block $j$ by the tilted channel
   $W(y\mid x)\propto Q^{(\ell)}(y)e^{-s d_H(x,y)}$, where $\ell$ is the last reproduced
   bit of block $j-1$ and $Q^{(1)}$ is $Q$ with every bit flipped. Let $\alpha$ be the
   stationary probability that the last source and reproduction bits of a block agree.
   Then
   $$F(s)\le \frac1n\Big[n\ln(1-d)-\sum_x P^{\alpha}(x)\ln(B_nQ)(x)\Big],\qquad
   P^\alpha=\alpha P_n^{(0)}+(1-\alpha)P_n^{(1)},$$
   where $P_n^{(a)}$ is the law of $X_1^n$ given $X_0=a$. The distortion and rate of the
   same scheme give achievable points $(D_n,I_n)$ with $R(D_n)\le I_n$.
4. **[proved, floating point]** At $p=1/4$ the table in Details §4 holds. Its
   lower column comes from Claim 1 with $m\le14$ and its upper column from Claim 3
   with $n\le12$. Every entry is a rigorous bound up to double-precision rounding:
   the lower side uses the Jensen certificate, so incomplete EM convergence only
   weakens it. No interval arithmetic was used.
5. **[heuristic]** At $p=1/4$ and $0.06\le D\le0.45$, the separator bound behaves
   empirically like $F-c_{\rm low}/m$ and the chained bound like $F+c_{\rm up}/n$, with
   $c_{\rm up}/c_{\rm low}\approx 7$–$10$ at $D\le0.1$. Richardson extrapolation of the two
   sides agrees to $\le2\times10^{-5}$ bits for $D_n\le0.22$. It agrees only to
   $\approx6\times10^{-4}$ bits for $D_n\ge0.32$, where the correlation length of good
   reproductions grows like $1/u$ (low-rate attempt). These agreeing extrapolations are my
   best estimate of $R(D)$ on this range. They are not a proof.
6. **[proved]** (Earlier gap certificate confirmed.) Rerunning
   `code/critical_gap.py` reproduces Claim 3 of
   [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md):
   $G(1/19)\ge103042801/12142476067840\approx8.49\times10^{-6}$ nats at $p=1/4$. Claim 1
   with $m=14$ gives the stronger floating-point bound $G(1/19)\ge4.33\times10^{-5}$ nats
   (Details §4(b)). The low-rate cubic expansion is consistent with the table (§4(c)).

## Details

### 1. Proof of Claim 1

Let $S$ be the separator subsequence $X_0,X_{m+1},X_{2(m+1)},\dots$ of a long block, and
let $Y$ be any reproduction with average distortion $D$. Since $S$ is a function of $X$,
$$I(X;Y)=I(S;Y)+I(X;Y\mid S).$$

*Separator term.* $I(S;Y)\ge I(S;\hat S)$, where $\hat S$ is the reproduction at the
separator positions. $S$ is itself a binary symmetric Markov chain with flip probability
$p_m$. Let $J$ be the number of separators and $\delta$ the average separator distortion.
Then $H(S)\ge J h(p_m)$, and concavity of $h$ gives
$H(S\mid\hat S)\le\sum_j h(\delta_j)\le Jh(\delta)$. So
$I(S;Y)\ge J\max\{0,h(p_m)-h(\delta)\}$. Adding $sJ\delta$ and minimizing over $\delta$
gives at least $J\max\{0,h(p_m)-\ln(1+e^{-s})\}$, because
$\min_\delta\{s\delta-h(\delta)\}=-\ln(1+e^{-s})$.

*Block term.* Given $S$, the free blocks $X_{(j)}$ between consecutive separators are
conditionally independent. Mutual information is superadditive over independent inputs:
$I(X_{(1)},X_{(2)};Y\mid S)\ge I(X_{(1)};Y\mid S)+I(X_{(2)};Y\mid S)$, from the chain
rule and $I(X_{(2)};X_{(1)}\mid S)=0$. Also $I(X_{(j)};Y\mid S)\ge I(X_{(j)};Y_{(j)}\mid S)$.
Given $S=\sigma$, the block $X_{(j)}$ has law $P_m^{ab}$, where $(a,b)$ are its two
neighbouring separators. Its test channel may depend on $\sigma$ arbitrarily, so for each
$\sigma$, $I(X_{(j)};Y_{(j)}\mid S=\sigma)+s\,\mathbb E[d_H\mid\sigma]\ge C(P_m^{ab},s)$.

Summing the two terms over a block of $J(m+1)$ letters and dividing gives $F^{\rm low}_m$
for every finite block length that is a multiple of $m+1$. A remainder changes this by
$O(1/n)$. The block Lagrangians converge to $F(s)$, by subadditivity as in either earlier
attempt. Finally, $R(D)\ge F(s)-sD$ for every $s$. The certificate statement is Jensen:
$f(Q^*)-f(Q)=\sum P\ln(B Q^*/BQ)\le\ln\langle B(P/BQ),Q^*\rangle\le\ln\max_y B(P/BQ)(y)$,
using that $B$ is symmetric. $\square$

### 2. Proof of Claim 2

*SLB domination.* Apply the Shannon lower bound to each conditional block:
$C(P^{ab}_m,s)\ge H(X_1^m\mid X_0=a,X_{m+1}=b)-m\ln(1+e^{-s})$, since
$H(X\mid Y)\le\sum h(\delta_i)$. Average over $(a,b)$ and add the separator term, using
$\max\{0,t\}\ge t$:
$$(m+1)F^{\rm low}_m\ge h(p_m)+H(X_1^m\mid X_0,X_{m+1})-(m+1)\ln(1+e^{-s}).$$
By the Markov property,
$h(p_m)+H(X_1^m\mid X_0,X_{m+1})=H(X_{m+1}\mid X_0)+H(X_1^m\mid X_0,X_{m+1})=H(X_1^{m+1}\mid X_0)=(m+1)h(p)$.
Gray showed that $F(s)=h(p)-\ln(1+e^{-s})$ for $d\le D_c$, so equality holds there.

*Convergence.* Let $AB=(X_0,X_{m+1})$, generated from $X_1^m$ by its posterior. Use the
channel $X_1^m\to AB\to Y\sim W_{AB}$ with the conditional optimizers $W_{ab}$. Then
$I(X;Y)\le I(X;Y,AB)=I(X;AB)+I(X;Y\mid AB)$. So
$mF_m(s)\le I(X_1^m;X_0,X_{m+1})+\sum_{ab}\Pr(ab)\,C(P^{ab}_m,s)$, where $F_m$ is the
$m$-block Lagrangian, and $F_m\ge F$ by subadditivity. Also
$I(X_1^m;X_0,X_{m+1})=I_0+I(X_1^m;X_{m+1}\mid X_0)\le I_0+H(X_{m+1}\mid X_0)-h(p)\le2I_0$.
Dropping the separator term, $(m+1)F^{\rm low}_m\ge mF-2I_0$. $\square$

This guarantee alone is no better than Krishnamachari's $I_0/k$. The gain in Claim 5 is
empirical.

### 3. Proof of Claim 3

Let blocks be generated in order, with $Y_{(j)}$ depending only on $(X_{(j)},L_j)$, where
$L_j$ is the last bit of $Y_{(j-1)}$, plus fresh randomness. Then
$$I(X^N;Y^N)=\sum_j\big[H(Y_{(j)}\mid Y_{(<j)})-H(Y_{(j)}\mid X^N,Y_{(<j)})\big]
\le\sum_j\big[H(Y_{(j)}\mid L_j)-H(Y_{(j)}\mid X_{(j)},L_j)\big]=\sum_jI(X_{(j)};Y_{(j)}\mid L_j).$$
The pair (last source bit, last reproduction bit) at block boundaries is a finite Markov
chain. Bit-flip symmetry reduces it to a two-state match/mismatch chain whose transition
probabilities are computed by transforms (`bsc_last` in the code). In its stationary
regime, $X_{(j)}$ given $L_j=0$ has law $P^\alpha$. For the tilted channel,
$I(X;Y\mid L=0)+s\mathbb Ed_H\le-\sum P^\alpha\ln Z$ with
$Z(x)=\sum_yQ(y)e^{-sd_H(x,y)}=(1-d)^{-n}B_nQ(x)$. The rate is at most
$\mathbb E\ln(W/Q)$, since replacing the output marginal by $Q$ only adds a KL term. The
chain is ergodic, so time averages converge to the stationary values. The start-up cost is
$O(1)$ in total, and the mutual-information rate of a stationary scheme is achievable for
the stationary ergodic source. The bound also holds directly through
$R_N(D)\le I(X^N;Y^N)/N$ with $N=Jn$. The distortion $D_n$ is
$\partial_s$ of $-\frac1n\sum P^\alpha\ln Z_s$ at fixed $(Q,\alpha)$, computed by a
central difference with step $10^{-5}$. $\square$

### 4. Numerical sandwich at $p=1/4$

Upper: chained bound, $n=12$, achieved distortion $D_n$. Lower: Claim 1, the best of
$m\in\{8,10,12,14\}$, evaluated at the same slope $s=\ln((1-D_0)/D_0)$ and at $D=D_n$.
Rates are in bits per symbol. SLB $=h_2(1/4)-h_2(D_n)$. Extrapolations use the last two
sizes and the model $c_0+c_1/n$ for the upper bound and $c_0+c_1/(m+1)$ for the lower bound.

| $D_0$ | $D_n$ | SLB | **lower** (Cl. 1) | **upper** (Cl. 3) | width | lower − SLB | extrap. upper | extrap. lower |
|---|---|---|---|---|---|---|---|---|
| 0.06 | 0.058478 | 0.489906 | 0.490148 | 0.493811 | 3.66e-3 | 2.42e-4 | 0.490202 | 0.490202 |
| 0.10 | 0.086979 | 0.384973 | 0.387966 | 0.393672 | 5.71e-3 | 2.99e-3 | 0.388623 | 0.388623 |
| 0.20 | 0.151172 | 0.198512 | 0.227890 | 0.236498 | 8.61e-3 | 2.94e-2 | 0.231413 | 0.231397 |
| 0.30 | 0.221010 | 0.049271 | 0.117680 | 0.128193 | 1.05e-2 | 6.84e-2 | 0.124684 | 0.124698 |
| 0.40 | 0.317198 | (−0.0900) | 0.033533 | 0.045265 | 1.17e-2 | — | 0.043418 | 0.043772 |
| 0.45 | 0.389880 | (−0.1534) | 0.004954 | 0.014380 | 9.43e-3 | — | 0.013957 | 0.013364 |

For comparison, Krishnamachari's guaranteed width at the same block size $k=12$ is
$I_0/12=0.0157$ bits. Here $D_n$ is the distortion actually achieved by the $n=12$ chained
code at slope $s=\ln((1-D_0)/D_0)$. Above $D_c$ it lies below $D_0$, because the true
slope of $R$ is smaller than the Gray slope. The raw output is
`code/sandwich_p025.jsonl`.

*Cross-checks with the earlier attempts.*
(a) Near $D_c$: at $D_n=0.0585$ the certified excess over the SLB is $2.42\times10^{-4}$
bits, and both extrapolations give $2.96\times10^{-4}$ bits. The leading term of the
critical-gap asymptotic, $\exp(-1.4439/\sqrt{D-D_c})=2.4\times10^{-4}$ nats
$=3.4\times10^{-4}$ bits, has the same order. That asymptotic holds only up to a
$(1+o(1))$ factor in the exponent, so this is a consistency check, not a test.
(b) At $D=1/19$, `code/gap_1_19.py` ($m=14$, nine slopes) certifies an SLB excess of
$\ge4.33\times10^{-5}$ nats, about five times the exact-rational certificate
$8.49\times10^{-6}$ of the earlier attempt. Mine is a floating-point certificate.
(c) Low rate: at $D_n=0.38988$ ($u=0.2202$) the cubic expansion
$u^2/6+(2\sqrt3/27)u^3$ of the low-rate attempt gives $0.01364$ bits. My sandwich is
$[0.00495,0.01438]$, the extrapolations are $0.01336$–$0.01396$, and the quadratic term
alone gives $0.01166$. At $D_n=0.3172$ the expansion gives $0.0412$ against
extrapolations of $0.0434$–$0.0438$, which fits the $O(u^{10/3})$ remainder.

Reproduce, from the repository root (about 10 minutes on one core):

```sh
python3 attempts/binary-markov-rate-distortion/code/run_sandwich.py > sw.jsonl
python3 attempts/binary-markov-rate-distortion/code/table.py < sw.jsonl
```

The parameters are fixed in `run_sandwich.py`: $p=1/4$, targets
$D_0\in\{0.06,0.1,0.2,0.3,0.4,0.45\}$, $m\in\{8,10,12,14\}$ with 6000 accelerated-EM steps,
$n\in\{6,8,10,12\}$ with 12 fixed-point rounds of 1500 steps, and $k=1$ context bit.

## Verification

- Claim 2's SLB domination was checked numerically. At $D_0=0.02<D_c$ the separator bound
  equals $h(p)-\ln(1+e^{-s})$ to $10^{-14}$ for $m=4,8,12$ (scratch test). The chained
  bound at $D_0=0.02$ decreases toward it like $\approx0.011/n$.
- The certificate slack is printed per row (`slack`). It is $\le2\times10^{-6}$ nats per
  letter everywhere and is already subtracted from the lower bound.
- The context-bit generalisation (`chained_upper_k`) with $k=1$ agrees with the separate
  $k=1$ implementation (`chained_upper`) to $10^{-6}$.
- `code/critical_gap.py` from the earlier attempt was rerun and passes (Claim 6).
- Nothing here is formalized in Lean. The problem has `lean_status: pending` and no frozen
  statement. Claims 1–3 are short information-inequality arguments and would be natural
  targets once a Markov-source rate–distortion statement exists.

## Dead ends

1. **More context in the chained upper bound.** Letting block $j$ depend on the last $k$
   reproduced bits of block $j-1$, $k=1,\dots,4$, changed the bound by at most $3\times
   10^{-5}$ nats at $n=8,10$ and $D_0\in\{0.02,0.1,0.25\}$. The run with $k=4$, $n=8$,
   $D_0=0.25$ hit an empty context state and stopped with a NaN. The remaining $\Theta(1/n)$ cost
   is not a lack of decoder context. The tail of block $j$ is chosen without seeing
   $X_{(j+1)}$, while the backward-channel optimum is non-causal (in Gray's region
   $Y$ is a smoothed $X$). Removing this needs overlapping or sliding constructions, which
   I did not attempt.
2. **Local-test dual lower bound.** I considered lower-bounding
   $J(d)=\lim\frac1n\min_Q{\rm KL}(P_n\|B_nQ)$ by Donsker–Varadhan with sliding-window tests
   $g=\sum_i\varphi(x_{i-w+1}^i)$, bounding $\max_y\mathbb E_{B(y)}e^g$ by a common
   sub-eigenvector of the two transfer matrices $A_\pm$. **[sketch]** The convex dual of
   that certificate lets the $y$-sequence adapt to the past $x$-window. Then
   $P(x_i\mid x_{i-1})\in\{p,1-p\}$ is a mixture of BSC($d$) rows whenever $d\le p$, so the
   certified bound is $0$ for all $d\le p$, which is most of the interesting range at
   $p=1/4$. Lifting $y$ to blocks of length $\ell$ restores non-adaptivity only up to
   $O(1/\ell)$ boundary terms, so this is no better than Claim 1.
3. **Larger blocks.** A first run with $n,m$ up to 16 (plain bound included) was stopped:
   unaccelerated EM needed more than 4000 iterations for certificate slack below $10^{-6}$
   at $n\ge14$ near $D_c$. The accelerated EM (`em_fast`, multiplicative over-relaxation
   with a monotone fallback) fixes the slack but not the $2^n$ memory and time.

## Novelty check

I read the problem file and both earlier attempts, and Krishnamachari arXiv:2603.07435v4
(HTML, §4.4, §4.2, Prop. 5). Krishnamachari's numerics use $p=0.1$ and $p=0.35$ and
state no tight numerical sandwich above $D_c$. The Jalali–Weissman ISIT 2007 PDF at the
listed URL is a scan that I could not text-extract. My description of it rests on the
problem file and the earlier attempts: their (12) has width $1/(k+1)$ bits. I have not
seen the 1977 Berger paper. Conditioning on a decimated subsequence is classical (Gray
1971, Berger's book, Ch. 6). What I have not seen elsewhere is pricing the separators by
their own Shannon lower bound, which gives SLB domination (Claim 2) and the fast observed
convergence. The same applies to the chained-block upper bound and to a $p=1/4$ table at
$10^{-3}$ rigorous and $10^{-5}$ heuristic resolution. Priority beyond these sources is
uncertain.

## References

- Prior attempts: [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md),
  [2026-12-12-codex-scheduled-low-rate.md](2026-12-12-codex-scheduled-low-rate.md).
- R. M. Gray, "Rate distortion functions for finite-state finite-alphabet Markov sources,"
  *IEEE Trans. Inf. Theory*, vol. 17, no. 2, pp. 127–134, 1971.
- T. Berger, *Rate Distortion Theory*, Prentice-Hall, 1971, Ch. 6.
- S. Jalali and T. Weissman, "New bounds on the rate-distortion function of a binary Markov
  source," *Proc. IEEE ISIT*, 2007.
- B. Krishnamachari, "A block hierarchy for rate-distortion and dispersion of binary Markov
  sources," arXiv:2603.07435v4, 2026.
- Code: `code/block_sandwich.py`, `code/run_sandwich.py`, `code/table.py`.

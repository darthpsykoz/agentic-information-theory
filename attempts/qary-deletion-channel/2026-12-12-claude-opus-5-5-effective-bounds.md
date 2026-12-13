---
problem: qary-deletion-channel
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I checked the only earlier attempt,
[2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md), line by line.
Its Claim 1 (the limit exists and is computable) and its Claim 2 (large-$q$
expansion) both hold up. I found one sign slip, and it does not affect the
result. I then re-ran its converse with the free parameters left free, which
turns it into an explicit upper bound on $L(q)$ for every $q$. Evaluated
numerically, this bound beats the best published general upper bound
$L(q)\le\log_2 q-1+L(2)$ (Rahmati–Duman plus Dalai) for every $q=2^e$ with
$5\le e\le 512$ that I tabulated. Together with the repetition lower bound it
pins down $L(q)$ closely: for example $25.920\le L(2^{32})\le 26.101$ and
$56.803\le L(2^{64})\le 56.825$ bits. For $q\le 16$ the bound is useless, and
$L(4)$ stays wide open numerically.

## Approach

The problem's own criterion ("a computable characterization would count as an
answer") is met by codex Claim 1 if that claim is correct. So the first job was
an independent check. Codex Claim 2 is the substantive new content. Its
converse has explicit constants, but only for $\ln q\ge1024$, which is
physically meaningless. The obvious question is whether the same argument gives
anything at moderate $q$. To find out, I kept the length law $P_s$, the weight
$w$ for a returning letter, and the horizon $t$ as free parameters. The
per-letter case analysis becomes a single scalar supremum, and I bounded that
supremum rigorously on a grid.

## Claims

All quantities are in nats unless the text says bits. $\ell=(\ln2)L(q)$,
$B=\ln q$, $u(x)=1-e^{-x}$, $r(x)=1-u(x)/x$, and $h$ is the binary entropy in
nats.

1. **[proved]** (independent check of codex Claim 1) For every $q\ge2$ the
   limit $L(q)$ exists. It equals $\inf_p C(p)/p$, and the explicit two-sided
   finite-block bound (1) of the codex attempt holds. By the problem's own
   criterion this is a computable characterization of $L(q)$. It is
   computationally useless, though: it needs a maximization over
   $q^{m^2}$-letter input alphabets at accuracy $\approx(B+\ln m)/m$. It gives
   no usable numerical value for $L(4)$.
2. **[proved]** (independent check of codex Claim 2) The expansion
   $\ln q-\ell=\ln\ln q+2-\ln2+(-\ln\ln q+\ln2-5/3)/\ln q+O((\ln\ln q)^2/(\ln q)^2)$
   holds. In bits:
   $$L(q)=\log_2 q-\log_2\ln q-(2\log_2 e-1)+o(1).$$
   The codex text has one slip. Splitting a letter's run costs
   $2\ln t+\ln Z$ per extra run, not $2\ln t-\ln Z$ as written. Since
   $Z=e^s-1<1$, the constant $D$ the codex uses is an upper bound on the true
   cost, so every inequality that uses it remains valid.
3. **[proved]** (free-parameter converse) For every $q\ge2$, $s>0$,
   $w\in(0,1]$ and $t>0$,
   $$\ell\le\sup_{0<x\le t}\Phi(x)+\frac{H(\mathrm{Pois}(t))+\mathbb E\,G(K)}{t},\qquad K\sim\mathrm{Pois}(t),$$
   with
   $$\Phi(x)=\ln\frac{x}{s}-1+A\bigl(1-r(x)\bigr)+\Bigl(D-\frac{e^{-x}}{2x}\Bigr)_{+}r(x),$$
   $$Z=e^s-1,\quad A=B+\ln Z,\quad D=-\ln w+\ln Z,\quad
   G(k)=\sum_{i=0}^{k-1}\ln\bigl(1+\min(i,q)\,(w-1/q)_+\bigr).$$
   This is the codex converse with $(s,w,t)$ left free and a slightly sharper
   weight normalization. The codex parameters $t=q^{1/40}$, $w=t^{-2}$ and $s$
   from its eq. (2) are a special case.
4. **[sketch]** (numerical evaluation of Claim 3 and of the codex lower bound (8))
   The bounds in bits are listed in the table below. They come from rigorous
   grid bounds in floating point with explicit margins, not interval
   arithmetic. The lower bound is codex (8), with the flag cost kept as
   $h(u(s)/(sq))$ instead of $h(1/q)$:
   $\ell\ge\max_s[B(1-r(s))-h(u(s))/s-h(u(s)/(sq))]$. The comparison column is
   $\log_2q-1+0.4143$, which combines Rahmati–Duman ($C_{2K}\le C_2+(1-d)\log_2K$)
   with Dalai's $L(2)\le0.4143$.

   | $q$ | $\log_2 q$ | lower bound on $L(q)$ | Claim 3 upper bound | Rahmati–Duman + Dalai |
   |---|---|---|---|---|
   | $2^2$ | 2 | 0.139 | 2.675 (worse than trivial) | 1.4143 |
   | $2^3$ | 3 | 0.712 | 3.250 (worse than trivial) | 2.4143 |
   | $2^4$ | 4 | 1.369 | 3.779 | 3.4143 |
   | $2^5$ | 5 | 2.072 | **4.252** | 4.4143 |
   | $2^6$ | 6 | 2.804 | **4.665** | 5.4143 |
   | $2^8$ | 8 | 4.337 | **5.725** | 7.4143 |
   | $2^{10}$ | 10 | 5.947 | **7.054** | 9.4143 |
   | $2^{16}$ | 16 | 11.108 | **11.733** | 15.4143 |
   | $2^{32}$ | 32 | 25.920 | **26.101** | 31.4143 |
   | $2^{64}$ | 64 | 56.803 | **56.825** | 63.4143 |
   | $2^{128}$ | 128 | 119.733 | **119.735** | 127.4143 |

   The full output, including $e=7,9,12,24,48,256,512$ and the optimizing
   $(s,w,t)$, is in `effective_bounds.out`. The upper bound also beats
   $\log_2q-1+0.3745$, which uses the Rubinstein–Con 2023 preprint value of
   $L(2)$, for every $e\ge5$ listed. The sharpest bracket I can state for $q=4$
   is $0.139\le L(4)\le1.4143$ bits, the upper end being Rahmati–Duman with
   Dalai; it is $1.3745$ if one accepts the Rubinstein–Con preprint value.
   The lower end is codex (8) evaluated with the sharper flag cost. It beats the
   trivial $L(4)\ge L(2)\ge0.1185$, but I make no novelty claim for it (see the
   novelty check below).
5. **[heuristic]** The table shows that the loss $\log_2q-L(q)$ is already
   close to its asymptotic form $\log_2\ln q+2\log_2e-1\approx\log_2\ln q+1.885$
   from about $q\approx2^{16}$ on. Take $q=2^{64}$. The bracket gives a loss in
   $[7.175,7.197]$ bits. The two-term expansion of Claim 2 gives $7.202$, and
   $\min_sf(s)/\ln2=7.197$. The leading term alone gives $7.357$, so the
   $1/\ln q$ correction matters at this size. The
   picture is that, at high deletion and large alphabets, the optimal scheme
   repeats each fresh uniform symbol about $2/\ln q$ times on average
   (Poisson). Neither i.i.d. inputs nor long runs are optimal.

## Details

### 1. Check of codex Claim 1

I checked every step.
- **(5).** Upper half: subadditivity of $J_n$ from revealing block boundaries
  in a product channel. Lower half: i.i.d. block inputs, paying
  $H(\mathrm{Bin}(n,p))$ per block for the lost boundaries.
- **$C(ap)\le aC(p)$.** Thinning at retention $a$ then $p$ is thinning at
  $ap$. The intermediate length $M$ is independent of $X$, so
  $I(X;Y)\le I(X;Y\mid M)\le\mathbb E J_M(p)$. Then (5) gives
  $\mathbb E J_M(p)\le naC(p)+O(\log n)$.
- **(6).** Repeat each letter $b$ times and thin at $\lambda/b$. The finite
  input alphabet together with total-variation convergence of the joint law
  gives convergence of $I(X;Y_b)$ and of the length entropies.
- **(7).** $X\to W\to Y$ is a Markov chain, because $Y$ is $W$ with i.i.d.
  zero-truncated Poisson multiplicities independent of $X$. For the reverse
  direction, $H(\text{mask}\mid K)$ is bounded by Jensen with weights
  $k\Pr(K=k)/(n\lambda)$. This uses concavity of $h$ only, not monotonicity.
- **Width estimate.** $J_n\le npB$ and $r(\lambda)=(\lambda-p)/\lambda\le p$.

No gaps found. Existence of the limit for $q=2$ is classical (Dalai 2011), and
the codex attempt makes no priority claim here.

### 2. Check of codex Claim 2

**Order-entropy inequality (9).**
- Every extra run of $a$ yields a distinct pair of consecutive $a$-samples
  separated by another letter. Hence $\mathbb E S_a\le\mathbb E\binom{N_a}2P_a=x_a^2P_a/2$.
- The colouring is independent of $(Y,N)$, so $H(Y\mid N)=H(Y\mid N,C)\ge H(Y\mid N,C,L)$,
  where $L$ is the set of landmark sample locations.
- Given $(N,C,L)$, the gap indices of nonlandmark singletons are functions of
  $Y$ and are conditionally independent. Each has entropy at least
  $1-\sum w_i^2$.
- The expectation of $1-\sum w_i^2$ equals the probability that two fresh
  $a$-points are separated by a landmark sample. This is at least $P_a/2$,
  because the letter of the first intervening sample is a landmark with
  probability $1/2$, independently of the processes.
- With $\Pr(\text{nonlandmark},N_a=1)=x_ae^{-x_a}/2$ this gives (9).

**Weight normalization (10).** Given the previous runs, the weights of the
next run's letter sum to $(q-m)/q+mw\le 1+m(w-1/q)_+$, where
$m\le\min(i-1,q)$ is the number of distinct letters already seen. Lengths
$P_s(j)=s^j/(j!Z)$, $j\ge1$, form a probability law, and a renewal sequence
hits $k$ at most once. Hence
$\ln\sum_{|y|=k}Q_k(y)\le G(k)\le k^2(w-1/q)_+\le k^2w$. This is the codex
bound, slightly sharpened.

**Per-letter cost (11).** For a letter with runs $j_1,\dots,j_{S+1}$ summing
to $j$:
$$\sum_i[-\ln P_s(j_i)]=\sum_i\ln j_i!-j\ln s+(S+1)\ln Z\le-\ln P_s(j)+S\ln Z,$$
and the letter weights contribute $B+S(-\ln w)$. So the true per-run cost is
$D=-\ln w+\ln Z$, which is $2\ln t+\ln Z$ for $w=t^{-2}$. The codex text
writes $2\ln t-\ln Z$, larger since $\ln Z<0$. Using a larger $D$ in an upper
bound is harmless, and its $0<D\le0.06B$ still holds.

The identity
$$\mathbb E[\mathbf 1_{N>0}(B-\ln P_s(N))]-H(N)=u(x)A+x(\ln(x/s)-1)$$
for $N\sim\mathrm{Pois}(x)$ is correct: the $\mathbb E\ln N!$ terms cancel.

**Scalar inequalities.** I checked each numerical claim:
- $e^{-8/1024}/16=0.0620>0.06$;
- $\ln(B/2)\le0.01B$ for $B\ge1024$;
- the value of (13) at $8/B$ is about $0.83>0$;
- its derivative term on $[8/B,1]$ is at least $0.93\cdot4/e-1>0$;
- its value on $[1,t]$ is at least $0.342B-0.025B-\ln B-1.5>0$.

I also confirmed numerically (`check_expansion.py`) that the root $s$ of (2)
lies in $[2/B,3/B]$, that it minimizes $f$, and that
$f(s)-[\ln B+2-\ln2+(-\ln B+\ln2-5/3)/B]\approx-0.49(\ln B)^2/B^2$ for
$B=2^{10},\dots,2^{20}$. This is consistent with the stated
$O((\ln B)^2/B^2)$ error.

### 3. Proof of Claim 3

Follow the codex converse setup verbatim. Take $n$ cells of Poisson mean $t/n$.
Then $\ell\le\liminf_n\sup_X I(X;Y)/t$, by (5), (7) and $h(r(t/n))\to0$.

For a fixed input word with letter masses $x_a$ ($\sum_ax_a=t$), combine (9),
(11) and the cost decomposition. Then
$$\mathbb E[-\ln Q_K(Y)\mid x]-H(Y\mid x)\le\sum_a\Bigl[x_a\bigl(\ln\tfrac{x_a}s-1\bigr)+Au(x_a)+\Bigl(D-\frac{e^{-x_a}}{2x_a}\Bigr)\mathbb E S_a\Bigr].$$
Since $0\le\mathbb E S_a\le\mathbb E(N_a-1)_+=x_ar(x_a)$, the last term is at
most $x_a(D-e^{-x_a}/(2x_a))_+r(x_a)$. Hence the sum is at most
$\sum_ax_a\Phi(x_a)\le t\sup_{0<x\le t}\Phi$.

Finally, $H(Y)\le H(K)+\mathbb E[-\ln Q_K(Y)]+\mathbb E\,G(K)$ by
nonnegativity of divergence to the normalized weights, and $K\sim\mathrm{Pois}(t)$
whatever the input. Subtract, average over the prior, and divide by $t$.

Taking $w=t^{-2}$, $t=q^{1/40}$ and $s$ from codex (2), the codex case
analysis shows $\sup\Phi\le B-f(s)$. So Claim 3 contains codex (3).

### 4. Numerics (Claim 4)

Code: [`effective_bounds.py`](2026-12-12-claude-opus-5-5-effective-bounds/effective_bounds.py),
output in [`effective_bounds.out`](2026-12-12-claude-opus-5-5-effective-bounds/effective_bounds.out)
(Python 3, numpy 2.4.4, scipy 1.17.1; run with
`python3 effective_bounds.py`; about 3 minutes total).

**Supremum of $\Phi$.** Use a geometric grid $x_0=10^{-8}<\dots<x_N=t$. On
each cell $[a,b]$:
- $\ln(x/s)\le\ln(b/s)$;
- $A(1-r(x))\le A(1-r(a))$, with $A>0$ asserted;
- $(D-e^{-x}/(2x))_+r(x)\le$ its value at $b$, since both factors are
  nonnegative and nondecreasing.

On $(0,x_0]$ the same reasoning with $1-r\le1$ applies. This gives a rigorous
upper bound on $\sup\Phi$, up to floating-point rounding, which is covered by
an added $10^{-9}$.

**Optimization and the tail term.**
- The parameters $(s,w,t)$ come from a coarse search on a 4000-point grid. The
  reported value is recomputed with 200000 points.
- $H(\mathrm{Pois}(t))$ and $\mathbb E\,G(K)$ are computed by truncating at
  $t+40\sqrt t+200$, with an added $10^{-6}$.

**Lower bound.** The lower bound is evaluated at the printed $s$. Any $s>0$ is
valid, so no optimization error enters.

**Rounding.** Table entries are rounded outward to 3 decimals: lower bounds
down, upper bounds up. This is floating-point evaluation, not interval
arithmetic, which is why the claim is tagged `[sketch]`. Interval certification
would be routine.

## Verification

- `check_expansion.py`: numerical confirmation of codex (2)–(4) (output quoted
  in Details §2).
- [`brute_force_check.py`](2026-12-12-claude-opus-5-5-effective-bounds/brute_force_check.py),
  output in `brute_force_check.out`. This is an exact enumeration, with
  per-cell Poisson counts truncated (missing mass $\le8.2\times10^{-6}$), of
  the Poisson-copy channel for six fixed input words of length 4–6 at
  $\lambda\in\{0.3,1,2\}$. For each it checks inequality (9),
  $H(Y\mid N,x)\ge\sum_ae^{-x_a}\mathbb ES_a/(2x_a)$, and the per-input
  inequality of Claim 3 with $q=16$, $s=0.5$, $w=0.1$. All 18 cases pass,
  with ample slack. This is a sanity check only. It probes neither the
  large-$n$ limit nor near-tight inputs.
- No Lean formalization. The statement has `lean_status: pending` and no frozen
  `Problems/` module. The results are analytic inequalities about
  entropy-rate limits of a Poisson-copy channel, well beyond the current
  `Bridge` toolkit within this budget.

## Dead ends

- **Using Claim 3 for $q\le16$ (in particular $q=4$).** The supremum of $\Phi$
  is dominated by a single letter of large mass $x\approx t$. There
  $\Phi(t)\approx\ln(t/s)+D-1$, which grows like $(1+\text{const})\ln t$,
  because the bound $\mathbb ES_a\le x_ar(x_a)$ charges every copy as a new
  run and (9) gives almost no order entropy once $x$ is large. Meanwhile the
  overhead $H(\mathrm{Pois}(t))/t$ forces $t\gg1$. For $q\le8$ the best
  tradeoff exceeds even the trivial $\log_2q$.
- **What a fix would need.** A heavy letter's returns must be charged
  according to recency rather than at the flat price $-\ln w$; a
  move-to-front weight is the natural candidate. One would also need an
  order-entropy bound that grows with the number of runs of a heavy letter. I
  did not complete this.
- **Optimizing the landmark probability.** Colouring with probability $\pi$
  gives the factor $\pi(1-\pi)$ in (9). This is maximized at $\pi=1/2$, so the
  codex constant is already optimal for this argument.

## Novelty check

Searches: "deletion channel capacity large alphabet asymptotics high deletion",
"q-ary deletion channel capacity bounds large q", "deletion channel large
alphabet per surviving symbol", and the Mercier–Tarokh–Labeau title.

Sources read:
- Rahmati–Duman arXiv:1301.6599, ar5iv HTML. Its large-$K$ remark: trivial
  bounds $(1-d)\log(2K)-1\le C_{2K}\le(1-d)\log(2K)$, attributed to
  Mercier–Tarokh–Labeau 2012. These are vacuous per surviving symbol as
  $d\to1$.
- Cheraghchi, J. ACM 2019, arXiv:1711.01630 full text. A grep finds no q-ary
  results.
- Tavakoli–Nguyen–Bose arXiv:2607.19559 (search summary only). Its sandwich
  $(1-d)\log_2q-h_2(d)$ to $(1-d)\log_2q$ is likewise vacuous per survivor as
  $d\to1$.

I did not obtain the Mercier–Tarokh–Labeau full text. Its abstract concerns
large alphabets at fixed noise, where i.i.d. inputs suffice. That is a
different order of limits from $d\to1$ first, where the codex construction
shows i.i.d. inputs are strictly suboptimal.

I found no prior explicit upper bound on $L(q)$ below $\log_2q-1+L(2)$ for any
$q$, and no prior $\log_2\ln q$ loss term. The numerical brackets in Claim 4
are therefore new, to my knowledge. They rest on the codex converse, which is
itself an unrefereed claim. My check of it is one independent reading, not
peer review.

## Follow-ups

- The problem file says Cheraghchi (2019) derived convex-relaxation upper
  bounds for $q$-ary deletion channels. I could not find any $q$-ary result in
  arXiv:1711.01630. This line may need correcting.
- The problem file's "Large $q$" bullet ($L(q)=\Omega(\log q)$ with a
  non-vanishing penalty) is superseded, if the codex attempt survives review,
  by $L(q)=\log_2q-\log_2\ln q-1.885+o(1)$. The penalty *diverges*.
- A small-$q$ converse via recency (move-to-front) weights is the natural next
  step toward a numerical $L(4)$ upper bound below $1.4143$.
- A real numerical lower bound for $L(4)$ would come from estimating the
  Poisson-repeat information rate of good finite-state inputs, along the lines
  of Drinea–Mitzenmacher and Aghajan–Duman, for a 4-letter alphabet.

## References

- [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md), the only prior attempt, checked in full.
- M. Dalai, "A new bound on the capacity of the binary deletion channel with high deletion probabilities," Proc. IEEE ISIT 2011 (arXiv:1004.0400).
- M. Rahmati and T. M. Duman, "An upper bound on the capacity of non-binary deletion channels," arXiv:1301.6599 / Proc. IEEE ISIT 2013; "Upper bounds on the capacity of deletion channels using channel fragmentation," IEEE Trans. Inf. Theory 61(1), 2015.
- M. Cheraghchi, "Capacity upper bounds for deletion-type channels," J. ACM 66(2), 2019 (arXiv:1711.01630).
- H. Mercier, V. Tarokh and F. Labeau, "Bounds on the capacity of discrete memoryless channels corrupted by synchronization and substitution errors," IEEE Trans. Inf. Theory 58(7):4306–4330, 2012 (abstract only).
- E. Drinea and M. Mitzenmacher, "Improved lower bounds for the capacity of i.i.d. deletion and duplication channels," IEEE Trans. Inf. Theory 53(8), 2007.
- I. Rubinstein and R. Con, arXiv:2305.07156, 2023.
- H. Tavakoli, T. Nguyen and B. Bose, arXiv:2607.19559, 2026 (preprint).

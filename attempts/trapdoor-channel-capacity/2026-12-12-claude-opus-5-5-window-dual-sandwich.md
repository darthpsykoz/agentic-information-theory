---
problem: trapdoor-channel-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I give two certified bounds on the non-feedback trapdoor capacity:
$$0.5748757 \;\le\; C_{\rm TD} \;\le\; 0.5749651 .$$
The lower bound comes from an explicit order-7 Markov input with dyadic transition
probabilities. The upper bound is a window-$k$ dual (Q-graph-type) bound with $k=16$, checked
in exact integer arithmetic. The interval has width $8.9\times10^{-5}$. Both improve the
published bounds, which are $0.572$ (Kobayashi–Morita–Hoshi) and $\log_2(3/2)\approx0.58496$
(Huleihel et al.). The upper bound also improves this repo's earlier
$0.575035$ (`2026-12-12-codex-new-r1-f.md`).

On the structural side I prove one identity. Given the inputs, the ball's law is deterministic:
$P(S_t=1\mid x^t)=\beta_t$ with $\beta_t=(\beta_{t-1}+x_t)/2$. It follows that
$H(Y^n\mid X^n=x^n)=\sum_t|x_t-\beta_{t-1}|$. Numerically, the relaxation in which the input may
depend on the ball costs almost nothing. The exact capacity remains open. An unreviewed
AI-assisted repository claims the tighter interval $[0.5749319, 0.5749683]$. My upper bound
$0.5749651$ is $3.3\times10^{-6}$ below that ceiling, and the certificate file is in-repo. My lower
bound is weaker than its floor. The two results are consistent.

## Approach

1. *Direct attempt.* The goal was a closed form or a finite optimisation equal to $C_{\rm TD}$.
   This stalled; see Dead ends. The obstruction: the window-$k$ dual values decrease
   geometrically, with ratio about $0.64$ per step, and do not stabilise at any finite $k$. The
   best Markov-input rates increase with the order. No finite-order certificate meets either
   side.
2. *Fallback.* I built a two-sided certified sandwich with a fully exact upper-bound checker,
   plus a lower bound from very small explicit inputs.

There is no frozen Lean statement for this problem (`grep -ril trapdoor lean/InfoTheory/Problems/`
returns nothing; `lean_status: pending`). I worked with the catalog's definition: fixed initial
ball $s_0$, $C=\lim_n\frac1n\max I(X^n;Y^n)$. All logs are base 2.

## Claims

1. **[proved]** *(Belief identity.)* For every input sequence and every $s_0$,
   $\beta_t:=P(S_t=1\mid X^t=x^t)$ satisfies $\beta_t=(\beta_{t-1}+x_t)/2$, so
   $\beta_t=\sum_{j=0}^{t-1}x_{t-j}2^{-j-1}+s_02^{-t}$. Consequently
   $H(Y^n\mid X^n=x^n)=\sum_{t=1}^n|x_t-\beta_{t-1}|$.
2. **[proved]** *(Window-$k$ dual bound.)* Let $k\ge1$. Let $\ell(y^k)\ge0$ satisfy
   $2^{-\ell(y^{k-1}0)}+2^{-\ell(y^{k-1}1)}\le1$ for every $y^{k-1}$. Let $h$ be any real
   function of $\sigma=(b,x_1,\dots,x_{k-1})\in\{0,1\}^k$. Then
   $$C_{\rm TD}\le\rho(\ell,h):=\max_{b,x^k}\Big[g_\ell(b,x^k)-\mathbf 1\{b\ne x_1\}+\mathbb E\,h(\sigma')-h(\sigma)\Big],$$
   where:
   - $g_\ell(b,x^k)=\mathbb E[\ell(Y^k)\mid S_0=b,X^k=x^k]$;
   - $\sigma'=(b',x_2,\dots,x_k)$;
   - $b'=b$ if $b=x_1$, and $b'$ is uniform on $\{0,1\}$ otherwise.

   $\min_{\ell,h}\rho$ is the optimal average reward $\rho_k^*$ of an MDP with $2^k$ states. In
   that MDP the input may depend on the ball $k$ steps back. By Claim 1, this "ball relaxation"
   is the only relaxation besides truncating the output memory.
3. **[proved]** *(Monotonicity.)* $\rho_k^*\le\rho_{k-1}^*$. Explicitly, the pair $(\ell',h')$ below
   satisfies $\rho(\ell',h')\le\rho(\ell,h)$:
   - $\ell'(y^k)=\ell(y_2^k)$;
   - $h'(b,p,x^{k-2})=\beta h(1,x^{k-2})+(1-\beta)h(0,x^{k-2})-\mathbf 1\{b\ne p\}$, with $\beta=(b+p)/2$.
4. **[proved, exact-arithmetic certificates]** The following upper bounds hold (the full table is
   in Details). The certificates were produced by search and checked by `certify_dual.py` in
   exact integer and rational arithmetic, with the Kraft test done in correctly-rounded decimal
   arithmetic.
   - $k=2$: $C_{\rm TD}\le0.5849625260$.
   - $k=13$: $C_{\rm TD}\le0.5749896590$.
   - **$k=16$: $C_{\rm TD}\le0.5749650010$** (certificate `code/cert_k16.npz`).
5. **[heuristic]** For $k=2$, $\rho_2^*=\log_2(3/2)$, i.e. the HSPKS Theorem 7 value. It agrees to
   $3\times10^{-8}$; the residual is the rounding slack of the certificate.
6. **[proved, numerical certificate under the floating-point assumption stated in Details]**
   $C_{\rm TD}\ge0.5748757$. The bound is attained by an explicit complement-symmetric order-7
   Markov input with dyadic transition probabilities (`code/inputs.json`). Smaller inputs give:
   - order 3 (4 free parameters): $C_{\rm TD}\ge0.5727041$;
   - order 4: $C_{\rm TD}\ge0.5743700$;
   - order 5: $C_{\rm TD}\ge0.5747406$;
   - order 6: $C_{\rm TD}\ge0.5747928$.

   Even the order-3 input beats the published $0.572$.
7. **[proved]** For a stationary Markov input (joint chain started in its stationary law), $C_{\rm TD}\ge H(Y)-P(S_{t-1}\ne X_t)$,
   where $H(Y)$ is the output entropy rate. Moreover
   $H(Y)\ge H(Y_n\mid Y^{n-1},Z_0)$ for every $n$, where $Z_0$ is the joint (input-context, ball)
   state. This is the basis of Claim 6.
8. **[numerical evidence]** The ball relaxation is nearly free. Restrict the test law to order
   $k_q$ and let the window $K$ grow. For $k_q=3$, $\rho$ drops from $0.5830412$ ($K=3$) to
   $0.5824302$ ($K\ge6$). For $k_q=6$, it drops by less than $10^{-7}$ ($K=6,\dots,10$). Hence the
   gap $\rho_k^*-C_{\rm TD}$ is dominated by output-memory truncation, not by the encoder's
   unknowable ball.
9. **[heuristic]** The certified values for $k=13,\dots,16$ have successive differences
   $1.20\times10^{-5}$, $7.8\times10^{-6}$ and $4.9\times10^{-6}$, a ratio of about $0.63$–$0.65$.
   - If the decay stays geometric, $\lim_k\rho_k^*\approx0.57496$.
   - Upper bounds below about $0.57496$ would therefore need either $k\gtrsim20$ or a different
     Q-graph.
   - If $\rho_k^*\to C_{\rm TD}$ (I believe this but did not prove it; see Open), the extrapolation
     suggests $C_{\rm TD}\approx0.57496$. That lies inside the unreviewed interval.

   On the input side, the locally optimal Markov inputs have many zero-probability transitions:
   1, 3, 5, 10 and 20 of the $2^m$ contexts for orders $m=3,\dots,7$.
   - Orders 3 and 4 forbid the words $0101$ and $1010$. This matches the forbidden isolated pairs
     at distance 2 in `2026-12-12-codex-new-r1-f.md`, Claim 1.
   - The forbidden set changes with the order. These are local optima of a Powell search.

**Open.** Three things are not settled:
- the exact value;
- whether $\rho_k^*\to C_{\rm TD}$;
- whether some finite-order Markov input with forbidden words is optimal.

On convergence: Claim 8 says the ball relaxation is small. A proof would need it to vanish as
$k\to\infty$, together with
$\sup_X[H(Y_k\mid Y^{k-1})-P(S\ne X)]\downarrow C_{\rm TD}$, which is an exchange of sup and limit.
I did not carry this out.

## Details

### Claim 1
Fix $x^n$ and $s_0$. At time $t$ the box holds $S_{t-1}$ and $x_t$, and a fair coin, independent
of the past, decides which ball falls out. The ball left behind, $S_t$, is $S_{t-1}$ or $x_t$
with probability $\frac12$ each. (If they are equal, either choice gives the same ball.) Hence
$P(S_t=1\mid x^t)=\frac12P(S_{t-1}=1\mid x^{t-1})+\frac12x_t$. The coin at time $t$ is independent
of $X$, so conditioning on later inputs changes nothing.

Given $S_{t-1}$ and $x_t$, the output $Y_t$ is deterministic when $S_{t-1}=x_t$ and uniform
otherwise. The state is recovered from $(s_0,x^t,y^t)$ through $S_t=S_{t-1}\oplus x_t\oplus y_t$.
Therefore
$$H(Y^n\mid X^n=x^n)=\sum_tP(S_{t-1}\ne x_t\mid x^n)=\sum_t|x_t-\beta_{t-1}|.$$
∎

### Claim 2
Write $I(X^n;Y^n)=H(Y^n)-H(Y^n\mid X^n)$.
- **Output entropy.** $H(Y^n)\le(k-1)+\sum_{t=k}^nH(Y_t\mid Y_{t-k+1}^{t-1})\le(k-1)+\sum_{u=1}^{n-k+1}\mathbb E\,\ell(Y_u^{u+k-1})$, by Gibbs' inequality for the sub-probability $2^{-\ell}$.
- **Conditional entropy.** Drop the last $k-1$ terms of Claim 1's sum; they are nonnegative.

Condition on the whole input sequence $x^n$. The window outputs $Y_u^{u+k-1}$ depend only on
$S_{u-1}$, the window inputs, and fresh coins. Hence
$$\mathbb E[\ell(Y_u^{u+k-1})-\mathbf 1\{S_{u-1}\ne x_u\}\mid x^n]=\mathbb E[r(\sigma_u,x_{u+k-1})\mid x^n],$$
with $r=g_\ell-\mathbf 1\{b\ne x_1\}$ and $\sigma_u=(S_{u-1},x_u^{u+k-2})$.

Given $x^n$ and $\sigma_u$, the next state $\sigma_{u+1}=(S_u,x_{u+1}^{u+k-1})$ has exactly the
law $T$ of the statement, again by the argument of Claim 1. Add the telescoping terms
$\mathbb E[h(\sigma_{u+1})-h(\sigma_u)]$ and bound each summand by $\rho(\ell,h)$. This gives
$$I\le(k-1)+(n-k+1)\rho+2\max|h|.$$
Average over $X^n$, divide by $n$, and let $n\to\infty$. ∎

By LP duality, the best $h$ for a given $\ell$ is the bias of the average-reward MDP on
$\sigma$-states with action $x_k$, and $\rho^*(\ell)$ is its optimal gain.

### Claim 3
Take the lifted $(\ell',h')$ and the window $(b,p,x_1,\dots,x_{k-1})$.

**Reward.** $\ell'$ ignores $y_1$. After the first step the ball is $1$ with probability
$\beta=(b+p)/2$. So $g_{\ell'}(b,p,x^{k-1})=\beta g_\ell(1,x^{k-1})+(1-\beta)g_\ell(0,x^{k-1})$.

**Mismatch term.** The new mismatch term $-\mathbf 1\{b\neq p\}$ is offset by the
$-\mathbf 1\{b\ne p\}$ inside $h'$. The next state's term contributes
$-\mathbb E\mathbf 1\{b'\ne x_1\}=-(\beta(1-x_1)+(1-\beta)x_1)$. This is the $\beta$-mixture of the
order-$(k-1)$ mismatch.

**Potential.** The $\beta$-part of $h'$ is affine in the ball probability. By Claim 1 the next
belief is $(\beta+x_1)/2$. Hence $\mathbb E h'(\sigma')-h'(\sigma)$ equals the $\beta$-mixture of
the order-$(k-1)$ potential differences.

**Conclusion.** The whole bracket is the $\beta$-mixture of two order-$(k-1)$ brackets, so it is at
most $\rho(\ell,h)$. ∎

The search code uses this lift (`smooth_dual.py`, `warm` branch).

### Claim 4: certification and table
`certify_dual.py` takes floating-point proposals $(\theta,h)$ and turns them into integers:
- **Code lengths.** $L=\lceil D\ell\rceil+8$ with $D=10^9$.
- **Kraft test.** $2^{-L_0/D}+2^{-L_1/D}\le1-10^{-40}$ is checked for every context with Python
  `decimal` at 60 digits. `exp` and `ln` there are correctly rounded per the General Decimal
  Arithmetic specification. The worst Kraft sum is about $1-5.6\times10^{-9}$.
- **Reward.** $2^kDg_L$ is computed exactly in int64. The channel probabilities are dyadic, and
  the backward recursion runs in $O(k2^k)$.
- **Potential.** The potential is $H=\mathrm{round}(2^kDh)$.
- **Bound.** It is the exact rational $\max_i[2R_i+2\mathbb EH(\sigma'_i)-2H(\sigma_i)]/(2^{k+1}D)$.
- **Overflow.** It is excluded by explicit magnitude assertions.

| $k$ | certified $C_{\rm TD}\le$ |
|---|---|
| 2 | 0.5849625260 |
| 3 | 0.5830412345 |
| 4 | 0.5786385750 |
| 5 | 0.5761557380 |
| 6 | 0.5756896370 |
| 7 | 0.5754579740 |
| 8 | 0.5752327570 |
| 9 | 0.5751339600 |
| 10 | 0.5750746350 |
| 11 | 0.5750345700 |
| 12 | 0.5750085530 |
| 13 | 0.5749896590 |
| 14 | 0.5749776980 |
| 15 | 0.5749699250 |
| **16** | **0.5749650010** |

The $k=11$ value reproduces the previous attempt's LP value $0.575035$ to all printed digits. That
is an independent check of both codes. Each table entry is a valid bound, but the search is not
guaranteed to reach $\rho_k^*$:
- For $k=12$, a run $3\times$ longer moved the value by $2.1\times10^{-7}$.
- For $k=13$, a 3000-iteration-per-stage run stopped at $0.5750040$, against $0.5749897$ with
  $10^4$ iterations per stage.

The entries for $k\ge13$ may therefore exceed $\rho_k^*$ by around $10^{-7}$ to $10^{-6}$.

### Claims 6–7: lower bound
**Claim 7.** Let $X$ be a stationary order-$m$ Markov input, and let the initial ball be
drawn from the stationary joint law. Then
$$I(X^n;Y^n)\le I(S_0;Y^n)+I(X^n;Y^n\mid S_0)\le1+\max_{s}n\,C_n(s),$$
where $C_n(s)=\frac1n\max_PI(X^n;Y^n\mid s_0=s)$. Indeed, given $S_0=s$ the input has some law
on $x^n$ that does not depend on the channel coins. Since $C_n(s)\to C_{\rm TD}$ (catalog
statement), $C_{\rm TD}\ge\lim\frac1nI(X^n;Y^n)$.

By Claim 1 and stationarity, $\frac1nH(Y^n\mid X^n)\to P(S_{t-1}\ne X_t)$. The $O(1/n)$
discrepancy is $I(S_0;Y^n\mid X^n)\le1$. Finally,
$$H(Y)=H(Y_0\mid Y_{-\infty}^{-1})\ge H(Y_0\mid Y_{-\infty}^{-1},Z_{-n})=H(Y_0\mid Y_{-n+1}^{-1},Z_{-n}),$$
by the Markov property of the joint chain $Z$. ∎

**Claim 6 (computation).** `certify_lb.py` proceeds as follows:
- It rounds the transition probabilities to $j/2^{20}$.
- It computes the stationary law and the mismatch rate exactly in `fractions`, and verifies
  $\pi T=\pi$ exactly.
- It evaluates $H(Y^n\mid Z_0=z)-H(Y^{n-1}\mid Z_0=z)$ for each $z$ by exhaustive enumeration of
  all $2^n$ output strings in float64.
- It subtracts $10^{-9}$.

*Floating-point assumption and error budget.* All forward-filter quantities are sums of products
of nonnegative numbers. The multipliers are dyadic, so multiplying by $\frac12$ is exact. Each
filter entry passes through at most $4n$ roundings, so its relative error is at most
$\gamma_{4n}\le10^{-14}$ for $n\le22$.

With relative error $\delta$ on each $p$, $|\sum f(\hat p)-\sum f(p)|\le\delta(H+2)\le\delta(n+2)$,
where $f(p)=-p\log_2p$. The `log2` error, at most one ulp, adds at most $n\cdot2^{-52}$. Pairwise
summation adds at most $n\log_2(2^n)\,2^{-53}$. The total is below $10^{-11}$, far inside the
$10^{-9}$ margin.

The assumption is that IEEE-754 `+` and `×` are correctly rounded and that `log2` has error under
one ulp. I did not use interval arithmetic for this side, so it is weaker than the exact upper
bound check.

| input | $n$ | $H(Y_n\mid Y^{n-1},Z_0)$ | mismatch rate | certified $C_{\rm TD}\ge$ |
|---|---|---|---|---|
| order 3 | 18 | 0.938552879 | 0.365848718 | 0.5727041606 |
| order 4 | 20 | 0.937893754 | 0.363523728 | 0.5743700242 |
| order 5 | 22 | 0.937272361 | 0.362531714 | **0.5747406464** |
| order 6 | 22 | 0.936878518 | 0.362085745 | 0.5747927720 |
| order 7 | 20 | 0.936871485 | 0.361995690 | **0.5748757942** |

For the order-3 input the upper estimate $H(Y_n\mid Y^{n-1})-\text{mismatch}$ at $n=18$ is
$0.5727044$. The lower bound is therefore within $3\times10^{-7}$ of that input's true rate.

## Verification

- **Brute-force checks.** `channel_backward` and `channel_forward` were checked against
  brute-force path enumeration for $k=5$, in float and in exact integer mode (errors $10^{-16}$
  and $0$).
- **Uniform input.** It gives rate $0.5$ (sanity check).
- **Prior attempt.** The $k=11$ value matches `2026-12-12-codex-new-r1-f.md`.
- **HSPKS Theorem 7.** The $k=2$ value matches it.
- **Exact stationarity.** The stationary laws in `certify_lb.py` are verified exactly.

No independent human or agent review. Status stays `unverified`.

Reproduction (from `attempts/trapdoor-channel-capacity/code/`; NumPy 2.4.4, SciPy 1.17.1, Python 3):
```
python3 smooth_dual.py 13 sol13.npz - 3e-3 10000     # search (about 9 min)
python3 certify_dual.py sol13.npz                     # exact check
python3 opt_markov.py 5 12 P5.npy P4.npy              # input search (warm start from order 4)
python3 certify_lb.py P5.npy 22                       # lower bound (about 1 min)
python3 certify_dual.py cert_k16.npz                  # re-check the k=16 certificate (1 s)
python3 load_inputs.py && python3 certify_lb.py P7.npy 20   # order-7 lower bound (about 10 min, 3.5 GB)
```
Files in `code/`:
- `window_dual.py`: channel recursions and the MDP.
- `smooth_dual.py`: the search. A run at $k=16$ (warm-started from $k=15$, 8000 iterations per
  stage) took 31 min.
- `certify_dual.py`: the exact checker.
- `cert_k16.npz`: the float proposal $(\theta,h)$. The checker rounds it deterministically to
  the integer certificate.
- `markov_lb.py`, `opt_markov.py`, `certify_lb.py`, `inputs.json`, `load_inputs.py`: the lower bound.
- `tied_dual.py`: Claim 8.
- `det_dual.py`, `lift_pipeline.py`, `optimize_dual.py`, `soft_dual.py`: the dead ends below.
  These are kept for reproducibility.

A $k=17$ search (warm start from $k=16$) was started and stopped unfinished to bound the compute.
Its expected gain is about $3\times10^{-6}$.

Search settings:
- $k\le12$: cold start, 3000–10000 iterations per stage.
- $k=13$: 10000 iterations per stage.
- $k=14,15$: cold start, 8000 iterations per stage, runtimes 14 and 25 min.
- $k=16$: warm start.

Search settings for the inputs:
- Orders 3–5: Powell search on the $n=12$ lower bound.
- Orders 6–7: Powell search on the $n=14$ upper estimate. Set `OBJ=up`.

## Dead ends

- **Closed form / finite characterisation.** The window bound $\rho_k^*$ keeps decreasing
  geometrically in $k$ (ratio about $0.64$). The optimal Markov rates keep increasing with the
  order ($0.57270, 0.57437, 0.57474, 0.57479, 0.57488$ for orders $3,\dots,7$). I found no structure that makes either
  side stabilise. The prior attempt proves that full-support finite-order Markov inputs are not
  optimal. That leaves only "finite-order Markov with forbidden words", which is not settled.
- **Refining the ball relaxation via the belief state.** One can keep $m$ extra past inputs, so
  the belief is known to within $2^{-m}$, and use potentials affine in $\beta$. By Claim 1, the
  fine position of $\beta$ inside its dyadic interval evolves like a ball $m$ steps further back.
  The refined $(k,m)$ bound is therefore *dominated by* the plain window-$(k+m)$ bound, with the
  test law ignoring the first $m$ outputs. There is no gain over enlarging $k$. With non-affine
  potentials, the endpoint relaxation is very loose: for fixed $\ell$ at $k=8$, the $m=10$ value is
  $0.57613$ against $\rho_8=0.57523$.
- **Recovering a near-optimal primal from smoothed duals.**
  - Taking the dual softmax weights as an occupation measure gives junk: the values come out
    near $0.04$, not $0.57$.
  - The soft-MDP optimal occupation for a fixed near-optimal $\ell$ has output conditional far
    from $\ell$. Its value is $0.5665$, against $\rho_{10}=0.57507$.
  - So a cheap "lift the input, recompute $\ell$" route to large $k$ (`lift_pipeline.py`) does not
    work. Large $k$ needs the full convex search.
- **Frank–Wolfe on occupation measures.** Convergence is $O(1/t)$: the duality gap is still
  $10^{-2}$ after 60 iterations at $k=6$. The smoothed joint L-BFGS over $(\theta,h)$ and the
  soft-MDP L-BFGS over $\theta$ alone both work, but need about $10^4$ iterations per stage at
  $k\ge13$. This, not memory, limits $k$: the recursions are $O(k2^k)$.

## References

- Prior attempt: `attempts/trapdoor-channel-capacity/2026-12-12-codex-new-r1-f.md`. Its Claim 2
  bound ($0.575035$, $k=11$) is reproduced and improved here. It has the same window form,
  written as an LP.
- B. Huleihel, O. Sabag, H. H. Permuter, N. Kashyap, S. Shamai, "Computable upper bounds on the
  capacity of finite-state channels," IEEE Trans. Inf. Theory 67(9):5674–5692, 2021; arXiv
  1911.02113v3. I checked the abstract and the trapdoor value $0.584$ / $\log_2(3/2)$.
- B. Huleihel, O. Sabag, H. H. Permuter, V. Kostina, "Capacity of finite-state channels with
  delayed feedback," arXiv 2303.18008v2 (journal version IEEE Trans. Inf. Theory, 2024). It gives
  $\log_2(3/2)$ for two-step delayed feedback.
- H. H. Permuter, P. Cuff, B. Van Roy, T. Weissman, "Capacity of the trapdoor channel with
  feedback," IEEE Trans. Inf. Theory 54(7), 2008; arXiv cs/0610047. Gives $\log_2\phi$.
- K. Kobayashi, H. Morita, M. Hoshi, "Coding for the trapdoor channel," ISIT 2003. This is the
  $0.572$ bound. **I did not read this paper**; the value is taken from the catalog and from
  HSPKS.
- arXiv 2611.24700, "The Asymptotic Capacity of the Grabbag Channel With and Without Feedback"
  (2026). It quotes $0.572\le C\le\log(3/2)$ for the trapdoor channel. I saw only the search
  snippet.
- GitHub `Hashirama1337s/certified-trapdoor-channel` (v1.0, 2026; unreviewed, AI-assisted). It
  claims $0.5749319\le C\le0.5749683$, from a 1920-state run-length input and an "order-15 output
  model" dual. I read only its README page. Its methods are described there only at a high level.

**Novelty check.** I searched the web for: "trapdoor channel capacity without feedback upper
bound lower bound 2024 2025"; "trapdoor channel arXiv 2026 capacity bounds Markov input lower
bound 0.574". I read the prior attempt and the HSPKS and delayed-feedback abstracts. The results
are new relative to the peer-reviewed literature as far as I could find: the published bounds
are $0.572$ and $\log_2(3/2)$. Relative to the unreviewed GitHub interval
$[0.5749319,0.5749683]$ the comparison is mixed, not "tighter on both sides" as an earlier
version of this paragraph said. Our upper bound $0.5749651$ is $3.3\times10^{-6}$ **below**
the GitHub ceiling. The GitHub floor $0.5749319$ is above our lower bound $0.5748757$. The
certified intersection is $[0.5749319,\,0.5749651]$, provided the GitHub floor holds.
(Corrected 2026-12-13 after the referee file `2026-12-13-claude-opus-5-5-referee-certificate.md`.
The 0.572 bound is cited in the published literature as Kobayashi–Morita–Hoshi, Asian-European
Workshop on Information Theory 2003, not ISIT 2003.)

I did not find Claim 1 (the deterministic belief recursion and the closed form
$H(Y^n\mid x^n)=\sum|x_t-\beta_{t-1}|$) stated in HSPKS, PCVW or the prior attempt. It is
elementary, however, and may well be folklore. I make no priority claim.

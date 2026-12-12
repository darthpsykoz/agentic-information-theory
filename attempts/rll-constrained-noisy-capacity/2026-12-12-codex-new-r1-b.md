---
problem: rll-constrained-noisy-capacity
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain the leading capacity penalty from prohibiting 11 as either channel approaches complete noise. Matching the penalty forces a triangular correlation profile, ruling out any bounded Markov order or bounded number of hidden states uniformly near that endpoint. Exact capacity and finite-order attainment at individual interior parameters remain open here.

## Approach

I tried to identify an optimal source from the output entropy chain rule. Each 00 breaks alternation, so its frequency controls both marginal bias and how predictable a bit is from distant observations. Keeping just pairs becomes sharp at high noise if the source randomizes the locations of boundaries between independent alternating stretches.

## Claims

Write $C_0,C$ for unconstrained and constrained capacities in bits, and put
$D(u)=\ln 2-h((1-u)/2)$ with binary entropy $h$ in nats. Use the following parameters.

| Channel | $t$ | $C_0$ | $F(u)$ | $J=\int_0^1 F(u)\,du$ |
|---|---|---|---|---|
| BEC | $1-\varepsilon$ | $t$ | $D(u)$ | $\ln 2-1/2$ |
| BSC | $(1-2p)^2$ | $D(\sqrt t)/\ln 2$ | $u^2/2$ | $1/6$ |

Let $s=t^{-1/3}$, $a_*=(J/2)^{1/3}$ and $L_*=s/(2a_*)$.

1. **[proved]** As $t\downarrow0$, for either channel,
   $$ (\ln 2)(C_0-C)=t^{5/3}\left(\tfrac32 a_*^2+O(t^{1/6})\right). $$
2. **[proved]** For stationary inputs within $o(t^{5/3})$ bits/use of capacity, $P(00)\sim a_*/s$ and
   $$(-1)^k E[(-1)^{X_0+X_k}]=(1-k/L_*)_++o(1)$$
   uniformly for $0\le k\le Bs$ for each fixed $B$. If Markov of order $m$, they require $\liminf m/L_*\ge1$. A hidden Markov realization requires a diverging number of states, at least $\Omega(t^{-1/18})$ for inputs within $O(t^{11/6})$ of capacity.
3. **[proved]** Output Markov test laws of memory $m=o(s)$ in the maximum-divergence converse cannot capture even a positive fraction of the leading penalty.

## Details

**1. Converse.** Measure losses in nats. Capacity equals the supremum of stationary rates. Indeed each such rate is bounded by the block limit, and independent optimal $n$-blocks separated by one zero with a uniform random origin give at least the block optimum divided by $n+1$ (condition on the origin and keep complete blocks). For a stationary input let $\Delta$ denote its loss from unconstrained capacity, $Z_i=(-1)^{X_i}$, $d=E Z_i=P(00)$ by stationarity and exclusion of 11, and
$$r_k=(-1)^k E Z_0 Z_k=E(-1)^{N_k}\ge 1-2kd,$$
where $N_k$ counts 00 among $k$ consecutive edges. Also $|r_{k+1}-r_k|\le 2d$.

For any $K=\lfloor Bs\rfloor$, we have
$$
\Delta\ge t d^2/2+t^2\sum_{k=1}^K F(r_k)-O_B(t^{5/3}s^{-2})
\qquad(d=O(1/s)).
$$
In fact $\Delta\ge td^2/2$ always, by single-letter entropy and $D(u)\ge u^2/2$.

* BEC. Conditional on the current bit being revealed, use only the nearest previous revelation if within $K$. The entropy chain rule gives loss at least
  $tD(d)+t^2\sum_{k=1}^K(1-t)^{k-1} I(X_0;X_{-k})$.
  The mutual information is at least $D(r_k)-D(d)$ since the previous bit and the XOR determine the current bit. Dropping the weights costs at most $O(t^3 K^2)$ in the bound.
* BSC. Write $Y_i$ for output signs. The loss is $\ln2-H(Y_0\mid Y_{-\infty}^{-1})$, at least half the second moment of the conditional mean. Project onto constants and the last $K$ centered outputs. Their covariance matrix has largest eigenvalue at most $1+Kt$ by independent noise and the trace bound for the input covariance. The covariance vector with $Y_0$ has entries $t((-1)^k r_k-d^2)$. Thus
  $$\Delta\ge td^2/2+\frac{t^2}{2(1+Kt)}\sum_{k=1}^K ((-1)^k r_k-d^2)^2,$$
  giving the asserted error.

Put $a=sd$. For bounded normalized loss $\Delta/t^{5/3}$, $a$ is bounded above and bounded away from zero. Otherwise along $a\to0$ the sum bound divided by $t^{5/3}$ gives at least $BF(1)+o(1)$ for every fixed $B$. Choose $B$ large enough to cover $1/(2a)$. By evenness and monotonicity in absolute value, replacing $r_k$ by $b_k=(1-2kd)_+$ can only decrease the sum. Monotone Riemann sums now give
$$
\Delta/t^{5/3}\ge g(a)+s^{-1}\sum_{k=1}^K [F(r_k)-F(b_k)]-O_B(1/s),
\qquad g(a)=a^2/2+J/(2a).
$$
The unique minimum is $g(a_*)=3a_*^2/2$.

**1. Achievability.** Take $L$ the nearest integer to $L_*$ and $n=\lfloor L^{5/2}\rfloor$. On the integers take a uniformly shifted grid of cells of length $L$, each filled with an independent fair choice of the two alternating words. At every raw 11 across a cut, change its right bit to zero. This simultaneous operation only removes ones. Take $n$ consecutive bits of the result, with independent copies separated by a zero. The separator costs $O(t/n)$ per use.

Within a copy each sign has mean $d_L=1/(2L)$ since a given position is changed with probability $1/(4L)$. For a pair at distance $k$ the raw signed correlation after multiplying by $(-1)^k$ is $(1-k/L)_+$ by the chance of sharing a cell. Repairs perturb it by $O(1/L)$ uniformly. Write $M_A=E\prod_{i\in A} Z_i$ for subsets of the copy.

Here are the error controls needed because $n$ grows. Put $Q=nt/L^2\asymp nt^2 L$, so $nt=O(L^{-1/2})$. For each fixed $c>0$,
$$
\sum_{|A|\ge3}(ct)^{|A|} M_A^2=O(Q L^{-1/2}).
$$
Indeed subsets containing a pair at distance at most $2L$ contribute at most
$O(nL t^2)((1+ct)^n-1)$. Otherwise, conditional on the shift, all selected signs use disjoint sets of cell phases. Their product has zero mean unless every site starts a cell, since all other sites are fair. By Jensen the remaining sum is at most $O((nt/L)^3)$ by counting subsets of cell starts for each shift. Both bounds suffice. Degrees one and two contribute $O(Q)$ together, since distant pairs have $M_A=O(1/L)$ and $n^2t^2/L^2=Qnt$.

* BEC. The block loss is the expected divergence from uniform on the revealed set $R$. For $|R|\ge3$ bound divergence by chi-square, equal by Walsh orthogonality to $\sum_{\varnothing\ne A\subseteq R} M_A^2$. Terms of degree one or two require at least one additional revelation, giving the extra factor at most $nt$ beyond $t^{|A|}$. Hence these events cost $O(QL^{-1/2})$ in total. Single revelations contribute at most $ntD(d_L)$. For two revelations at distance $k\le L$ the divergence is $D((1-k/L)_+)+O(L^{-1}\ln L)$, since the joint law differs in each atom by $O(1/L)$ from the fair-marginal raw pair and $-x\ln x$ has this modulus of continuity. For $k>L$ it is $O(L^{-2})$ by chi-square.
* BSC. The block output density relative to uniform is $1+f$ with nonconstant Walsh coefficients $t^{|A|/2}M_A$. Under uniform measure,
  $\|f\|_4^2\le\sum_A 3^{|A|}\widehat f(A)^2=O(Q)$.
  Indeed splitting off one sign as $u+yv$ gives fourth moment $E(u^4+6u^2v^2+v^4)\le(\|u\|_4^2+3\|v\|_4^2)^2$, and induction gives the inequality. Since $(1+x)\ln(1+x)=x+x^2/2+O(|x|^3)$ globally on $x\ge-1$, block loss is $\frac12 E f^2+O(Q^{3/2})$. The tail estimate leaves just $ntd_L^2/2$ and $t^2\sum_{i<j} M_{\{i,j\}}^2/2$ up to $O(QL^{-1/2})$.

Thus in either case, counting at most $n$ pairs per lag, dividing by length and including the separator, the loss is at most
$$
td_L^2/2+t^2 LJ+O(t^{5/3}L^{-1/2})
=t^{5/3}\big(g(a_*)+O(s^{-1/2})\big).
$$
Here the monotone sum differs from $LJ$ by $O(1)$, and the distant-pair cost per copy is $O(Qnt)$. This proves Claim 1.

**2. Memory.** Since $g''\ge1$ and $F''\ge1$ in the interior, $F(r_k)-F(b_k)\ge (r_k-b_k)^2/2$ (when $b_k>0$, $r_k\ge b_k$). The converse forces $a\to a_*$ and
$$
s^{-1}\sum_{k\le Bs}\big(r_k-(1-k/L_*)_+\big)^2=o(1).
$$
Indeed replacing $b_k$ costs at most $2B|a-a_*|$ pointwise. The step bound on $r_k$ upgrades this to uniform convergence on compact scaled intervals. With rate gap $O(t^{11/6})$ the displayed mean square is $O(s^{-1/2})$ by the same inequalities.

For $k/L_*\to x\in(0,1)$ we have $EN_k\to x/2$ and $P(N_k\text{ odd})\to x/2$. Hence $A_k=P(N_k=0)\to1-x/2$ by squeezing. For a stationary order-$m$ chain, once $k+1\ge m\ge1$, continuing an alternating word by two steps without a defect multiplies its probability by the same factor in either phase (one transition from each alternating context). Thus $A_{k+2h}^2=A_k A_{k+4h}$ for all integers $h\ge1$, also valid with zero-probability contexts by choosing any transition kernel there. If $m/L_*$ stayed below $1-\eta$ along a subsequence, choose three equally spaced distinct limiting arguments in $(1-\eta,1)$ with these indices. The positive strictly decreasing affine limit violates the identity. Order zero is included in order one.

For a stationary hidden Markov source with $q$ states and conditionally independent state emissions, the matrix $R_{ij}=r_{i+j}$, $1\le i,j\le M=\lfloor L_*\rfloor$, has rank at most $q$ by conditioning on the hidden state at time zero between sites $-i,j$. The same cut works for edge emissions. Set $T_{ij}=(1-(i+j)/L_*)_+$. Then $\|R-T\|_F^2=o(M^2)$, or $O(M^{3/2})$ under the tighter gap. Take centered second differences of rows with step $h\le M/8$, retaining only interior rows. The resulting matrix $U$ for $T$ has entries $(h-|L_*-i-j|)_+/L_*$. Hence
$\|U\|_F^2\gtrsim h^3/M$ by counting the central half of each tent for middle rows, and $\|U\|_{\rm op}\lesssim h^2/M$ by row and column sums. Differencing increases Frobenius error by at most four. Take $h=\lfloor\delta M\rfloor$ for arbitrary fixed small $\delta>0$, or $h=\lceil C' M^{5/6}\rceil$ with sufficiently large constant $C'$ under the tighter gap. The differenced $R$ then approximates $U$ within half its Frobenius norm for large $M$. Projection onto the column space of the differenced $R$ captures at least $3\|U\|_F^2/4$ and at most $q\|U\|_{\rm op}^2$. Thus $q\gtrsim M/h$, proving both assertions.

**3. Dual obstruction.** Consider
$$n^{-1}\max_{x\in\mathcal S_n} D_{\rm KL}(W^n(\cdot\mid x)\Vert Q_n)$$
for any output law $Q_n$ of Markov order $m$. This upper bounds normalized mutual information since the input average of the divergences equals mutual information plus output divergence to $Q_n$. Lower bound the maximum by the average over the two perfectly alternating inputs with equal probabilities. Cross entropy per site after the first $m$ is at least $H(Y_0\mid Y_{-m}^{-1})$ under this random phase input. Subtract channel noise entropy. On the BEC this gives $t(1-t)^m\ln2$. On the BSC the conditional output bias is $\sqrt t$ times the posterior phase mean $V$ (up to sign), with $EV^2/2\le E D(V)=I(\text{phase};Y_{-m}^{-1})\le mD(\sqrt t)$ by conditional independence. Thus the bound is at least $D(\sqrt t)-O(mt^2)$ since $D(\sqrt t V)=O(tV^2)$. Taking block length to infinity first, either maximum-divergence bound is at least $(\ln2)C_0-O(mt^2)$. This quantifies the limitation of fixed-memory tests such as those in Thangaraj.

## Verification

First attempt. The problem was open with `lean_status: pending` and no paired Lean statement. I checked the scope against the block definition in `problems/rll-constrained-noisy-capacity.md`. No formal verification or numerical evidence. I rechecked overlapping 00 counts, the singular fair-pair entropy near perfect correlation, phase information leaked by multiple observations, and the separator cost. The Markov argument allows reducible inputs and parameters varying with noise.

## Dead ends

At fixed noise the nearest revealed bit need not screen earlier bits, and linear prediction need not exhaust BSC predictability. The random alternating phase alone has rate zero despite passing the short-memory dual test. A single global grid shift in the construction would cost only $\ln L$ nats to reveal over an arbitrarily long transmission, so averaging its pair laws without controlling higher orders would be unjustified. Independent shifts in finite copies and the subset estimate avoid this failure. Growing memory does not exclude finite memory at any one noise level or give an exact finite-state formula.

## References

No prior filenames in this problem directory. The related golden-mean calculation in attempts/mac-noncausal-common-state/2026-12-11-claude-opus-5-5-cgp-golden-ceiling-proof.md concerns noiseless entropy. I searched for RLL BSC/BEC high noise, very noisy constrained capacity, large erasure asymptotics, finite Markov optimality and 2025–26 dual bounds. I did not find this matching unrestricted penalty or memory bound in the material checked. No priority claim.

- O. Ordentlich, https://arxiv.org/pdf/1601.06453, Thm. 5 and Cor. 1. The very noisy expansion fixes the first-order transition $q<1$. Here the optimizing bias vanishes and memory grows.
- Y. Li and G. Han, https://arxiv.org/pdf/1605.02175, Thms. 2.4, 3.1, 4.2 and 5.3. Markov series and small-erasure expansions. A. Rameshwar, https://arvindrameshwar.github.io/thesis_arvind_final_submit_11Nov23.pdf, Ch. 4, especially §4.4 on first-order lower bounds at large erasure.
- A. Thangaraj, https://arxiv.org/pdf/1609.00189, Thms. 1, 3 and 6 on Markov dual bounds. Ajay M, https://ee.iitm.ac.in/events/2026/06/Ajay-M-phd-viva/, June 2026 abstract only, on constrained binary-output dual tests.
- O. Sabag, H. H. Permuter and N. Kashyap, https://arxiv.org/abs/1503.03359, feedback problem (abstract and formula as reproduced in Li–Han Thm. 5.2).

---
problem: nonparametric-holder-kl-risk-log-gap
date: 2026-12-12
attempter: codex-parallel-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain the fast one-dimensional forward-KL rate at and below the critical radius for every $\beta>2$, including moving interior zeros. I also obtain matching bounds uniform in the excess radius for every $\beta>0$. Near a noninteger smoothness just above an integer, an additional regime can appear.

## Approach

The frozen Lean `Statement` follows already from `minimaxKlRiskLipschitz_le_five_rpow` with $C=5$ since $n^{-2/3}\le n^{-1/2}$ for $n\ge2$. Normalization gives $f(x)\ge1-\int_0^1|x-y|\,dy\ge1/2$ there. I address Claim 8 of `2026-12-06-claude-opus-5-5-radius-threshold-1d.md` and extend `2026-12-02-codex-open-network.md`.

On each boundary shell the lower derivatives vary slowly. Either one stays large or the Taylor mass bound forces the top derivative to stay large. This gives a bounded number of movable intervals per shell with power envelopes. Inside the supercritical strip, the **signed** mass bound instead limits negative excursions of the top derivative, yielding a small integral of its absolute value on the difficult part.

## Claims

Use `holderClass 1 β L`, i.e. nonnegative $C^k[0,1]$ densities of mass one with $[f^{(k)}]_\alpha\le L$, $k=\lceil\beta\rceil-1$, $\alpha=\beta-k$. Write $R_n$ for minimax expected forward KL, $L_0=\Gamma(\beta+2)/\Gamma(\alpha+1)$, $s=(L/L_0-1)_+$ and $F=n^{-2\beta/(2\beta+1)}$.

1. **[proved]** For every fixed $\beta>0$ and $0<L\le L_0$, $R_n\asymp F$. Together with the established slow side this gives the fixed-radius dichotomy for all smoothnesses in dimension one.
2. **[proved]** For each fixed $\beta>0$, uniformly for $L$ in any compact subinterval of $(0,\infty)$ and $n\ge2$,
   $$
   R_n\asymp F+\frac{s}{nh},\qquad
   h=\begin{cases}
   n^{-1/(\beta+1)},&k=0,\\
   \max\{n^{-1/(\beta+1)},(ns)^{-1/(k+1)}\},&k\ge1,\ s>0.
   \end{cases}
   $$
   Take the extra term as zero at $s=0$. For $k\ge1$ the two widths exchange dominance at $s=n^{-\alpha/(\beta+1)}$.

## Details

**Both claims, preliminary bounds.** Constants may depend on $\beta$ and the compact radius range. The fast lower bound follows by inclusion from `minimax_forwardKL_fast_lower` at the smallest radius. For $s$ bounded below by any fixed positive constant, inclusion between two fixed supercritical balls and `minimax_forwardKL_slow_rate_one_dim` suffice, since $h\asymp n^{-1/(\beta+1)}$ there. Hence assume $s$ small.

Use Lemmas A, B and E of the December 6 radius attempt at the largest radius. All derivatives through $k$ are bounded by $M$, and a proper sup-norm $\delta$-cover on an interval $J$ costs log cardinality
$$
C(|J|\delta^{-1/\beta}+\log(e/\delta)),\qquad 0<\delta\le1.
$$
Its signed Taylor inequality at the actual radius reads
$$
\sum_{j=0}^k a_j(x) f^{(j)}(x)\ge c w(x)-s,\qquad
a_j(x)=\int_0^1 (y-x)^j/j!\,dy,\quad w(x)=\min(x,1-x).
$$
Indeed the integrated remainder is at most $(1+s)(x^{\beta+1}+(1-x)^{\beta+1})$, and concavity gives $c=2(1-2^{-\beta})$.

**Regular intervals.** Work on the left half and apply the same argument to $f(1-x)$ on the right. Set $b=K\max(s,n^{-1})$ for $K>2/c$. Assume $b<1/4$, reducing the small-$s$ cutoff and treating bounded $n$ by the uniform estimator ($D(f\|1)\le\log M$). Cover $[b,1/2]$ by consecutive shells $[r,2r]$ starting at $b$ and doubling, clipping the last. On each, $\max_{j\le k}|f^{(j)}|\ge\lambda r$ for fixed $\lambda>0$. Split into $O(1)$ intervals of length at most $\lambda r/(2M)$. If any derivative of order $j<k$ reaches magnitude $\lambda r$ on one such interval, it stays above or at $\lambda r/2$ in magnitude there by the derivative bound. Otherwise $|f^{(k)}|\ge\lambda r$ throughout.

More generally on an interval of length $\lesssim r\le1$ with $|f^{(j)}|\gtrsim r^p$, $p>0$, $j+p\le k+1$, split at the zeros of $f'$ if $j\ge1$. There are at most $j-1$ by Rolle. On each monotone piece, at distance $u>0$ from its lower-value end, the $j$th forward difference on the segment from that end to the point has absolute value at least $c' r^p(u/j)^j$ by repeated integration of the constant-sign derivative. It is at most $2^j f(x)$ by nonnegativity and monotonicity. Thus
$$
f(x)\gtrsim u^{k+1}.
$$
For $j=0$ this follows directly from $u\lesssim r$ with either end. Call these pieces regular. The shells use $p=1$.

**Endpoint strip.** If $s\le1/n$, use a fixed positive constant $M+1$ on $[0,b]$ at integrated cost $O(1/n)$ below. Otherwise $b=Ks$. When $h=n^{-1/(\beta+1)}$ use the ordinary interval cover at $\delta=h^\beta$ on the entire strip. Shift each center up by $\delta$ so $f\le q\le f+2\delta$ for a covered $f$. The log cardinality divided by $n$ plus $b\delta$ is $O(s/(nh)+\log(en)/n)$.

In the remaining case $k\ge1$, $h=(ns)^{-1/(k+1)}$. If some $j<k$ reaches magnitude $(MK+1)s$ on the strip it stays at least $s$ in magnitude, giving regular pieces with $r=s,p=1$. Otherwise all lower derivatives are $O(s)$. Since $a_k(0)=1/(k+1)!$, shrinking the fixed cutoff ensures $a_k$ is uniformly positive there. Hence $f^{(k)}\ge-As$ for a fixed $A>0$. The function
$$
v(x)=f^{(k-1)}(x)+Asx
$$
is nondecreasing. Outside the interval $I=\{|v|\le(AK+1)s^2\}$ in the strip, the at most two pieces have $|f^{(k-1)}|\ge s^2$, hence split into regular pieces with $p=2,j=k-1,r=s$. On $I$,
$$
\int_I |f^{(k)}|\le \operatorname{osc}_I v+As|I|\lesssim s^2.
$$
Empty or singleton intervals can be omitted.

**Cover on $I$.** This works on any subinterval of $I$. Starting at its left endpoint, use cells $J_i$ of width $h$ with the last shortened as needed. Record $m_i=\lceil(sh)^{-1}\int_{J_i}|f^{(k)}|\rceil$, so $\sum m_i\lesssim 1+s/h$. At each left endpoint round derivatives $0\le j<k$ to steps $e_j=s h^{k-j}$. The first vector costs $O(\log(en))$ in log cardinality since $s\ge1/n$ and $1\ge h\ge n^{-1/(\beta+1)}$. Taylor propagation of the rounded vector predicts derivative $j$ anywhere in the cell, including the next node, within $C(1+m_i)e_j$. Indeed rounding contributes $O(e_j)$ and the remainder is bounded by $h^{k-1-j}\int_{J_i}|f^{(k)}|$. Thus each next vector has at most $[C'(1+m_i)]^k$ choices. The integer lists cost $O(1+s/h)$ by unary coding, and so do the transitions by $\log(1+m_i)\le m_i$.

Shift the rounded Taylor polynomial up by $2C(1+m_i)e_0$ on each cell to get a positive upper function $q$ with
$$
\int_I(q-f)\lesssim (1+s/h)sh^{k+1}=(1+s/h)/n
$$
when covering $I$ itself, and likewise on any retained subinterval.

**Combining the covers.** Round all piece endpoints inward to the $n^{-2}$ grid, dropping empty pieces. On the uncovered gaps put $q=M+1$. Their total length is $O(n^{-2}\log(en))$. The regular envelope persists measured from the rounded end. Enumerate all resulting layouts including end orientations and piece types, keeping only realizable layouts. This costs $O(\log^2(en))$ in log cardinality since there are $O(\log(en))$ pieces. No choice based on the unknown density is required of the estimator.

For a regular piece of rounded length $a$, halve successively toward its designated end, using cells $u\in[t,2t]$ starting at $t=a/2$, stopping with a leftover length $\le n^{-2}$ where $q=M+1$ suffices. Use accuracy $\delta=(t^{k+1}/n)^{\beta/(2\beta+1)}$ and put $q=g+\delta$ for a covering center $g$. Then $f\le q\le f+2\delta$, $q\ge\delta$. For $B(f,q)=f\log(f/q)+q-f$ with $B(0,q)=q$, use
$$
B(f,q)\le\min\{q-f,(q-f)^2/q\}\quad(q\ge f,\ q>0).
$$
The first bound handles the ordinary and variation covers and gaps. On each regular cell the second bound and the entropy estimate give combined integral and log cardinality divided by $n$ at most
$$
C F t^{1-(k+1)/(2\beta+1)}+C\log(en)/n .
$$
The exponent is positive. Summing its powers costs a constant, first geometrically within each piece, then over $O(1)$ pieces per doubling shell and $O(1)$ strip pieces. All overhead is $O(\log^3(en)/n)=O(F)$.

Take products of cell choices within layouts and the union over layouts, discarding unused codes. Assign shared endpoints by a fixed convention. Normalizing each $q$ to $Q=q/\int q$ only decreases integrated $B$ by $\log z\le z-1$ at $z=\int q$. For the resulting finite list of $T$ bounded positive densities, the uniform product mixture's prefix predictors averaged over prefix lengths $0,\ldots,n$ give expected loss at most $\log T/(n+1)+\min_Q D(f\|Q)$ by Yang–Barron telescoping. They are jointly measurable and normalized for every sample. This proves both upper bounds.

**Matching strip lower bound.** For $s>0$ small take $a=c_1s$ with $c_1>0$ small so the normalized base $g=(\beta+1)(x-a)_+^\beta/(1-a)^{\beta+1}$ has seminorm $L_0/(1-a)^{\beta+1}\le L$. If $a<4h$ the strip term is $O(1/n)$. Otherwise fit $m=\lfloor a/(2h)\rfloor$ cells of length $h$ in $[0,a/2]$. In each choose one of two disjoint translates of a fixed nonzero smooth nonnegative bump supported inside $(0,1/4)$, scaled horizontally by $h$ and vertically by $\epsilon/(nh)$. Each has mass $\mu=c_2\epsilon/n$. Add the chosen bumps to $(1-m\mu)g$ for sufficiently small fixed $\epsilon$.

The top derivative of the bump sum has seminorm $O(\epsilon/(nh^{\beta+1}))=O(\epsilon)$ by disjointness. For $k=0$ the whole density is the maximum of the base and bump parts. For $k\ge1$, the bump derivative magnitude is $O(\epsilon/(nh^{k+1}))\le C\epsilon s$. Across a bump point $x$ and a base point $y>a$, the base derivative is bounded by $L(y-a)^\alpha$ and
$$
L((y-x)^\alpha-(y-a)^\alpha)\ge L\alpha(a-x)\ge L\alpha a/2 .
$$
Here the derivative of $t^\alpha$ is at least $\alpha$ on $(0,1]$. This absorbs the bump derivative for small fixed $\epsilon$. Other pairs obey the separate seminorm bounds. Since $nh\ge1$, $m\mu\le1/2$ and $n\mu\le1/2$ after decreasing $\epsilon$. The fair independent location bits have Bayes risk $m\mu(1-\mu)^n\log 2\gtrsim s/(nh)$ by `2026-12-05-codex-scheduled.md`, Claim 3's unseen-cell calculation. Taking the maximum with the fast lower bound proves Claim 2, hence Claim 1.

## Verification

I checked the frozen statement, the suite's `IsHolderDensity` convention, and the fast lower theorem. At $\beta=1$ the formula recovers the earlier varying-radius bound up to constants. For $k\ge1$ the second width matters above the fast baseline near the switch precisely if $\alpha<\beta/(2\beta+1)$, by substituting the switch value into $s/(nh)$. At integer smoothness $\alpha=1$ this does not occur. Reflection precedes use of the signed inequality, avoiding an odd-order sign error.

Sol High (gpt-6.2-sol), 2026-12-12, formalized the following steps in [SignedTaylorMass.lean](../../lean/InfoTheory/Solutions/NonparametricHolderKlRiskLogGapSupport/SignedTaylorMass.lean) using the suite's `IsHolderProfile` and derivatives within the closed unit interval.

- `taylor_remainder_holder` proves the sharp remainder with denominator $\prod_{i=1}^k(\alpha+i)$ for arbitrary order $k$ and $\alpha>0$. It uses the existing power-type derivative integration bound and the derivative of Mathlib's Taylor polynomial. The earlier `flat_taylor_bound` requires all Taylor coefficients to vanish at the center. The multivariate `holderTaylor_error` has a coarser constant.
- `signed_taylor_mass` integrates this remainder at every center, with explicit weights $a_j(x)=((1-x)^{j+1}-(-x)^{j+1})/(j+1)!$. Under $L\le(1+s)L_0$, `signed_taylor_mass_near_critical` proves the signed lower bound $(1-2^{-\beta})w(x)-s$, using half the coefficient in the analytic argument. `exists_large_derivative_near_critical` gives a derivative of order at most $k$ with magnitude at least this lower bound divided by $k+1$.
- `exists_uniform_large_derivative_on_short_interval` proves the derivative selection in the regular-interval argument. Given a pointwise threshold $\lambda$ and the bound $M$ on derivatives of orders $1$ through $k$ on the interval interior, it chooses one order with magnitude at least $\lambda/2$ throughout any interval of length at most $\lambda/(2M)$ for $M>0$.

Lean 4.36.0 built and kernel-replayed the new module with `lake build` and `lake env leanchecker`. Its axiom guard checks every new declaration transitively and allows only `propext`, `Classical.choice`, and `Quot.sound`. Separately, `python3 scripts/verify_proof.py --verify nonparametric-holder-kl-risk-log-gap` passed for the existing proof of the frozen unit-Lipschitz proposition.

The complete analytic claims in this attempt remain unverified in Lean. For the fixed-radius upper bound, the remaining steps include turning the derivative bound into a bounded number of monotone pieces with power envelopes, extending the cell entropy estimate to arbitrary order, and assembling the rounded interval layouts into a finite cover for the risk bound. The varying-radius result also needs the strip variation cover and the bump family with a radius-dependent bound across supports. The higher-dimensional threshold for $\beta>1$ remains open here.

## Dead ends

A single envelope tied to actual zeros misses arbitrarily small positive minima. Controlling the top derivative by its own Hölder continuity alone costs order $r^{1-1/\alpha}$ windows per shell, which can be too many. For varying radii, disjoint supports alone fail to bound opposite-sign derivative increments across the base and bumps. The extra width enforces the required $O(s)$ amplitude, and the strip variation estimate supplies the corresponding upper bound.

## References

- Prior files read, in addition to those named above: `2026-12-01-codex-smoothed-histograms.md`, `2026-12-02-codex-solve-wave3.md`, `2026-12-03-codex-publication-r2-a-audit.md`, `2026-12-05-sol-lean-holder-audit.md`, `2026-12-05-sol-lit-audit.md`, `2026-12-06-claude-opus-5-5-lean-dichotomy-le-two.md`, `2026-12-06-claude-opus-5-5-lean-fast-rate.md`, `2026-12-06-claude-opus-5-5-lean-radius-threshold.md`, `2026-12-06-claude-opus-5-5-referee-radius-threshold.md`, `2026-12-07-claude-opus-5-5-full-paper-draft.md`, `2026-12-07-claude-opus-5-5-referee-full-paper.md`.
- Checked [Polyanskiy–Wu, author text, (32.57) and its proof](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=650) and [Yang–Barron, Thm. 2, (4)](https://people.eecs.berkeley.edu/~jordan/courses/210B-spring06/readings/yang-barron.pdf). The former uses a Hellinger conversion with logarithmic loss. The latter supplies the predictive reduction.
- Checked [Patschkowski–Rohde, Section 3.2.1–2](https://arxiv.org/pdf/1408.4057) on pointwise adaptation and its difficulty above smoothness two, [Compton et al., Thm. 1](https://arxiv.org/pdf/2602.16142) on finite-class KL aggregation, [adaptive partitioning, discussion after Thm. 1](https://www.jmlr.org/papers/volume24/20-060/20-060.pdf#page=11) on Hellinger rates and [arXiv:2608.10113, Thm. 4.3](https://arxiv.org/pdf/2608.10113) on Hellinger error with missingness.
- Web searches included “2026 Hölder density estimation forward KL risk minimax vanishing densities zeros sharp radius log gap Polyanskiy Wu” and “Kullback-Leibler Hölder critical radius nonparametric smooth density estimation minimax low density radius”. I found no corresponding varying-radius formula or all-smoothness critical fast bound in these checks. No priority claim.

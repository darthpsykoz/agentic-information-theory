---
problem: wiener-phase-noise-capacity
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

A four-symbol optimization gives a uniform gap strictly below one bit for the symbol-spaced channel. The same construction gives certified approximations to arbitrary accuracy, with block length independent of both channel parameters. It leaves the single-letter and bandwidth-constrained oversampling questions open.

## Approach

Reveal the phase immediately **before** a block for the converse. For achievability, replace the last input of each block by an independent Gaussian data symbol. In the conditional output entropy, this symbol supplies a noisy phase reference for the next block. Its phase information cancels between the cost of replacement and the cost of joining blocks.

## Claims

1. **[proved]** Use nats internally. Let $G_m$ be the supremum of $I(X^m;Y^m\mid\Theta_0)$ under **each** $\mathbb E|X_i|^2\le P$, with the original no-feedback independence. For any integer $m\ge1$, in bits per use,
   $$
   U_m=\frac{G_m}{m\ln2},\qquad
   L_m=\max\{0,U_m-D_m/(m\ln2)\},\qquad
   D_m=\tfrac12\ln(8\pi(m+1)/e)+29/36
   $$
   satisfy $L_m\le C\le U_m$. In particular $D_4/(4\ln2)<1$.
2. **[proved]** These are computable functions of positive real parameters. Thus $C=\inf_m U_m=\sup_m L_m$ with an effective uniform error bound.

## Details

**1. Converse.** The ordinary block suprema with total expected energy at most $nP$ are superadditive by independent concatenation and decoding each marginal block (the phase is stationary). They are bounded by $n\ln(1+P)$ by revealing the phases, so their normalized limit exists. Write $g(Q)$ for the genie mutual information of an $m$-input law $Q$. First symmetrize the entire input by independent uniform rotations at each coordinate. Concavity and rotation covariance show that this loses nothing for either the ordinary or genie objective. The resulting output law is independent of the entire phase path. Thus for a block starting after time $k$, with inputs $X_b$, outputs $Y_b$ and past outputs $Y^k$,
$$
I(X^n;Y_b\mid Y^k)\le h(Y_b\mid\Theta_k)-h(Y_b\mid X_b,\Theta_k).
$$
Indeed drop the past from the positive entropy and use phase independence. In the subtracted entropy condition additionally on $\Theta_k$, after which only $X_b$, fresh increments and fresh noises matter.

For $n\ge m$, use all $m$ offsets of disjoint length-$m$ blocks, bounding the two end pieces in each partition by $2m\ln(1+nP)$ via coherent reception. Each full sliding window occurs once. Mix the $n-m+1$ window laws with $m-1$ zero laws at weights $1/n$. Each coordinate costs at most $P$, so concavity bounds the sum of window informations by $nG_m$. Divide by $mn$ and pass to the limit.

**1. Phase comparison.** For a unit phasor $A$ of law $\mu$, put
$J_\mu(s)=I(A;\sqrt{s}A+Z)$, with $Z\sim\mathcal{CN}(0,1)$ independent, and write $J$ for uniform phase. For $s\ge t\ge0$,
$$
0\le J_\mu(s)-J_\mu(t)\le J(s)-J(t)\le\ln((1+s)/(1+t)).
$$
Indeed the increment is information from a conditionally independent extra observation at SNR $s-t$ given the one at $t$, by unitary combining. It is concave in the prior (conditional output entropy minus noise entropy) and rotation invariant, hence maximized by uniform phase. The linear estimate from the first observation has mean square error $1/(1+t)$ for uniform phase. Subtract its scaled prediction from the extra observation and apply Gaussian maximum entropy for the last inequality.

For $V_s=|\sqrt{s}+Z|^2$, polar coordinates give
$J(s)=h(V_s)-1$, since a circular output has entropy $h(V_s)+\ln\pi$. As $\operatorname{Var}V_s=1+2s$,
$$
J(s)\le\tfrac12\ln(2\pi e(1+2s))-1.
$$

**1. Replacement.** Take any symmetrized feasible $Q$. Write $S=|X_m|^2$. Keep the prefix and replace $X_m$ by an independent $\mathcal{CN}(0,P)$ symbol of power realization $T$, exponential of mean $P$ independent of $S$. Call the new law $R$. For the positive entropy the old last-symbol contribution is at most
$$
h(Y_m)=\ln(\pi e)+\mathbb E J(S)+I(S;V_S),
$$
where $V_S$ uses fresh noise. The new contribution is exactly $\ln(\pi e(1+P))$ by independence and circularity. In the subtracted entropy, let $\mu$ be the posterior law of $e^{j\Theta_m}$ given the starting phase, prefix inputs and prefix outputs. Conditioning also on the last input leaves this posterior unchanged by channel independence given the prefix inputs. The old and new conditional entropies of the last output are therefore $\ln(\pi e)$ plus the averages of $J_\mu(S)$ and $J_\mu(T)$, respectively. The prefix terms agree. By the phase comparison,
$$
g(Q)-g(R)\le I(S;V_S)-\ln(1+P)
 +\mathbb E J(T)+\mathbb E\big[(J(S)-J(T))_+\big] .
$$
By observing $\sqrt S+\Re Z$ and simulating the independent imaginary component,
$I(S;V_S)\le\tfrac12\ln(1+2P)$.
The last expectation is at most $\mathbb E\ln^+(S/T)$, taken as zero at $S=0$. Integrating over $T$ gives $\mathbb E f(S/P)$ with
$f(x)=\int_0^x(1-e^{-u})\,du/u$. Its derivative is decreasing, so this is at most $f(1)\le1-1/4+1/18=29/36$ by Taylor's inequality.

**1. Joining.** Send independent $R$ blocks. Their block outputs are independent because the conditional law given any phase path is the same product across blocks. In the conditional entropy chain given all inputs, the excess over the genie entropy per block is the mutual information of the starting phase with the block outputs given all inputs and past outputs. For a noninitial block fix the inputs, let $T$ now denote the preceding symbol energy and $B$ the current block energy. Reveal the current increments in this mutual information. They are independent of the starting phase and the past. After derotation and unitary combining, the block gives one observation of the starting phasor at SNR $B$ plus pure noise. The preceding output already observes that very phasor at SNR $T$. Dropping all earlier outputs increases the conditional entropy of the combined observation and leaves its noise entropy unchanged. The excess is thus at most $J(T+B)-J(T)$, since the phase before observing the preceding output is marginally uniform given the inputs alone. For the initial block the bound is $J(B)$, finite in expectation and negligible over many blocks. Zero energies simply supply pure noise.

Consequently $mC\ln2\ge g(R)-\mathbb E[J(T+B)-J(T)]$. Combining with replacement cancels $\mathbb E J(T)$. Jensen's inequality and $\mathbb E(T+B)\le(m+1)P$ give
$$
g(Q)-mC\ln2\le
\tfrac12\ln\frac{(1+2P)(1+2(m+1)P)}{(1+P)^2}
+\tfrac12\ln(2\pi e)-1+29/36\le D_m .
$$
Take the supremum, with no attainment assumption. Finally $e^{2D_4}=40\pi e^{11/18}<80\pi<256$ since $\ln2\ge2/3$.

**2. Effective evaluation.** Rotate away the known starting phase. The following procedure approximates $G_m$ in nats.

- Replace vectors of norm above $K\sqrt P$ by zero, with positive integer $K$ satisfying $K^2>2m$. Their probability $q\le a=m/K^2$. Splitting information on the tail indicator and using the coherent bound on that event gives loss at most $h_2(a)+am\ln(1+P/a)$, with binary entropy in nats. Indeed the retained conditional information weighted by $1-q$ is still achieved or exceeded by the modified law, and both error terms increase up to $a$.
- Round each real and imaginary part toward zero in steps $\sqrt P/N$, $N$ a positive integer. This preserves feasibility. For bounded coupled signals $A,A'$ in $\mathbb C^m$ at distance at most $\delta$, Gaussian smoothing changes entropy by at most $2\sqrt m\,\delta$. To see this interpolate $A_u=A+u(A'-A)$ with independent noise $Z^m$. The density $p$ of $Y=A_u+Z^m$ satisfies $\partial_u p=-\nabla\cdot(p\,\mathbb E[A'-A\mid Y])$ in real coordinates and $\nabla\ln p=-2\mathbb E[Z^m\mid Y]$. Differentiate entropy, integrate by parts and use Cauchy–Schwarz. Bounded shifts give Gaussian tails for the density and its derivatives and at most quadratic growth for $|\ln p|$. Couple the same phase path before and after rounding, both marginally and for each fixed original input. Thus information changes by at most $4\sqrt m\,\sqrt{2mP}/N$.
- Maximize over the resulting finite grid laws. The feasible probability vectors form a rational polytope after dividing energies by $P$. For example, round all nonzero-point probabilities down to multiples of $1/H$ and move the remainder to zero. With $M$ grid points and $b=M/H<1/2$, the loss is at most $h_2(b)+b\ln M$ by splitting the laws into common and residual mass and bounding the mixture indicator information.
- Each remaining entropy integral admits effective quadrature. With $r=K\sqrt P$, every output density lies between $\pi^{-m}e^{-(\|y\|+r)^2}$ and $\pi^{-m}e^{-(\|y\|-r)_+^2}$. These give an integrable Gaussian times polynomial tail bound for $-p\ln p$. On compact output boxes truncate the standard normal innovations (scaled by $\sigma_W$) using their Gaussian tails times $\pi^{-m}$ for density error. The positive lower envelope controls the logarithm. The remaining finite sums and integrals of elementary functions on boxes can be enclosed by interval subdivision to any tolerance.

All error budgets tend to zero in the indicated order. The procedure can be expensive. No numerical optimization is assumed in the gap proof.

## Verification

First attempt. The problem is open with `lean_status: pending`. No paired Lean statement was found, so the scope is the mathematical statement in `problems/wiener-phase-noise-capacity.md` only. No formal verification or independent review. I checked the sliding-window argument against power concentrated on one residue class, the replacement inequality in both SNR orders, and the zero-input case. Neither division by the innovation variance nor a phase mixing time enters the proof. The argument also tolerates zero drift and uses unit complex noise variance throughout.

## Dead ends

Cutting into ordinary stationary blocks loses a phase reference. Bounding dependence across a cut by the mutual information of adjacent phases gives $\ln(2\pi)-h(W\bmod 2\pi)$, unbounded as drift vanishes. Conversely, simply repeating a genie optimizer gives no lower bound on its last symbol energy. The Gaussian replacement addresses both issues. I could not collapse the optimization to one letter because the posterior in the replacement step depends on the whole prefix.

## References

No earlier attempt filenames exist for this problem. A repository search for Wiener phase noise and Barletta–Rini found no related attempt. Web searches covered discrete-time Wiener phase noise capacity, finite-block computable bounds, constant gaps below one bit, and 2025–2026 SISO and correlated phase-noise bounds. I did not find the uniform block approximation above in the following checks. No priority claim.

- Durisi et al., [On the Capacity of MIMO Wiener Phase-Noise Channels](https://publications.lib.chalmers.se/records/fulltext/172842/local_172842.pdf), Proposition 1 and (10) for symmetrization and the one-step genie.
- Khanzadi et al., [On the Capacity of the Wiener Phase-Noise Channel](https://arxiv.org/pdf/1503.08644), v3, discussion of (39), (42) and Figs. 1–2 for the scope of numerical comparisons.
- Barletta and Rini, [Capacity of Discrete-Time Wiener Phase Noise Channels to Within a Constant Gap](https://arxiv.org/pdf/1701.04982), v1, abstract and Theorems IV.2 and V.1. The comparator is the abstract's 6.65 bits. Their [oversampled preprint](https://arxiv.org/pdf/2001.07485), introduction and Theorem 5, instead quotes 7.36 bits for the earlier work. The bound here beats either figure using block optimization.
- Farsi et al., [On the Capacity of Correlated Phase-Noise Channels](https://arxiv.org/pdf/2405.05709), Theorems 1–2 and discussion after (12). Their bound there targets multiple subchannels and refers the scalar case back to Durisi et al.

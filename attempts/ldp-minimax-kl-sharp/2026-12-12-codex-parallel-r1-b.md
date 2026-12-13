---
problem: ldp-minimax-kl-sharp
date: 2026-12-12
attempter: codex-parallel-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Singleton randomized response attains the unrestricted sharp forward-KL constant for three letters when $e^\varepsilon\ge2$, and for every fixed alphabet at an explicit sufficiently large fixed privacy budget. In the latter range I obtain uniqueness up to output splitting and a linear penalty for weight outside the singleton layer, with asymptotically sharp slope.

## Approach

I use the fixed-privacy reduction of `2026-12-02-codex-scheduled.md`, Claims 1–2. In two dimensions a change of units makes the Gaussian experiment exchangeable and moves the asymmetry into loss weights. In higher dimensions I bound the second derivative of finite-prior Bayes risks uniformly over priors. This controls arbitrarily small perturbations of randomized response, which the earlier scalar oracle bound could only localize.

## Claims

Write $E=e^\varepsilon$, $d=k-1$, $Q_1$ for uniform singleton randomized response, and $C(Q)=\lim_n\sqrt n R_n(Q)$ in nats. A staircase design has $Q(S\mid i)=\mu_S(1+(E-1)\mathbf1_{i\in S})$ with stochastic rows. Let $t$ be its uniform-input probability of $|S|\ne1$.

1. **[proved]** For $k=3,\ E\ge2$, $Q_1$ is asymptotically minimax over all finite-output LDP channels.
2. **[proved]** For $k\ge3,\ E\ge20000 k^{5/2}$, every staircase design satisfies $C(Q)/C(Q_1)\ge1+t/(12d)$. The only optimal fixed LDP channels are $Q_1$ up to input-independent splitting of each output into disjoint labels and removal of unused labels. Moreover, for each fixed $k\ge3$,
   $$
   \lim_{E\to\infty}\inf_{\text{staircase }Q,\ t>0}
       \frac{C(Q)/C(Q_1)-1}{t}=\frac1{2d}.
   $$
3. **[proved]** In both ranges the unrestricted and frozen Subset Selection limits of $\sqrt n$ times risk in bits equal
   $$
   \frac{\sqrt{E+d}}{(E-1)\ln2}\,g(I_d+J_d/E),
   $$
   where $J_d$ is all ones and $g$ is defined below. Thus the frozen eventual ratio holds in these ranges.

## Details

Use $g(A)$ for minimax risk from $X\sim N(h,A^{-1})$, $h\ge0$ coordinatewise, under $\sum_i\phi(h_i,v_i)$, $\phi(u,v)=u\ln(u/v)-u+v$ with $\phi(0,v)=v$. Write $V=g([1])$. By the December 2 reduction, $C$ is the supremum of Gaussian values on boundary faces, infinite for nonidentification. The unrestricted limit minimizes $C$ over staircase designs even allowing channels to vary with $n$. At vertex $j$ the precision in the $d$ rare masses equals $a A_j$, where
$$
 a=(E-1)^2/(E+d),\quad
 A_j=(E+d)\sum_S\frac{\mu_S z_{jS}z_{jS}^\top}{1+(E-1)\mathbf1_{j\in S}},
 \quad z_{jS,i}=\mathbf1_{i\in S}-\mathbf1_{j\in S}\quad(i\ne j).
$$
This follows by differentiating the output law with $j$ absorbing mass changes. For $Q_1$, $A_j=A_0:=I+J/E$ at every vertex. Gaussian garbling makes $g$ decreasing in positive-semidefinite order and homogeneity gives $g(aA)=g(A)/\sqrt a$.

We use the December 2 and 7 bounds
$$
 V\sum_i A_{ii}^{-1/2}\le g(A)\le V\sum_i\sqrt{(A^{-1})_{ii}}. \tag{1}
$$
The lower bound reveals other means separately for each coordinate under product priors. The upper uses marginal rules. In any dimension $g$ is the supremum of finite-prior Bayes risks. Indeed December 2 proves compact exhaustion by tightness, and its scalar finite-prior argument works on boxes verbatim. Clipping actions into $[\eta,T]^d$ on $[0,T]^d$ costs at most $d\eta$, the bounded risks share a modulus by Gaussian total variation continuity, and finite mesh minimax on the closure of randomized risk vectors gives the assertion as mesh and $\eta$ vanish. Also $V\ge(\ln2)/4>1/8$ by the equal prior on 0 and 1, using overlap at least $1/2$ by Pinsker and pointwise average loss at least $(\ln2)/2$.

For $Q_1$ the efficient variance of each absent mass times $a$ is at most $(E+d-1)/(E+d)$ by affine inversion of that output frequency. Thus nonvertices cost at most $(d-1)V/\sqrt a$, below the vertex lower bound $dV/\sqrt{a(1+1/E)}$ in both claimed ranges.

**1. Three letters.** For positive definite $A=\left(\begin{smallmatrix}x&c\\c&y\end{smallmatrix}\right)$ put $m=(x+y)/2$. Then
$$
 g(A)\ge g\begin{pmatrix}m&c\\c&m\end{pmatrix}. \tag{2}
$$
Indeed write $A=D B D$ with $D=\operatorname{diag}((x/y)^{1/4},(y/x)^{1/4})$. Then $B$ has diagonals $\sqrt{xy}$ and off-diagonal $c$. Transform observation, parameter and action by $D$. Precision becomes $B$ and coordinate losses have weights $D_{ii}^{-1}$. Take finite priors approaching $g(B)$ and average each with its swap, which cannot decrease unweighted Bayes risk by concavity and symmetry. Posterior means minimize both weighted and unweighted loss, with equal expected unweighted contributions by symmetry. The weighted Bayes risk is therefore at least the unweighted one by AM–GM. Identically zero coordinates use limiting positive actions. Now increase both diagonals to $m$.

Drop constant outputs and renormalize, which can only increase information. Let $b_i$ be the weight of the pair missing $i$, $B_*=\sum b_i$. Row sums force singleton weights $u+b_i$ with $(E+2)u=1-(E+1)B_*$. Take $j$ minimizing $b_j$. In $A_j/(E+2)$ the off-diagonal is $c=u/E+L b_j$, $L=1+1/E$, and each diagonal is $c+u+L b_i$ for $i\ne j$. After (2), the contrast and common eigenvalues satisfy respectively
$$
 m-c=u+L(B_*-b_j)/2\le1/(E+2),\qquad
 m+c=(1+2/E)u+L(B_*+3b_j)/2\le1/E.
$$
The first uses $L/2\le(E+1)/(E+2)$ for $E\ge2$, the second $3b_j\le B_*$. These are precisely the eigenvalue bounds from $A_0/(E+2)$. Thus this vertex costs at least the randomized-response constant. Singular channels already have infinite cost.

**2. Uniform curvature bound.** On $A\succeq I/2$, $g(A)+800dV\|A\|_F^2$ is convex. To prove it, fix any finite prior and vary precision along a symmetric direction $H$ of Frobenius norm one. Write $m_i=\mathbb E[h_i\mid X]$, $\ell=\sum_i\phi(h_i,m_i)$, omitting coordinates identically zero. The score and its derivative are
$$
 S=\tfrac12\{\operatorname{tr}(A^{-1}H)-(X-h)^\top H(X-h)\},
 \qquad S'=-\tfrac12\operatorname{tr}(A^{-1}HA^{-1}H).
$$
The Bayes risk $B$ has second derivative
$$
 B''=\mathbb E[\ell(S^2+S')]
 -\sum_i\mathbb E\frac{\mathbb E[(h_i-m_i)S\mid X]^2}{m_i}. \tag{3}
$$
Indeed the first derivative is $\mathbb E[\ell S]$ by conditional stationarity, and $m_i'=\mathbb E[(h_i-m_i)S\mid X]$. For a fixed finite prior, posterior log means grow at most linearly in $\|X\|$ locally in precision by Gaussian likelihood ratios, and $|m_i'|/m_i$ is bounded by twice the maximum absolute score over the support. Polynomial factors against Gaussian tails justify differentiation.

Here $\|S\|_4^4\le60$ by diagonalizing $A^{-1/2}HA^{-1/2}/2$ whose squared eigenvalues sum to at most one, then expanding independent centered squared standard normals with second and fourth moments 2 and 60. Also $|S'|\le2$. Conditional Jensen applied to $h_i-X_i$ gives $\|h_i-m_i\|_4\le2\sqrt2\,3^{1/4}<4$. Since $\Pr(h_i/m_i>e^s\mid X)\le e^{-s}$ for $s\ge0$, the positive log ratio has fourth moment at most 24 (take positive part zero at $h_i=0$). Thus
$$
 \|\phi(h_i,m_i)\|_2\le\|h_i-m_i\|_4(1+24^{1/4})<13
$$
by $\phi(u,v)\le|u-v|(1+\log_+(u/v))$. Conditional Cauchy–Schwarz and $\mathbb E[|h_i-m_i|\mid X]\le2m_i$ bound each subtracted term in (3) by $2\mathbb E[|h_i-m_i|S^2]\le64$. Hence $|B''|\le(130+64)d<1600dV$. Taking the supremum of the convexified Bayes risks proves the assertion.

**2 continued. Small perturbations.** Write $\|\cdot\|=\|\cdot\|_F$. For $\|K\|\le1/2$, (1) implies
$$
 0\le g(I+K)/V-d+\operatorname{tr}K/2\le\|K\|^2. \tag{4}
$$
Use the scalar tangent bounds and $(I+K)^{-1}=I-K+K^2(I+K)^{-1}\preceq I-K+2K^2$. Put $r=\sqrt k/(30E)$. Apply the preceding convexity on the line through $A_0$ in direction $D/q$, $q=\|D\|\in(0,1/2]$, comparing slopes on $[-r,0]$ and $[0,q]$. Using (4) at $A_0$ and $A_0-rD/q$ gives
$$
 \frac{g(A_0+D)-g(A_0)}V
 \ge-\tfrac12\operatorname{tr}D
 -q\left[\frac{(d/E+r)^2}{r}+800d(r+q)\right]
 \ge-\tfrac12\operatorname{tr}D-q(147k^{3/2}/E+800dq). \tag{5}
$$
Here $E\ge20000 k^{5/2}$ ensures $d/E+r\le1/2$. This also holds at $q=0$.

For $D_j=A_j-A_0$ we have $\|D_j\|\le7kt$. Indeed put $R_i=\sum_{|S|\ne1}Q(S\mid i)$, so $\sum_i R_i=kt$. Row normalization gives
$$
 (E+d)\mu_{\{i\}}-1=-t+(E+d)(t-R_i)/(E-1).
$$
Their absolute values sum to at most $5kt$, and each singleton matrix factor $zz^\top/(1+(E-1)\mathbf1_{j\in S})$ has norm at most one. For $s=|S|\ge2$ the corresponding norm is $s$ or $(k-s)/E\le s$. Since $(E+d)s\le2(k+(E-1)s)$, these terms add at most $2kt$. Empty sets contribute zero.

Write $\langle\cdot\rangle$ for averaging over vertices and $w_s$ for uniform-input layer probabilities. Counting ordered pairs separated by $S$ as in December 7 gives
$$
 \langle\operatorname{tr}A_j\rangle=d(1+1/E)\sum_s w_s F_s/F_1,\qquad
 F_s=\frac{s(k-s)}{k+(E-1)s}.
$$
For $s\ne1$, $F_s\le F_2$ in this range by the December 7 layer comparison, and
$$
 \eta=1-F_2/F_1=\frac{2E-d(d-1)}{d(2E+k-2)}\ge\frac1{3d}.
$$
Consequently $-\langle\operatorname{tr}D_j\rangle\ge d(1+1/E)\eta t$.

If $t\le12 k^2/E^2$, then $7kt\le1/2$. Averaging (5) yields
$$
 \frac{\langle g(A_j)\rangle-g(A_0)}V
 \ge t\left[\tfrac12 d(1+1/E)\eta
 -1029k^{5/2}/E-39200dk^2t\right]\ge t/12,
$$
since $1/6-1029/20000-470400/20000^2>1/12$. Use $g(A_0)\le dV$ and the maximum over vertices to conclude. If $t>12k^2/E^2$, (1) and Jensen over vertices and coordinates give
$$
 \frac{C(Q)}{C(Q_1)}
 \ge \frac1{\sqrt{(1-\eta t)(1+\rho)}}
 \ge\frac{1+\eta t/2}{1+\rho/2},\qquad
 \rho=\frac{d-1}{E(E+d)}.
$$
Here the upper bound for $g(A_0)$ uses diagonal $1-1/(E+d)$ of $A_0^{-1}$. Since $\rho\le t/(12d)$ and $\rho\le1$, this gives the same penalty.

For sharpness fix $k$ and let $E$ grow. For $t\ge1/E$ the last ratio bound gives slope at least $1/(2d)-O_k(1/E)$ since $\eta=1/d+O_k(1/E)$. For $0<t<1/E$ the averaged (5) gives the same slope using its first bracketed lower bound with the actual $t$. Conversely mix $Q_1$ with the uniform pair layer at weight $t=1/E$, revealing the layer. All vertex traces are equal with the trace loss exactly $d(1+1/E)\eta t$. Equation (4) at both precisions has error $O_k(E^{-2})$ by the norm bound. Nonvertices cost at most $(d-1)V/\sqrt{a(1-t)}$ by retaining only singleton information, strictly below the vertex value for large $E$. Dividing the resulting difference by $t\,g(A_0)$ in normalized units gives slope tending to $1/(2d)$.

**2–3. General mechanisms and Lean scope.** For each used output divide its probability vector by its minimum to obtain $v\in[1,E]^k$. Decompose it into staircase patterns by including each $i$ independently with probability $(v_i-1)/(E-1)$. Multiply the weights back by the minimum, split the output and merge equal patterns. This refines the original experiment, since the original label can be simulated conditionally on the pattern. Averaging simulated full-support reports preserves positivity and decreases KL. In Claim 2 equality forces $t=0$, so each independent subset has size one almost surely. Its size has zero variance, forcing every inclusion probability to be zero or one. Thus all columns are scaled singleton patterns and normalization forces the merged channel to be $Q_1$. Conversely splitting preserves risk. In both ranges $Q_1$ satisfies the frozen predicate with $s=1$, so the restricted limit is squeezed between the unrestricted and fixed-channel limits. Positivity gives the eventual ratio for every positive tolerance.

## Verification

Analytic checks only. I checked the $E=2$ contrast equality case, zero posterior coordinates, singular channels, the negative term in (3), and the slope comparison as $t\downarrow0$ at fixed $E$. The limits in Claim 2 take $n\to\infty$ first. The result uses the cited unverified Gaussian reduction and has no Lean certification.

## Dead ends

I first tried the proposed four-letter separation at $E=41/25$. The common and contrast information eigenvalues move in opposite directions, and balancing the diagonals of a three-dimensional precision leaves three generally unequal off-diagonals. The curvature bound permits a negative second derivative, so it cannot certify an interior minimum at that crossover or rule out better nonuniform regular pair designs. For $1<E<2$ in Claim 1, take $b_j=0$ and the other two weights equal and small positive. The contrast bound fails strictly even after balancing. The universal frozen statement, the remaining fixed budgets and general growing-alphabet regimes remain open here.

## References

All prior attempts read in this worktree

- `2026-11-28-claude-opus-5-5-boundary-local-minimax.md` (mixture candidate), `2026-12-02-codex-open-quantum.md` (binary), `2026-12-02-codex-scheduled.md` (Gaussian reduction).
- `2026-12-03-codex-attack-ldp-kl.md` (computability), `2026-12-03-codex-wave-ldp.md` and `2026-12-05-codex-scheduled.md` (varying privacy).
- `2026-12-07-codex-scheduled.md` and the December 6 sections of `hypotheses/ldp-two-component-subset-selection-optimality.md` (oracle bound and localization), `2026-12-08-claude-opus-5-5-symmetrization-reduction.md` (conditional symmetrization). The improvements here are unconditional ternary comparison for $E\ge2$ and exact unrestricted optimality with stability in place of large-$E$ localization.

I searched “locally private distribution estimation minimax KL loss subset selection ternary randomized response 2026 exact privacy”, “local differential privacy sharp asymptotic minimax KL divergence multinomial estimation three symbols Gaussian boundary subset selection” and “Gaussian channel Bayes risk Bregman divergence posterior mean derivative SNR entropy loss semiconvexity minimax risk matrix estimation”. I checked the following primary sources.

- [Kairouz–Oh–Viswanath, Definition 3](https://jmlr.org/papers/volume17/15-135/15-135.pdf) gives staircase patterns. [Pastore–Gastpar, Theorem 2](https://jmlr.org/papers/volume22/18-726/18-726.pdf) gives a fixed-law divergence expansion.
- Abstracts of [Ye–Barg](https://arxiv.org/abs/1810.07283) and [Pan v2](https://arxiv.org/abs/2603.11523v2) concern power losses. [Ghazi et al.](https://arxiv.org/abs/2606.07443) optimize binary testing, and [Li–Zadik](https://arxiv.org/abs/2611.05831) study Gaussian Bregman estimation and functional inequalities (abstract and [posterior formula (45) vicinity](https://arxiv.org/pdf/2611.05831)). I found no corresponding sharp fixed-budget forward-KL mechanism comparison in these checks. No literature priority claim.

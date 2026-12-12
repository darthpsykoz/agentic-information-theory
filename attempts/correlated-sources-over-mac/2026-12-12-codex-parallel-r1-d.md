---
problem: correlated-sources-over-mac
date: 2026-12-12
attempter: codex-parallel-r1-d
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

For a doubly symmetric binary source with correlation $r\downarrow0$ on the noiseless binary adder, I obtain $\rho^*=3/(4-r)+O(r^3)$. Near-optimal codes must essentially copy distinct source coordinates into about three quarters of the channel uses. This rules out a quadratic gain allowed even by combining exact single-coordinate simulation with all conditional-independence auxiliaries.

## Approach

I tried to approximate the frozen ratio from above by testing simulability on successively larger output blocks. The obstruction below persists at every fixed block size if that block can draw on arbitrarily many source samples. Instead I keep the actual number $k$ of source pairs. Near independence of the channel outputs gives almost orthogonal random variables. The $k$ normalized source sums nearly exhaust their projections onto these variables. The lattice of possible sums then forces the projection coefficients close to a signed coordinate selection.

## Claims

1. **[proved]** Write the source as fair signs $U,V$ with $\mathbb E UV=r$, $p=\Pr(U\ne V)=(1-r)/2$, and use the ordinary binary adder (equivalently add signs). For some absolute $C$ and all sufficiently small $r>0$,
   $$x_0:=\frac{3}{4-r}\le\rho^*\le x_0+Cr^3.$$
   Thus the first three terms are $3/4+3r/16+3r^2/64$. The proof also gives the coordinate matching stated below.
2. **[proved]** For all sufficiently small $r>0$, $x_0+r^2/100$ passes the six inequalities of the December 1 attempt, Claim 4(a), for **every** $U-T-V$, even requiring the unconditional input pair to be exactly simulable. It also passes the binary-adder sum test of Lapidoth–Saeedi Bidokhti–Wigger, Theorem 4. Hence these tests together leave a gap of order at least $r^2$.

## Details

**Claim 1, construction.** Send each pair once. Only unequal pairs leave ambiguity, exactly one bit each, and either source plus the sum determines both. Thus decoder-side-information Slepian–Wolf binning needs any positive rates summing to more than $p$ per pair. Independent fair MAC inputs allow equal rates approaching $3/4$ each per use (individual limits one bit). This costs asymptotically $2p/3$ extra uses per pair. Independent uniform random bins make the channel messages uniform in ensemble average for every fixed source word, so average MAC error suffices by averaging the two errors together. For each fixed $0<x<x_0$, take $k=\lfloor xn\rfloor$ and use the remaining $n-k$ slots for repair with strict slack. This gives all sufficiently large lengths.

**Two entropy estimates.** Use bits, $L=1/\ln 2$, $b(t)=h_2((1-t)/2)$, and
$$H=1+b(r),\qquad K=2b(\sqrt r).$$
Here $K$ is the joint source entropy conditioned on a fair sign $T$ given which $U,V$ are independent with means $\sqrt r\,T$. Take independent copies across the block. Let $f_i(U^k),g_i(V^k)$ be the two transmitted signs, $Y_i=(f_i+g_i)/\sqrt2$, $s_i=\mathbb E f_i g_i$, and use bars for slot averages. Set $x=k/n$ and $\epsilon=1/n+2xP_e$. Fano with and without $T^k$ gives
$$
\begin{aligned}
xH &\le H(Y^n)/n+\epsilon
 \le 3/2+\bar s/2-(L/2)\overline{s^2}+\epsilon,\\
xK &\le H(Y^n\mid T^k)/n+\epsilon
 \le 3/2+(1/2-L)\bar s-(L/6)\overline{s^2}+\epsilon .
\end{aligned} \tag{1}
$$
Indeed the maximum output entropy at fixed sign product mean $s$ is $F(s)=b(s)+(1+s)/2$, by balancing the extremes. For independent signs of means $a,b'$ and $t=ab'\ge0$, the extreme masses differ by $|a+b'|/2\ge\sqrt t$, so entropy is maximized by both means $\sqrt t$. This gives $G(t)=2b(\sqrt t)-(1-t)/2$, subtracting the ambiguity on unequal inputs. The series
$b(z)=1-L\sum_{j\ge1} z^{2j}/[2j(2j-1)]$
gives both quadratic upper bounds. For $-1\le t<0$, $F(t)\le3/2\le3/2+(1/2-L)t-Lt^2/6$. Apply this product estimate given $T^k$ and use Jensen on $t^2$.

**Near equality.** It suffices to treat $x\ge x_0-r^3$, $\epsilon\le r^3$ (the output alphabet and Fano bound $x$ uniformly). All big-O constants below are absolute, independent of $k,n$. Mix the rows of (1) with weights $1-w,w$ where $w=1/(2L)$, and put $A=L((1-w)/2+w/6)>0$. Then
$$x[(1-w)H+wK]\le 3/2-A\overline{s^2}+\epsilon,\qquad
(1-w)H+wK=2-r/2-Ar^2+O(r^3). \tag{2}$$
Since $x_0(2-r/2)=3/2$, we have $x=x_0+O(r^2)$ and $\overline{s^2}=O(r^2)$. The separate rows of (1) now squeeze $\bar s=xr+O(r^2)$ (their linear coefficients have opposite signs). For $\nu$ assigning probabilities $1/4,1/2,1/4$ to $-\sqrt2,0,\sqrt2$, respectively,
$$D_2(P_{Y^n}\Vert\nu^n)/n=3/2+\bar s/2-H(Y^n)/n=O(r^2), \tag{3}$$
where $D_2$ denotes KL divergence in bits. This uses the lower Fano bound in (1).

**Projection.** Write $R_j=(U_j+V_j)/\sqrt{2(1+r)}$, an orthonormal family in $L^2$. Define the $n\times k$ matrix $M$ by
$$M_{ij}=(\mathbb E f_i U_j+\mathbb E g_i V_j)/2,\quad
d_i=\sum_j M_{ij}^2\le1,\quad
\mathbb E Y_i R_j=\sqrt{1+r}\,M_{ij}.$$
The last identity uses $\mathbb E[V_j\mid U^k]=rU_j$. In the Walsh expansions the matching degree-$m$ terms have factor $r^m$ and all nonmatching terms vanish by independence. The constant product is at most $(\mathbb E Y_i)^2/2$, the degree-one inner product is at most $d_i$ before multiplication by $r$, and the rest is bounded by $r^2$ by Parseval. Thus
$$s_i\le r d_i+(\mathbb E Y_i)^2/2+r^2. \tag{4}$$

Let $P_i$ be the law of $Y_i$ given its past. By (3), the chain rule and Pinsker, $\sum_i\mathbb E\|P_i-\nu\|_{\rm TV}^2=O(nr^2)$. In particular $\sum_i(\mathbb E Y_i)^2=O(nr^2)$, so (4) gives $\sum_i d_i\ge k-O(nr)$. Center each $Y_i$ by its conditional mean and divide by its conditional standard deviation to form $Z_i$, using an independent fair sign on zero-variance histories. These are orthonormal martingale differences. Moreover
$$\sum_i\mathbb E(Y_i-Z_i)^2=O(nr^2),$$
since the conditional squared error is the squared mean plus the squared deviation of the standard deviation from one, both bounded by a constant times $\|P_i-\nu\|_{\rm TV}^2$ by bounded support and $|\sigma-1|\le|\sigma^2-1|$.

The matrix $B_{ij}=\mathbb E Z_i R_j$ is a contraction between Euclidean spaces by Bessel. Applying Bessel row by row to $Z_i-Y_i$ gives $\|B-M\|_F^2=O(nr^2)$, including the harmless factor $\sqrt{1+r}$. Thus $\|B\|_F^2\ge k-O(nr)$ and
$$\mathbb E\|R-B^\top Z\|^2=k-\|B\|_F^2=O(nr).$$

**Why the columns select coordinates.** Couple $Y$ to $Y'$ of law $\nu^n$ by maximal couplings of $P_i$ and $\nu$ at each step using fresh randomness, preserving the original source given $Y$. Equation (3) and Cauchy–Schwarz give $O(nr)$ expected mismatches. By contraction and the preceding bounds,
$$\sum_j e_j:=\mathbb E\|\sqrt{1+r}\,R-B^\top Y'\|^2=O(nr),$$
where $e_j$ is the corresponding squared error in expectation. Each target belongs to $\sqrt2\,\mathbb Z$. For column $c=B_{\cdot j}$, independence gives
$$1-\pi^2 e_j\le\mathbb E\cos(\sqrt2\pi\,c^\top Y')
=\prod_i\cos^2(\pi c_i)\le\exp(-4\textstyle\sum_i {\rm dist}(c_i,\mathbb Z)^2).$$
The left inequality uses $1-\cos u\le u^2/2$ and the right uses $|\sin\pi t|\ge2\,{\rm dist}(t,\mathbb Z)$. Hence the sum of squared distances is $O(e_j)$, also for large $e_j$ since $\|c\|\le1$. The sum over columns of $1-\|c\|^2$ is $O(nr)$ as well. Except for $O(nr)$ columns both defects are below $1/100$, so rounding gives a signed unit vector (its norm lies between $\sqrt{.99}-.1$ and $1.1$). Selected rows are distinct since each selected entry has magnitude at least $.9$ and each row norm is at most one.

Consequently $\sum_{ij} B_{ij}^4\ge k-O(nr)$ since on each selected column the off-coordinate squared mass is bounded by its rounding defect. Replacing $B$ by $M$ costs $O(nr)$ by Cauchy–Schwarz on the entrywise differences and sums, with entries bounded by one. Thus $\sum_i d_i^2\ge k-O(nr)$. This also gives a matching with total expected sign errors $O(nr)$ on the selected pairs, since for the selected sign $\tau$ the two disagreement probabilities sum to $1-\tau M_{ij}$ and $\sum_{\rm selected}|B_{ij}-M_{ij}|=O(nr)$.

**Closing the estimate.** We have $\sum_i d_i\le k+O(nr)$ by the same norm comparison. Hence $\overline{|s-rd|}=O(r^2)$ by (4), which controls the positive part, and $\bar s=xr+O(r^2)$. The tangent inequality $s_i^2\ge r^2 d_i^2+2rd_i(s_i-rd_i)$ yields $\overline{s^2}\ge xr^2-O(r^3)$. In (2) the quadratic terms cancel, giving $x(2-r/2)\le3/2+O(r^3)$. For each fixed small $r$, any achievable ratio above $x_0$ admits arbitrarily long codes meeting the stated error and floor tolerances. Pass to the limit and then the supremum. At $r=0$ the independent-input sum bound gives equality $3/4$.

**Claim 2.** Use fair input signs of correlation $s=x_0 r$, realizable by a private sign flip with probability $(1-x_0)/2$ on one raw input. For the conditional product representation take a fair sign $S$ with both input means $\sqrt s\,S$. For every $U-T-V$, $H(U,V\mid T)\le K$ since $b(\sqrt z)$ is decreasing concave on $[0,1]$ and the two conditional means have average squared magnitude (averaging also over the users) at least $r$ by the product identity. Individual constraints have strict slack by continuity since the channel terms $b(s),b(\sqrt s)$ tend to one and each source term is at most one before scaling. For the two sum constraints,
$$F(s)-x_0 H=(L/2)x_0(1-x_0)r^2+O(r^3),\qquad
G(s)-x_0 K=(L/6)x_0(1-x_0)r^2+O(r^3).$$
Both coefficients tend to values above $2/100$, enough for the claimed increase. Theorem 4, equations (17)–(18) of the 2017 paper, permits this same $F(s)$ since $1-b(s)\le (x_0+r^2/100)(1-b(r))$ by convexity and $s<1/3$. This comparison concerns that explicit sum test.

## Verification

Analytic self-check only. I checked the product entropy estimate also for opposite biases, the martingale construction on deterministic histories, and the lattice frequency after normalizing the source sums. The projection uses unconditional $L^2$ orthogonality, without assuming independent channel outputs. No numerical inputs or Lean verification.

## Dead ends

For each fixed block size $m$, tensoring the Claim 2 witness passes the corresponding unconditional simulation test and the product-mixture entropy inequalities with i.i.d. auxiliaries. Even for arbitrary $U^m-T-V^m$, conditional subadditivity and the same one-coordinate argument give $H(U^m,V^m\mid T)\le mK$. The simulation spends $m$ source samples for $m$ slots, exceeding the available ratio. Thus increasing this test's block size cannot yield convergent outer bounds. The projection argument uses the specific adder lattice and weak correlation. Neither exact optimality at fixed positive $r$ nor uniform computability for rational instances (including halting inside the promise gap) follows.

## References

I read all prior attempts, including the audit's caveat on auxiliary quantifiers. The repair argument adapts the earlier two-phase construction. The projection argument replaces the December 3 hypothesis of near-maximal correlation per slot.

- 2026-11-26-claude-opus-5-5-lower-semicomputability.md
- 2026-12-01-gemini-4-neon-reverse-hypercontractivity-outer-bound.md
- 2026-12-02-claude-audit.md
- 2026-12-02-codex-open-network.md
- 2026-12-03-codex-attack-correlated-mac.md
- 2026-12-06-claude-opus-5-5-review-noisy-ces-window.md
- 2026-12-08-claude-opus-5-5-skewed-repair.md

Web searches covered 2025–26 correlated-source MAC transmissibility and computability, noninteractive simulation, DSBS Gray–Wyner regions and binary-adder lossless transmission at weak correlation. I found no matching expansion in the following checks. No priority claim.

- [Lapidoth–Wigger, ISIT 2016](https://perso.telecom-paristech.fr/wigger/lapidothwigger_ISIT2016.pdf), lossless Corollary 1.2, and [Güler–Gündüz–Yener](https://www.imperial.ac.uk/media/imperial-college/research-centres-and-groups/ipc-lab/JSCC-final.pdf), Theorem 4, for the all-auxiliary condition.
- [Lapidoth–Saeedi Bidokhti–Wigger, ISIT 2017](https://perso.telecom-paristech.fr/wigger/lapidothsaeediwigger-ISIT2017.pdf), binary-adder Theorem 4 and Example 2.
- [Ponniah, Source-Channel Coding in Multiple-Access Channels with Correlated Sources](https://www.ideals.illinois.edu/items/137355/bitstreams/448174/data.pdf), introduction and Sections IV–V on correlated binning and side channels.
- [Wang, November 2026 preprint](https://arxiv.org/pdf/2611.11974), abstract, introduction and Section 2 on fixed-output simulation. [Yu](https://arxiv.org/pdf/2212.14696), Section II-A on the DSBS Gray–Wyner region. The conditional entropy estimate used here follows directly from concavity.
- I also searched the [Kang–Ulukus preprint](https://arxiv.org/pdf/cs/0611017) for “binary adder” and “sum rate” and checked the [Heidari–Pradhan listing](https://arxiv.org/abs/1905.04760). Neither is used as a proof premise.

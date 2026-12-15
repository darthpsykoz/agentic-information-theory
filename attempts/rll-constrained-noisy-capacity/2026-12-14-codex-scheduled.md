---
problem: rll-constrained-noisy-capacity
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I obtain the next term of the no-feedback capacity at high noise for both channels and the sharp memory threshold for attaining the leading loss. In units of the width of the optimal triangular correlation profile, **four** is necessary and sufficient. Two independent coin tosses per four cells suffice to arrange the changes of alternating phase.

## Approach

At a fixed erasure probability I tried to rule out Markov optimizers by studying the gaps between consecutive occurrences of 00. Under a finite-order Markov law, probabilities of long alternating windows form geometric progressions in steps of two. I could not infer an incompatible tail from the fixed-noise optimality equations. Near complete noise the capacity converse instead specifies a whole limiting correlation function. Its second differences force the rescaled gaps onto the integers, and four consecutive samples give an obstruction to stopping at three. For the matching construction, slightly random cell lengths hide the grid from the channel observations. The size of this randomization matters for the next capacity term.

## Claims

Use nats per channel use. Write $C$ for the block capacity in the problem, $C_m$ for the supremum of rates of stationary inputs of Markov order at most $m$, $C_0^{\rm free}$ for unconstrained capacity, $D(u)=\ln 2-h((1-u)/2)$ with binary entropy $h$ in nats, and $J=\int_0^1 F(u)\,du$.

| Channel | $t$ | $C_0^{\rm free}$ | $F(u)$ | $J$ |
|---|---|---|---|---|
| BEC | $1-\varepsilon$ | $t\ln 2$ | $D(u)$ | $\ln 2-1/2$ |
| BSC | $(1-2p)^2$ | $D(\sqrt t)$ | $u^2/2$ | $1/6$ |

Let $s=t^{-1/3}$, $a_*=(J/2)^{1/3}$ and $L_*=s/(2a_*)$. All limits are for $t\downarrow0$.

1. **[proved]** For either channel,
   $$
   C_0^{\rm free}-C=\tfrac32 a_*^2 t^{5/3}
       -\tfrac12 F(1)t^2+O(t^{31/15}\log(1/t)).
   $$
   The coefficient of $t^2$ in the loss is $-(\ln 2)/2$ on the BEC and $-1/4$ on the BSC. The same expansion holds for the loss of an explicit input of order at most $4L_*+O(L_*^{3/5})$.
2. **[proved]** For any positive integer memory budget $m=m(t)$,
   $$
   C-C_m=o(t^{5/3})\quad\Longleftrightarrow\quad
   \liminf_{t\downarrow0}m/L_*\ge4.
   $$
   In particular for every fixed $\eta>0$ the normalized gap has strictly positive liminf along any sequence with $m\le(4-\eta)L_*$. The boundary assertion for $m\sim 4L_*$ concerns the leading loss only.

## Details

### Converse through the lattice correction

Write $\Delta=C_0^{\rm free}-R$ for the loss of a stationary source of rate $R$. The supremum of stationary rates equals $C$. Restriction to finite intervals proves one inequality. For the other, concatenate independent optimal blocks with a single zero between blocks, randomize the origin uniformly in a period, and condition on that origin in the output entropy lower bound. Complete blocks contribute their full mutual information.

Put $Z_i=(-1)^{X_i}$, $B_i=1_{\{X_{i-1}=X_i=0\}}$, $d=E B_i=E Z_i$ by stationarity and exclusion of 11, and $N_k=\sum_{i=1}^k B_i$. Then
$$
r_k=(-1)^k E Z_0Z_k=E(-1)^{N_k}\ge 1-2kd,\qquad
|r_{k+1}-r_k|\le2d.
$$
We refine the pair converse of [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md). Always $\Delta\ge td^2/2$ by single-letter entropy. For $d=O(1/s)$ and $K=\lfloor As\rfloor$ with $A$ fixed,
$$
\Delta\ge td^2/2+t^2\sum_{k=1}^K F(r_k)-O_A(t^2/s).
\tag{1}
$$
Indeed on the BEC retain only the nearest past revelation within $K$ in predicting the current revealed bit. The loss is at least
$tD(d)+t^2\sum_{k=1}^K(1-t)^{k-1}I(X_0;X_{-k})$.
Given the earlier bit it suffices to specify the XOR, so $I(X_0;X_{-k})\ge D(r_k)-D(d)$. On the BSC use output signs $Y_i$. The loss is $E D(E[Y_0\mid Y_{-\infty}^{-1}])$. Project the conditional mean onto constants and the last $K$ centered outputs. Their covariance matrix is bounded by $(1+Kt)I$ by independent noise and the trace bound for input covariance. Their covariance vector with the current output has entries $t((-1)^kr_k-d^2)$. Using $D(v)\ge v^2/2$ gives a lower bound of $td^2/2$ plus half the squared vector norm divided by $1+Kt$. In either calculation the errors in (1) are $O(t^2Kd^2+t^3K^2)$.

It suffices to consider $\Delta/t^{5/3}$ below a fixed constant larger than the proposed limit. Then $a=sd$ is bounded and bounded away from zero. Otherwise along $a\to0$, (1) gives normalized loss at least $AF(1)+o(1)$ for every $A$. Choose $A$ large enough to include $H=1/(2d)$ within the window. Set $b_k=(1-k/H)_+$. We have
$F(r_k)-F(b_k)\ge(r_k-b_k)^2/2$ by strong convexity, using $r_k\ge b_k$ only where $b_k>0$. Also
$$
\sum_{k\ge1}F(b_k)=HJ-\tfrac12 F(1)+O(H^{-1}\log H).
\tag{2}
$$
For the trapezoidal rule on the lag axis, the first unit interval costs at most the variation there, $O(H^{-1}\log H)$. On the rest the sum of errors is bounded by the total variation of the derivative, by comparing each secant with the two endpoint derivatives. This is $O(H^{-1}\log H)$ since $D'(u)=\operatorname{atanh}(u)$ and the derivative joins zero continuously at $H$.

Consequently the leading cost is at least $t^{5/3}g(a)$ with the correction and errors of (1)–(2), where
$$
g(a)=a^2/2+J/(2a),\qquad \min g=g(a_*)=3a_*^2/2.
$$
This proves the lower bound on loss in Claim 1. For any sequence attaining the leading coefficient it also shows
$$
dL_*\to1/2,\qquad r_{\lfloor xL_*\rfloor}\longrightarrow(1-x)_+
\tag{3}
$$
uniformly on bounded nonnegative $x$. Indeed strict minimization gives $a\to a_*$, and the mean squared deviation from $b_k$ on every fixed scaled interval vanishes by (1). The step bound upgrades this to uniform convergence.

### Why the necessary factor is four

Take any sequence as in (3) and put $M=L_*$. Condition on $B_0=1$ and denote successive positive defect locations by $S_j$, $S_0=0$. Each gap $G_j=S_j-S_{j-1}$ has the same law under this conditioning. Recurrence holds in both directions by stationarity. More explicitly, transporting mass from each defect to the next gives equal arrival and departure expectations by summing over displacements, also when weighted by any bounded function of the process viewed from the arrival point. This proves invariance of the conditioned law under moving to the next defect. Components without defects cause no difficulty.

Along a subsequence take a joint weak limit of the gaps divided by $M$ on the compact countable product of $[0,\infty]$ with itself. Write $g_j$ for these limiting gaps. First $g_j\ge1$ almost surely. For $k=\lfloor M\rfloor$,
$$
E(N_k-1)_+\le E N_k-P(N_k\text{ odd})=o(1)
$$
by (3). Counting consecutive pairs inside the window makes the left side exactly $d E[(k-G_1)_+\mid B_0=1]$. This proves the assertion since $Md\to1/2$ and all gaps have the same marginal.

In fact every finite $g_j$ is integral. The key signed identity, for $k\ge1$, is
$$
r_{k-1}-2r_k+r_{k+1}
=4d\,E\left[\sum_{j\ge1}(-1)^{j-1}1_{\{S_j=k\}}\ \middle|\ B_0=1\right].
\tag{4}
$$
Insert the factors $1-(-1)^{B_0}$ and $1-(-1)^{B_k}$ at the two ends of $(-1)^{B_1+\cdots+B_{k-1}}$ and expand. For a smooth test function $\psi$ compactly supported in $(0,\infty)$ multiply by $M\psi(k/M)$ and sum. Moving the second difference onto the test function gives the limit $\int_0^\infty(1-x)_+\psi''(x)\,dx=\psi(1)$. The other side therefore yields
$$
2 E\sum_{j\ge1}(-1)^{j-1}\psi(g_1+\cdots+g_j)=\psi(1).
\tag{5}
$$
To justify truncation, take an integer $q$ beyond the support. The alternating tail after $q$ is bounded by $\|\psi\|_\infty+\int|\psi'|$ by summation by parts, and vanishes unless $S_q/M$ lies at or below the upper support endpoint, an event of vanishing probability. Interpret $\psi(\infty)=0$. On $(1,2)$ only $j=1$ can contribute. Inductively on $(n,n+1)$, a sum there with at least two gaps would require every gap to be less than $n$ and thus integral by the preceding steps. Nonnegative test functions now exclude mass in every such interval.

For this converse only, write $V_k=P(N_k=0)$. A first difference gives
$V_k-V_{k+1}=dP(G_1>k\mid B_0=1)$ by counting a defect followed by $k$ empty sites. Thus
$$
V_{\lfloor Mx\rfloor}\to V(x)=1-\tfrac12 E\min(x,g_1).
\tag{6}
$$
The limit is affine on $(3,4)$. It cannot be constant there. To see this, put $l=\lfloor M\rfloor$ and $U_i=(-1)^{il}Z_{il}$ for $0\le i\le4$. Distinct pairs have expectation of their product tending to zero by (3). Put $P_i=U_iU_{i+1}U_{i+2}U_{i+3}$ for $i=0,1$. Since $P_0P_1=U_0U_4$, the products disagree with probability tending to $1/2$. They have equal laws, hence $\liminf P(P_0=1)\ge1/4$. Expanding the indicator that the first four signs are equal gives one eighth of one plus all six pair products plus $P_0$. Its expectation has liminf at least $1/16$. Each of the three length-$l$ intervals contains at most one defect except with probability $o(1)$ by the excess-count bound above. Thus $V(3)\ge1/16$. If $g_1\le3$ almost surely, (6) would make $V$ constant and positive from 3 onwards. This is impossible. For any fixed $n$ the $n$ signs at spacing $l$ have expected squared sum tending to $n$ by (3), whereas on the empty interval of length $(n-1)l$ the square is $n^2$. Hence $V(n-1)\le1/n$. We conclude $P(g_1\ge4)>0$ and $V$ has strictly negative slope throughout $(3,4)$.

For a stationary order-$m$ input, once $k+1\ge m$, an alternating word of length $k+1$ continues for two more alternating symbols with a fixed probability independent of its phase. It uses each alternating context once. Arbitrary transitions on null contexts preserve the formula, as any path reaching one has probability zero. Hence $V_{k+2j}^2=V_kV_{k+4j}$ for positive integers $j$. If $m/M\le4-\eta$ along a subsequence, choose three distinct equally spaced scaled lengths strictly between $\max(3,4-\eta)$ and 4, approximated by these indices divided by $M$. The identity contradicts the strictly decreasing affine limit. This proves necessity and the positive liminf assertion by taking arbitrarily close approximations to the restricted suprema.

### The four-cell input

Let $L$ be a multiple of four with $L\sim L_*$, and $w=\lfloor L^{3/5}\rfloor$. Take independent cycles of four cells. In each cycle draw four independent base lengths $D_i=L+4V_i$ with $V_i$ uniform on the integers in $[-w,w]$, and two independent fair coins $b,c$, independent of all lengths. Use the following **actual** lengths and place a defect at the indicated right boundaries.

| Cell | Length | Defect at end |
|---|---|---|
| 1 | $D_1+b$ | B if $b=1$ |
| 2 | $D_2$ | none |
| 3 | $D_3+c$ | C if $c=1$ |
| 4 | $D_4+3$ | A always |

A cycle starts at the preceding A. A boundary at $i$ with a defect means $X_{i-1}X_i=00$. Each gap is odd since only its last cell has a length increment, either 1 or 3. Fill the gap from the first defect site inclusive to the next exclusive with $010\ldots0$. This creates exactly the indicated defects and no 11. Use the stationary renewal law, giving each descriptor (lengths and coins) and each admissible age within it mass equal to its ordinary probability divided by the mean cycle length. Advancing age and refreshing at A preserves that law. With cycle length $T$,
$$
ET=4L+4,\qquad d=\frac{E(1+b+c)}{ET}=\frac1{2(L+1)}.
\tag{7}
$$

The order is at most $m_L=4L+16w+8$. A completed gap determines its last defect type. Residue 3 modulo four indicates A. Residue 1 and a length near $L$ indicate B, while residue 1 and a length near $2L$ or $3L$ indicate C. The ranges are separated for large $L$. The last defect is visible from $m_L$ bits, since every gap is at most $4L+16w+5$. If it is B or C, the preceding defect is also visible, since the two gaps on either side of that B or C fit inside a single cycle. When only one is visible the type is A. At any defect the future gap law depends only on the type, since the unused base lengths and future coins are independent of the past. This also follows directly under stationarity by fixing the defect at a specified site, which removes the length bias. Between defects the only additional information is survival through the current age. These facts determine the next-bit law from the indicated suffix, including the case of an unseen preceding defect.

### Correlations and loss of dependence on the initial state

We need three estimates on different scales. All constants below are uniform for large $L$.

**Stationary pairs.** For $k\ge0$ put $u_k=E(D_1-k)_+/L$. Then
$$
r_k=1-2kd\quad(0\le k\le L-4w),\qquad
\sup_{k\ge0}|r_k-u_k|=O(1/L).
\tag{8}
$$
The first assertion uses the minimum gap. For the second, first omit all length increments while keeping the defect choices. Work only with parity of defect counts in this auxiliary model. The stationary cell index is uniform among the four types, independent of the sequence of base lengths seen from the origin and the offset within the current cell, since those lengths are iid before length biasing. If no boundary is crossed the parity sign is one. With one crossing it averages to zero over the four types (two fair choices, one mandatory, one absent). With two or more crossings at least one independent fair choice is included. The no-crossing probability is $u_k$.

For $k\le12L$ compare the two stationary averages by summing over starting sites of an ordinary cycle and dividing by its mean length. Match sites by cell and offset, leaving at most five extra sites. Over this lag only boundedly many cycles are crossed, so every relevant boundary moves by a bounded number of sites relative to the start. Only boundedly many starting offsets per cycle can have the far endpoint within that distance of a boundary. This changes the numerator by $O(1)$ and the denominator by $O(1)$. For $k>12L$ flip coin $b$ of the first complete cycle after the starting cycle. It lies entirely inside the interval. This preserves the sampling law and reverses the parity from that cycle, shifting all later boundaries by one site. For fixed descriptors the far endpoint can cross a shifted defect for only $O(1)$ starting ages, since their range has length at most $5L$ and defects are separated by at least $L-4w$. Averaging over ages proves the long-lag bound.

**Prediction from a specified state.** Let $S_i$ denote the descriptor and age at site $i$, a finite-state Markov chain determining $Z_i$. Uniformly over its initial state,
$$
|E[Z_k\mid S_0]|\le O(1/w)\qquad(k>12L).
\tag{9}
$$
Use the same coin flip, now averaging over $V_1$ of that complete cycle instead of starting ages. With all other choices fixed, the later defects move in steps of four as $V_1$ ranges through its $2w+1$ values. Only $O(1)$ choices can give a crossing at the far endpoint, by the minimum spacing. The initial sign is fixed and the parity identity then gives (9).

**Mixing.** For $K=\lceil C' L^{9/5}\log L\rceil$ with $C'$ a sufficiently large absolute constant, the law of $S_k$ for $k\ge K$ is within $L^{-10}$ in total variation of stationarity from every initial state. Here are details since the jitter shrinks relative to the cycle length.

Take $q=\lceil 10^4(L/w)^2\rceil$. The sum of $q$ fresh cycle lengths is
$$
q(4L+3)+4W+U,\quad W=\sum_{i=1}^{4q} V_i,\quad U\sim{\rm Bin}(2q,1/2)
$$
with independent terms $W,U$. Its mass at each integer within $10L$ of $qET$ is at least $c_0/L$ for some absolute $c_0>0$. Indeed $W$ has symmetric unimodal masses by repeated convolution with a discrete uniform (subtract successive moving sums). Its standard deviation $\sigma=\sqrt{4qw(w+1)/3}$ lies between $100L$ and $300L$ for large $L$. Expanding the fourth moment gives $E W^4\le3\sigma^4$ since $E V_i^4\le w^2 E V_i^2\le3(E V_i^2)^2$. Cauchy–Schwarz on $W^2$ above $\sigma^2/4$ gives $P(|W|\ge\sigma/2)\ge3/16$. Chebyshev loses at most $1/16$ beyond $4\sigma$. Unimodality thus gives mass at least a constant times $1/L$ throughout $[-\sigma/2,\sigma/2]$. Each residue of $U$ modulo four has probability at least $1/8$ by considering its first three trials. Since $q=o(L)$, all choices of $U$ of the required residue leave a central target for $W$. This proves the assertion.

From a given state the residual time to the next renewal is at most $5L$. At time $qET+5L$, every age $0,\ldots,L-1$ can therefore be obtained with probability at least $c_0/L$ by placing the renewal after $q$ further cycles at that age's start. These events are disjoint and the new descriptor has its ordinary law, since all cycles exceed $L$. Thus the transition dominates a fixed positive multiple of a common probability law. Coupling at successive such times gives geometric contraction in blocks of $O(L^{9/5})$ steps, proving the stated estimate.

### Summing the pair costs

Let $H=L+1$ as in (7) and $b_k=(1-k/H)_+$. Then
$$
\sum_{k=1}^K F(r_k)=HJ-F(1)/2+O(L^{-1/5}\log L).
\tag{10}
$$
Through $L-4w$ the profile equals $b_k$. Up to $L+4w+1$ both profiles in the remaining strip are $O(w/L)$ by (8), costing $O(w^3/L^2)$ in total. Beyond this strip $r_k=O(1/L)$, costing $O(K/L^2)$. Apply (2).

For the BEC we will also use
$$
\sum_{k=1}^K I(X_0;X_{-k})\le\sum_{k=1}^K D(r_k)+O(L^{-1/5}\log L).
\tag{11}
$$
Put $c_k=E Z_0 Z_{-k}=(-1)^kr_k$. Relative to the fair-marginal pair of correlation $c_k$, only the two equal-sign probabilities change, by $\pm d/2$. The divergence to the uniform pair is $D(c_k)$ plus the divergence to this fair-marginal pair, since the total mass on equal signs is unchanged. Mutual information is no larger, and chi-square bounds the extra term by $2d^2/(1+c_k)$. The denominator is at least $k/H$ up to $L-4w$ and bounded below by a positive constant thereafter by (8). Summing gives $O((\log L)/L+K/L^2)$ as needed.

### Controlling multiple observations

For both channels enlarge the observed past by the state $S=S_{-2K}$. This can only increase the entropy deficit of the current output. Conditional on that state the older outputs through time $-2K$ are irrelevant. Write $n=2K-1$ for the window length and $B=12L$. We prove
$$
\Delta\le td^2/2+t^2\sum_{k=1}^K F(r_k)
              +O(t^2 L^{-1/5}\log L).
\tag{12}
$$
The estimates use $t\asymp L^{-3}$. In particular
$$
t^2 LK=O(L^{-16/5}\log L),\qquad
(tK)^2/w^2+(tK)^3=O(L^{-18/5}\log^3 L).
\tag{13}
$$

**BEC.** Divide the loss by the current revelation probability $t$. With no revelation in the window the deficit is $D(d)+O(L^{-10}\log L)$ by mixing. With one revelation at lag $k\le K$, mixing before it gives the stationary pair up to total variation $L^{-10}$, so the deficit averaged over its value is $D(d)+I(X_0;X_{-k})+O(L^{-10}\log L)$ by the modulus of $-x\ln x$ on a fixed alphabet. For a single revelation at $k>K$, mix forward from that site, even conditional on its state, giving the same baseline without the mutual information. Each single-revelation pattern has probability at most $t$.

Two or more revelations with at least one at lag at most $B$ have probability $O(t^2 LK)$ by counting pairs, and cost at most $\ln2$ conditionally. With two or more all farther away, the conditional prediction of $Z_0$ is $O(1/w)$ by (9) averaged over the state at the latest revelation. The mask carries no source information. These events thus cost $O((tK)^2/w^2)$ in total. Use (11), (13) and $D(d)=d^2/2+O(d^4)$ to obtain (12).

**BSC.** Fix $S$ and take expectations $E_u$ under uniform window signs $y$. Let $P$ be the conditional window density relative to uniform and $G=P E[Z_0\mid y,S]$. For subsets of lag indices the Walsh coefficients are
$$
\widehat P(A)=t^{|A|/2}E\left[\prod_{i\in A}Z_{-i}\mid S\right],\qquad
\widehat G(A)=t^{|A|/2}E\left[Z_0\prod_{i\in A}Z_{-i}\mid S\right].
$$
This follows by expanding $\prod_{i=1}^n(1+\sqrt t\,y_i Z_{-i})$. We will use
$\|f\|_4^2\le\sum_A3^{|A|}\widehat f(A)^2$
under uniform measure. For $f=u+y_iv$ with $u,v$ independent of that coordinate, expanding the fourth moment and applying Cauchy–Schwarz bounds it by $(\|u\|_4^2+3\|v\|_4^2)^2$, giving the inequality by induction.

Let $G_R$ be the constant and the linear terms at lags at most $K$. Mixing gives the corresponding coefficients $d+O(L^{-10})$ and $\sqrt t(c_k+O(L^{-10}))$. At larger lags the linear coefficients are $O(\sqrt t/L)$ by mixing forward from that lag to time zero. For degree two use the trivial moment bound on the $O(LK)$ pairs with one lag at most $B$. For all other pairs condition on the state at the closer lag and apply (9), giving a moment bound $O(1/w)$. Degrees at least three cost $O((Kt)^3)$ in the weighted sum by the binomial theorem. Thus uniformly in $S$,
$$
\begin{aligned}
\|G-G_R\|_4^2
 &\le O(tK/L^2+t^2 LK+(tK)^2/w^2+(Kt)^3)
 = O(L^{-16/5}\log L),\\
E_u G^2 &=d^2+t\sum_{k=1}^K c_k^2+O(L^{-16/5}\log L),\\
\|G_R\|_4+\|G\|_4&=O(L^{-1}).
\end{aligned}
\tag{14}
$$
Here the second line uses orthogonality and the third uses (10) for $F(u)=u^2/2$.

The denominator in the posterior mean requires care, since $K\sqrt t$ grows. Set $f=P-1$ and let $f_E$ be its linear part from the earliest $B+1$ window sites. We have
$$
\|f_E\|_4=O(\sqrt{tL})=O(L^{-1}),\qquad
\|f-f_E\|_4=O(\sqrt{Kt}/w+Kt)=O(L^{-6/5}\log L).
$$
Indeed the remaining singleton moments satisfy (9) forward from $S$, and all higher degrees use the binomial bound. Also $E_u P^{-4}=O(1)$ by convexity, averaging the inverse fourth power of the product density for a fixed input path. Its uniform expectation is
$(((1+\sqrt t)^{-4}+(1-\sqrt t)^{-4})/2)^n=\exp(O(Kt))$.

Now
$$
E_u[G^2/P]=E_uG^2-E_u[G^2 f]+E_u[G^2 f^2/P].
$$
The last term is $O(L^{-4})$ since Cauchy–Schwarz and Hölder give an upper bound $\|G\|_4^2\|f\|_8^2\|P^{-1}\|_4$. For clarity, the same coefficient estimates give $\|f\|_8=O(L^{-1})$. Splitting off one sign and using Hölder bounds the eighth moment by $(\|u\|_8^2+7\|v\|_8^2)^4$ since $\binom{8}{2j}\le\binom4j7^j$. Thus one replaces 3 by 7 in the weighted sums. In the middle term $E_u[G_R^2 f_E]=0$ by disjoint coordinates and centering. The absolute remainder is bounded by
$$
\|G\|_4^2\|f-f_E\|_2+
\|G-G_R\|_4\|G+G_R\|_4\|f_E\|_2
=O(L^{-16/5}\log L).
$$
This avoids a denominator error of the same order as the term being computed.

Under the actual conditional law the posterior mean $v=G/P$ has second moment $E_u[G^2/P]$. The conditional output deficit is $E D(\sqrt t\,v)=t E v^2/2+O(t^2 E v^2)$ since $|v|\le1$. Combining with (14) gives (12) after averaging over $S$.

### Choice of length

Using (7), (10) and (12), the constructed loss is at most
$$
t^{5/3}g\left(\frac{s}{2(L+1)}\right)-t^2F(1)/2+O(t^2 L^{-1/5}\log L).
$$
Take the multiple of four nearest $L_*-1$. The argument of $g$ differs from $a_*$ by $O(1/L)$, with quadratic cost by stationarity of the minimum. Together with (1)–(2) this proves Claim 1. For sufficiency in Claim 2, take the largest multiple of four at most $L_*$ with $4L+16\lfloor L^{3/5}\rfloor+8\le m$. Under the stated liminf condition this still gives $L\sim L_*$. Continuity of $g$ suffices for the leading coefficient.

## Verification

This is an unrefereed proof. The catalog marks the Lean statement pending. I found no paired module and used the no-feedback block definition in the problem file. No formal resolution is claimed.

Run `python3 -B attempts/rll-constrained-noisy-capacity/code/four_cell_checks.py` from the root. The [stdlib checker](code/four_cell_checks.py) uses integers and rational numbers. For $(L,w)=(32,1),(64,2),(96,3)$ it enumerates 12,428 cycles and checks legality, gap decoding and agreement of next-defect probabilities in 20,684 contexts indexed by age and visible preceding gap. At $(32,1)$ it computes stationary parity via renewal recursion for both the auxiliary and actual laws through lag 768, verifies the exact auxiliary formula, the initial linear segments, and a finite discrepancy below $1/8$. It checks (4) in 17,510 cases on periodic legal words of periods 2 through 12, and the sign identities on all 32 five-sign patterns. These are consistency checks. The asymptotic estimates use the arguments above.

## Dead ends

At fixed interior noise, even knowing the frequency of 00 and all single-letter marginals does not give (3). The pair inequalities discard extra information in the past and provide no equality condition forcing the signed gap measure in (5). For the BEC the mixed flip score in [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) still involves histories in which a single revealed zero fails to screen earlier bits. I do not rely on its disputed exceptional-set argument. Exact capacities and finite-order attainment at an individual interior parameter remain open here.

I also considered a periodic grid with independent choices of phase. A global offset costs vanishing rate to reveal and can change the leading conditional pair costs. At the other extreme, length fluctuations of order $L$ smooth the triangular profile on its own scale. For the finer expansion the strip error $w^3/L^2$ must vanish while mixing must be fast enough that $K/L^2$ vanishes. Even with the chosen intermediate width, bounding all two-revelation events by their probability alone would leave an error of order $(Kt)^2$ after division by $t$, larger than the desired order $t$. Estimate (9) and separating the earliest linear terms on the BSC address these failures.

## References

I read all five earlier attempts. [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md) gives the leading term with error $O(t^{11/6})$ and necessary memory factor one. [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) studies low erasure and isolated exceptions. [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) finds the larger penalty at $m=o(s)$. [2026-12-13-codex-scheduled-bec.md](2026-12-13-codex-scheduled-bec.md) gives an excess coefficient $O(1/b)$ for $m=\lceil bs\rceil$ and supplies the renewal conditioning strategy refined here. [2026-12-14-claude-opus-5-5-referee.md](2026-12-14-claude-opus-5-5-referee.md) asks whether the excess ever vanishes at finite $b$. Claim 2 answers this at and above $b=4/(2a_*)$ and bounds the excess away from zero below that threshold, without assuming existence of the limit below threshold.

The related [high-noise manuscript](../../paper/rll-constrained-high-noise-capacity/main.tex) gives the loss between $g(a_*)t^{5/3}-7t^2$ and $g(a_*)t^{5/3}+O(t^{11/6})$. The sharper asymptotic in Claim 1 identifies the common next coefficient. Its implicit remainder constant does not replace the explicit finite-noise converse there.

I searched for high-noise and large-erasure RLL capacity, very noisy expansions, finite-order Markov optimality without feedback, and bounded runs with white binary autocorrelations. I did not find the four-cell threshold or the unrestricted $t^2$ correction in these sources. No comprehensive priority claim is intended.

- H. D. Pfister, [The Capacity of Finite-State Channels in the High-Noise Regime](https://arxiv.org/pdf/1001.1214), §4.2. The leading slope is approached by a first-order input tending to alternation. The loss here separates sources sharing that slope.
- G. Han and B. Marcus, [Derivatives of Entropy Rate in Special Families of Hidden Markov Chains](https://personal.math.ubc.ca/~marcus/pubs_electronic/derivatives_published.pdf), IEEE Trans. Inf. Theory 53 (2007), 2642–2652, Appendix E, flagged in the earlier referee report. The calculation at crossover $1/2$ is the second derivative for a fixed binary Markov chain. It does not supply the joint limit with growing input memory.
- Y. Li and G. Han, [Asymptotics of Input-Constrained Erasure Channel Capacity](https://arxiv.org/pdf/1605.02175), author preprint, Corollary 2.5, (10)–(11) and §3. Their finite-order erasure series specializes to nearest-revelation conditioning at order one. Their small-erasure expansion concerns the opposite endpoint.

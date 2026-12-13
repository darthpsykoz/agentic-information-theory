---
problem: mimo-interference-channel-constant-dof
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I obtain a finite algebraic formula for the almost-everywhere sum DoF and the same answer for ordinary i.i.d. fading with full CSI. The formula uses the lower convex hull of attainable input and interference dimensions. This is an unreviewed mathematical claim.

## Approach

Use only the cross links to choose nested transmit and interference spaces. On successive quotients the Anantharam–Jog–Nair (AJN) entropy inequality charges a fixed amount of interference per unit of input entropy. Fill the cheapest quotients first, using fractional signal dimension on just one quotient. Generic direct links separate the desired signal from that interference by a projection argument.

## Claims

1. **[proved]** Put $k=K-1$. For integers $0\le x\le M,0\le y\le N$ retain $(x,y)$ if generic cross links admit complex spaces $V_i,W_j$ of dimensions $x,y$ respectively with $H_{ji}V_i\subset W_j$ for every $i\ne j$. Let $f$ be the lower convex envelope of the retained points. Then the constant sum DoF is $K d$ almost everywhere, where
   $$d=\max\{x\in[0,M]:x+f(x)\le N\}.$$
   This is a finite test over the algebraic closure of the rational function field in the cross entries. In particular $d=MN/(M+N)$ whenever $M/N+N/M\le k$.
2. **[sketch]** The same formula holds for ergodic i.i.d. jointly absolutely continuous channel matrices with $\mathbb E\log(1+\|H\|)<\infty$, full block CSI and average power as in the question.

## Details

**1. Geometry.** For each possible dimension tuple, including unequal dimensions, feasibility is closed algebraic in the links by projection from a product of Grassmannians (projective). Thus outside finitely many proper closed sets the feasible list is fixed and permutation invariant. For example, test each tuple on the finitely many identity-minor charts by polynomial ideal membership of $1$ in the containment equations, using indeterminate channel entries. A proper ideal on any chart suffices.

Call a collection of spaces satisfying the containments a configuration. For real $s$ minimize
$$F_s=\sum_j\dim W_j-s\sum_i\dim V_i$$
over all configurations. Componentwise sums and intersections are configurations, and $F_s$ is modular, so there are unique smallest and largest minimizers (take intersections and sums). Each has uniform dimensions on either side because its dimension tuple is componentwise extremal in a permutation-invariant list. Hence the minimum is $K\min_x(f(x)-sx)$. For $s<t$ any minimizer $A$ at $s$ lies in any minimizer $B$ at $t$. Indeed
$$0\le F_s(A\cap B)-F_s(A)+F_t(A+B)-F_t(B)
=-(t-s)\sum_i(\dim V_i^A-\dim V_i^{A\cap B}).$$
This gives input inclusion, and the outputs are always the spans of the required images.

Consequently the successive vertices from $(0,0)$ to $(M,\min(N,kM))$ have nested configurations, unique by choosing slopes strictly between adjacent edge slopes (use exterior slopes at endpoints). The envelope is nondecreasing. These flags can be taken rational in the cross entries on a dense open set. Indeed over the algebraic closure of the generic field the same feasible list and uniqueness apply. In normalized minor charts every coordinate of the unique solution is fixed by all field automorphisms over the base, hence belongs to it by characteristic zero. Extend adapted bases by ordinary elimination.

For an edge from $(a,b)$ to $(a+u,b+v)$ write $s=v/u$. The induced cross maps $B_{ji}$ between these successive quotients have joint image spanning each output quotient. For arbitrary complex subspaces $U_i$ of the input quotients,
$$\sum_j\dim\Big(\sum_{i\ne j}B_{ji}U_i\Big)\ge s\sum_i\dim U_i.$$
Otherwise lifting them above the lower vertex with their output spans improves $F_s$. This holds also in real dimensions for arbitrary real subspaces. Indeed a negative minimum for the real quotient problem would have a unique largest minimizer invariant under multiplication by $\mathrm i$, hence complex, a contradiction.

For the stated explicit range put $r=N/M$. A retained pair with $y<rx$ requires
$$x(M-x)+y(N-y)\ge kx(N-y)$$
by counting Grassmannian dimensions against independent linear constraints on the different links for fixed spaces. But dividing by $x(N-y)>0$ gives left side $(M-x)/(N-y)+y/x<1/r+r\le k$. Thus the envelope is the chord in this range.

**1. Converse.** Use orthonormal bases adapted to the flags. Smooth each block input independently to $S_i=X_i+G_i$ with small fixed white complex Gaussian variance $\epsilon>0$ such that each joint cross map $A_j=(H_{ji})_{i\ne j}$ and each direct map sends this noise to covariance at most identity. For block length $n$, reliable independent messages and rates $R_i$, Fano and giving away other messages give
$$n\sum_i R_i\le\sum_i h(S_i)+O(n)+o(n).$$
Indeed the clean direct observation with unit noise is degraded from $S_i$. Also Fano at the actual receivers gives
$$n\sum_i R_i\le nKN\log(1+P)-\sum_j h(A_j S)+O(n)+o(n),$$
where $A_j S$ denotes the blockwise image **in its span**. Projecting interference plus noise there gives at least that entropy by independent noise addition, with pure noise on the orthogonal complement. Output entropy uses maximum entropy and Jensen. Deterministic encoders suffice (or condition throughout on independent encoder seeds and average).

For edge $e$ let $L_e$ be the sum over users of the conditional block entropies of its input coordinates in $S_i$ given all later coordinates of that user. Then
$$\sum_j h(A_j S)\ge\sum_e s_e L_e-O(n),\qquad
-O(n)\le L_e\le nK u_e\log(1+P)+O(n).$$
For the first inequality expand output entropies from last to first. Later outputs depend only on later inputs. Condition further on all later inputs and subtract their contributions. Within this edge condition at time $t$ also on all earlier inputs of this edge, which determine its earlier outputs given the later layers. In this step replace the earlier outputs by the full earlier inputs, so the conditioning is the same for every receiver and factors by user. The current input vectors remain independent across users under this conditioning. AJN Theorem 4 now gives the inequality per time with input weights $s_e$ and output weights one by the real subspace inequality and $s_e u_e=v_e$. Zero slopes need no inequality. The input chain rule recovers $L_e$. Smoothing ensures finite conditional entropies and the lower bound, power gives the upper bound.

Divide by $nK\log P$, first taking reliable codes then a high-SNR subsequence. The limiting layer quantities $z_e$ satisfy $0\le z_e\le u_e$, with average user prelog $D\le\sum z_e$ and $D+\sum s_e z_e\le N$. Filling capacities in increasing slope order minimizes cost, so $D+f(D)\le N$. This allows unequal user rates.

**1. Constant achievability.** At a feasible vertex with $a+b\le N$, transmit on its $a$ coordinates and discard its $b$ output coordinates. The generic projected direct map is injective. This handles an optimum at a vertex, including slack at $M$. Otherwise take the crossing edge and $\theta=(N-a-b)/(u+v)\in(0,1)$. Use adapted orthonormal coordinates, discard the first $b$ outputs and use only the first $a+u$ inputs. In the remaining $m=N-b$ outputs interference occupies at most the next $v$ coordinates. The desired map $D_j$ is a generic complex $m\times(a+u)$ matrix conditional on the cross links.

Use independent bounded continuous uniform inputs on the first $a$ complex coordinates. On each of the next $2u$ real coordinates use independent copies of the following scalar law. For the finite set of real entries of all realified $B_{ji}$ take the rational span of monomials through degree $l$, including $1$, of dimension $p_l$. Along a subsequence $p_{l+1}/p_l\to1$ by polynomial growth. With a basis $w_h$ at degree $l$, use i.i.d. uniform digits
$$T\in\Big\{\sum_{h=1}^{p_l} c_hw_h:0\le c_h<Q,\ c_h\in\mathbb Z\Big\},\qquad X=\sum_{q\ge0}\rho^q T_q.$$
The $Q^{p_l}$ digits are distinct. Each real interference coordinate has at most $(C_l Q)^{p_{l+1}}$ possible digits, by expressing the finitely many products in a degree $l+1$ basis and clearing fixed denominators. Stotz–Bölcskei Theorem 2 (Hochman) permits $\rho$ in any open subinterval of $(0,1)$ with scalar dimension $t=p_l\log Q/\log(1/\rho)<1$ for intervals chosen below the saturation threshold. Choose $t$ arbitrarily close to $\theta$ from below, first allowing slack, then choosing $l$, then $Q$ large and tuning $\rho$, so
$$a+ut+v p_{l+1}\log(C_l Q)/\log(1/\rho)<m.$$
A common nonzero rescaling meets the power normalization.

The desired input law has exact real dimension $A=2(a+ut)$ by products. The independent projected interference law has exact dimension $B\le 2v p_{l+1}\log(C_l Q)/\log(1/\rho)$ by the digit cover. Here exact dimensionality of both self-similar laws follows from Feng–Hu Theorem 2.8, including overlaps, since interference uses a common contraction. Thus $A+B<2m$.

For clarity, for almost every $D_j$ the sum $D_j X_j+I_j$ has information dimension $A+B$, where $I_j$ denotes projected interference. For differences $(x,y)$ and $0<q<A+B$, on any bounded matrix ball
$$\int\|Dx+y\|^{-q}\,dD\le C_q\|(x,y)\|^{-q}.$$
If $y$ dominates the maximum possible $Dx$ by a factor two this is immediate. Otherwise rotate $x$ to the first complex axis and integrate the first column, using $q<2m$. The product measure of dimension $A+B$ restricts to sets of arbitrarily high mass with finite $q$-energy. Impose a uniform small-ball upper bound of exponent strictly between $q$ and $A+B$ at their centers, then sum dyadic shells. Fubini gives finite projected energy on these restrictions almost surely. Thus their normalized mesh-$\delta$ cell probabilities have sum of squares $O(\delta^q)$, giving entropy at least $q\log(1/\delta)-O(1)$. Concavity, mass tending to one and countably many $q\uparrow A+B$ give the lower bound. The upper bound follows by Lipschitz mapping of the compact product. For a compact exact-dimensional law, mesh entropy divided by $\log(1/\delta)$ tends to its dimension. The same uniform ball upper bounds give the lower estimate, and uniform ball lower bounds of exponent dimension plus slack on high-mass subsets give the upper estimate by packing, with the remainder bounded by ambient dimension.

For bounded $U$ and independent standard Gaussian $Z$, $h(\sqrt P U+Z)=H(\lfloor\sqrt P U\rfloor)+O(1)$ in real coordinates. Given the floor, residual entropy lies between noise entropy and a constant by bounded fractional part. Conversely the floor uncertainty given the noisy observation is bounded by the entropy of the floor difference, bounded by its second moment uniformly. Independent random coding treating interference as noise therefore attains $(A+B-B)/2=a+ut$ per user in prelog. Take a countable sequence approaching $\theta$. For each fixed generic cross realization this works for almost all direct links. Fubini applies also without choosing the digits measurably in the cross links. The supremum of these treating-noise rates over bounded independent input laws with strict power slack is measurable by approximation with finite rational laws (Gaussian smoothing gives entropy continuity on bounded supports). Use integer powers tending to infinity and monotonicity. This proves the claimed common value.

**2. Fading.** For the converse condition on the channel sequence. The entropy argument works with different flags at every time. To avoid assuming integrability of AJN constants, use it only on a good set of states of probability $1-\eta$ or more where norms, required inverse smoothing variance and all AJN upper constants are bounded. Such sets exhaust almost all states by finiteness (AJN Theorem 3 expresses constants as suprema over Gaussian covariances, so rational positive definite real covariances suffice). On other slots use white smoothing of variance $(1+\|H\|_F^2)^{-1}$ and further condition good-slot interference entropies on all bad-slot smoothed inputs. Specifically, couple each noisy interference observation as the cross image of the smoothed inputs plus independent Gaussian noise of the remaining covariance. Expand bad slots first, obtaining at least their original noise entropy by conditioning on the unsmoothed signals in that term alone. Given bad-slot smoothed inputs, bad observations then supply no further information about good slots. In the input entropy expand bad slots first as well, costing at most $nKM\eta\log(1+P/\eta)+O(n)$ in expectation by Jensen. The conditional good-slot inputs still factor across users. The direct degradation noise cost and output norm cost are integrable by the log moment. For the latter use $1+\|H\|^2 p\le(1+\|H\|^2)(1+p)$ for conditional total power $p$ before averaging. Thus $D\le\sum z_e+M\eta$ with the other constraints unchanged. Let $\eta\downarrow0$.

For achievability use rational adapted bases, now possibly nonorthogonal. Vertex transmission works as before. On the crossing edge let $L,L'$ be dimensions over $\mathbb C$ of the spaces of rational functions spanned by monomials through degrees $l,l+1$ in all quotient cross entries and one original cross variable. Again $L'/L\to1$ along a subsequence and $L\to\infty$. Use
$$T=\left\lceil (uL+vL')/(m-a)\right\rceil$$
slots. Eventually $T\ge L'$. Evaluate bases of the two spaces across the slots to obtain matrices $E,E'$. Every maximal row minor is nonzero almost surely, since independent functions have evaluation vectors spanning the coefficient space and nonzero rational determinants vanish only on null sets. Send $a$ unrestricted streams per slot and $L$ symbols via $E$ on each of the $u$ extra coordinates. After discarding $b$ coordinates, interference lies in copies of $E'$ on the $v$ designated outputs by multiplication.

These interference columns and desired columns are jointly independent almost surely. Mark $L'$ different times per designated output for interference pivots, then $L$ different times per extra input for desired pivots, using one continuing cyclic list of times. Each time gets at most $m-a$ marks. Within each time reserve the marked interference rows and assign distinct remaining rows to marked inputs and the $a$ unrestricted inputs. Specialize the projected direct matrix to route just those inputs to their assigned rows with unit gains and zero elsewhere. On reserved rows the interference minors are invertible, then the desired minors are invertible. Thus a full minor is a nonzero polynomial in the free direct entries. This construction yields $a+uL/T\to d$. For each fixed block size, normalize transmit matrices and zero-force on blocks with bounded effective noise and normalization loss, silencing the rest. The retained probability tends to one as bounds increase by almost sure full rank, giving the asserted ergodic prelog.

## Verification

First attempt. The directory was absent and the problem open. The problem has `lean_status: pending` and no paired frozen statement, so verification here is against the written model only. No Lean or independent verification. The fading comparison specifies a finite log moment because absolute continuity alone permits even infinite single-user ergodic capacity.

I checked the zero-slope case (common transmit nullspace), unused receive dimensions, the real versus complex subspace test, and conditioning across time. For $N\ge KM$ the formula gives $M$ per user, for $M\ge KN$ it gives $N$, and for $(4,2,3)$ it gives $6/5$, already covered by Wang–Sun–Jafar. The argument claims the main sum problem only. It gives no explicit classification of single-shot feasibility for all stream counts. That related question also admits a finite chart test by imposing interfering containments with dimensions $(d,N-d)$ and nonvanishing desired quotient determinants over the generic field.

## Dead ends

Applying AJN once with weight $N/M$ fails whenever an attainable pair lies below the chord. For example with $(K,M,N)=(4,4,1)$ each transmitter has a common cross kernel of dimension one, violating the product-subspace inequality. Counting independent monomials as if the transformed links were free variables also fails because elimination can impose relations. Taking actual spans avoids that assumption.

## References

- No prior attempt filenames for this problem. Related repository context in `problems/gaussian-optimality-mutual-information.md` distinguishes AJN from fixed-noise extremality. Here smoothing precedes the noiseless AJN maps.
- [Wang, Sun and Jafar, Genie Chains](https://newport.eecs.uci.edu/~syed/papers/j73.pdf), introduction, model and Theorem 1, including $P_1$. The catalog example is within their range. [Liu and Yang, Genie Tree](https://arxiv.org/pdf/1309.6727), Theorems 1–2, (24)–(29) and footnote 8. Their Region I converse is restricted to $\mathcal Q$. The chord argument here requires no such membership test or antenna cutoff.
- [Anantharam, Jog and Nair](https://arxiv.org/pdf/1901.06619), Theorems 3–4, especially (14)–(15). [Stotz and Bölcskei](https://arxiv.org/pdf/1506.01866), §V Theorem 2 and its power-series check. [Feng and Hu](https://arxiv.org/pdf/1002.2036), introduction and Theorem 2.8 on conformal systems.
- [W. Liu et al., 2025](https://kiss.kstudy.com/Detail/Ar?key=4159682), abstract only. It describes a linear precoding construction and simulations. I did not use it as a converse.
- Searched for K-user MIMO DoF with “genie chains”, “decomposition bound”, “genie tree”, “constant complex”, “quiver” and “Brascamp-Lieb”, including 2025–26 and post-2023 searches. I found no general matching hull argument in the results checked. No priority claim.

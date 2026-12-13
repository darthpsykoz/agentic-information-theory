---
problem: rll-constrained-noisy-capacity
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For the no-feedback BEC and BSC with consecutive ones forbidden, I determine the leading capacity penalty for stationary Markov inputs whose order grows more slowly than the inverse cube root of the channel's effective signal. Every such order, including order one, gives the same leading penalty. The penalty strictly exceeds the unrestricted high-noise constant, and near-optimal inputs in this memory range have asymptotically Poisson occurrences of 00.

## Approach

The unrestricted optimizer has a triangular limiting correlation profile in the high-noise analysis of [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md). To see whether a finite-order chain can realize it, I examine successive returns to the alternating context that ends in zero. The number of these visits up to time $k$ is close to $k/2$ when the memory is short compared with the spacing of 00. Independence across returns forces an exponential correlation profile. A first-order source realizes the fastest decay permitted by its frequency of 00.

## Claims

Rates are in nats per symbol. Set $t=1-\varepsilon$ for the BEC and $t=(1-2p)^2$ for the BSC, and write $s=t^{-1/3}$. Let $C_0$ be the unconstrained capacity and $C_m$ the supremum of the stationary input rate over legal Markov laws of order at most $m$. Define
$$
D(u)=\ln 2-h((1-u)/2),\qquad
F(u)=\begin{cases}D(u)&\text{BEC},\\u^2/2&\text{BSC},\end{cases}
\qquad J=\int_0^1\frac{F(u)}u\,du,
\qquad a_*=(J/2)^{1/3}.
$$
Here $h$ is binary entropy in nats. The values of $J$ are $\ln 2-\pi^2/24$ for the BEC and $1/4$ for the BSC.

1. **[proved]** For every integer-valued $1\le m=m(t)=o(s)$,
   $$
   C_0-C_m=t^{5/3}\left(\tfrac32a_*^2+o(1)\right).
   $$
   The same leading loss is achieved by the first-order chain with $P(0\mid0)=2a_*/s$ and $P(0\mid1)=1$ for small $t$. In particular $C_m-C_1=o(t^{5/3})$. In the same regime the unrestricted penalty has a smaller constant, as follows from the previous attempt's unrestricted result with $J$ replaced by $\int_0^1 F(u)\,du$.
2. **[proved]** For any sequence of such sources within $o(t^{5/3})$ of $C_m$, the stationary probability $d$ of 00 satisfies $sd\to a_*$, and the counts of 00 among the first $\lfloor sx\rfloor$ edges converge in finite-dimensional distributions to a rate-$a_*$ Poisson process in $x\ge0$. In particular, the sign correlation multiplied by $(-1)^k$ converges to $\exp(-2a_*x)$ at $k=\lfloor sx\rfloor$, uniformly for $x$ in bounded intervals.

## Details

### A noise-independent return estimate

For a stationary legal source put $Z_i=(-1)^{X_i}$ and let $N_k$ count 00 on edges with left endpoint $0,\ldots,k-1$. Stationarity and exclusion of 11 give $E Z_i=d$. Every edge other than 00 changes sign, so
$$
r_k=(-1)^k E[Z_0 Z_k]=E[(-1)^{N_k}].
$$
For an order-$m$ law let the state at time $i$ be the word of length $m$ ending at $i$. Denote the two alternating states by $A$ (ending in 0) and $A'$ (ending in 1), put $\beta=P(\text{state}\notin\{A,A'\})$, and assume $md\le 1/8$. A union bound gives $\beta\le(m-1)d$, so
$$
P(A)\ge (1+d)/2-\beta>0,\qquad q=P(00\mid\text{state }A)\le d/P(A).
$$
At state $A'$ the next bit is 0 and the next state is $A$. Starting at $A$, each cycle up to the next visit to $A$ takes the deterministic two-step route $A\to A'\to A$ with probability $1-q$. Otherwise the first edge is 00. Each cycle terminates almost surely because $A$ has positive probability in a stationary finite-state chain, so $A$ belongs to a recurrent class. This applies to reducible and periodic chains. In that class let $u$ be the conditional probability that a cycle contains an odd number of 00 edges given that its first edge is 00, with $u=0$ when $q=0$. Cycle signs are independent by the strong Markov property and their common mean is $\mu=1-2qu$.

Let $V_k$ be the number of visits to $A$ at times $0,\ldots,k-1$, and $l=\lfloor k/2\rfloor$. Each pair of consecutive times $2i,2i+1$ contributes one visit except possibly when either context is nonalternating or the intervening edge is 00. Each exceptional pair changes the count by at most one. Thus $E|V_k-l|\le 1+l(2\beta+d)$.

Condition on the initial state belonging to $\{A,A'\}$. The first visit to $A$ is at time 0 or at time 1 after a defect-free step. Given this conditioning the infinite sequence of cycle signs has the independent law above. If the state at time $k$ also belongs to $\{A,A'\}$, the sign $(-1)^{N_k}$ equals the product of the first $V_k$ cycle signs. At $A$ all launched cycles have ended. At $A'$ the possibly unfinished cycle has only one deterministic defect-free step left. Comparing to the product of the first $l$ signs, for any integer $w\ge1$ we obtain
$$
|r_k-\mu^l|
\le 4\beta+\frac{2[1+l(2\beta+d)]}{w}+4wq. \tag{1}
$$
The terms bound respectively the effects of a nonalternating endpoint, the event $|V_k-l|>w$, and a cycle beginning with 00 in the fixed window of at most $2w$ cycle indices around $l$. The last is a union bound over deterministic indices under the initial conditioning. It requires no independence between $V_k$ and the signs.

When $sd$ is bounded and $m=o(s)$, take $w=\lceil\sqrt{ms}\rceil$. On $0\le k\le Bs$ for fixed $B$, (1) gives an error $O_B(\sqrt{m/s})$, with the constant allowed to depend on the bound on $sd$. In particular, along any subsequence with $sd\to a$ and $squ\to b$,
$$
0\le b\le 2a,\qquad
r_{\lfloor sx\rfloor}\ \longrightarrow\ e^{-bx}
\quad\text{uniformly for bounded }x\ge0. \tag{2}
$$
The bound on $b$ uses $P(A)\to1/2$. The exponential follows from $qu=O(1/s)$.

### Entropy lower bound on the loss

Write $\Delta=C_0-R$ for the loss of any stationary source. The block information rate equals output entropy rate minus the per-symbol conditional noise entropy, so $\Delta\ge td^2/2$ for both channels by the single-letter bound and $D(v)\ge v^2/2$. For fixed $B$, take $K=\lfloor Bs\rfloor$. Whenever $sd$ stays bounded, we also have
$$
\Delta\ \ge\ \frac{td^2}{2}+t^2\sum_{k=1}^K F(r_k)-o_B(t^{5/3}). \tag{3}
$$

On the BEC the loss is $t$ times the conditional entropy deficit of $X_0$ given the revealed past. Use only the nearest past revelation, and only its value when its lag is at most $K$. Its lag is independent of the input. This gives a lower bound $tD(d)+t^2\sum_{k=1}^K (1-t)^{k-1} I(X_0;X_{-k})$. Since the XOR with $X_{-k}$ determines $X_0$ given $X_{-k}$, the mutual information is at least $D(r_k)-D(d)$. In substituting into the bound, replacing the weights with 1 in the $D(r_k)$ sum costs $O(t^3K^2)$, and subtracting $D(d)$ costs $O(t^2Kd^2)$.

On the BSC use output signs $Y_i$, with $E[Y_i\mid Z_i]=\sqrt t Z_i$. Then $\Delta=E D(E[Y_0\mid Y_{-\infty}^{-1}])$. Bound by half the second moment of this conditional mean, and project it onto the constants and the linear span of the last $K$ centered outputs. Their covariance matrix is bounded above by $(1+Kt)$ times the identity since the input covariance matrix has trace at most $K$ and the noise is independent. The covariance vector with $Y_0$ has entries $t((-1)^k r_k-d^2)$. The squared norm of the linear prediction of the centered $Y_0$ is at least the squared norm of this vector divided by $1+Kt$ (by projecting onto the linear combination with this vector as coefficients). This gives
$$
\Delta\ge \frac{td^2}{2}+\frac{t^2}{2(1+Kt)}\sum_{k=1}^K ((-1)^k r_k-d^2)^2.
$$
Since $|r_k|\le1$, replacing the squared terms by $r_k^2$ and the denominator factor by 1 costs $O(t^2Kd^2+t^3K^2)$. Both channel errors are $o_B(t^{5/3})$.

For a sequence with bounded $\Delta/t^{5/3}$, the single-letter bound gives $sd=O(1)$. Pass to any subsequence with convergent $sd,squ$ as in (2). Combining (2) and (3) and dividing by $t^{5/3}$ gives, for each $B$, a liminf at least $a^2/2+\int_0^B F(e^{-bx})\,dx$. If $b=0$, this can be arbitrarily large, contradicting boundedness. Therefore $a>0$ and letting $B\to\infty$ gives
$$
\liminf\frac{\Delta}{t^{5/3}}\ge \frac{a^2}{2}+\frac{J}{b}
\ge \frac{a^2}{2}+\frac{J}{2a}\ge \frac32a_*^2. \tag{4}
$$
The last expression is the unique minimum in $a>0$. Equality in both comparisons forces $a=a_*$ and $b=2a_*$. To evaluate $J$ for the BEC, integration of $D'(u)=\operatorname{arctanh}(u)$ and monotone convergence give $J=\sum_{n\ge1}1/[(2n)^2(2n-1)]$. Decompose the summand as $1/(2n-1)-1/(2n)-1/(2n)^2$.

### Matching first-order sources

Fix $a>0$ and take $P(0\mid0)=q=2a/s$, $P(0\mid1)=1$. Its stationary bias $d=q/(2-q)$ satisfies $sd\to a$, and its nonconstant transition eigenvalue is $-\alpha$ for $\alpha=1-q$. In particular $E[Z_0 Z_k]=d^2+(1-d^2)(-\alpha)^k$.

On the BEC the nearest past revelation is sufficient by the first-order Markov property. Thus
$$
\Delta=tD(d)+t^2\sum_{k\ge1}(1-t)^{k-1} I(X_0;X_{-k}).
$$
For $k/s\to x$, the marginal bias vanishes and the joint law is within $o(1)$ of a fair-marginal pair of correlation $(-1)^k e^{-2ax}$. Its mutual information tends to $D(e^{-2ax})$ by continuity and invariance under flipping one bit. The convergence is uniform on bounded intervals in $x$. For the tail, the pair joint law differs from the product of its marginals in each entry by $|(1-d^2)\alpha^k|/4$, and the product entries are bounded away from zero for small $t$. The chi-square bound on KL gives $I(X_0;X_{-k})\le C\alpha^{2k}$. After dividing the sum by $s$ this tail is bounded by $O(e^{-4aB})$ beyond $Bs$. Riemann summation and $D(d)=d^2/2+O(d^4)$ give the upper bound matching (4) at $a=a_*$.

On the BSC let $M_i=E[Z_i\mid Y_{-\infty}^{i-1}]$ and $M_i^+=E[Z_i\mid Y_{-\infty}^i]$. Bayes' formula gives
$$
M_i^+=\frac{M_i+\sqrt{t}\,Y_i}{1+\sqrt{t}\,M_iY_i},\qquad
E[(M_i^+-M_i)^2\mid Y_{-\infty}^{i-1}]=\frac{t(1-M_i^2)^2}{1-tM_i^2}.
$$
The second identity follows by averaging over the two probabilities $(1\pm\sqrt{t}M_i)/2$. The Markov prediction is $M_{i+1}-d=-\alpha(M_i^+-d)$. By the orthogonality of the update to the past and stationarity, writing $V=E(M_i-d)^2$ gives
$$
V=\frac{\alpha^2 t}{1-\alpha^2} E\left[\frac{(1-M_i^2)^2}{1-tM_i^2}\right].
$$
The expectation is bounded by $1/(1-t)$, so $V=O(s^{-2})$. Since $E M_i^2=V+d^2=O(s^{-2})$, the expectation equals $1+O(s^{-2})$ by bounding the difference from 1 by $O(M_i^2)$ uniformly. Now $\Delta=E D(\sqrt t M_i)$ and $D(v)=v^2/2+O(v^4)$ uniformly for $|v|\le1/2$. The Taylor error is $O(t^2 E M_i^2)$. Using $1-\alpha^2\sim 4a/s$ gives
$$
\frac{\Delta}{t^{5/3}}\ \longrightarrow\ \frac{a^2}{2}+\frac{1}{8a}.
$$
This again matches (4) at $a=a_*$. The testing chain lies in every order-at-most-$m$ class. Applying (4) to approximating maximizers proves Claim 1 without assuming attainment. Its comparison to unrestricted capacity uses Claim 1 of [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md). The strict inequality of constants follows from $\int_0^1 F(u)/u\,du>\int_0^1 F(u)\,du$ for both channels. The short-memory penalty constant is about $28.7\%$ larger for the BEC and $31.0\%$ larger for the BSC.

### Defect counts at the optimum

For near-optimal inputs in Claim 2, every converging subsequence in (4) must have $a=a_*$ and $b=2a_*$. Since $P(A)\to1/2$, $qu\le q$ and $qP(A)\le d$, this forces $sq\to2a_*$ and $s(d-qP(A))\to0$. The latter is the scaled intensity of 00 edges that start outside state $A$. Its expected count up to time $Bs$ goes to zero by stationarity.

Conditional on the initial state being alternating, indicators that each successive cycle begins with 00 are independent Bernoulli variables of parameter $q$. The count of 00 edges starting from $A$ up to time $k$ is the sum of the first $V_k$ indicators. For any finite list of times $k=\lfloor sx\rfloor$ with $x\le B$, the same fixed-window bound as in (1) shows, with probability tending to one, equality to the sums stopped at $\lfloor k/2\rfloor$. Indeed the visit count window fails with probability $O_B(\sqrt{m/s})$ and any nonzero indicator in the window has probability at most $2wq=O(\sqrt{m/s})$ with $w=\lceil\sqrt{ms}\rceil$. Also the initial conditioning fails with probability $\beta=o(1)$. Disjoint increments of the sums at deterministic indices are independent binomials with trial counts $s(x_j-x_{j-1})/2+O(1)$ and parameter $q\sim2a_*/s$, so their limits are independent Poisson variables with means $a_*(x_j-x_{j-1})$. This proves the stated limit of counts. The uniform correlation profile follows separately from (2).

## Verification

The proofs above are mathematical arguments. The problem file has `lean_status: pending` and there is no paired Lean statement. The result concerns the stationary Markov restriction of the block problem in the catalog. The unrestricted comparison cites the prior unrefereed proof.

Run `python3 -B attempts/rll-constrained-noisy-capacity/code/short_markov_checks.py` from the repository root. The script checked (1) in 37,152 rational cases for orders 1 through 6, alternating-context transition probabilities $0,1/31,1/127,1/1021$, lags 0 through 128 and four window widths. It checked 9,252 filtering identities by exact joint-mass recursion for three first-order transitions and three noise strengths through histories of length seven. The finite checks do not certify the limits. The repository catalog, frozen-statement lock and site build also passed.

## Dead ends

For a direct structural resolution at a fixed BEC erasure probability, I considered the masked mixed log-odds difference from [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md). A pair of alternating contexts controls first returns in the rare-defect regime but does not screen the log-odds difference for arbitrary masks at fixed noise. Here (1) has a vanishing error only when $md\to0$ and the lag and defect spacing are comparable. The argument leaves exact capacity at interior parameters, finite-order optimality at a fixed noise level outside what the earlier attempt proves, and the leading constant for memory of order $s$ unresolved.

## References

I read both prior attempts in this directory. I use the first one's unrestricted high-noise constant for comparison and its pair-based converse as a starting point for (3). The second addresses small erasure and possible isolated exceptions at fixed Markov order.

- Y. Li and G. Han, *Asymptotics of Input-Constrained Erasure Channel Capacity*, IEEE Trans. Inf. Theory 64 (2018), 148–162. [Published record](https://hub.hku.hk/handle/10722/258610) and [author copy](https://hkumath.hku.hk/~ghan/Mutual_Information_Concavity_20.pdf), especially Corollary 2.5 and Theorem 4.2. The first-order series gives the BEC identity used here. Their unrestricted asymptotic expansion is about small erasure.
- V. A. Rameshwar, [*Capacity Computation and Coding for Input-Constrained Channels*](https://arvindrameshwar.github.io/thesis_arvind_final_submit_11Nov23.pdf), §4.4, Theorems 4.4.3 and 4.4.4. I checked the nearest-revelation formula and the analytical lower bound used at large erasure.
- H. D. Pfister, [*The Capacity of Finite-State Channels in the High-Noise Regime*](https://arxiv.org/pdf/1001.1214), §4.2, and O. Ordentlich, [*Novel Lower Bounds on the Entropy Rate of Binary Hidden Markov Processes*](https://arxiv.org/pdf/1601.06453), Theorem 5 and Corollary 1. Both analyze the first-order chain at high BSC noise. Pfister identifies the approach to alternation. Their displayed entropy expansions at a fixed transition parameter do not give a uniform remainder while that parameter approaches the periodic boundary. The filtering calculation above takes that joint limit directly.
- A. Thangaraj, [*Dual Capacity Upper Bounds for Noisy Runlength Constrained Channels*](https://arxiv.org/pdf/1609.00189), Theorems 3 and 6, and B. Huleihel, O. Sabag, H. H. Permuter and V. Kostina, [*Capacity of Finite-State Channels with Delayed Feedback*](https://arxiv.org/pdf/2303.18008). Their finite-memory bounds concern auxiliary output distributions or feedback, a different optimization from restricting the memory of the true input.
- O. Sabag, H. H. Permuter and N. Kashyap, [*The Feedback Capacity of the Binary Erasure Channel With a No-Consecutive-Ones Input Constraint*](https://www.ee.bgu.ac.il/~haimp/IT_no_repeated_ones_erasure_channel.pdf), IEEE Trans. Inf. Theory 62 (2016), 8–22. The capacity formula there uses feedback.

I searched for high-noise and large-erasure constrained capacity, Markov input optimality, growing Markov order, and recent RLL bounds. The sources above give fixed-source expansions, first-order formulas, or upper bounds for the unrestricted rate. I did not find the exact common penalty or the Poisson limit for the entire class $m=o(t^{-1/3})$. No general priority claim is made.

---
problem: trapdoor-channel-capacity
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I obtain a negative answer to the finite-order Markov question for the nonfeedback trapdoor channel. The obstruction uses three isolated ones. Two isolated ones alone permit an exact finite-range solution. I also obtain convergence of the window converses, existence of stationary optimizers and uniqueness of their output law. The exact capacity remains open.

## Approach

Can the finite-window upper bound and a stationary Markov lower bound coincide? I first control what is lost by removing the encoder's dependence on the old ball. For attainment, I extend the isolated-pair argument of [2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md) to triples. A distant singleton must eventually separate exactly from a pair under any finite-order law. I show that the optimality equations would propagate this separation back to distance seven, where a certificate contradicts it.

All entropies and logs use bits. The channel starts with a fixed ball as in the problem. There is no paired Lean file yet (`lean_status: pending`). This is an unrefereed mathematical attempt with an integer certificate.

## Claims

1. **[proved]** For the window dual of [2026-12-12-claude-opus-5-5-window-dual-sandwich.md](2026-12-12-claude-opus-5-5-window-dual-sandwich.md), $0\le\rho_k^*-C_{\rm TD}\le 5/k$. A stationary maximizing input exists. All such inputs induce the same stationary output law, which has full support and excess entropy at most five bits.
2. **[proved]** No stationary finite-order Markov input attains $C_{\rm TD}$, even with forbidden transitions. For every fixed order the best stationary rate is strictly below capacity. This also excludes time-homogeneous chains of that order with arbitrary initial laws.

## Details

### 1. Joining blocks

For any law on an entering ball $B$ and $k$ inputs, run fresh fair channel coins and write $Q$ for the output law and $d$ for the expected number of mismatches between entering ball and new input, summed over the block. Given the ball and inputs the output entropy is $d$ on average, by state reconstruction. Put $F=H(Q)-d$.

Use just the input marginal, independently of the past, with an arbitrary actual entering ball $s$. The resulting output entropy is at least $H(Q)-3$. Couple the inputs and coins, sampling the fictitious $B$ conditionally on the inputs. The outputs can differ only at the first emission of the old ball. Its geometric location has entropy two, and one bit specifies the correction. The mismatch sum increases by at most two in expectation, the mean time through that emission. These statements apply conditionally on any actual entering state. Thus a concatenation of independent input blocks, even of different sizes, gives mutual information at least $\sum(F-5)$ by conditioning each output block additionally on its entering state and subtracting the actual mismatch sum. In particular
$$ F\le kC_{\rm TD}+5. \tag{1} $$

In the window dual minimize over lengths and potentials, interpreting the value as an infimum. For fixed lengths, finite LP duality gives a maximum over probability measures on $(B,X_1^k)$ with flow balance
$$ (B,X_1^{k-1})\ \stackrel d=\ (S_1,X_2^k). $$
Indeed potentials multiply those equalities in the Lagrangian, and the feasible polytope is nonempty (constant zeros suffice). Minimax exchanges the infimum over finite Kraft lengths with this maximum by Sion's theorem, since the measure set is compact convex, lengths form a convex set, and the payoff is continuous and separately affine. Minimizing expected length gives conditional entropy, by smoothing zero probabilities if necessary. Thus $\rho_k^*$ maximizes
$H(Y_k\mid Y_1^{k-1})-\Pr(B\ne X_1)$.
Flow balance with fresh coins gives equal prefix and suffix laws on outputs of length $k-1$ and the same mismatch probability at every position, by marginalizing and iterating. The objective is at most $F/k$ by the entropy chain rule. This proves the asserted upper estimate by (1). The converse $C_{\rm TD}\le\rho_k^*$ is the telescoping inequality in the cited window attempt, also checked in [2026-12-13-claude-opus-5-5-referee-certificate.md](2026-12-13-claude-opus-5-5-referee-certificate.md).

Take a diagonal subsequential limit of all fixed prefixes of maximizing flows as $k\to\infty$. Consistency gives a stationary input process with a stationary ball evolving by fresh coins (the balance identities persist on every finite prefix). Equivalently the stationary ball is determined from past inputs and independent coins since the last replacement is almost surely finite. At each fixed depth the conditional output entropy minus mismatch dominates the limiting value $C_{\rm TD}$. Letting depth grow proves attainment. Indeed the stationary information rate is $h(Y)-\Pr(B\ne X_1)$, since conditioning additionally on the initial ball costs at most one bit, and changing to a fixed ball costs bounded entropy by the coupling above. Equation (1) gives $H(Y_1^k)-kh(Y)\le5$ for any optimizer.

Here is a uniqueness argument. Let $P$ be any stationary optimizing input with output $U$. Among $N$ consecutive cells of size $n$, mark each independently with probability $p$. In each marked cell use an arbitrary test input law $R$ of length $n$. In each maximal unmarked run sample one fresh block from $P$ of the appropriate length. All segments are independent given the flags. For the test law use any fictitious entering ball to define $F_R$. Conditional on flags the preceding joining estimate yields at least
$$ NnC_{\rm TD}-Np(nC_{\rm TD}-F_R+10)-5 $$
bits, since each unmarked segment has $F\ge \text{length}\cdot C_{\rm TD}$. The unconditional information also includes the information about the flags, by the Markov chain flags–inputs–outputs. Independence of flags lower-bounds this extra information by the sum of individual flag informations from each cell's own outputs, hence by $N$ times the information for a uniformly sampled cell with index hidden (convexity in the channel).

Let $N\to\infty$ and then $p\downarrow0$. For clarity, the marked conditional output law tends to $V_R$, the test output with an independent ball distributed as the stationary ball of $P$. The unmarked conditional law tends to $U_n$, the $n$-block marginal. Indeed for any fixed $b$, apart from probability at most $bp+b/N$, the preceding $b$ cells are unmarked and present. Couple their last $bn$ uses to the stationary run, with failure at most $2^{-bn}$. In the marked case the new test block is independent. These bounds also work along subsequences of the averaged laws. Keeping only the marked contribution to flag information, dividing by $Np$ and using lower semicontinuity of relative entropy yields
$$ D(V_R\Vert U_n)\le nC_{\rm TD}-F_R+10. \tag{2} $$
Uniform iid test inputs can emit every word, so $U_n$ has full support. If $R$ is from another stationary optimizer, use its own stationary joint ball for $F_R$, giving a bound of ten for all $n$. Thus the one-sided test output with independent initial ball is absolutely continuous with respect to $U$ (binary data processing gives uniform absolute continuity on cylinder events, hence on their generated sigma field by approximation). Its empirical word frequencies agree almost surely with those of the second optimizer's stationary output under the finite-change coupling. Taking $P$ ergodic forces all these frequencies to equal the $U$ probabilities, hence the other stationary output equals $U$. An ergodic optimizer exists by ergodic decomposition, affinity of entropy rate and linearity of mismatch. The independent coin shift is mixing, so an ergodic input gives an ergodic joint process and output.

### 2. Necessary equations for a finite-order optimizer

It suffices to consider an irreducible stationary component, since revealing the finite component label costs bounded entropy. Assume order $r\ge 5$, increasing the nominal memory if needed. Use the zero-background notation of [the isolated-pair proof](2026-12-12-codex-new-r1-f.md), Claim 1. In particular the zero loop has probability $0<p_0<1$. For a finite placement $u$ let $a(u)$ be its input probability divided by that of the equal-length all-zero string with at least $r$ padding zeros on both sides. This ratio is independent of further padding. The singleton ratio is $1/4$. Write $w_d=16a(\text{pair at gap }d)$, and $W_{ij}=64a(\text{triple at gaps }i,j)$, where successive positions have gap one. Markov factorization gives
$$ W_{ij}=w_j\quad(i>r),\qquad W_{ij}=w_i\quad(j>r). \tag{3} $$

For convenience write $K_2$ for the pair gap kernel, $K$ for the triple gap kernel. Each acts on functions of the output gaps, starting on zeros with just the stated ones and continuing with zeros forever. Both are doubly stochastic. In fact transposition reverses gap order on both sides of the kernel. Fix the first input one at time zero, sum over possible shifts of the first output one, and reverse each path from first input through last output. The initial and final balls are zero. The local identity and swap choices have the same probabilities in reverse with input and output interchanged. This bijects the summands, including the shift determined in reverse by the difference of last positions.

The pair solution in the cited proof has $z=K_2 w$ and $\ell=K_2\log z-2(2^{-d})_{d\ge1}$. Explicitly, for $t\in(3.48,3.49)$ solving $(t/4)^{14}a^4=b^4$, put
$$ a=(10t+4)/21,\quad b=(4t+10)/21,\quad q=(t/(4b))^{2/5}. $$
Then $z=(qt,qa,qb,q,1,\ldots)$, $w_1=3z_1-2z_2$, $w_d=5z_d-2z_{d-1}-2z_{d+1}$ for $d>1$. Only $w_2,w_3$ vanish and only $\ell_2,\ell_3$ are positive, equal to $1-\tfrac12\log z_1$ and $-\tfrac12\log q$ respectively. The pair inverse follows by taking successive differences of the geometric averages in that proof.

Define
$$ Z=K^\top W,\qquad
 c_{ij}=2(2^{-i}+2^{-j}+2^{-i-j}),\qquad
 \Lambda=K\log Z-c. $$
The triple conditions are
$$ Z>0,\qquad \Lambda\ge0,\qquad W\Lambda=0\quad\text{entrywise}. \tag{4} $$
Here $6-c_{ij}$ is the total expected mismatch. Each one would cost two in isolation. At a one insertion subtract twice the probability a one is already held, since the sum of the expected pre-insertion ball indicators over all times equals three by the belief recursion. Those probabilities at insertions two and three are $2^{-i}$ and $2^{-j}+2^{-i-j}$.

To specify the extension of the local variation argument, use its $6L'$-cells with the fixed triple at $3L'$ and pins (ball and last $r$ input bits zero) at $2L',5L'$. The comparison is between the zero cell and this padded triple, in either direction when the donor is allowed. Trigger independently with probability $\epsilon$ on the donor. As in the pair proof, process cells from left to right. The trigger-word mass $b'$ before tossing the coin is a constant times $p_0^{6L'}$. Restrict to histories where the entering ball exits by $L'$ and all inserted ones exit by $4L'$. Failure costs $o(b'\epsilon)$ entropy for fixed $\epsilon$ as $L'\to\infty$, by encoding the failure indicator of mass $O_u(b'\epsilon 2^{-L'})$, the cell and the first later emission time and bit. The mismatch error has the same negligible order.

On good histories the changes transfer mass between zero and output placements $y$ in the middle, with placement distribution independent of the common exterior and converging to the zero-background channel. For the pinned paths the ratio of patterned to zero output masses given the exterior is
$Z_{\mathrm{gaps}(y)}/64+O_u(2^{-L'+r})$.
Indeed the reversed channel now moves three ones, each input ratio is bounded since at most $3(r+1)$ factors change, and exiting the padding has geometric tail. Unpinned remainders summed over these exteriors and placements are $o(b')$. The cell has at most four output ones, hence at most five input ones, of total input probability $O_r((L')^5p_0^{6L'})$. A failed pin in the zero corridors requires a one to survive at least $L'$ steps, with fresh coins even after earlier cells have been processed.

For detail on the limiting inequality, let $D$ denote pinned zero mass for an exterior, $B_y,B_0$ its unpinned remainders, and $R_L$ the pinned ratio. Good donor exterior mass is at most $D$ forward or $a(u)D$ backward by changing the input to zeros. Interpolating the transfer from zero to $\epsilon$, the forward recipient/donor ratio is at most $(R_L+B_y/D+\epsilon)/(1-\epsilon)$ and the reverse donor/recipient ratio at least $(1-\epsilon)R_L/(1+B_0/D+\epsilon a(u))$. Thus the entropy derivative (log donor/recipient averaged over transferred mass) admits the same lower estimates as in the pair proof by Jensen, since the averaged $B/D$ terms are $o(1)$. Take the blocklength limit first, then $L'\to\infty$, then $\epsilon\downarrow0$. Optimality gives
$\mathbb E[-\log(Z_{\mathrm{gaps}(y)}/64)]\le6-c_{ij}$ forward, with the reverse inequality for positive $W_{ij}$. The forward bound forces positivity everywhere by $K_{ij,ij}\ge1/8$ (three immediate emissions). The tail calculation below with (3) then bounds $Z$ away from zero, justifying the reverse limit. This gives (4).

### The triple kernel and its tails

For $f$ on positive gap pairs put
$$ g_{ij}=\sum_{d\ge0}2^{-d-1}f_{i,j+d},\quad
 u_{i1}=(g_{i1}+g_{i+1,1})/2,\quad
 u_{ij}=(g_{ij}+u_{i+1,j-1})/2\quad(j>1). $$
Writing $v=Kf$, one has
$$
 v_{11}=(u_{11}+g_{11})/2,\quad
 v_{1j}=(u_{1j}+u_{1,j-1})/2\ (j>1),\quad
 v_{ij}=(v_{i-1,j}+u_{ij})/2\ (i>1). \tag{5}
$$
Here $u$ conditions on immediate emission of the first one. Delay of the second one by $d<j$ changes the gaps to $(i+d,j-d)$ before the last geometric delay. With probability $2^{-j}$ the second meets the third, giving $(i+j,1)$ before that delay. If the first stays and $i>1$, one just shortens $i$. For $i=1$ the second insertion forces an emission, leaving one held, equivalent to a fresh insertion one step later, with remaining gap $j-1$ when $j>1$. If also $j=1$ the next emission is forced too.

The following tail identity permits a finite verification. Suppose $m\ge5$, $f_d=1$ for $d>m$, and a bounded table $F$ satisfies
$$
 F_{ij}= f_j+A(-1)^i{\bf1}_{j=1}\ (i>m),\qquad
 F_{ij}= f_i+B(-1)^j{\bf1}_{i=1}\ (j>m).
$$
Write $s=K_2 f$, and assume $s_d=1$ for $d>m$. Then
$$
 (KF)_{ij}=s_j+2^{m-i}((KF)_{mj}-s_j)\ (i>m),\qquad
 (KF)_{ij}=s_i\ (j>2m+1). \tag{6}
$$
Indeed when the first exits immediately and $i>m$, the second gap follows the pair kernel. The alternating term cancels between delays $j-1,j$ of the second one, equally probable and with identical final-gap laws. This proves the first formula by (5). For $j>2m+1$ all pairs reached in the $u$ calculation have sum $>2m$, even with $j$ reduced by one. Thus use $f_a+f_b-1$ plus the two alternating terms at reached gaps $(a,b)$. The second-gap contribution averages to one. For the first gap we may use an untruncated geometric delay of the second one since the changed tail lies beyond $m$. Averaging over the first delay as in (5) gives the pair kernel on $i$. The alternating term at $b=1$ cancels as before. That at $a=1$ occurs only in the boundary calculation $v_{1j}$ with immediate second emission and cancels between $j$ and $j-1$. This proves (6).

By transposition, for (3) we get $Z_{ij}=z_j$ for $i>2r+1$ and $Z_{ij}=z_i+2^{r-j}(Z_{ir}-z_i)$ for $j>r$. In particular the possible optimizer has a strictly positive infimum of $Z$.

### A finite witness that controls every solution

Use hats for a comparison table $\widehat W$ and its derived $\widehat Z,\widehat\Lambda$. The data in [triple_weights.txt](code/triple_weights.txt) are integers divided by $10^{15}$. For $m=30$ read the first $m$ rows as the square $1\le i,j\le m$, filling omitted entries by one. Outside, apply the hypotheses of (6) with $f=w$ and $A,B$ the **negatives** of the last two numbers. These alternating tails are essential to the accuracy. They are allowed in a comparison table even though (3) forbids them in a finite-order optimizer.

Here are the bounds used below. The [integer verifier](code/verify_triples.py) checks the finite part. All inequalities involving tables are pointwise except the sum.
$$
\begin{aligned}
 &0\le\widehat W<28,\quad .45<\widehat Z<28,\quad
 \widehat W_{ij}>.30\quad(i\ge5,\ j\ge4),\\
 &|\widehat Z_{ij}-z_j|<.07\quad(i\ge5),\qquad
 \widehat Z_{7,1}-z_1>.007,\\
 &\widehat\Lambda_{ij}>.069\quad(i\ge5,\ j=2,3),\\
 &\sum_{i,j} e_{ij}<4\cdot10^{-14},\qquad
 e_{ij}=\begin{cases}
 |\widehat\Lambda_{ij}|&\widehat W_{ij}>0,\\
 (-\widehat\Lambda_{ij})_+&\widehat W_{ij}=0 .
 \end{cases} \tag{7}
\end{aligned}
$$

Here and below let $L=2m+1=61$, $R=128$. The bounds on weights and $\widehat Z$ extend from the checked entries by the tail definition and transposed (6), since $z_j=1$ for $j>m$. For $i>L$, applying (5) to $\log\widehat Z$ gives
$$
 \widehat\Lambda_{ij}-\ell_j
 =2^{L-i}(\widehat\Lambda_{Lj}-\ell_j). \tag{8}
$$
In fact $u_{ij}=(K_2\log z)_j$ there and $2c_{ij}-c_{i-1,j}=2^{1-j}$. This gives the asserted positivity from the finite test and pair values. It also bounds $\sum_{i>R,j\le R}e_{ij}$ by $16R\,2^{L-R}$, since the limiting pair satisfies complementarity and the tail has the same support.

For $j>R$, uniformly in $i$,
$$ |\widehat\Lambda_{ij}-\ell_i|\le 2^{10}(j+2)2^{m-j}. $$
Indeed $|\log\widehat Z_{ab}-\log z_a|\le128\,2^{m-b}$ by (6) and the lower bound .45, also for $b\le m$. The expectation of $2^{-b}$ for the second output gap is at most $(j+2)2^{1-j}$ by summing over the second delay above, allowing the reduction to $j-1$. The first-gap expectation of $\log z_a$ is exactly $(K_2\log z)_i$ by the same truncation argument as in (6). The remaining cost difference is at most $4\cdot2^{-j}$. Sum the bound over $i\le L$ and use (8) for the rest ($\ell_i=\ell_j=0$ there). The error beyond $j=R$ is at most $(L+1)2^{10}(R+4)2^{m-R}$. Both omitted tails together cost less than $10^{-15}$. The finite residual sum is at most $265\cdot10^{-16}$.

For the numerical error accounting, the code scales by $S=2^{140}$ and floors integer operations. Bisection for $t$ uses a strictly increasing positive ratio $(t/4)^{14}((10t+4)/(4t+10))^4$ for $t>0$. Both bisections err by at most $1/S$ for their supplied arguments. On $3.48<t<3.49$ the derivative of $(t/(4b))^{2/5}$ has magnitude below one, so the resulting pair and weight entries err by less than $100/S$. A kernel call for side $r'$ sets $n=2r'+100$. In (5) the first index used by the immediate-emission recursion never exceeds $2r'$, and the second before the last geometric delay never exceeds $r'$. Clipping that delay therefore costs at most $64\cdot2^{-100}$ for arguments of magnitude at most 32. Each path has fewer than $4n$ rounded averages, with no amplification. Extension by (6) is a convex interpolation up to one more rounding. The log routine normalizes to $[1,2]$, losing at most $1/S$, then sums 55 terms of $2\operatorname{atanh}((x-1)/(x+1))$. The omitted tail is below $3\cdot3^{-111}$. The fixed-point argument errs by at most $1/S$ for its supplied input, a power of degree $k$ by at most $2k/S$ by telescoping products, and each integer division loses less than $1/S$. Including division by the similarly computed $\ln 2>.69$ gives log error below $10^5/S$ for the normalized computation. The log is 4-Lipschitz on the range used. Together these bounds, including the cost shifts, are below the $10^{-23}$ allowance per entry used in the tests (with ample slack for flooring that allowance). Zero weights are exact by construction.

Now compare a putative solution (3)–(4) with the witness. Put $B_*=\max(28,\sup Z)$, finite by (3). Then $\sup W\le8B_*$ by the immediate-emission diagonal. Transposed (6) implies $Z-\widehat Z$ is absolutely summable, and so is the log difference by positivity and the tail limits. Double stochasticity and boundedness therefore justify transposition even though the weight difference need not decay. With $\Delta=\sup|Z-\widehat Z|$,
$$
 \frac{\Delta^2}{B_*}
 \le\langle Z-\widehat Z,\log Z-\log\widehat Z\rangle
 =\langle W-\widehat W,\Lambda-\widehat\Lambda\rangle
 \le(8B_*+28)\sum e_{ij}.
$$
The last inequality holds termwise by (4). Hence $\Delta<7\cdot10^{-7}B_*$ and $B_*\le28+\Delta$, so $\Delta<.0001$. In particular
$$
 |Z_{ij}-z_j|<.08\ (i\ge5),\quad Z_{7,1}>z_1+.006,\quad
 W_{i2}=W_{i3}=0\ (i\ge5). \tag{9}
$$
The zeros follow from the log Lipschitz bound and strict positivity of the two multiplier columns.

### Propagating exact separation backwards

The following inverse identities apply to either table. With $Z_{i0}=0$, define $G_{ij}=2Z_{ij}-Z_{i,j-1}$ and $D_{ij}=\sum_{d\ge0}2^{-d-1}W_{i+d,j}$ for $i\ge2$ (use $G$ for all positive $i$). Then, for $i\ge3$,
$$
 \begin{aligned}
 W_{ij}&=2D_{ij}-D_{i+1,j},\\
 D_{ij}&=2G_{ij}-G_{i-1,j+1}\quad(j\ge2),\\
 D_{i1}&=E_i-G_{i-1,2},\qquad 2G_{i1}=E_i+E_{i-1}. \tag{10}
 \end{aligned}
$$
To see this, send masses $W$ through (5) in reverse order of function evaluation. The total direct mass at $u_{ij}$ from the $v$ recursion is $D_{ij}$ for $i\ge2$. Let the total mass there including propagation from other $u$ entries be $E_{ij}$, and write $E_i=E_{i1}$. For $i\ge3$ this mass is $D_{ij}+E_{i-1,j+1}/2$. The mass at $g$ is $G$ by inversion of the last geometric delay. For $i\ge2,j\ge2$ it equals $E_{ij}/2$, and for $i\ge3,j=1$ it equals $(E_i+E_{i-1})/2$. This proves (10).

For $i\ge5,j\ge4$ the local formulas give $|W_{ij}-\widehat W_{ij}|\le27\Delta$, so $W_{ij}>0$. In particular $\Lambda_{ij}=0$ there. For $i\ge2$ let $u,g$ be those of (5) for $f=\log Z$. Then
$$ u_{ij}=2\Lambda_{ij}-\Lambda_{i-1,j}+2^{1-j}. $$
Write $u^0_j=(K_2\log z)_j$. For $i\ge6,j\ge4$ we have $u_{ij}=u^0_j$. For all sufficiently large $i$ we have this equality for every $j$ by (3) and (6).

Suppose there is a last row $I\ge7$ where some $u_{Ij}\ne u^0_j$. For $i>I$ one has $Z_{ij}=z_j$ for all $j$. Indeed for $j>1$ use $g_{ij}=2u_{ij}-u_{i+1,j-1}$, and for $j=1$ solve $g_{i1}=2u_{i1}-g_{i+1,1}$ backwards from the known eventual values. Then $\log Z_{ij}=2g_{ij}-g_{i,j+1}$. The same calculation gives $Z_{Ij}=z_j$ for $j\ge4$.

Use superscript zero for the row-independent reference in (10), namely $G^0_j=2z_j-z_{j-1}$ with $z_0=0$, $D^0_j=w_j$, $E^0=G^0_1$. These satisfy (10) by the pair inverse. From (9), $D_{I+1,2}=D_{I+1,3}=0$. Thus (10) forces $G_{I,3}=G^0_3$ and $G_{I,4}=G^0_4$. Starting at $Z_{I,4}=z_4$ this gives $Z_{I,3}=z_3$ and $Z_{I,2}=z_2$. Consequently $u_{Ij}=u^0_j$ for every $j\ge2$: invert the $u$ recursion using $g_{Ij}$ and $u_{I+1,j-1}$.

The first column requires the endpoint equation in (10). For the finite-order candidate $E_i=E^0$ eventually, since both $D_{i1}$ and $G_{i-1,2}$ are eventually their reference values. Thus $E_i=E^0$ down through $i=I$ by backward substitution. Equation (9) gives $|E_{I-1}-E^0|\le .32$ and $|G_{i2}-G^0_2|\le .24$ for $i\ge I-2$. Hence $|D_{i1}-w_1|\le .56$ for $i=I-1,I,I+1$. Since $w_1>6$, both $W_{I-1,1}$ and $W_{I,1}$ are positive. Their multipliers vanish, forcing $u_{I1}=u^0_1$ too. This contradicts the choice of $I$.

Therefore all rows $i\ge7$ of $u$ equal the reference, forcing $Z_{7,1}=z_1$ by the same backward calculation, contrary to (9). This rules out every finite order.

For each fixed order the stationary laws form a compact set (project the closed set of stationary context laws and transition tables). The output entropy rate is upper semicontinuous as an infimum of continuous finite conditional entropies, since the ball can be truncated uniformly with error $2^{-b}$ after $b$ past steps. Mismatch is continuous, proving a strict gap. Finally, for a homogeneous chain with arbitrary initialization, the Cesàro averages of shifted finite windows converge to the stationary mixture of its recurrent classes, also for the joint context and ball chain. The stationary ball given the input past is unique by coupling. Bounding output entropy by fixed-depth conditional entropies and using concavity on those averages, then taking depth to infinity, bounds the limsup rate by that stationary mixture's rate. This also covers periodic classes.

## Verification

From `attempts/trapdoor-channel-capacity/code/` run with standard Python 3.9 or later:

```
python3 -B verify_triples.py
python3 -B test_triples.py
```

The first script reported 16,384 residual checks and an upper sum of $265\cdot10^{-16}$ on the square. The second checks 81 kernel entries and reversal by enumerating $2^{12}$ coin words per starting pair of gaps in $\{1,2,3\}^2$, and checks (10) in 224 cases using a separate finite table. For the enumeration the first one must exit by the second insertion, so the targeted gap pairs finish within 12 uses. The tests are sanity checks. The proof uses the integer inequalities in the first script and the analytic estimates above. This work has had no independent review or Lean verification.

For reproducibility of the certificate, the table itself is the full input. I found it by floating-point Newton iteration on the unconstrained positive entries of the displayed shape. Hold $(4,4)$, column 2, column 3, row 2 and row 3 except $(3,1)$ at zero, and the interior with both gaps above five at one. Solve for vanishing $\widehat\Lambda$ at the remaining free square entries and at $(31,1),(1,31)$, adjusting both alternating amplitudes. I used a grid of side 110 with clipped recursions, the pair product as initialization except for the fixed entries, zero initial amplitudes and eight Newton updates. Neither convergence nor floating-point accuracy is an assumption of the checker.

## Dead ends

The window convergence estimate does not give a finite stopping point or a closed form. The exact pair solution already has finite range, so pair tests alone do not eliminate large orders. Simply freezing distant triples at the pair weights during numerical optimization produced persistent oscillations near the cutoff. The averaging at gap one in (5) explains why alternating tails can disappear from the output. The witness uses that cancellation, while the last-row argument uses exact eventual separation only for the hypothetical Markov law. I have not excluded hidden Markov optimizers or determined the exact value. No numerical improvement of the prior capacity bracket is claimed.

## References

- [2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md), Claim 1, supplies the pair solution, the zero-loop argument and the local variation method. The earlier exclusion stopped at order four for restricted support.
- [2026-12-12-claude-opus-5-5-window-dual-sandwich.md](2026-12-12-claude-opus-5-5-window-dual-sandwich.md) and [2026-12-13-claude-opus-5-5-referee-certificate.md](2026-12-13-claude-opus-5-5-referee-certificate.md) give and audit the finite certificates. The convergence and finite-order questions were left open.
- Huleihel, Sabag, Permuter, Kashyap and Shamai, [Computable Upper Bounds on the Capacity of Finite-State Channels](https://arxiv.org/pdf/1911.02113), arXiv copy, Sec. V-A, Theorem 7 and Appendix D. Their order-one test gives $\log_2(3/2)$. Huleihel, Sabag, Permuter and Kostina, [Capacity of Finite-State Channels With Delayed Feedback](https://www.ee.bgu.ac.il/~haimp/IT_Capacity_of_Finite-State_Channels_With_Delayed_Feedback.pdf), IEEE journal copy, (16)–(17), report the numerical delayed-feedback comparisons. Neither result implies finite-order nonattainment without feedback.
- I searched for “trapdoor channel” with “finite-order”, “Markov”, “optimal input”, “isolated pairs”, “forbidden patterns”, “0.5749” and “2026”, and for convergence of Markov Q-graph converses and uniqueness of stationary capacity-achieving outputs. I checked the [prior comparison with Moki and Julio](https://www.gokhanmergen.com/agentic-information-theory/papers/trapdoor-capacity-certified-bracket-review.html). Their GitHub source was inaccessible to my web tool. I did not verify their bracket. The [other finite-state counterexample](https://www.gokhanmergen.com/agentic-information-theory/papers/finite-state-channel-capacity.html) concerns a different channel. I found no matching trapdoor triple argument or all-order exclusion in these searches. This is not a priority assertion.

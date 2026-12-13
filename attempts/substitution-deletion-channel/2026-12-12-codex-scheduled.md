---
problem: substitution-deletion-channel
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The relative loss from hidden deletions in the high-deletion limit is of exact order $(1-2p)^{2/5}$ near crossover $1/2$. This matches the achievability exponent in [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md). I also obtain a uniform two-parameter estimate, including a logarithmic regime for rare deletions, and identify the linear correction for small deletion probability at fixed crossover.

## Approach

A receiver given the input can learn the deletion pattern from the noisy output. The information it learns is a capacity loss. To keep this cost small, typical surviving strings must look similar under short translations. Chaining those translations gives a second cost, a detectable excess in the squared sums of noisy signs. The key is to couple two masks so that the **same** middle string moves by a prescribed amount.

For rare deletions a different measurement works. The ambiguity in a deletion position is naturally measured by the number of sign changes crossed. Entropy bounds control how many physical positions can fit in a given range of this coordinate.

## Claims

Use signs, bits, base-two logs, $q=1-d$, $\rho=1-2p$, $c=1-h_2(p)$, and write $\Delta=\Delta(d,p)=qc-C(d,p)$ per **input** bit. All order constants in Claims 1 and 2 are absolute.

1. **[proved]** For $\rho^3\le d<1$,
$$
\frac{\Delta}{qc}\asymp (d\rho^2)^{1/5}.
$$
In particular $c-L(p)\asymp \rho^{12/5}$ as $\rho\downarrow0$, improving the previous converse of order $\rho^4$. Thus $L(p)=\rho^2/(2\ln 2)-\Theta(\rho^{12/5})$.

2. **[proved]** For $0<d\le\rho^3$ put $B=\min\{\rho^2/d,\rho^6/d^2\}$. Then
$$
\Delta=d\log B+O(d).
$$
For $\rho\le1/2$ in this range, $\Delta\asymp d(1+\log B)$. The two logarithms exchange roles at $d=\rho^4$.

3. **[proved]** For each fixed $0<p<1/2$,
$$
C(d,p)=qc-h_2(d)+d\,A(p)+o_p(d)\qquad(d\downarrow0),
$$
where the subscript denotes dependence on fixed $p$. The formula below for $A(p)$ uses two independent likelihood processes and has an explicit truncation error. Independent fair signs attain this expansion.

These are partial answers. The previous attempt gives finite approximations to $L$ with a uniform error bound. I do not get its interior values in closed form, global monotonicity of $L/c$, or the limiting coefficient of the fractional power.

## Details

### Accounting and a test for correlations

Let $D$ be the independent deletion mask on $n$ symbols, $K$ its number of deletions, $X$ the input and $Y$ the received word. Write $U_j$ for the uniform law on $j$ signs and $D_2$ for divergence in bits. Since $K$ is visible and $H(Y\mid X,D)=nq h_2(p)$,
$$
G=nqc-I(X;Y)=
\mathbb E_K D_2(P_{Y\mid K}\Vert U_{n-K})+I(D;Y\mid X,K).
\tag{1}
$$
Also $G\ge\mathbb E_D D_2(P_{Y\mid D}\Vert U_{n-K})$ by giving the receiver $D$. Finally
$$
I(D;Y\mid X,K)=nh_2(d)-H(K)-H(D\mid X,Y).
\tag{2}
$$
For every $n$, $\Delta\ge\min_{P_X}G/n$ by splitting long transmissions into blocks and revealing the output lengths. For achievability we use arbitrarily long inputs directly. By Rahmati–Duman (13), $\Delta/(qc)$ is nondecreasing in $d$, so its limit is $1-L(p)/c$.

Here is the test used twice below. For $r$ disjoint windows of length $a$ in a random sign string $W$, write $S_i$ for the sum of the signs in window $i$. Let $E$ be the divergence of the BSC output of $W$ from uniform. Then
$$
\rho^2\sum_i(\mathbb E S_i^2/a-1)
\le C_0(\sqrt{rE}+E).
\tag{3}
$$
Indeed the left side is the expectation of the sum of $T_i^2/a-1$ for the **output** sums $T_i$. Under uniform signs each term has natural log moment generating function at most $-t-\frac12\ln(1-2t)\le 2t^2$ for $0\le t\le1/4$. This follows by integrating $\exp(\sqrt{2t/a}\,Z T_i)$ over a standard Gaussian $Z$ and using $\cosh x\le e^{x^2/2}$. Comparison with the exponentially tilted uniform distribution gives the upper bound $(E\ln 2+2rt^2)/t$. Optimize up to the cutoff. The same bound holds averaged over side information with fixed $r$ and average divergence, by Jensen.

### 1. Many deletions on the relevant time scale

First suppose $\rho$ is sufficiently small. Set
$$
t=(d\rho^2)^{1/5},\quad M=1/(t\rho^2),\quad
m=t/\rho^2,\quad w=\sqrt{dM}=t^2/\rho^2.
$$
Thus $w\ge1$, $m/w=1/t$, $M/m=1/t^2$, and $M m\rho^4=1$.

**Converse.** Take three consecutive pieces of length $N=\lceil M/q\rceil$ each. Expose as side information $Z$ the middle mask and, pairing corresponding sites of the two outside pieces, the number of survivors in each pair. This determines $K$. Let $b$ count pairs with exactly one survivor and $k$ count middle survivors. The event
$$
\mathcal E=\{b\ge w^2,\ k\ge M/2\}
$$
has probability bounded below absolutely. These independent binomials have means at least $2w^2,M$ respectively, so the second moment bound $\Pr(V\ge\mathbb E V/2)\ge(\mathbb E V)^2/(4\mathbb E V^2)$ suffices.

Fix $X,Z$ on this event. The middle survivor word $W$ is fixed. Its offset in the noiseless output is a known integer plus a $\mathrm{Bin}(b,1/2)$ variable. For **any** $1\le h\le H=\lceil w/8\rceil$ we can couple two conditional masks, both with the correct law, so the two offsets differ by $h$ with probability at least $1/4$. Indeed the overlap of the binomial and its translate is at least $1-h\max_j\Pr(\mathrm{Bin}(b,1/2)=j)$ by unimodality and telescoping. The maximum is at most $1/\sqrt{b+1}$ (square the central mass and induct from even $b$ to $b+2$ using the ratio $(b+1)/(b+2)$, then use the same ratio to pass to $b+1$). For $b\ge4$ use $h\le\sqrt b/8+1$, and for $1\le b\le3$ use $h=1$ and maximum mass at most $1/2$. Match the overlapping masses, couple the residuals arbitrarily, then sample masks conditional on offsets.

Let $V_h(W)$ count disagreements $W_i\ne W_{i+h}$ on the overlap. For the two conditional BSC product laws $P,P'$ given the coupled masks, the squared Hellinger distance $1-\sum_y\sqrt{P(y)P'(y)}$ is at least $1-\exp(-\rho^2 V_h/2)$ on a successful match, by multiplying affinities. Its expectation is at most $2\ln 2$ times $I(D;Y\mid X=x,Z=z)$ by the triangle inequality through the mixture law, squaring, and $2H_{\rm Hell}^2(P,Q)\le(\ln 2)D_2(P\Vert Q)$. The coupling can depend on $x,z$. Therefore if
$$
\max_{1\le h\le H}V_h(W)>\epsilon/\rho^2,
\tag{4}
$$
the conditional information is bounded below by a positive constant for fixed $\epsilon=10^{-4}$. Since $I(D;Y\mid X,K)\ge I(D;Y\mid X,Z)$, we get $G\gtrsim1$ if (4) holds on even half of $\mathcal E$ in probability.

Otherwise on a constant-probability event, for all $1\le j<a=\lfloor m\rfloor$,
$$
V_j(W)\le \lceil j/H\rceil\epsilon/\rho^2\le 9\epsilon M.
$$
Here $V_{u+v}\le V_u+V_v$ by comparing via the intermediate sign. Use $r=\lfloor M/(2a)\rfloor$ successive disjoint windows in the middle survivors. Their sums satisfy
$$
\sum_i S_i^2\ge ra^2-4\sum_{j=1}^{a-1}V_j(W)\ge ra^2/2
$$
since $ra\ge M/3$ for small $\rho$. Condition now only on $\mathcal E$, and average (3) with the **whole mask** as side information. The lower bound on squared sums holds for at least half this conditional probability, with nonnegative sums of squares elsewhere. Thus $C_0(\sqrt{rE}+E)\gtrsim\rho^2ra$ with $E$ the conditional average full-mask divergence. Since $\rho^2 a\le1$, $E\gtrsim r\rho^4a^2\asymp1$. This again gives $G\gtrsim1$. Dividing by $3Nqc\asymp M\rho^2$ proves the converse.

**Achievability.** Use the repetition proof of Claim 2 in `2026-12-12-codex-new-r1-d.md` with block length $\ell=\lceil m/q\rceil$ and $u=\lceil M/m\rceil$ blocks per group. Write $m'=\ell q$, $M'=um'$. Conditional on counts the per-survivor loss is at most $c\rho^2m'/2$ by that proof. For clarity, each preceding observation of a repeated sign costs at most $\rho^2 c$ in the bound on redundancy of the next observation, and the expected second factorial moment of a block count is at most $(m')^2$.

Round cumulative group counts down to multiples of $w'=\lceil\sqrt{dM'}\rceil$, retaining the final remainder. The entropy per group is at most 5 bits plus a vanishing end cost, exactly as there since the count variance is $dM'$. Predict internal boundaries by adding $\lfloor jm'\rfloor$ to the rounded start and clipping at the rounded end. Expected absolute error is at most $4\sqrt{dM'}$ by the same variance bound, rounding and $dM'\ge1$. Comparing to the product of the predicted BSC rows costs at most $J_p=\rho\log((1-p)/p)$ per misassigned position. Hence
$$
\Delta/q\le c\rho^2m'/2+5/M'+4J_p\sqrt{dM'}/m'=O(ct)
$$
since $J_p=O(c)$ here. The variance factor $d$ is essential for the joint estimate.

To cover $\rho\ge\rho_0>0$, $d\ge\rho^3$, use monotonicity from $d_0=\rho_0^3$ (take $\rho_0<1$). On a two-symbol input with unequal-sign probability $v$, one survivor costs at least $vc$ conditionally, while two cost at least $1-h_2((1-\rho^2(1-2v))/2)$ by taking their product, as in the previous attempt. Either $v\ge1/4$ or the latter cost is bounded below uniformly. Both length events have positive probability at $d_0$. The trivial relative upper bound one now suffices.

### 2. Rare deletions

We can suppose $d\le1/4$, since otherwise both $\Delta$ and $d\log B$ are $O(d)$ in this range. Put $s=\lceil\rho^{-2}\rceil$, $a_0=\max(1,\lceil d/\rho^4\rceil)$, so $1/(dsa_0)\asymp B$.

**Achievability.** Repeat fair independent signs $a_0$ times and group $s$ such blocks together. If $\rho>1/2$, simply use independent bits, giving $\Delta\le h_2(d)=d\log B+O(d)$ by (1)–(2) since $B\asymp1/d$ there. Otherwise the loss when the mask is known is $O(\rho^4(a_0-1))=O(d)$ per input by the factorial moment bound above using $a_0(a_0-1)q^2$. Reveal group deletion counts to bound $I(D;Y\mid X)$ from above. Each has mean $\mu=dsa_0$ and entropy at most $(1+\mu)\log(1+\mu)-\mu\log\mu$ by comparison to a geometric law. Dividing by $sa_0$ gives $d\log B+O(d)$ since $\mu=O(1)$. Within a group predict no deletions and truncate at the known received length. Each internal boundary moves by at most the deletion count, costing on average at most $J_p s\mu$ per group in the product-row comparison. This is $O(d)$ per input. These costs bound the loss because $I(X;Y\mid D)-I(X;Y)\le I(D;Y\mid X)$.

**Converse.** Let $n$ be a power of two with $1/2<nd\le1$, and $E_0=D_2(P_{Y\mid K=0}\Vert U_n)$. By (1) we can charge both $q^n E_0$ and the information about the mask, additively. We will show
$$
H(D\mid X,Y)\le nd\log(sa_0)+O(1+\sqrt{E_0}).
\tag{5}
$$
As $q^n$ is bounded below, $H(K)=O(1)$ by the geometric comparison, and $nh_2(d)=nd\log(1/d)+O(1)$, (1)–(2) and completing the square give $G\ge nd\log B-O(1)$.

To prove (5), recursively bisect the input, providing the left deletion count whenever the parent count $j$ is at least two. The root count is visible. These data have entropy $O(1)$ given the length. Indeed $\log(j+1)\le j(j-1)$ for $j\ge2$, and the expected sum of second factorial moments at depth $l$ is at most $(nd)^2 2^{-l}$. The resulting leaves have known output segments and at most one deletion apiece.

For input $x$ set $R_i=\#\{j<i:x_j\ne x_{j+1}\}$ and $b_i=\lfloor R_i/s\rfloor$. In any leaf with one deletion at $i$, the location maximizing likelihood given $x$ and its noisy segment, say $\hat i$, obeys
$$
\Pr(|R_{\hat i}-R_i|\ge u\mid x,i,\text{leaf})\le 2 e^{-\rho^2u/2}
\qquad(u\ge1).
$$
Indeed as candidate positions move right of $i$, the likelihood ratio changes only at transitions, multiplying by independent row likelihood ratios under the true law. Its square root is a nonnegative supermartingale with expectation $(1-\rho^2)^{u/2}$ after $u$ transitions. The chance of ever reaching one from that time onward is bounded by this expectation by stopping at the first crossing (zero chance if there are fewer transitions). The same argument works to the left. Hence $b_i-b_{\hat i}$ has bounded first absolute moment and entropy by comparison with $2^{-|j|}/3$. This costs $O(1)$ per deletion. Given $b_i$ there are at most $L_i=\#\{j:b_j=b_i\}$ possible positions, counting even outside the leaf. Thus the remaining entropy is at most $d\sum_i\mathbb E\log L_i$ by independence of the mask.

Here is the needed length bound, for $I$ uniform on $[n]$ independently of $X$:
$$
\mathbb E\log L_I\le\log(sa_0)+O(1+\sqrt{E_0}).
\tag{6}
$$
Partition $[n]$ into full consecutive windows of size $a$, discarding the remainder. A bin of length at least $4sa$ contains at most $s-1$ internal transitions. After losing less than $2a$ sites at its ends and at most $(s-1)a$ to windows with transitions, at least half the bin is covered by full constant windows. By (3) on the no-deletion law, with $r=\lfloor n/a\rfloor$, each constant window contributing $a^2$ to the squared sum,
$$
\Pr(L_I\ge4sa)
\le 2/a+C_1\left(\sqrt{\frac{E_0}{n a\rho^4}}+\frac{E_0}{n\rho^2}\right).
$$
Sum these tail bounds at $a=2^j a_0$, $j\ge0$, up to $4sa\le n$. The first two terms sum to $O(1+\sqrt{E_0})$ since $na_0\rho^4\ge1/2$. Cap the last term at one and bound it by $O(\sqrt{E_0/(n\rho^2)})$. There are at most $O(\log(2+n\rho^2))$ terms, none unless $n\rho^2\ge 4$. This proves (6), hence (5).

For the two-sided order statement in Claim 2, large enough $\log B$ is covered by the additive result. For bounded $\log B$ and $\rho\le1/2$, compare with $d'=\rho^3/F$ for a sufficiently large absolute $F$. Indeed $B\ge\rho^3/d$, so $d'\le d$, and $\log B'$ is large enough that $\Delta(d',p)\gtrsim d'$. Monotonicity of $\Delta/q$ and $q\ge7/8$ give the assertion.

### 3. Linear term at fixed crossover

Define two independent walks $P_j^+,P_j^-$ starting at one and multiplying at each step by an independent copy of
$$
V=\begin{cases}
1 &\text{with probability }1/2,\\
p/(1-p)&\text{with probability }(1-p)/2,\\
(1-p)/p&\text{with probability }p/2 .
\end{cases}
\qquad
A(p)=\mathbb E\log\left(1+\sum_{j\ge1}(P_j^++P_j^-)\right).
$$
Truncation at $J$ incurs error at most $4\beta^{J+1}/((1-\beta)\ln 2)$, where $\beta=\mathbb E\sqrt V=(1+\sqrt{1-\rho^2})/2<1$, by $\ln(1+x)\le2\sqrt x$ and subadditivity of the square root.

For a single uniform deletion in a block, its conditional entropy given input and output is the expected logarithm of the sum of candidate-to-true likelihood ratios (including the true term one). For fair independent input the two sides have precisely these walk laws stopped at the ends. Indeed adjacent sign differences are independent fair bits, and each step uses a different flip. Thus the block entropy tends to $A(p)$ as block length grows, by the tail estimate and vanishing boundary fraction for fixed $J$. For i.i.d. input the divergence in (1) vanishes. Giving all deletion counts in fixed length $b$ blocks lower bounds $H(D\mid X,Y)$ by the contributions of their single-deletion events alone, since the blocks then separate. Their frequency per input site is $dq^{b-1}$. Taking transmission length to infinity, then $d\downarrow0$, then $b\to\infty$ proves achievability by (2).

**Converse.** Fix $R>1$, put $l=\lceil\log(1/d)\rceil$, $b=l^5$, $a=l^2$, and take $n=b\lceil R/(bd)\rceil$. For a maximizing input $G\le nh_2(d)$ by comparison to i.i.d. signs, hence $E_0=O_R(l)$ since $q^n\to e^{-R}$. We show
$$
H(D\mid X,Y)\le nd(A(p)+o(1))
\tag{7}
$$
for fixed $p,R$. Here and below estimates may depend on them.

Two consequences of this divergence bound will be useful. In any family of disjoint length-$k$ windows, average total variation of their no-deletion noisy marginals from uniform is $O(\sqrt{E_0/f})$ for $f$ windows, by subadditivity of entropy and Pinsker. For all length-$k$ windows, $k\le b+1$, the average is $O(\sqrt{k E_0/n})$ by grouping starts modulo $k$. At fixed $k$ this also implies vanishing average variation of the **input** marginals by invertibility of the finite BSC matrix. Further, the average probability of at most $(k-1)/4$ transitions in the input windows is at most
$$
C_p e^{-c_p k}+O(\sqrt{E_0/f})
\tag{8}
$$
for the disjoint family, with the analogous replacement for all starts. Indeed test whether the sum of adjacent output products exceeds $\rho^2(k-1)/4$. Under uniform signs its upper tail is exponentially small. For a fixed input with so few transitions its expectation is at least $\rho^2(k-1)/2$ and the lower tail is exponentially small by bounded differences in the independent flips (each changes the sum by at most four). This proves (8).

Use the entropy chain rule on successive block masks, conditioning on the previous masks as well as $X,Y$. The start of the current output segment is then known. First bound the entropy of its deletion count. For each block except the last, estimate zero versus one deletion by testing the $a$ output signs starting at the nominal start of the **next** block assuming zero current deletions. With no deletion among the next $a+1$ inputs, the two predictions are the first $a$ and the shifted $a$ signs of that next block passed through the BSC. If there are fewer than $a/4$ transitions there, guess zero. Otherwise use maximum likelihood, with error at most $\exp(-\rho^2a/8)$ from the product affinity. Missing observations can be handled arbitrarily on the exceptional events. For the last block the count is known from total length. Thus the average error probability is at most
$$
O((bd)^2+ad)+O(e^{-c'_p a})+
bd\,O(e^{-c_p a}+\sqrt{b E_0/n})=o(bd/l)
$$
by (8) on disjoint windows and independence of the count and input. In particular, poor windows cost an error only when there is a deletion, apart from the listed exceptional events. Fano's bound $h_2(P_e)+P_e\log b$, averaged by concavity, is $o(bd)$ per block.

Given the count, retain just $X$ and the isolated segment to upper bound remaining entropy. Counts of two or more cost at most $O((bd)^2\log b)$ on average per block since $\log\binom bj\le j\log b$. For one deletion, truncate the log likelihood sum at distance $J$. For fixed $J$ the average converges to the truncated walk expectation by local input convergence, as the fraction within $J$ of block edges vanishes and the truncated log is bounded. At distance $j$ each candidate's expected square-root likelihood ratio given the input and true position is $(1-\rho^2)^{v/2}$ with $v$ the number of intervening transitions. Averaging over blocks and uniform true positions, counting absent candidates as zero, bounds this by $O(e^{-c''_p j}+\sqrt{(j+1)E_0/n})$ by (8) over all starts. The second errors sum to $O(b^{3/2}\sqrt{E_0/n})=o(1)$. The same log tail inequality used above now permits $J\to\infty$. Thus the average single-deletion entropy tends to $A(p)$, proving (7).

Finally $H(K)\le\log(e(1+nd))$ by geometric comparison. Apply (1)–(2), divide by $nd$, take $d\downarrow0$ first and then $R\to\infty$ to remove this count overhead. This gives Claim 3.

Two checks on this coefficient follow from the proofs. First, $A(p)=\log(1/\rho^2)+O(1)$ uniformly as $\rho\downarrow0$, by comparing Claims 2 and 3 with $d\downarrow0$ **first** at each $p$. Second, restricting the walk sum (including the initial one) to sites in the true run gives exactly the length of that run. For a fair two-sided sequence this length has mass $j/2^{j+1}$ at $j$ by counting the $j$ possible offsets. All further likelihoods are positive for $p>0$, so
$$
A(p)>\sum_{j\ge1}j 2^{-j-1}\log j.
$$
This strictly improves the linear term obtainable by subtracting $qh_2(p)$ from the pure-deletion expansion.

## Verification

Run `python3 -B attempts/substitution-deletion-channel/code/check_shift_and_likelihood.py` from the repository root. The [integer checks](code/check_shift_and_likelihood.py) passed for binomial overlap through $b=512$, shift chaining, squared sums and bin coverage on all binary words of lengths 1 through 12, and the entire joint law of likelihood increments for every single-deletion position through length 7 at $p=1/10,1/4,4/9$. The last comparison enumerates every input and noisy output and uses the direct Hamming distances to all candidate traces. These are finite cross-checks. The asymptotics rely on the arguments above. No independent review or Lean verification is claimed. The Markdown problem has `lean_status: pending` and no paired statement in `lean/InfoTheory/Problems/` at this revision.

## Dead ends

Direct comparison of optimizers at two crossovers stalls in (1). Extra flips reduce both the output divergence and the information about the mask, but the benchmark $c$ also decreases. Ordering the unnormalized terms does not order their ratios to $c$. The two-piece estimates determine the endpoint order without resolving that comparison.

Independent mask draws give a lower bound involving the **truncated** Hamming distance through Hellinger affinity. Replacing that by the mean Hamming distance would reverse the effect of saturation. Coupling equal middle masks with a selected offset permits the truncation *after* maximizing over shifts. In the rare regime that coupling loses power because almost every pair can have offset zero. Counting transitions and charging long bins against the no-deletion output law avoids this problem.

## References

I checked the only previous attempt, `2026-12-12-codex-new-r1-d.md`, especially Claims 1–3. Searches included “deletion substitution channel capacity high substitution noise asymptotics”, “high deletion 2026”, “small deletion fixed substitution probability first order constant” and “noisy synchronization d log d”. I did not find the matching high-noise converse, the joint logarithmic estimate or the fixed-crossover likelihood coefficient in the sources below. This search does not establish priority.

- M. Rahmati and T. M. Duman, [Upper Bounds on the Capacity of Deletion Channels Using Channel Fragmentation](https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf), IEEE Trans. Inf. Theory, 2015, Sec. III-C, (13). This gives the normalized monotonicity in $d$ used above.
- A. Aghajan and T. M. Duman, [Lower Bounds on Deletion Channel Capacity in the High-Deletion Regime via Channel Composition](https://arxiv.org/pdf/2611.36585), November 2026 preprint, Corollary 8. Its all-$d$ lower bound (13) divided by $q$ tends to $-0.4043$ as $p\uparrow1/2$. The previous attempt obtains the leading term and the achievability half of the endpoint order here.
- M. Kazemi and T. M. Duman, [Characterization of Deletion/Substitution Channel Capacity for Small Deletion and Substitution Probabilities](https://arxiv.org/pdf/2503.02545), 2025 preprint, Theorem 3. Its entropy-scale estimate treats both probabilities going to zero. Claim 3 keeps $p$ fixed and resolves the order-$d$ term.
- M. Rahmati and T. M. Duman, [Bounds on the Capacity of Random Insertion and Deletion-Additive Noise Channels](https://arxiv.org/pdf/1101.1310), v4, Lemma 1 and (23), and Y. Kanoria and A. Montanari, [Optimal Coding for the Binary Deletion Channel With Small Deletion Probability](https://ykanoria.github.io/Deletion_paper.pdf), IEEE Trans. Inf. Theory, 2013, Theorem I.1. Combining (23) with that pure-deletion expansion gives the run-only comparison following Claim 3.

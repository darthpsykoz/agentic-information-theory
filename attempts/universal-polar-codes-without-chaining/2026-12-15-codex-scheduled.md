---
problem: universal-polar-codes-without-chaining
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For the equal-capacity BSC/BEC pair, the optimal SC compound gap has **kernel-size exponent one** at every fixed capacity. It is of order $1/\ell$ for every rational capacity and Lebesgue-almost every capacity. This improves the $\ell^{-1/2}$ order for typical kernels established in `2026-12-12-codex-new-r1-g.md` and gives a converse uniform over all binary kernels. The finite-blocklength complexity question remains open.

## Approach

A dense random transform concentrates the transition into a narrow band whose width depends on the channel dispersion. Instead, send the entropy of $b$ input bits per time step into $b$ output streams, in order, by a time-invariant causal linear map. Read **one whole stream at a time**. Only one stream should have intermediate entropy, with almost constant bit entropies there. This deliberately leaves a positive fraction of intermediate channels. On iterating the same kernel, their fraction falls geometrically.

For the converse, suppose all prefix losses are small. A quantitative more-capable comparison and the product variance inequality then force each coordinate to be either almost completely predictable from the other outputs or almost unpredictable. One parity constraint cannot move two coordinates across this divide. The first genuine mixing step moves none.

## Claims

Use standard SC with a fixed tie bit or independent fair ties as in `2026-12-12-codex-new-r1-g.md`. Set $H=1-C$, $0<C<1$, and $g_\ell=C-R_{\rm SC}(\ell,C)$ for the pair. Write $\|z\|$ for distance to the nearest integer.

1. **[proved]** There is $c_C>0$ such that $g_\ell\ge c_C/\ell$ for all $\ell\ge2$.
2. **[proved]** For integers $b\ge2$, $\ell\ge b+2$, $J\ge1$ with $\|b^jH\|>0$ for $1\le j\le J$,
   $$
   g_\ell\le b^{-J}+\frac{K b}{\ell}
   \left(1+\sum_{j=1}^J\frac{b^{1-j}}{\|b^j H\|}\right)
   $$
   with an absolute $K$. A single $\ell$-square kernel is used at every level.
3. **[proved]** For each fixed $C$, $g_\ell=\ell^{-1+o(1)}$. If the infinite series in Claim 2 converges for some $b$, then $g_\ell=\Theta_C(1/\ell)$. This includes all rational $C$ and almost every $C$.

## Details

### SC facts used throughout

Write $S$ for the BSC and $E$ for the BEC. Entropies and rates are in bits. For a BMS channel $W$ let $x(W)$ be its conditional input entropy under fair input. At one level take uniform $X$, $U=XG^{-1}$ and channel output $Y$. The child entropies are $H(U_i\mid U_{<i},Y)$, summing to $\ell x(W)$. For any depth, average child quantities over the uniform path. The tensor recursion holds in natural order because earlier input rows are known invertibly and all later rows are summed over. See the SC bookkeeping in `2026-12-12-codex-new-r1-g.md`, also reviewed in `2026-12-12-claude-opus-5-5-referee-large-kernel.md`.

In particular the common rate is bounded above by the average minimum of the two child capacities at any depth. Indeed each selected bit's true-prefix MAP error is at most the block error under the stated ties, by linear symmetry even with frozen zeros. Binary Fano and conservation in each subtree give the bound. At depth one, half the $\ell^1$ distance between the entropy vectors divided by $\ell$ is therefore a lower bound on the gap. This dominates any absolute prefix entropy difference divided by $\ell$.

For a polarizing kernel the gap equals the limit of half the mean absolute difference of the two path entropies. To see achievability, use Korada–Şaşoğlu–Urbanke (KŞU), Definition 10 and Theorem 14, at any positive exponent below the kernel exponent. At depth $m$ the indicator of $Z\le 2^{-(\ell^m)^\beta}$ differs in mean absolute value from the path capacity by $o(1)$ for either channel. On this event entropy tends uniformly to zero by the MAP bound and Fano, and the event probability tends to $C$. Intersect the two sets and use the SC union bound. The mean absolute difference has a limit by conditional Jensen and boundedness. Taking a strict rate slack and filling finitely many initial depths implements the stated supremum.

### 1. A strict comparison for linear codes

For uniform input $X$ on a binary linear code of length $n$, put
$$
D_W=nC-I(X;Y_W).
$$
For prefix length $r$ take the code $U_{\le r}=0$ with $n=\ell$. Then
$$
D_W=I(U_{\le r};Y)=r-H(U_{\le r}\mid Y)
$$
on the right under unrestricted fair inputs, since conditioning on any prefix gives a translate of the code and all translates have the same mutual information. Thus $D_S-D_E$ is the prefix difference with the BEC entropy first. We will use **all** the prefix codes, including the trivial endpoints.

**Interpolation.** Use signs for bits. A BMS use here reveals a random reliability $R$ independent of the input, then a sign $Z$ with mean $RX$. Put
$f(t)=1-h_2((1-t)/2)$, so $S$ has constant reliability $t\in(0,1)$ with $f(t)=C$. For $v\in[t,1]$ let $Q_v$ have reliability $v$ with probability $C/f(v)$ and zero otherwise. Its mutual information at input mean $a$ is $C-Cf(va)/f(v)$. It increases with $v$. In fact
$$
f(z)=\sum_{k\ge1}\frac{z^{2k}}{(2k)(2k-1)\ln 2}
$$
by integration, and the ratio $f(va)/f(v)$ averages $a^{2k}$ under weights that shift to larger $k$ as $v$ increases (monotone likelihood ratio). For fixed $u=(1+t)/2$ the gain from $t$ to $u$ is at least $\kappa_C a^2(1-a^2)$, $\kappa_C>0$. Indeed in the double sum for $f(ta)f(u)-f(ua)f(t)$ pair terms with indices $k<l$. Each is nonnegative with factor $(t^{2k}u^{2l}-t^{2l}u^{2k})(a^{2k}-a^{2l})$, and $(1,2)$ suffices. Thus one may take
$$
\kappa_C=\frac{C(t^2u^4-t^4u^2)}{24(\ln 2)^2 f(t)f(u)}.
$$

Let $W_\lambda$ be the flagged mixture of $S$ and $Q_u$ with weight $\lambda$ on $Q_u$. Then $D_S\ge D_{W_\lambda}\ge D_E$ by replacing one channel at a time conditional on all other outputs. With $m_i=\mathbb E[X_i\mid Y_{-i}]$ under $W_\lambda^n$,
$$
-\frac{d}{d\lambda}D_{W_\lambda}\ge \kappa_C\sum_i \mathbb E[m_i^2(1-m_i^2)].
$$
Indeed the flagged mutual information is multi-affine in the individual mixing weights, and a single partial derivative is precisely the expected single-use gain with prior mean $m_i$.

Let $\Delta$ be the maximum $D_S-D_E$ over the prefix codes. Write $A(\lambda)$ for the sum on the right without $\kappa_C$. On $[1/4,3/4]$ its integral for each prefix is at most $\Delta/\kappa_C$, so at some $\lambda_*$ depending on that prefix, $A(\lambda_*)\le 2\Delta/\kappa_C$. Work on this interval. In particular $R\le u<1$ and the original BSC flag has probability at least $1/4$.

**Concentration of extrinsic estimates.** Write $a_i=\mathbb E m_i^2$. We show uniformly in $i$ that
$$
a_i(1-a_i)\le M A(\lambda),\qquad M=\frac{16}{c(1-t)t^2(1-u)^2},\qquad c=\left(\frac{1-t}{1+t}\right)^2.
$$
By linear symmetry under each codeword sign flip, $\mathbb E[m_i\mid X]=a_i X_i$ (use $\mathbb E X_i m_i=a_i$), and $\mathbb E[m_i^2\mid X]=a_i$. Apply the product variance inequality conditional on the transmitted vector to $m_i$, then average. For each resampled $j\ne i$ the conditional variance contribution is at most $\mathbb E(m_i-\mathbb E[X_i\mid Y_{-i,-j}])^2$, by using this predictor independent of the resampled output given the others and $X$.

Given $Y_{-i,-j}$ write $a,b'$ for the two conditional means of $X_i,X_j$ and $k$ for their conditional covariance. Adding output $j$ changes $a$ by $R_j Z_j k/(1+R_j Z_j b')$, bounded in absolute value by $O_C(|k|)$. Conversely on the BSC flag at $i$, the two possible $m_j$ are
$b'\pm tk/(1\pm ta)$, each with conditional probability bounded below, separated by at least $2t|k|$. For each, $1-m_j^2\ge c(1-(b')^2)$ with $c$ as above, since both posterior sign probabilities are at least $(1-t)/(1+t)$ times their priors. If $|b'|\le1/2$, the separation bounds the conditional mean of $m_j^2(1-m_j^2)$ below by a constant times $k^2$. If $|b'|>1/2$, Jensen on that flag gives mean square at least $(b')^2$, and $k^2\le1-(b')^2$. In both cases the conditional lower bound is at least $c(1-t)t^2 k^2/16$, since each BSC sign including its flag has probability at least $(1-t)/8$. The squared change above is at most $k^2/(1-u)^2$. This proves the variance bound after summing.

**A common test channel for every prefix.** The same estimates give
$$
|a_i'(\lambda)|\le M A(\lambda).
$$
Indeed $a_i$ is multi-affine in the flag probabilities outside $i$. In the $j$-th partial derivative, given $Y_{-i,-j}$, either choice of channel at $j$ gives expected squared updated mean equal to $a^2$ plus the expected squared change, by the tower property. The difference between these two nonnegative expected squares is bounded in magnitude by $k^2/(1-u)^2$, already charged above to the $j$-th summand of $A(\lambda)$. Integrating from $\lambda_*$ to $1/2$ and using that $a(1-a)$ is 1-Lipschitz on $[0,1]$ now gives at **the same** $W_{1/2}$ for all prefixes and indices
$$
a_i(1-a_i)\le 3M\Delta/\kappa_C.
$$
No union bound over prefixes was used.

**Counting.** Set $\epsilon=\min(t^2/128,(1-u)/32)$ and suppose $\Delta<\kappa_C\epsilon/(6M)$. Then every $a_i$ is either below $\epsilon$ or above $1-\epsilon$. Call the latter coordinates known. Passing to the next prefix code is equivalent to revealing one more parity $P$ of the current uniform codeword. The moments with that extra observation agree with those in the zero-parity subcode by coset symmetry. Hence known coordinates stay known by conditional Jensen.

At most one new coordinate becomes known per step. Otherwise take two such coordinates $i,j$ and put $V=Y_{-i,-j}$. Before the step their conditional means $a,b'$ given $V$ have mean squares at most $\epsilon$ by Jensen. Their conditional covariance $k$ satisfies $\mathbb E k^2\le 4\epsilon/t^2$. Indeed the squared change in the first mean on adding output $j$ has expectation at most $\epsilon$ by orthogonality. Given $V$, on the original BSC flag of probability $1/2$ the conditional expectation of this squared change is $t^2 k^2/(1-t^2(b')^2)$.

Thus $H(X_i,X_j\mid V)>1.8$. In detail, at each $V$ the chi-squared divergence from the uniform pair is $a^2+(b')^2+(k+ab')^2$ by the sign expansion. Its expectation is at most $4\epsilon+8\epsilon/t^2$, and dividing by $\ln 2$ upper bounds the entropy deficit by $\ln x\le x-1$.

After revealing $P$, each bit has MAP error at most $1/64$ even given just $(V,P)$. For $i$, the mean square of its posterior mean given $(V,P,Y_j)$ exceeds $1-\epsilon$, so its error is at most $\epsilon/2$ by $|m|\ge m^2$. Removing $Y_j$ costs at most a factor $1/(1-u)$ in error, since every likelihood is at least $1-u$ times the fair-input output law, also after averaging over $X_j$ given $X_i,V,P$. The other bit is symmetric. Thus $H(X_i,X_j\mid V,P)\le 2h_2(1/64)<0.3$ by Fano, impossible for one binary $P$.

The initial count is zero and the terminal count is $\ell$. Every step must therefore add one. But until the first parity involving at least two still free coordinates, the constraints just fix individual coordinates. At that first mixing step the new extrinsic means on the parity support have magnitude at most $u$ (products of the other reliabilities), and the other free means are zero. Since $u^2<1-\epsilon$, no coordinate becomes known. If there is no mixing step, every child is equivalent to the original channel and the common rate is zero, as in the prior attempt. This proves Claim 1 with $c_C=\min(C,\kappa_C\epsilon/(6M))$ by the SC prefix bound.

### 2. Construction and entropy estimates

Put $T=\lfloor(\ell-2)/b\rfloor$. On $bT$ coordinates group the physical bits into independent uniform columns $X_s$ of size $b$, $1\le s\le T$. Form
$$
V_s=\sum_{q=1}^s B_{s-q}X_q
$$
over the binary field, with $B_0$ uniform invertible and the later $b$-square matrices independent uniform with independent entries. List the components of $V$ **by stream first**, in increasing time within each stream. This is an invertible map from $X$ to the SC input bits. On the remaining $L=\ell-bT\in[2,b+1]$ positions append identity coordinates and finally the self-inverse Arıkan pair. Take $G$ inverse to the resulting map in row convention. The last row has weight two, so the kernel polarizes with positive exponent by KŞU. All operations are internal to a single kernel, with ordinary zero freezing and one SC order.

Fix a finite-output BMS channel of entropy $x$ and assume $bx=r+z$, $r$ integral and $0<z<1$. Let $F_k(s)$ denote the entropy of the first $k$ streams through time $s$ given all corresponding physical outputs through $s$, with matrices fixed. Write
$$
d_s=rs-F_r(s),\qquad e_s=bxs-F_{r+1}(s).
$$
Both are nonnegative and nondecreasing. For $d_s$ use the maximum $r$ bits added per time. For $e_s$ use the residual entropy of the physical inputs given the streams and outputs. Revealing an initial segment of physical inputs leaves the same problem on the suffix by time invariance. Set $D=d_T+e_T$.

**From totals to individual bits.** The bit entropies within every stream are nondecreasing in time. In the entropy at time $s+1$ reveal the first physical column. Subtract its known contributions and shift, obtaining the entropy at $s$ with horizon $T-1$, at least that with horizon $T$ since the extra outputs and earlier streams at time $T$ can only help. In particular let $v_s$ denote the bit entropies of stream $r+1$. For every $k$,
$$
\sum_{s\le k}v_s
\ge F_{r+1}(k)+F_r(T-k)-F_r(T)
\ge kz-D .
$$
The first bound expands the joint entropy of the first $r$ streams and the first $k$ bits of the next one. For the remaining times condition further on all first $k$ physical columns. The second uses the definitions. Therefore the sum of negative deviations from $z$ is at most $D$, since they form a prefix. The total signed deviation is $d_T-e_T$. The first $r$ streams have total shortfall $d_T$ from ones and the trailing streams have sum $e_T$. Consequently the full stream vector differs in $\ell^1$ by at most $4D$ from
$$
(\underbrace{1,\ldots,1}_{rT},\underbrace{z,\ldots,z}_{T},
  \underbrace{0,\ldots,0}_{(b-r-1)T}).
$$

**Uniformity in channel shape.** For a given matrix realization and entropy $x$, both $d_T,e_T$ are maximized at the BSC of entropy $x$. Indeed the BSC is least capable at fixed capacity (Geng et al., Corollary 1). Replacing one coordinate conditional on all others extends the mutual information ordering to every input code. Apply the prefix identity from part 1 to the first $k$ streams with $n=bT$ and capacity $1-x$. Higher code mutual information gives higher $F_k(T)$. Thus the same BSC cost, written $D_G(x)$, covers even synthetic channels depending on $G$.

**Expected cost.** We prove
$$
\mathbb E_G D_G(x)\le K_1 b/\min(z,1-z).
$$
A difference with first nonzero column at time $q+1$ vanishes in the first $k$ streams with probability at most $2^{-k(T-q)}$. The instantaneous image is uniform nonzero, and each later time uses a fresh matrix acting on that same nonzero column.

Given the true input and output, let $S_q$ be the posterior surprisal of the first $q$ physical columns, $S_0=0$. Let $M_k$ be the posterior mass of all inputs matching the realized first $k$ streams, so $F_k(T)=\mathbb E[-\log_2 M_k]$ for fixed matrices. Grouping alternatives by first difference gives
$$
\mathbb E_G M_k\le 2^{-S_T}+\sum_{q=0}^{T-1}2^{-S_q-k(T-q)}.
$$
Concavity of the logarithm applied conditionally therefore gives
$$
\mathbb E_G d_T\le\mathbb E\log_2\sum_{q=0}^T 2^{rq-S_q},
\qquad
\mathbb E_G e_T\le\mathbb E\log_2\sum_{q=0}^T 2^{S_T-S_q-(r+1)(T-q)}.
$$
For the second bound use $\mathbb E S_T=bxT$. In either sum, reversing the columns if necessary, the exponents form a random walk $Z_j$ starting at zero with mean increment $-\delta$ for $\delta=z$ or $1-z$. Centered increments have log moment generating function at most $K_2 b\theta^2$ for $|\theta|\le c$ with absolute constants. Indeed each bit surprisal has tail at most $2^{1-t}$ at $t\ge0$ by counting its two posterior masses, so the centered exponential Taylor remainder is uniformly bounded by a constant times $\theta^2$ near zero. Add the independent bit bounds.

With $\theta=c'\delta/b$ sufficiently small, $\exp(\theta(Z_j+j\delta/2))$ is a nonnegative supermartingale starting at one. Stopping at the first crossing gives expected maximum of $Z_j+j\delta/2$ at most $1/\theta$ by integrating the exponential tail. The log sum is bounded by this maximum plus $\log_2(1/(1-2^{-\delta/2}))$. This proves the expected cost bound independently of $T$.

**Reusing the kernel.** At a node with ideal entropy $x$ as above, propagate the displayed ideal vector on the stream part and put zeros on the $L$ extra positions. The one-step absolute error in sum is at most $4D_G(x)+L$ for an actual channel of entropy $x$. For an actual channel of entropy $y$ add at most $\ell|y-x|$. Indeed one can change the channel to entropy $x$ by flagged occasional perfect revelation or erasure. Degradation orders all child entropies in the same direction and their sum difference is exact. At an ideal endpoint propagate that endpoint everywhere, which costs only the inherited error by conservation.

Starting at $H$, at level $j-1$ only a fraction $(T/\ell)^{j-1}$ of paths are interior, with common ideal entropy $x_{j-1}=\{b^{j-1}H\}$ (fractional part). Thus at depth $J$ the mean absolute error for either actual channel is at most
$$
\sum_{j=1}^J (T/\ell)^{j-1}
\frac{4D_G(x_{j-1})+L}{\ell}.
$$
After this depth, at endpoint nodes the mean distance to the endpoint stays unchanged in every deeper subtree. At interior nodes bound the difference between channels by one. The SC limit formula and triangle inequality therefore bound the gap by the last display plus $b^{-J}$. Average over the **one** matrix draw, use $T/\ell\le 1/b$, and take a realization at most the mean. This proves Claim 2.

### 3. Choice of radix

If the series converges let $J$ tend to infinity in the bound on the optimum. For $H$ rational with reduced denominator $q$, any $b$ coprime to $q$ works since the distances are at least $1/q$. For any fixed $b$, the sets $\|b^j H\|<b^{-j/2}$ have summable Lebesgue measures, so Borel–Cantelli gives convergence almost everywhere after excluding the countably many exact hits.

Finally fix irrational $H$ and any $0<\eta<1$. Take $J=\lceil1/\eta\rceil$. The vectors $(bH,b^2H,\ldots,b^J H)$ are equidistributed modulo one as the integer $b$ varies. Indeed each nonzero integer linear combination has irrational leading coefficient, so its exponential sums have vanishing normalized mean by Weyl's polynomial theorem (equivalently induct on degree by van der Corput differencing, starting with a geometric sum). Apply the torus Weyl criterion. Thus for every sufficiently large $\ell$ some $b$ between $\ell^\eta$ and $2\ell^\eta$ has all fractional parts in $[1/4,3/4]$, by subtracting the counts through the two endpoints. Claim 2 gives $O_{C,\eta}(\ell^{-1+\eta})$. Claim 1 finishes the proof.

## Verification

The catalog entry has `lean_status: pending`. I found no corresponding module in `lean/InfoTheory/Problems/`. These are mathematical proofs against the written question, unrefereed and without Lean certification.

Run `python3 attempts/universal-polar-codes-without-chaining/code/scheduled_streams.py` from the repository root. This standard-library check uses exhaustive finite sums in floating point. It checks within-stream monotonicity, the prefix bound and the profile error for 8,192 cases. For $(b,T)=(2,3)$ it uses all invertible initial blocks and all subsequent blocks. For $(3,2)$ it uses the identity initial block and all subsequent blocks. The BSC crossovers are $0.04,0.09,0.19,0.28$ with matching BECs.

At $t=1/2$ it traverses all 20,160 ordered bases in dimension four (18,624 mixing), caching the 66 distinct nonzero prefix spaces. It compares the mixture derivatives of the extrinsic second moments with central differences at $1/2$ of step $10^{-5}$, checks monotonicity under adjoining a parity and tests the counting argument with illustrative thresholds $0.01,0.99$. The minimum over mixing bases of the largest prefix entropy difference was about $0.0099500508$ bits. These checks only exercise finite identities and examples. They do not certify the asymptotics or provide the uniform converse constant.

## Dead ends

- A repeated pair of coordinates in a prefix code alone gives no uniform comparison. In a long repetition code the other observations can already reveal the bit with high probability. Nor does a uniform $o(1)$ bound on each coordinate's posterior uncertainty justify summing it over a growing code. The common-mixture derivative bound and the count of newly predictable coordinates avoid both issues.
- A radix with $b^jH$ integral hits zero drift in the walk estimate. The proof gives no uniform $O_C(1/\ell)$ for arbitrary exceptional irrationals, and no optimal leading constant.
- A large kernel can have expensive SC likelihoods. The argument first fixes $\ell$ and then takes tensor depth to infinity. It gives no compound finite-blocklength exponent with uniform $O(N\log N)$ cost for growing kernels. The last intersection argument is for the specified pair, without a claim for the continuum of BMS channels.

## References

- Prior files `2026-12-12-codex-new-r1-g.md` and `2026-12-12-claude-opus-5-5-referee-large-kernel.md`. These give the typical-kernel coefficient, strict loss for each fixed kernel, and the account of [Hassani's thesis](https://doi.org/10.5075/epfl-thesis-5706), Section 5.5. I rely on those files for the thesis history.
- [Hassani, Korada and Urbanke, Theorem 5](https://arxiv.org/pdf/0907.3291) gives the subtree comparison for the binary transform. [Hassani and Urbanke, Section V, especially the polar view of chains](https://arxiv.org/pdf/1307.7223) align incompatible sets by matching indices across blocks. Here the time ordering is built into an invertible kernel with no matched information sets.
- [Korada, Şaşoğlu and Urbanke, Theorem 14 and Definition 10](https://arxiv.org/pdf/0901.0536) for KŞU polarization. [Guruswami, Riazanov and Ye, Theorem 5.3](https://arxiv.org/pdf/1911.03858) treats a random-code transition for a given channel.
- [Geng, Nair, Shamai and Wang, Corollaries 1–2](https://arxiv.org/pdf/1001.2062) for the BMS more-capable extremes. [A Quantitative Version of More Capable Channel Comparison](https://arxiv.org/pdf/2401.14214), Section 2, treats additive slack in channel ordering. The lower bound here uses a rigidity argument along an entire flag of subcodes.
- [Sukhavasi and Hassibi, time-invariant ensemble](https://arxiv.org/pdf/1102.3526) uses causal Toeplitz checks for anytime reliability. [Convolutional Polar Kernels](https://arxiv.org/pdf/2008.11611) studies polarization behavior of a different recursive family. The distinction here is stream-major SC order and simultaneous control of the entropy deficit and residual entropy around one fractional stream.
- Novelty search included “compound polar codes universal kernels dispersion BMS”, “polar codes universal compound capacity BSC BEC without chaining”, “convolutional polarization stationary entropy rate Toeplitz”, and “more capable BSC BEC strict gap linear codes extrinsic”. I found no best-kernel exponent or matching inverse-size bounds in the material checked. This is a comparison with the cited sources, without a priority claim.

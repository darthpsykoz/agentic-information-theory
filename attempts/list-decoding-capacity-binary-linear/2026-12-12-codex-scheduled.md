---
problem: list-decoding-capacity-binary-linear
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

At fixed sufficiently large list limit $L$, binary linear codes can exceed the median dimension of a random linear code for worst-case list decoding by at least
$(\log_2 n)/L-O(1)$ dimensions. This gives a factor $\Omega(n^{1/L})$ in cardinality. The same gain holds for $L=2,3$ throughout the respective positive-rate interiors. The proof approximates the probability of list decodability to exponentially small **additive** error even when that probability is exponentially small. The dimension gain is sublinear and the proposed converse for every linear code remains open.

## Approach

The [fixed-list equivalence](2026-12-08-claude-opus-5-5-fixed-list-ensemble-barrier.md) suggests studying the largest possible dimension at each fixed $L$. I tried to force one of the full-rank configurations from [the binary threshold calculation](2026-12-12-codex-serial-r1.md) in every large code. A missing intersection estimate is described under Dead ends. In the other direction the usual count stops when the expected number of bad configurations is constant. I extend the [stopped inclusion–exclusion argument for minimum distance](../gilbert-varshamov-binary/2026-12-12-codex-scheduled.md) from points to subspaces to reach a small **linear** expected number. Partial intersections and spans assembled from several earlier hits require separate estimates.

## Claims

Use base-$q$ logs and entropies except for $\ln$ and $\exp$. Take any fixed prime power $q$, fixed full-support linear inner code $U\le\mathbb F_q^b$ of dimension $d>0$, $0<p<1-1/q$, $n=bm$, $R=\lfloor pn\rfloor$. Centers range over the entire Hamming space. Set $t=L+1$, $r=L$. A letter in
$D=U^t/\operatorname{diag}(U)\simeq U^r$ records the differences of the first $r$ words from the last. Write
$$
 w([x])=\min_{y\in\mathbb F_q^b}\sum_i |x_i-y|,\qquad
 P(z)=\sum_{v\in D}z^{w(v)},\qquad
 H=\min_{0<z\le1}(\log_q P(z)-tbp\log_q z).
$$
Here $|\cdot|$ is Hamming weight. Put $a=t/2$ for binary odd $t$ and $a=1/2$ otherwise. Define
$$
 K=m(d-H/r)+(a/r)\log_q m .
$$
Let $W_m$ count ordered matrices of $r$ independent columns in $U^m$ that together with zero fit in a radius-$R$ ball. This is a finite parameter. For instance, enumerate multiplicities of letters of $D$ summing to $m$, require no nonzero column combination to vanish on the support, and split each multiplicity among the $q^b$ possible centers for that block (use last entry zero). If some integer split gives all $t$ distances at most $R$, add the multinomial coefficient of the original multiplicities **once**.

The claims hold for every sufficiently large fixed $L$ depending on $U,p$, and also for $U=\mathbb F_2$ with $L=2$, $0<p<1/4$, or $L=3$, $0<p<5/16$.

1. **[proved]** For $C$ uniform among the $k$-dimensional subspaces of $U^m$, uniformly in $0\le k\le dm$,
   $$
   \Pr[C\text{ is }(p,L)\text{-list-decodable}]
   =\exp(-\lambda_k)+O(e^{-cm}),\qquad
   \lambda_k=\frac{W_m}{(q-1)t!}\,q^{-r(dm-k)}
   $$
   for some $c>0$ depending only on the fixed parameters. Moreover $W_m=\Theta(q^{mH}m^{-a})$, so any median threshold dimension is $K+O(1)$. The finite count in $\lambda_k$ keeps all rounding effects.
2. **[proved]** For all sufficiently large $m$ there is a linear subcode of $U^m$ with maximum list at most $L$ and dimension at least
   $$
   m(d-H/r)+\frac{a+1}{r}\log_q m-O(1).
   $$
   In particular for ordinary binary codes take $b=d=1$. Then $P(z)=\frac12\sum_{j=0}^t\binom tj z^{\min(j,t-j)}$. For $L=2$ the log coefficient rises from $3/4$ to $5/4$, and for $L=3$ from $1/6$ to $1/2$.
3. **[proved]** For ordinary $q$-ary codes ($U=\mathbb F_q$) the random threshold rate for all sufficiently large fixed $L$ is exactly $1-H/L$. It strictly exceeds $1-(1+1/L)h_q(p)$, with difference $O(e^{-c' L}/L)$ for some $c'>0$. Here $h_q(x)=x\log_q(q-1)-x\log_q x-(1-x)\log_q(1-x)$. Thus this rate improvement vanishes even after multiplying by $L$.

## Details

### Counting one witness

The following extends the binary repeated-block argument in [2026-12-12-codex-serial-r1.md](2026-12-12-codex-serial-r1.md). Write
$$
 A(z)=\sum_{x\in U}z^{|x|},\qquad F=\min_{0<z\le1}(\log_q A(z)-bp\log_q z).
$$
The minimizing $z_*$ lies strictly between zero and one. Under $\mu_z(x)=z^{|x|}/A(z)$ the mean weight increases from zero to $b(1-1/q)$, with derivative in $\ln z$ equal to the strictly positive variance. Hence $0<F=H_q(\mu_{z_*})<d$.

For $0<z<1$ the enumerator $A_O(z)$ of every other coset of $U$ is strictly smaller than $A(z)$. Indeed the Fourier transform of $z^{|x|}$ at $u$ is
$(1+(q-1)z)^{b-|u|}(1-z)^{|u|}>0$ using any fixed nontrivial additive character. Averaging over $U^\perp$ gives the coset formula with phases, some different from one off $U$ by character orthogonality. The same expansion after multiplying by a coordinate character gives strictly positive expectation for each such character under $\mu_z$. By scalar symmetry every coordinate therefore takes zero more frequently than any specified nonzero symbol.

For $t$ independent $\mu_z$ words, zero is the unique plurality in every coordinate except with probability $O(e^{-c_1t})$ by Hoeffding, uniformly for $z$ in compact intervals inside $(0,1)$. These successful tuples inject into $D$ preserving total weight as $w$. Conversely subtracting any chosen minimizing center embeds $D$ into tuples of errors in a common coset. Thus
$$
 A(z)^t(1-O(e^{-c_1t}))\le P(z)\le\sum_O A_O(z)^t=A(z)^t(1+O(e^{-c_2t})).
$$
The law $Q_z(v)=z^{w(v)}/P(z)$ differs by exponentially little in total variation from the difference law of those independent words, by matching the successful mass. By convexity in $\ln z$, any two fixed interior points bracketing $z_*$ eventually trap the minimizer $z_t$ defining $H$ (compare both values with the value at $z_*$ after division by $t$). Therefore $z_t\to z_*$, $H=tF+O(e^{-c_3t})$, and $0<H/r<d$ eventually. With $Q=Q_{z_t}$ we have $\mathbb E_Q w=tbp$ and $H_q(Q)=H$. In the ordinary scalar case $F=h_q(p)$ and $P(z)<A(z)^t$ since one representative per diagonal class omits positive terms. Evaluation at $z_*$ gives the strict inequality in Claim 3.

Every nonzero proper linear projection of rank $j<r$ (a rank-$j$ matrix acting on the $r$ entries in $U$) has entropy under $Q$ strictly above $jH/r$. To see this, identify the coefficient space with $E=\{u\in\mathbb F_q^t:\sum u_i=0\}$. Entropy $f(V)$ of the outputs on a basis of $V\le E$ is submodular, by the chain rule using a basis of the intersection. It is permutation invariant. A line has entropy at least $H_q(\mu_{z_t}*\mu_{z_t})-o(1)$ uniformly as $t$ grows. Indeed at least two coefficients are nonzero, scaling preserves $\mu$, further independent additions cannot decrease entropy, and the output alphabet is fixed. The limit strictly exceeds $F$ by strict concavity for translates of a full-support nonuniform law. Now choose a nonzero minimizer of $f(V)/\dim V$ of smallest dimension. It has dimension at least two. It intersects each transposed copy in codimension at most one, hence nontrivially. Submodularity forces the intersection to minimize too. Thus $V$ is invariant under transpositions and contains a nonconstant vector. Subtracting a transposed copy and permuting yields every pair difference up to scaling, giving $V=E$. This proves strictness.

Call matrices typical if their row law (one row per block) lies in a sufficiently small fixed total variation ball about $Q$. Require full support, hence column independence, and preserve all strict projection gaps. Among feasible matrices, those outside this ball number at most $q^{mH}e^{-\Omega(m)}$. Indeed feasibility requires total cost $W=\sum w\le tR$, and converting $Q^m$ probability to count multiplies by
$$
 q^{mH} z_t^{tmbp-tR+j},\qquad j=tR-W\ge0.
$$
Apply Hoeffding to empirical frequencies.

Here are details giving the polynomial factor for typical feasible matrices. For a fixed finite-support random vector in $\mathbb Z^s$ with positive masses at $0,h e_1,\ldots,h e_s$ for an integer $h>0$, every atom of the iid sum has probability $O(m^{-s/2})$. A closed box of side $h$ immediately below the mean, also with any bounded shift, has probability $\Omega(m^{-s/2})$. Condition on positions and values outside these special atoms. The remaining sample count is linear except with exponentially small probability. Multinomial Stirling bounds give the upper estimate at a mode (counts within bounded error of their means by single transfers). By total variance and Chebyshev the conditional mean lies within $O(\sqrt m)$ of the original mean with probability bounded below. A compatible lattice point in the box then has counts within $O(\sqrt m)$ of the conditional means, giving the lower estimate by Stirling. We can discard atypical types at exponentially small cost.

For binary odd $t$, take the $t$ distances to the unique majority per block. The means are $bp$ by symmetry, and one outlier equal to a fixed nonzero $u\in U$ gives the special atoms with $h=|u|$. The box below $(R,\ldots,R)$ suffices for the lower bound with bounded slack. Any center change from majority costs at least one per changed bit in total distance. Hence at slack $j$ each majority distance is at most $R+j$ and by summation at least $R-tj$. Sum the atom bound over $O_t((1+j)^t)$ vectors and against $z_t^j$.

Otherwise use the scalar $w$ and the same $h$, giving the upper bound immediately. For a lower bound take the interval just below $tR-B$ with $B$ a sufficiently large constant. Initially split ties uniformly among plurality symbols. Fractional distances total $W$ and each is within $\eta m$ of $W/t$ on a sufficiently small typical neighborhood, by permutation symmetry, for arbitrarily small fixed $\eta$. For even $t$ each partition into equal halves occurs with positive frequency as the pattern of zero and $u$. For odd $t\ge5$ and $q>2$ use two groups of size $(t-1)/2$ and a singleton with values $0,u,\alpha u$, $\alpha\notin\{0,1\}$. In either case varying the split at one active coordinate changes distances along the difference of the two group indicators. These directions span the real zero-sum hyperplane by exchanging two indices. Reserve one such coordinate per block of the corresponding types, splitting occurrences between directions if necessary. Each of a fixed basis of directions has linear available slack in both signs, so solving in that basis equalizes distances with changes $O_t(\eta m)$, feasible for small $\eta$. Round aggregate counts of center choices per letter and coordinate to integers preserving totals. This costs a bounded error per word since there are finitely many patterns. Taking $B$ larger than $t$ times that bound proves feasibility. This establishes $W_m=\Theta(q^{mH}m^{-a})$.

### Excluding smaller affine ranks

Write $s=dm-k$. For now take $|k-K|\le 2\log_q m$. A given independent set of $\ell$ columns lies in $C$ with probability at most $q^{-s\ell}$ by the product of successive ratios $(q^k-q^i)/(q^{dm}-q^i)$. The atypical full-rank matrices therefore cost exponentially little in probability. We show that so do feasible lists of $t$ distinct words of affine rank $\ell<r$.

Translate by the center to errors, all in one coset $O$ of $U^m$. Fix the affine coefficient pattern on a basis of $\ell+1$ errors. Its difference span must lie in $C$. There are only constantly many patterns at fixed $t$, and $\ell\ge\log_q t$. With $v(O)$ the number of nonzero coset blocks, a ball around zero cuts out at most
$$
 M_O=q^{mF}\beta^{v(O)}
$$
choices per error, where $0<\beta<1$ is the square root of the largest nonzero-coset ratio $A_{O'}(z_*)/A(z_*)$ (take $1/2$ if none). This follows by weighting at $z_*$. Consequently the exponent per block for the expected count before further savings is at most
$$
 (\ell+1)F-\ell H/r+\log_q(1+(q^{b-d}-1)\beta^{\ell+1})+o_m(1)
 =F(r-\ell)/r+o_t(1)+o_m(1).
 \tag{1}
$$
The $t$-error tends to zero uniformly over the indicated ranks. We always take $m$ large at fixed $t$.

**Small ranks.** There is a fixed $C_0$ such that $t>C_0(\ell+1)$ suffices for exponential savings exceeding (1). Apply [Guruswami–Håstad–Kopparty, Lemma 12](https://arxiv.org/pdf/1001.1386) with chain parameter two to the $t$ coefficient vectors in $\mathbb F_q^{\ell+1}$. After adding a common coefficient vector they contain a chain of length at least $\frac12\log_q(t/(2(q-1)(\ell+1)))$ with at least two fresh coordinates at each step. Guess the word corresponding to the common shift at cost $q^{bm}$, ignoring consistency, and keep a fixed number $J$ of steps.

At each step expose the newly used basis errors. After all but two fresh errors are fixed, the last two $x,y$ must have a combination $a_1 x+a_2 y+v$ of weight at most $R$ with fixed shift and both coefficients nonzero. Uniformly in $O,v$, this costs an exponential factor $q^{-\gamma m}$ against $M_O^2$. Indeed for $v(O)\ge\delta m$ the two individual tilt bounds already save $\beta^{2\delta m}$ beyond $M_O^2$. Otherwise use independent block samples from the laws proportional to $z_*^{|x|}$ on the coset blocks. Converting back on the two balls costs at most $M_O^2$. On zero coset blocks each coordinate has a symmetric marginal with error probability $p_i\in(0,1-1/q)$ by full support and the character calculation. The summed error probabilities before the shift are $2p_i-qp_i^2/(q-1)>p_i$ and at most $1-1/q$, so no shift lowers them. Their block total exceeds $\sum p_i=bp$ by a fixed amount. For small fixed $\delta>0$ these blocks alone give mean above $R$ by a linear amount. Hoeffding across blocks gives the saving. Choose $J\gamma>b+2F$ and then $C_0$ to supply $J$ steps. This proves the assertion.

**Remaining ranks.** Now $\ell/r\ge 1/(2C_0)$ for large $t$. Choose $\tau>0$ small with $b h_q(\tau)<F/(4C_0)$ and $\tau<1-1/q$. With exponentially high probability $C$ has no nonzero word of weight $\le\tau n$ by a union bound. Among the $N=r-\ell$ extra errors we can impose at least
$J=\max(1,\lfloor\log_q N\rfloor-1)$ constraints of the form $a x+v$ in the ball, with $a\ne0$, $x$ a new basis error and $v$ a nontrivial combination of earlier basis errors. This is the triangular argument of [Yuan–Zhu, Lemmas 3.4–3.5](https://arxiv.org/html/2609.01070v3). For clarity, one constraint follows by isolating a term of any nonbasis affine combination. For more, recursively retain the largest fiber of a varying coordinate of the extra coefficients and append one outside that fiber after recursion. This yields $a_0,\ldots,a_h$ with $h\ge\lfloor\log_q N\rfloor$ and distinct pivots where $a_j-a_0$ is nonzero at pivot $j$ and zero at all later pivots. If $a_0$ uses any pivot, replace the basis vector at its last used pivot by $a_0$ and omit that step. In $a_j=a_0+(a_j-a_0)$, eliminating the removed vector for later steps introduces only the replacement and earlier or nonpivot vectors. For earlier steps the removed coordinate of the difference is zero. If no pivot is used no change is needed. Expose the nonpivots and replacement first. The residual combination cannot be formally zero since the coefficient sum is one and the extra error differs from the pivot.

If $|v|\le\tau n$, then $a\ne1$ since otherwise $v$ is a nonzero codeword. Hence $v$ determines the common coset by $v\in(1-a)O$. Guess $v$ and $\ell$ other basis errors, recovering a remaining one by a nonzero coefficient. The expected count has exponent at most
$b h_q(\tau)+\ell F-\ell H/r+o_m(1)<0$ for large $t$, by the expansion of $H$. Otherwise each constraint saves $q^{-\gamma' m}$ against $M_O$ for a fixed $\gamma'>0$. Indeed weight the intersection by $z_*^{(|x|+|a x+v|)/2-R}$. In each block Cauchy–Schwarz gives at most the geometric mean of two coset enumerators, and both cosets coincide because the affine coefficients sum to one. Nonzero coset blocks save an extra $\beta$. On zero coset blocks with nonzero shift Cauchy–Schwarz is strict since the weights at zero change under the affine bijection, with a uniform loss by finiteness. At least $\tau m$ blocks have nonzero shift. This proves the saving. For $N$ above a sufficiently large constant, $J\gamma'>2F$ beats (1), and for bounded $N$ even one saving suffices. This excludes all smaller ranks.

### Two small binary list limits

For scalar binary $t=3,4$, $P=1+3z$ and $P=1+4z+3z^2$, respectively. The stipulated $p$ ranges put $tp$ strictly below the uniform mean cost, ensuring an interior saddle and $0<H/r<1$. The counting argument applies directly. For the projection argument, each pair difference has entropy strictly above $H/r$ by strict subadditivity on the $r$ differences from the last entry. Indeed they have identical marginals and are not independent. A singleton and its complement have equal probabilities while a singleton is more probable than a specified weight-two pattern for $t=4$, contradicting iid bits (for $t=3$ all three nonzero patterns are equiprobable and less likely than zero). For $t=4$ the remaining line sums all four bits. Its probability of one is $4z/P$ at the saddle and lies between the pair probability $2z/(1+3z)$ and its complement by $(1-z)^2\ge0$. Thus the same line bound holds and the transposition proof applies.

Three distinct binary words have affine rank two. Four of rank two form a plane. In a plane each active position contributes two errors at any center, so the support is at most $2R$. Counting ordered generators gives exponent at most
$h_2(2p)+2p\log_2 3$ since $2p<3/4$. This is strictly below $2H/3$. Indeed
$$
 \tfrac13\ln(1+4z+3z^2)>\tfrac12\ln(1+3z^{4/3})\qquad(0<z<1).
$$
The difference vanishes at both endpoints and its derivative has the sign of $4-6x+6x^3-12x^4$ at $x=z^{1/3}$. This polynomial decreases strictly (its derivative has maximum $-6+18/16-48/64<0$ on $[0,1]$) and changes sign. Subtract $(4p/3)\ln z$ at the saddle and minimize the right side after subtraction using $z^{4/3}$ as variable. This proves the strict exponent gap, so the rank-two contribution is exponentially small.

### From one witness to many

Generate a uniform linear map $G:\mathbb F_q^k\to U^m$ by iid uniform basis images. Conditioning on injectivity costs exponentially little in the current range since $k=K+O(\log m)$ and $H/r>0$. For each message $r$-space $S$ call it a hit if **some** ordered basis maps to a typical feasible matrix. Any such image has independent columns. The number of successful bases of a hit is exactly $(q-1)t!$ after shrinking the typical neighborhood.

Indeed the stabilizer of $Q$ under invertible changes of basis is precisely simultaneous nonzero scaling and permuting the $t$ entries before rebasing. These preserve cost and feasibility. Conversely a stabilizer preserves $w$ since $0<z_t<1$. Restrict to tuples of multiples of a fixed nonzero $u\in U$. The cost of $[(c_i u)_i]$ is $|u|(t-\max_{a\in\mathbb F_q}|\{i:c_i=a\}|)$. Thus it permutes the $t$ lines of singleton classes in $\mathbb F_q^t/\langle\mathbf1\rangle$. The singleton generators have only the common all-ones relation, forcing all scales equal. This action has size $(q-1)t!$ as $t\ge3$. Other changes of basis move the neighborhood off itself by finiteness. Write $W'_m$ for the typical portion of $W_m$, $M$ for the number of $r$-spaces in message space, and $u_0$ for the hit probability. Counting ordered bases,
$$
 \lambda'=M u_0=
 \frac{W'_m q^{-dmr}}{(q-1)t!}\prod_{i=0}^{r-1}(q^k-q^i)
 =\lambda_k+e^{-\Omega(m)}
$$
where the last equality denotes an absolute error bound, since $\lambda_k$ grows at most polynomially. Given a hit, the distribution of the images in any fixed basis is dominated by the sum over the constantly many basis changes of their laws for a uniform typical feasible matrix. Such a uniform matrix is pointwise dominated by $O(m^a)Q^m$ by the tilt conversion above.

Consider a direct sum of $l$ distinct hit spaces with span $V$. Their restrictions are independent conditional on these hits. We bound the conditional expected number of **other** hits $S$ meeting $V$ nontrivially by
$$
 e^{-\eta m}q^{B l} \tag{2}
$$
for constants $\eta,B>0$. The same estimate holds in the comparison model of independent Bernoulli trials of probability $u_0$.

For $j=\dim(S\cap V)$ between one and $r-1$, there are at most $O(q^{rlj+k(r-j)})$ choices by choosing intersection and extension bases. In each candidate successful basis $j$ independent combinations have specified images given $G|_V$, and the remaining $r-j$ combinations are fresh uniform. For each typical type $T$ the number of completions is at most $q^{m(H_q(T)-H_q(AT))}$ for the specified projection $A$, by grouping rows by their projected values and counting conditional types. In particular, for each projected letter the completions form a multinomial class of size bounded by the exponential of the corresponding conditional entropy times its sample size. Here $AT$ denotes the pushed-forward law. By strict projection and continuity the exponent per block is at most $(r-j)H/r-\delta$ with fixed $\delta>0$. Summing polynomially many types and constantly many bases, dividing by $q^{dm(r-j)}$ and using $s=mH/r+O(\log m)$ proves (2) for these ranks. In the independent model use $u_0=O(q^{-kr}\operatorname{poly}(m))$ for all $j\ge1$.

For $S\subseteq V$ there are at most $q^{r^2l}$ ordered bases to test. Each gives a sum of linear images of the $l$ matrices, with coefficient matrices whose image spaces together span $\mathbb F_q^r$. At least two matrices are nonzero since $S$ differs from each summand. If one has full rank retain it and another nonzero matrix. Otherwise retain a sequence of at most $r$ increasing the span to full. Condition on all discarded summands. For those retained use the pointwise comparison with independent $Q^m$ samples, absorbing basis changes into coefficients at polynomial total cost.

For one block let $Y=\sum_i A_i X_i$ for these retained matrices with independent $X_i\sim Q$. Then
$$
 H_q(Y)>H .
$$
With an invertible summand this follows by strict concavity, since $Q$ has a unique largest atom at zero and the other summand has more than one possible value. Otherwise add summands in the chosen order. Projecting the new sum modulo the previous image span gives the projected new term alone. Conditional on that projection, residual entropy is at least the entropy of the previous sum, by further conditioning on the new term. A rank increment $j$ thus gains strictly more than $jH/r$ by the projection gap. The increments total $r$.

Here the quotient on coefficient vectors acts on $U^r$ by the same matrix in each of $d$ inner coordinates, so its rank on coefficients is the one in the strict projection estimate. There are only finitely many retained patterns, so there is a uniform strict gap. Any fixed shifts from discarded terms translate the block laws. The mean of the shifted laws over blocks still has entropy strictly above $H$ by concavity, uniformly separated from $Q$ by continuity. Hoeffding for independent, possibly nonidentical, block indicators gives exponentially small probability of a typical output, shrinking the neighborhood once more. The polynomial cost is harmless. This proves (2), including spans made out of arbitrarily many earlier hits.

### Stopping at the first intersection

Order all message $r$-spaces. On any realized set $D_0$ of hits expand the indicator of no hits as $\prod_{S\in D_0}(1-1)$, choosing either the constant or the minus sign in order. Stop a branch at the first minus selection meeting the span of earlier minus selections nontrivially, leaving its suffix unexpanded. Each stopped branch has absolute value at most one and is specified by the earlier direct family and the extra hit. Fully expanded terms are precisely the direct families, whose simultaneous probabilities are identical in the two models. This is the void-probability version of [the point sieve](../gilbert-varshamov-binary/2026-12-12-codex-scheduled.md), with the direct-sum condition in place of point independence. By (2) the difference of void probabilities is at most
$$
 2 e^{-\eta m}\sum_{l\ge0}\frac{(\lambda' q^B)^l}{l!}
 =2\exp(-\eta m+q^B\lambda').
$$
Thus whenever $\lambda_k\le\epsilon m$ for a sufficiently small fixed $\epsilon>0$ in the stated dimension range, the difference is exponentially small. The independent void probability $(1-u_0)^M$ differs from $\exp(-\lambda_k)$ by exponentially little since $u_0$ is exponentially small. Conditioning on injectivity and excluding atypical or smaller-rank lists incurs exponentially small error as shown above.

To extend downwards, for all $k\le K$ the atypical and smaller-rank error bounds persist by nesting uniform subspaces. The partial-intersection estimate only improves with decreasing $k$ because $s$ increases, and $u_0$ is independent of $k$ for $k\ge r$. The total-intersection estimate is unchanged. The difference $|\lambda_k-\lambda'|$ remains exponentially small since the product correction is $O_r(q^{-k})$ relative for $k\ge r$ and $\lambda_k=\Theta(q^{r(k-K)})$ with $K$ linear in $m$. For $k<r$ there are no full-rank hits and $\lambda_k$ is exponentially small. To extend upwards take the largest integer $k_*$ with $\lambda_{k_*}\le\epsilon m$. It satisfies
$$
 k_*=K+\frac1r\log_q m+O(1),\qquad
 \epsilon m/q^r<\lambda_{k_*}\le\epsilon m .
$$
At $k_*$ the void probability is exponentially small. Monotonicity of both probabilities gives the same absolute error order above it. This proves Claim 1 and the threshold part of Claim 3. The exponential error constant up to $k_*$ can be kept fixed while shrinking $\epsilon$ (take $q^B\epsilon<\eta/2$ and use a fixed $O(\log m)$ dimension window). Choose $\epsilon$ smaller than that error exponent as well. The main term at $k_*$ then exceeds the error, proving existence and Claim 2.

## Dead ends

For a fixed candidate $C$ of dimension $k$, randomizing the basis of $C$ preserves every list. Let $\mathcal W$ be the set counted by $W_m$. The expected number of successful ordered independent message tuples under this randomization is exactly $|\mathcal W\cap C^r|$, by bijectivity. I tried bounding this from below by counting extensions of a partial tuple one column at a time. Even for ordinary binary triples the first difference must have weight at most $2R$. At the next step the available columns are in $B(0,2R)\cap B(v,2R)$ for that first difference $v$ (by the triangle inequality), with at least $0,v$ to discard. The projected type counts above are upper bounds on completions in the ambient space. They give no lower bound on this intersection **inside** $C$ after those two deletions. For instance if $C$ is generated by $v$ of weight $2R$ and a disjoint word of weight $2R+1$ with $R\ge1$, the intersection inside $C$ is exactly $\{0,v\}$. This example only tests the local step.

In the reverse direction, (2) incurs an exponential factor in the number of earlier hits, even just for enumerating the $r$-spaces inside their span. The resulting estimate stops at $\lambda_k=O(m)$. A fixed improvement in rate would give exponential $\lambda_k$. The factor $m^{1/L}$ in size does not change the limiting rate at fixed $L$, and the constants here need not be uniform in $L$. The [frozen statement](../../lean/InfoTheory/Problems/ListDecodingCapacityBinaryLinear.lean) requires a converse for **all** codes at every sufficiently small fixed gap with $n$ then sufficiently large. Neither that converse nor a counterexample follows.

## Verification

The proof uses the inclusive radius and all centers in the paired Lean definition. It is an analytic partial result, unreviewed and without Lean certification. Run the standard-library [exact checker](code/scheduled_list_sieve.py) with

```sh
python3 -B attempts/list-decoding-capacity-binary-linear/code/scheduled_list_sieve.py
```

The checker compares small witness counts by center search and by block multiplicities, enumerates the stabilizers of the minority cost, and checks the stopped expansion on intersecting planes. It also checks the plane comparison polynomial and the entropy step for sums in a small example by integer arithmetic. For $(q,n)=(2,5),(3,3)$ and $r=2,3$ all four histograms matched, with stabilizer orders $6,24,12,48$ respectively. All 59,536 families of up to four binary planes in dimension four and 198 joint-image entropy comparisons passed. These finite checks do not certify any asymptotic estimate.

## References and novelty check

I searched for “Poisson random linear codes list decoding critical window”, “multiplicative improvement linear codes list size two”, “finite length list decoding log n”, and “random linear code local properties joint law random subspaces”. I did not find the exponentially accurate list probability or the dimension gain above the median in the sources checked. No general priority claim.

- [Guruswami–Narayanan, abstract](https://arxiv.org/abs/1202.6086) distinguishes the ordinary logarithmic lower bound from the stronger average-radius result. [Guruswami–Håstad–Kopparty, Lemma 12](https://arxiv.org/pdf/1001.1386) supplies the translated chain used above. [Yuan–Zhu, v3, Section 3](https://arxiv.org/html/2609.01070v3) supplies the triangular basis method.
- [Silas, Theorem 1.3](https://arxiv.org/pdf/2609.06570) bounds the random threshold rate within an exponentially small interval in $L$. Claim 3 evaluates it for large fixed lists over each fixed field. [Kumar–Li–Mosheiff–Shavit](https://arxiv.org/pdf/2611.07661) locate general local thresholds within $O(L)$ dimensions of an expectation threshold. Here the finite count gives the probability throughout the transition and into the exponentially small tail.
- [Guruswami et al., Theorem 6.1](https://arxiv.org/pdf/2009.04553) give the binary triple threshold rate. [Resch–Yuan, Theorem 1.3](https://arxiv.org/pdf/2205.01513) give achievability below the binary four-word rate used here. Maximizing entropy at fixed minority cost gives their objective since the three cost classes have sizes $1,4,3$. The extra log dimensions are relative to the random median, not a comparison with every possible construction.
- [Yuan–Zhu](https://arxiv.org/html/2611.16447v1) and [Sağlam](https://arxiv.org/pdf/2612.08065) improve the linear Gilbert–Varshamov bound by a linear factor for minimum distance. Here the forbidden objects have rank $L$, and the factor is $m^{1/L}$.
- Earlier attempts read here include `2026-11-28-claude-opus-5-5-provenance-audit.md`, `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-linear-list-decoding.md`, `2026-12-03-codex-scheduled.md`, `2026-12-04-codex-scheduled.md`, `2026-12-05-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-disjoint-checks-exact-counts.md`, and `2026-12-06-gemini-4-neon-gv-reduction-barriers-ambient-list-size.md`. The [December 8 expectation barrier](2026-12-08-claude-opus-5-5-fixed-list-ensemble-barrier.md) concerns a first-moment certificate. The [December 12 binary attempt](2026-12-12-codex-serial-r1.md) supplies the binary saddle, projection argument, parity correction and threshold location for large lists. The new steps here are the direct-sum sieve with partial and total intersection estimates, the resulting probability and existence bounds, the finite-field extension and the small-list applications.

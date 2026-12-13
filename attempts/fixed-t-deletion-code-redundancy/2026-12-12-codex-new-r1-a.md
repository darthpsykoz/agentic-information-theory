---
problem: fixed-t-deletion-code-redundancy
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I tried to reach coefficient two by shrinking En Gad's random substring hash and optimizing the code inside its best class. At $n^{2+o(1)}$ labels, with high probability even optimal selection in any one class costs at least another $(1/6-o(1))\log_2 n$ bits. This is a restriction on the method. The unrestricted limit and its value remain open.

## Approach

Vary isolated run lengths between one and two. Fixed total length gives a Hamming slice, and the hash acts there by independent random columns. I adapt Conlon–Gowers' additive transference argument to bound the negative eigenvalues of a graph of equal-hash moves. Low Fourier levels and their translates then give a bound simultaneous over all labels.

## Claims

1. **[proved]** Fix $t\ge2$, $d=2t-1$, $0<\delta<d-1$, $n\le Q=2^r\le n^{d-\delta}$ and $L=3(2\lceil\log_2 n\rceil+4)$. Assign each binary $L$-gram an independent uniform vector in $G=\mathbb F_2^r$ and sum over all windows with multiplicity to label each word. With probability $1-o(1)$, every $t$-deletion code contained in any one label class has size at most
   $$
   \frac{2^n}{Q}(\log n)^{O_t(1)}\sqrt{Q^{1/d}/n}.
   $$
   Thus for $t=2$ and $Q=n^{3-\gamma+o(1)}$, $0<\gamma\le1$, the loss relative to the average class is a factor at least $n^{\gamma/6-o(1)}$. This also precludes keeping a constant fraction of all words and separating same-label conflicts with $n^{o(1)}$ colours, by summing over labels and colours.

## Details

**Proof of Claim 1.** Write $s=\lceil Q^{1/d}\rceil$. We use $m=Bs=\Theta(n/\log n)$ with integer $B$, so $B$ grows polynomially. All implicit constants may depend on $t$. Set $A=10d+20$.

**A signed sum estimate.** Sample independent uniform $a_1,\ldots,a_m\in G$ in $B$ blocks of size $s$. With failure probability $O(n^{-A})$, simultaneously for all signs $z_i\in\{-1,1\}$,
$$
P(z)=\frac Q{m^{d+1}}
\sum_{\substack{i_1,\ldots,i_{d+1}\ \text{in distinct blocks}\\
 a_{i_1}+\cdots+a_{i_{d+1}}=0}}
\prod_j z_{i_j}
\ \ge\ \left(m^{-1}\sum_i z_i\right)^{d+1}-O(\eta),
\qquad \eta=(\log n)^{d+2}/\sqrt B .
$$

Use uniform averages on $G$, normalized convolution, and point densities $D_a=Q1_{\{a\}}$. A list density is $s^{-1}\sum_{i=1}^s z_iD_{a_i}$, with weights in $[-1,1]$. Take as tests the constant one and all convolutions of $d$ signed lists (weights $\pm1$) whose **unsigned** convolution is bounded by $K=(\log n)^d$ everywhere. There are at most $N=1+(2Q)^{ds}$ tests. Arbitrary bounded weights on admissible lists give convex combinations by randomizing signs.

For $d$ independent random lists the chance of inadmissibility is smaller than any inverse polynomial. Indeed, after $j$ lists the maximum number of tuples per sum is at most $(\log n)^j$ except with such probability. Starting with the empty tuple, condition on the preceding lists. For each target sum at most $s^{j-1}$ last values can contribute, so the number of hits among $s$ draws is dominated by a binomial of mean at most $s^j/Q=O_t(1)$ (cap the probability at one). The chance of more than $\log n$ hits is superpolynomially small by the binomial tail bound. Multiply by the previous maximum and union bound over $G$ and $j$. Finally $Q/s^d\le1$.

Let $\mu=m^{-1}\sum D_{a_i}$. With failure probability $O(n^{-A})$,
$$
\sup_{u\in\operatorname{absconv}(\text{tests})}
\langle\mu-1,|u|\rangle\le O(\eta).
$$
Here the hull consists of linear combinations with coefficient absolute sum at most one. For clarity, an independent copy of the sample and Jensen's inequality bound the expected supremum by the expected supremum of sample-minus-copy averages. Swapping each pair independently and splitting the supremum bounds this by twice
$\mathbb E\sup_u m^{-1}\sum_i\epsilon_i |u(a_i)|$
for independent fair signs. Dropping the absolute values inside this last sum only increases the expectation. Indeed, averaging one sign gives half the supremum over $u,v$ of the two remaining sums added together plus $|u(a_i)|-|v(a_i)|$ (before normalization). Bound this difference by $|u(a_i)-v(a_i)|$ and interchange $u,v$ to remove that modulus. Iterate. The linear supremum now reduces to the signed tests, giving at most $K\sqrt{2\log(2N)/m}$ by the exponential moment bound for sign sums. Changing one sample changes the original supremum by at most $2K/m$, so bounded differences gives the assertion.

For $f=m^{-1}\sum z_iD_{a_i}$ this implies existence of $|g|\le1$ matching $f$ against every test to error $O(\eta)$. Indeed the vector of test inner products for $f$ belongs to the convex compact set of such vectors for bounded $g$ enlarged by an $O(\eta)$ coordinate box. Otherwise a separating functional normalized to coefficient absolute sum one gives a hull element $u$ with $\langle f,u\rangle>\mathbb E|u|+O(\eta)$, impossible since $|f|\le\mu$ (use the preceding bound's constant).

For the replacement argument, any $d$ distinct sample blocks are admissible except on an event of probability $O(n^{-A})$. Also, for any specified $j<d$ distinct sample blocks completed by $d-j$ fresh independent random lists, the conditional probability of inadmissibility given the sample is at most $n^{-2A}$ simultaneously, with the same failure allowance. This follows from the superpolynomial tail, Markov and a union bound over polynomially many choices. Thus a convolution of $j$ distinct signed blocks and $d-j$ copies of $g$ also tests $f-g$ to error $O(\eta)$. Represent each $g$ by the expectation of a fresh list weighted by $g$ at its draws. Bad completions cost at most $2Qn^{-2A}$ since every list has normalized absolute mass at most one and sup norm at most $Q$.

Now average the convolution at zero of $p$ ordered distinct sample block densities and $d+1-p$ copies of $g$, summing with denominator $B^p$. For $p=d+1$ this is $P(z)$. Fix the other $p-1$ blocks and average the last block. Including the excluded blocks gives $f$, at cost at most $dK/B$ since the other $d$ factors convolve to a function bounded by $K$ (by one if any factor is $g$). Replace $f$ by $g$ using the test estimate, since every group element is self-inverse. This reduces $p$ by one. At $p=0$ Fourier inversion gives $\sum_\chi\widehat g(\chi)^{d+1}\ge(\mathbb E g)^{d+1}$ by evenness. The constant test finishes the estimate.

**A slice in one syndrome.** Let $M$ have columns $a_i$. With additional failure probability $O(n^{-A})$ all nonzero $h\in G$ have $|M^Th|>2m/5$ by a binomial tail and union bound. Suppose $F$ is contained in the weight-$w$ slice $S$, $0.30m\le w\le0.37m$, has constant $Mx$, and contains no pair at Hamming distance $2t$. Write $b=1_F$, $\alpha=|F|/|S|$, $\rho=|S|/2^m$. Use cube Fourier coefficients with uniform probability. The weighted sum of translations flipping the tuples in $P$ has eigenvalues $P(((-1)^{u_i})_i)$ at frequencies $u$. Its quadratic form on $b$ vanishes since each tuple flips exactly $2t$ bits. All eigenvalues are at least $-O(\eta)$ and those on $|u|\le m/5$ are bounded below by a positive constant. Hence by Parseval
$$
\sum_{|u|\le m/5}\widehat b(u)^2\le O(\eta)\alpha\rho/Q .
$$
Indeed the same eigenvalues and squared coefficients occur on each translate by $M^Th$, since the flips lie in the kernel and $Mx$ is fixed on $F$. These $Q$ balls are disjoint.

On the other hand symmetrizing $b$ over coordinate permutations gives $\alpha 1_S$, so convexity lower bounds the left side by $\alpha^2$ times the corresponding mass for $1_S$. Under weights $\widehat{1_S}(u)^2/\rho$, the second moment of $m-2|u|$ is $m+2w(m-w)$ by squaring the sum of single-bit translations and counting returns to $S$. This is at least $0.42m^2$, whereas the middle region $m/5<|u|<4m/5$ contributes at most $0.36m^2$. The two tails have equal mass since the all-ones character is constant on $S$. Thus the low ball has mass at least $0.03\rho$ before normalization, proving $\alpha\le O(\eta)/Q$, including the empty case.

**Partition of binary words.** In the first $J=\lfloor n/(8(2L+1))\rfloor$ consecutive groups of $2L+1$ runs each, consider the central run if its length is one or two. Take $m=s\lfloor J/(4s)\rfloor$. Require more than $J(2L+1)$ runs so these runs are complete. Hold the initial bit and all lengths fixed except the selected centres below. Toggling a centre changes the parity spectrum by a fixed nonzero vector. Indeed take the $L-1$ flanking bits on each side together with the centre. Only the internal window counts of this piece need be differenced, since the flanks agree, and the total count changes by one. These pieces are disjoint. Greedily accept eligible centres in order if their difference supports avoid all earlier accepted supports, stopping at $m$. This choice depends only on eligibility and flanks. Fixing all unselected lengths therefore partitions successful words into full slices, with $w$ the number of selected twos forced by length $n$.

Here are the exceptional-set estimates. Generate an infinite fair string conditional on its initial bit, so successive run lengths are independent with probabilities $2^{-j}$ for $j\ge1$. Truncation fails the run requirement with exponentially small probability by the binomial law of transitions. Before truncation the groups are independent. Given eligibility, either hypothetical centre length has independent fair flank bits apart from the two adjacent bits forced opposite the centre (read geometric runs outwards). Each specified internal window therefore takes any particular value with probability at most $16\cdot2^{-L}$. A union bound over $O(L)$ windows and $O(JL)$ previously used grams gives conditional collision probability $O(JL^2 2^{-L})=o(1)$. Eligibility has probability $3/4$, so until stopping the success probability is at least $1/2$. Coupling to independent fair trials gives failure probability $e^{-\Omega(J)}$. Selected lengths independently equal two with probability $1/3$ given eligibility flags and flanks, so the slice range fails with probability $e^{-\Omega(m)}$. These estimates are unconditional before imposing completion, hence add to bound the exceptional fraction of finite words.

On each remaining slice the label is affine with independent uniform columns under the random hash, by disjoint nonempty supports. Two slice points differing in $2t$ places have a common output by shortening the $t$ excess runs on each side. Thus the slice bound applies to every single-label code. The expected fraction of words in slices failing the random estimates is $O(n^{-A})$, so with high probability it is at most $n^{-A/2}$ by Markov, without independence between slices. Summing the bounds and absorbing exceptional words proves Claim 1.

## Verification

The entry has `lean_status: pending` and no paired frozen statement was found. I used the written disjoint-output definition. No Lean or numerical verification is claimed. I checked the diagonal issue explicitly by requiring distinct blocks even when column values repeat, and used disjoint frequency translates to retain the factor $1/Q$ for an adaptively chosen label. All probability estimates concern the random map or the counting measure on words, never a random deletion channel.

## Dead ends

The direct plan needed a class of density $n^{-2+o(1)}$ losing only a subpolynomial factor to conflicts. Even the separated run changes already defeat this for typical random maps of that size. A naive fourth-moment argument including repeated indices fails because paired indices alone contribute order $Q/m^2$ for $t=2$. The proof removes those terms before comparison. It leaves exceptional or deliberately structured maps, combinations of many labels, and arbitrary codes uncontrolled. For $2<\log_n Q<3$ the loss proved here need not exhaust the saving over coefficient three.

## References

- No prior attempt directory existed. Related files checked include `attempts/edit-distance-code-capacity/2026-12-03-codex-scheduled.md` and `2026-12-08-codex-scheduled.md` on fractional deletions, and `problems/burst-deletion-code-redundancy.md` on consecutive deletions.
- E. En Gad, [Polynomially larger deletion codes by linear hashing of substring counts, v2](https://arxiv.org/html/2609.19493v2), Theorem 1.1, §§1.4, 2–3, 6 and 8 (statement, spectrum parameters, hash, witness bound and questions). The stated remainder is $O_t(\log\log n)$. Section 8 asks about $O_t(1)$, which the catalog attributes to this source. Claim 1 gives a quantitative obstruction even with optimal within-class selection, beyond the failure of the union bound noted there.
- D. Conlon and W. T. Gowers, [Freiman homomorphisms on sparse random sets, v2](https://arxiv.org/pdf/1603.01734), §§2–3, especially Corollary 2.3 and Lemma 3.1, for dense comparison of nondegenerate quadruples. Here the finite list tests and sign contraction give a polynomial error for independent columns.
- R. Gabrys, S. Singhvi and E. Yaakobi, [Making Every Edit Count, v1](https://arxiv.org/abs/2611.04023v1), abstract, for the explicit $2t\log_2 n+O_t(1)$ mixed-edit guarantee.
- Web searches covered 2026 two-deletion redundancy beyond greedy, En Gad substring hashing obstructions, random linear codes and weight-four Cayley graphs, and sparse random Freiman transference. I found no matching single-class bound in the material checked. No priority claim.

---
problem: shannon-capacity-random-graphs
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For the confusability graph $G\sim G(n,1/2)$, I determine the first-order size of an independent code with injective coordinate projections, allowing the projection alphabets to overlap. The estimate holds uniformly for blocklengths $k=o(\sqrt{\log n})$. For arbitrary codes I give an upper bound uniform in blocklength. In particular, a code with effective alphabet at least $n^\beta$ requires blocklength at least $2\beta\log_2 n-O(\log\log n)$ for any fixed $\beta>0$. Alon's all-length conjecture remains open.

## Approach

I tried to turn the matching and fiber argument for the strong square into a logarithmic bound uniform in blocklength. Its loss can be quantified using two kinds of matchings of codewords. For the sharper matching estimate I account for the reuse of each graph edge separately. A second moment on a fixed partition of the graph supplies matching lower bounds and permits a wider range of lengths when different words use disjoint vertex sets.

## Claims

Write $L=\log_2 n$, $p_k=1-2^{-k}$, and $\lambda_k=-\log_2 p_k$. Let $W_k=\alpha(G^{\boxtimes k})$. Let $A_k$ be the maximum size of an independent code with injective coordinate projections, and let $D_k$ be the maximum size of an independent code whose different words use disjoint sets of vertices. A single word in the definition of $D_k$ may repeat a vertex.

1. **[proved]** For every $\eta>0$ and every integer function $K=o(\sqrt L)$ with $K\ge1$, with probability tending to one,
   $$
   \left|\frac{A_k}{2kL/\lambda_k}-1\right|\le\eta\qquad(1\le k\le K).
   $$
2. **[proved]** The same two-sided bound holds for $D_k$ for every $K=o(L)$.
3. **[proved]** With probability tending to one, simultaneously for every positive integer $k$,
   $$
   W_k^{1/k}\le 111 L(k!)^{2/k}2^{(k+1)/2}.
   $$
   In particular $\sup_{1\le k\le K} W_k^{1/k}=n^{o(1)}$ for every $K=o(L)$. For fixed $\beta,\epsilon>0$, with probability tending to one every $k\le 2\beta L-(6+\epsilon)\log_2 L$ satisfies $W_k^{1/k}<n^\beta$.

## Details

### A probability bound for injective arrays

Consider tests on independent fair bits, each requiring at least one zero in a list of at most $k$ distinct bits. Assume every bit is used by at most $k$ tests. If the union of the lists has size $v$, the joint success probability is at most $p_k^{v/k}$.

Pad every list to size $k$ with private fair bits. This enlarges the success event. Order the bits by increasing multiplicity $d$ in the padded lists. For each bit in that order, integrate it out and apply Hölder with exponent $d$ to the $d$ factors using the bit. A factor is replaced by its conditional $L^d$ norm. Iterating bounds the joint probability by the product of the resulting mixed norms, one per test. The same exponents work if any of these factors happens to be constant in the bit being integrated.

For one padded test let $a_1\ge\cdots\ge a_k$ be its reciprocal exponents. After $j$ integrations the factor is one whenever a remaining bit is zero. Otherwise write the factor as $2^{-u_j}$. With $u_0=+\infty$ the rule is
$$
u_j=a_j\phi(u_{j-1}/a_j),\qquad
\phi(x)=-\log_2((1+2^{-x})/2).
$$
This also holds for the last bit, after which the norm is $2^{-u_k}$. The function $\phi$ is increasing and concave, so its perspective is jointly concave and nondecreasing in its second argument. The initial value $u_1=a_1$ is linear. Thus $u_k$ is concave in the vector of reciprocal exponents.

We show $u_k\ge(\lambda_k/k)\sum_i a_i$. For $k=1$ this is equality. For $k\ge2$ any decreasing vector in $[1/k,1]^k$ is a convex combination of the $k+1$ vectors with the first $t$ entries equal to one and the others equal to $1/k$. On that vector the $k$th power of the norm is
$$
1-2^{-(k-t)}[1-(1-2^{-t})^k].
$$
The target upper bound is $p_k^{1+t-t/k}$. Equality holds for $t=0,k$. For $1\le t<k$, Bernoulli's inequality shows that it suffices to verify
$$
2^t[1-(1-2^{-t})^k]\ \ge\ 1+t-t/k.
$$
For $t=1$ this follows from $2^{k-1}\ge k$. For $t\ge3$ and $k=t+1$, the two-term union bound gives the left side at least $t+1-\binom{t+1}{2}2^{-t}$, which suffices since $(t+1)^2\le 2^{t+1}$. For $t\ge2$ and $k=t+2$ the same argument uses $\binom{t+2}{2}2^{-t}\le 1+t/(t+2)$. Both inequalities follow from the case $t=3$ or $t=2$, respectively, by successive ratios. For $t\ge3$ and $k\ge t+3$ the left side increases in $k$ and is at least $t+3-\binom{t+3}{2}2^{-t}\ge t+1$. The last inequality follows from its case $t=3$ because the binomial expression decreases in $t$. For $t=2$ and $k\ge5$, the left side is at least $4[1-(3/4)^5]=781/256>3$. In the remaining case $(t,k)=(2,3)$ the norm bound follows directly from $(91/128)^3\le(7/8)^7$. This proves the bound on $u_k$.

In the product of the mixed norms, every bit of multiplicity $d$ contributes $d$ terms $1/d$ to the sum of reciprocal exponents. Thus the product is at most $p_k^{v/k}$, even after discarding the contributions of the padding bits.

Now fix a labelled array of $m$ words and $k$ injective columns. For a pair of words the test bits are the graph edges between their letters in corresponding coordinates. Duplicates within the test can be removed. Each edge bit occurs in at most one test per column. If the array uses $b$ vertices, each of these is incident to at least $m-1$ test edges, by looking in any column containing it. Hence $v\ge b(m-1)/2$. The probability that the array is independent is at most $2^{-\lambda_k b(m-1)/(2k)}$. At most $n^b b^{km}$ arrays use $b$ vertices. In particular $b\ge m$, so the expected number of independent arrays of size $m$ is at most
$$
\sum_{b=m}^{\min(n,km)}
 2^{b[L+k\log_2(km)-\lambda_k(m-1)/(2k)]}.
$$
For fixed $\delta>0$ take $m=\lceil(1+\delta)2kL/\lambda_k\rceil$. We have $\lambda_k$ of order $2^{-k}$ with absolute constants, so $k\log_2(km)=O(k^2+k\log L)=o(L)$ uniformly for $k\le K=o(\sqrt L)$. The bracket is at most $-\delta L/2$ for large $n$. A geometric sum and then a union bound over $k$ exclude size $m$ throughout that range with probability tending to one. Every larger array contains one of size $m$.

### Disjoint word supports and the joint second moment

For an array with disjoint word supports, different pairs of words use disjoint edge bits. Each test compares at least one and at most $k$ distinct edges and has success probability at most $p_k$. Therefore
$$
\Pr(D_k\ge m)\le n^{km}p_k^{\binom m2}.
$$
For $m=\lceil 2kL/\lambda_k\rceil+3$ this is at most $n^{-2k}$. Summing over all $k\ge1$ gives the simultaneous bound $D_k\le\lceil 2kL/\lambda_k\rceil+2$. It follows in particular that $D_k\le 2k L2^k$ for $L\ge3$, since $\lambda_k\ge 2^{-k}/\ln 2$ and the rounding adds at most three.

For the lower bound, partition part of the vertex set into $k$ disjoint coordinate alphabets of size $N=\lfloor n/k\rfloor$. Let $Z$ count the independent labelled arrays with $m$ words and injective columns on these alphabets. Every such array has disjoint word supports. Each fixed array's success probability is exactly $p_k^{\binom m2}$.

Consider two arrays and let $s_i$ be the number of shared vertices in column $i$. Their tests use exactly $S=\sum_i\binom{s_i}{2}$ common edge bits. Conditional on all common bits, the two success events are independent. Within either array, even after conditioning, the probability of success is a product of the conditional probabilities for the individual word pairs, since their bit sets within that array are disjoint.

For one test with $r$ common bits let $F$ be its conditional probability of success and $q=2^{-k}$. The test fails only when all its common bits and all its private bits are ones. Thus
$$
\frac{\mathbf E F^2}{p_k^2}=1+(2^r-1)(q/p_k)^2\ \le\ p_k^{-r/k}.
$$
For the inequality, the base-two logarithm of the middle expression is convex in $r$ because it is the log of a sum of exponentials with nonnegative coefficients. At $r=0,k$ its values are $0,\lambda_k$, respectively, giving the chord bound. Cauchy–Schwarz now bounds the two arrays' joint success probability divided by $p_k^{2\binom m2}$ by $p_k^{-S/k}$. This argument allows the shared bits to occur in completely different word pairs in the two arrays.

Fix one array and take the second uniformly among all arrays. The $s_i$ are independent since the columns are sampled independently. The probability that any specified $s$ vertices of the fixed column occur in the second column is $(m)_s/(N)_s$, using falling factorials. Consequently $\Pr(s_i=s)\le(m^2/(N-m))^s$ when $s\ge1$ and $m<N$. Using $\binom s2\le ms/2$ gives
$$
\frac{\mathbf E Z^2}{(\mathbf E Z)^2}\le(1-r_*)^{-k},\qquad
r_*=\frac{m^2}{N-m}2^{\lambda_k m/(2k)},
$$
whenever $r_*<1$. Take fixed $0<\delta<1$ and $m=\lfloor(1-\delta)2k\log_2 N/\lambda_k\rfloor$. For all $k\le K=o(L)$, we have $m=N^{o(1)}$ and $r_*\le N^{-\delta+o(1)}$ uniformly. By the second moment inequality the failure probability is at most $(1-r_*)^{-k}-1=n^{-\delta+o(1)}$. A union bound over the lengths completes the lower bound for $D_k$. The replacement of $\log_2 N$ by $L$ and the rounding have uniformly vanishing relative effect. Since $D_k\le A_k$, this also supplies the lower bound for Claim 1.

### Arbitrary codes and varying lengths

With probability tending to one, every subset of size $t\ge100 L$ has edge density at least $1/4$. Indeed Hoeffding bounds the failure probability at a fixed subset by $\exp(-\binom t2/8)\le 2^{-\binom t2/8}$. Union bounding over at most $n^t$ subsets at each size gives a total $o(1)$.

On this event, every vertex set of size at least $\lceil100L5^{r-1}\rceil$ contains a clique of size $r$ for every integer $r\ge1$. For $r=1$ any vertex suffices. For $r>1$, choose a vertex of degree at least $(t-1)/4\ge t/5$ within the set and use induction in its neighborhood. A vertex set of size $s\le 2k^2L2^k$ consequently partitions into at most $111kL2^k$ cliques. To see this, take $r=\lfloor k/5\rfloor+1$ and remove cliques of size $r$ until fewer than $\lceil100 L5^{r-1}\rceil$ vertices remain, which may be singletons. The removed cliques number at most $s/r\le10kL2^k$, and the remainder bound is at most $101L2^{k/2}$ because $5^{1/5}\le 2^{1/2}$.

For a nonempty independent code $C$ of length $k$, take a maximal subcode with disjoint word supports and let $H$ be the union of its letters. Every word of $C$ has some letter in $H$ by maximality. On the simultaneous bound for $D_k$, the size of $H$ is at most $k D_k\le2k^2 L2^k$. Apply the clique partition to $H$. For a specified coordinate and clique, the words with their symbol in that clique project injectively to an independent code on the other $k-1$ coordinates. In fact any pair of words in the fiber has compatible letters in the specified coordinate, and must have a nonedge between distinct letters elsewhere. Summing over coordinates and cliques yields $W_k\le111 k^2 L2^k W_{k-1}$, with the empty-word convention $W_0=1$. Multiplication gives Claim 3. The logarithm of its upper bound is at most $(k+1)/2+\log_2(111L)+2\log_2 k$. It is $o(L)$ uniformly for $k\le K=o(L)$ and is below $\beta L$ throughout the stated range for fixed $\beta,\epsilon>0$ and sufficiently large $n$.

## Verification

The catalog has no frozen Lean statement for this problem. The arguments concern the strong power and the unrestricted supremum stated in the problem file, and the three claims are unformalized mathematical proofs.

Run the [exact check](code/verify_scheduled.py) with Python 3. It checks the scalar step-vector estimates and overlap chord bound for $1\le k\le128$. It also counts success events by exact inclusion–exclusion for all labelled three-word injective arrays with up to three coordinates and four vertices, up to relabeling that fixes the first column. For the two-array bound it checks all pairs in that range with four vertices per disjoint coordinate alphabet, up to relabeling that fixes the first array. The checks exercise repeated edge bits and shared bits whose word-pair positions change. The finite computations check these instances of the inequalities. The analytic arguments give the general statements.

## Dead ends

The direct length-uniform logarithmic bound would require control beyond the fiber recurrence. Pairwise disjoint word supports make the pair tests independent, but the test's failure probability can be exactly $2^{-k}$. Claim 2 shows that the associated matching size actually grows on the scale $k2^k L$ even while $k=o(L)$. Treating every matching vertex or clique as a separate fiber therefore incurs substantial losses. The union bound on overlapping injective arrays also loses the factor $2^{b k\log_2(km)}$ from arbitrary assignments of vertices to array positions. The proof needs $k\log_2(km)=o(L)$ for the sharp injective threshold. The finite-power bounds leave open whether the supremum over all blocklengths is of logarithmic order.

## References

- N. Alon, [The Shannon capacity of a union](https://www.cs.tau.ac.il/~nogaa/PDFS/shann3.pdf), Combinatorica, 1998, §5. N. Lavi and I. Sason, [Advances in the Shannon capacity of graphs](https://doi.org/10.3934/math.2026111), AIMS Mathematics, 2026, open issue 6. Both state the same logarithmic conjecture.
- N. Alon and E. Lubetzky, [The Shannon capacity of a graph and the independence numbers of its powers](https://web.math.princeton.edu/~nalon/PDFS/eyall.pdf), IEEE Trans. Inf. Theory, 2006, §2. Their disjoint-letter filtering argument controls initial powers in a random construction designed to produce a later jump. The quantified bound here concerns ordinary $G(n,1/2)$ and gives an explicit range of growing powers.
- N. Alon and A. Orlitsky, [Repeated communication and Ramsey graphs](https://web.math.princeton.edu/~nalon/PDFS/chann91.pdf), IEEE Trans. Inf. Theory, 1995, and U. Feige, [Randomized graph products, chromatic numbers, and the Lovász theta-function](https://weizmann.elsevierpure.com/en/publications/randomized-graph-products-chromatic-numbers-and-the-lov%C3%A1sz-%CE%B8-func/), STOC, 1995. Their Ramsey constructions and randomized-product bounds address different graph distributions or product operations. U. Feige and V. Grinberg, [Upper bounds on the theta function of random graphs](https://arxiv.org/abs/2506.02952), arXiv:2506.02952, gives recent square-root-scale theta benchmarks.
- [2026-12-12-codex-new-r1-a.md](2026-12-12-codex-new-r1-a.md) proves the sharp unrestricted square asymptotic and treats all lengths when only two coordinate alphabets can be large. The upper bound here leaves every coordinate alphabet unrestricted and quantifies the growth in length. The scalar mixed-norm argument and disjoint-alphabet second moment adapt the tournament calculations in [2026-12-06-codex-scheduled.md](../sperner-capacity-directed-graphs/2026-12-06-codex-scheduled.md) and [2026-12-03-codex-scheduled.md](../sperner-capacity-directed-graphs/2026-12-03-codex-scheduled.md). The graph test is a one-sided OR, so it has a different probability, no automatic tests from reversed signs, and a different endpoint in the scalar estimates. H. Finner's [generalized Hölder inequality](https://doi.org/10.1214/aop/1176989534) is related to the variablewise integration.
- Searches on 2026-12-13 included “Shannon capacity random graph strong powers Alon conjecture,” “random graph strong products independence injective disjoint words threshold,” and “largest aligned independent tuples Erdős–Rényi.” I found fixed-power filtering arguments and theta bounds. I found neither the injective-projection constant nor the stated growing-power range for this graph distribution in the sources checked. Priority remains unverified.

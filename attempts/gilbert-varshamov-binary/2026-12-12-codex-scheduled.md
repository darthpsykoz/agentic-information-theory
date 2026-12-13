---
problem: gilbert-varshamov-binary
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

A stopped inclusion–exclusion argument approximates the entire set of low-weight messages of a random linear code, including their images, by independent samples with exponentially small total variation error at sufficiently small linear expected count. For minimum distance this improves the uniform distributional error from $O(e^{-c\sqrt n})$ in Hao–Huang–Livshyts–Tikhomirov [1] to $e^{-\Theta(n)}$ at rates bounded away from zero and one.

Conditioning on a circuit gives a binary linear size guarantee with coefficient $0.54$ in units of the log inverse ball density for fixed relative distances $0.1\le\delta<1/2$. This passes the earlier $0.531196$ coefficient with one hyperplane. A separate second moment rules out constant rate gains from a single hyperplane in a typical random parent. The unrestricted asymptotic rate remains open.

## Approach

I first tried to beat the binary GV exponent by allowing many dependencies in the parent but requiring them all to have even size. This is the exact condition for one hyperplane to avoid the low-weight messages. Counting pairs of odd circuits by the dimension of the intersection of their spans obstructs this approach far above GV (Claim 3). Toward the reverse inequality, even the full Delsarte program has rate $1/2$ at $\delta=1/2-1/\pi$ by [4, Theorem 1.1 and Remark 1.3], strictly above GV there.

At the remaining finite-length scale, counting all circuits overweights large realizations of the low-weight set. I bound the chance of having few **additional** hits after prescribing one circuit. The tool is a sieve which stops a branch as soon as the selected messages become dependent. This only requires estimates for a single extra linear combination, even after passing to a quotient. It avoids high factorial moments of arbitrary dependent sets.

## Claims

Use natural logs. For a uniform $m\times n$ generator $G$ over a fixed finite field $\mathbb F_q$, take one fixed representative per projective point in message space. Let $N=(q^m-1)/(q-1)$, let $K$ be the radius-$t$ Hamming ball about zero, and set
$$
a=|K|q^{-n},\qquad B=-\ln a,\qquad \lambda=Na.
$$
Write $V_q(n,t)=|K|$. A hit is a representative $x$ with $xG\in K$, including zero images. Write $S$ for the hits.

1. **[proved]** Fix a compact interval inside $(0,1-1/q)$ for $t/n$. There are $c,\epsilon>0$ depending only on this interval and $q$ such that if $\lambda\le\epsilon n$, the law of $\{(x,xG):x\in S\}$ is within $e^{-cn}$ in total variation of the analogous law using $N$ independent uniform words. This also holds for any fixed subset of representatives with expected hit count at most $\epsilon n$. Consequently, uniformly over $m/n$ in any compact subinterval of $(0,1)$, for a uniform dimension-$m$ linear code $C$ and independent uniform words $Z_i$,
   $$
   \sup_t\left|\Pr[d_{\min}(C)>t]-\Pr[\min_{i\le N}\mathrm{wt}(Z_i)>t]\right|
   = e^{-\Theta(n)}.
   $$
   The upper and lower estimates may have different exponential constants.

2. **[proved]** Suppose $q=2$ and $t/n\to\delta\in[1/10,1/2)$. If $\lambda\le1.08B$, then $S$ is linearly independent with probability $1-o(1)$. In particular, for all sufficiently large $n$ and any positive integer $k$ satisfying
   $$
   2^k\le 0.54\,B\,\frac{2^n}{V_2(n,t)},
   $$
   there exists a binary linear $[n,k,t+1]$ code. This is a dimension criterion. Rounding down can cost a factor of two in cardinality.

3. **[proved]** Suppose $q=2$, $t/n\to\delta\in(0,1/2)$ and $\ln\lambda/\sqrt{n\ln n}\to\infty$. With probability $1-o(1)$ there is an odd circuit in $S$. Thus no hyperplane avoids $S$ in a typical such parent, even allowing a choice after seeing $G$.

## Details

### A stopped expansion

Take a fixed ordered list of indexed nonzero vectors (parallel copies allowed), each absent or present with a mark. For a realized marked set $D$ let $f(D)\in[0,1]$ be any test. For $T\subseteq D$ put
$$
\Delta_T f=\sum_{A\subseteq T}(-1)^{|T|-|A|}f(A),\qquad
L_D(T)=|\{y\in D\setminus T:y\in\mathrm{span}(T)\}|.
$$
Spans and independence use the vectors, with the indices retained. Then
$$
\left| f(D)-\sum_{T\subseteq D\ \mathrm{independent}}\Delta_T f\right|
\le\sum_{T\subseteq D\ \mathrm{independent}}2^{|T|+1} L_D(T).
\tag{1}
$$
For $f(D)=(1-p)^{|D|}$, $0\le p\le1$, one can replace $2^{|T|+1}$ by $p^{|T|+1}$.

Indeed, process the present indices in order, writing each insertion operator as identity plus the difference between insertion and identity. Keep expanding both branches unless selecting the difference at $y$ would make the selected set $T\cup\{y\}$ dependent. In that case leave this branch unexpanded and charge its absolute value to $(T,y)$. Its value is the mixed difference at $T\cup\{y\}$ evaluated on the entire remaining suffix. This costs at most $2^{|T|+1}$, or $p^{|T|+1}$ for the product test by direct multiplication. Each pair is reached at most once and the fully expanded leaves are precisely the independent terms. In particular two models agreeing on all independent marked restrictions have expectation difference at most the sum of their two expected budgets in (1).

### 1. Exponential approximation

For $U_i$ independent uniform on $K$, every nontrivial combination of $b\ge2$ terms with all coefficients nonzero lands in $K$ with probability at most $\rho=e^{-c_0 n}$ uniformly in $b$. To see this, absorb the coefficients by symmetry and condition on all but two terms. Put $\theta=t/n$. A uniform ball point is dominated pointwise by $O(\sqrt n)$ times the product law having mass $1-\theta$ at zero and $\theta/(q-1)$ at each other symbol per coordinate. Indeed its smallest product mass on the ball is $\exp[-n(H(\theta)+\theta\ln(q-1))]$, where $H$ denotes binary entropy in nats, and Stirling gives the corresponding ball lower bound using weight $t$. The sum of two such product samples has nonzero probability $2\theta-q\theta^2/(q-1)$ per coordinate. This is uniformly above $\theta$ and at most $1-1/q$, so translating cannot decrease the probability that a coordinate is nonzero. A binomial lower-tail bound absorbs the $O(n)$ comparison factor.

For a list of $M$ representatives the two models agree on independent restrictions. Conditional on $b$ independent hits, each of at most $q^b$ additional points in their span has hit probability at most $\rho$ in the linear model and $a$ in the independent one. Thus (1) bounds total variation by
$$
2(\rho+a)\sum_{b\ge0}\frac{(2qMa)^b}{b!}
=2(\rho+a)e^{2qMa}.
$$
As $a$ is exponentially small, this proves the marked assertion.

For the distributional consequence choose fixed $0<\theta_-<\theta_+<1-1/q$ so that $\lambda$ at $\lfloor n\theta_-\rfloor$ is exponentially small and at $\lfloor n\theta_+\rfloor$ exponentially large throughout the rate interval. Such choices follow from the ball exponent above, increasing continuously from zero to $\ln q$. Between these endpoints use the marked estimate on all representatives when $\lambda\le\epsilon n$. Otherwise use it on $\lfloor\epsilon n/a\rfloor$ representatives. The probability of no hits on that subset is at most $e^{-\epsilon n+a}+e^{-cn}$, bounding the full avoidance probability as well. Below the interval use the union bound and above it use monotonicity. Conditioning on full row rank costs at most $Nq^{-n}$ in total variation by the union bound on zero images and gives a uniform subspace. Finally at $t=0$ the difference for the full-rank model is $1-(1-q^{-n})^N\sim Nq^{-n}$, giving the asserted lower order on the exponential scale.

### Binary return estimates

Now $q=2$. Put $P_b=\Pr[\sum_{i=1}^b U_i\in K]$. The probability cannot increase on translating the sum. Indeed a radial nonincreasing mass on the cube stays radial nonincreasing after convolution with another such mass. For points differing in one bit, compare the convolution at bit zero and bit one with all other bits fixed. Pairing the two values of the summation bit gives a sum of products of nonnegative first differences. Coordinate symmetry gives radiality. Applying this also to the ball indicator gives maximality at zero, hence $P_b\ge a$ by averaging translations and $P_{b+1}\le P_b$.

There is $L=O_\delta(\ln n)$ with $P_b\le e^{-B+o(n)}$ uniformly for $b\ge L$. Use the product comparison above on $L$ terms. Their sum has Bernoulli parameter $(1-(1-2\theta)^L)/2$ and hence point masses at most $2^{-n}(1+|1-2\theta|^L)^n$. Choose $L$ so $|1-2\theta|^L\le n^{-2}$. The comparison costs $\exp(O((\ln n)^2))$, which also bounds the multiplicative loss for all longer sums.

For Claim 2 we further have
$$
P_2\le \exp[-0.17 B+o(n)].
\tag{2}
$$
Indeed if $u,v,u+v$ all lie in $K$, their combined weight is twice the size of the union of the first two supports. The number of pairs is at most $\sum_{i\le3t/2}\binom ni3^i$, giving log probability at most $n[H(3\theta/2)+(3\theta/2)\ln3-2H(\theta)]+O(\ln n)$. The function
$$
F(x)=2.17H(x)-H(3x/2)-(3x/2)\ln3-0.17\ln2
$$
is positive at $1/10$ (exact check below), and $F(1/2)=F'(1/2)=0$. Its second derivative has the sign of $-0.67+1.755x$ on this interval, so the convex final segment is nonnegative by the tangent at $1/2$, and the concave initial segment by its endpoint values. This proves (2) by continuity.

### 2. Conditioning on a circuit

A circuit is an inclusion-minimal dependent set. A binary circuit of size $j+1$ consists of $j\ge2$ independent messages and their sum. Let $A$ be the event that a specified circuit consists of hits, and $W$ its span. Then $\Pr(A)=a^jP_j$. Since every ordering of a circuit gives such a description, the expected number of these circuits in $S$ is at most
$$
\lambda^j P_j/(j+1)!.
\tag{3}
$$
For $\lambda\le B/2$ summing (3) gives $o(1)$ by (2) for $j<L$ and the long return bound for $j\ge L$. Otherwise $\lambda=\Theta(n)$, and pairwise independence gives $\mathrm{Var}(|S|)\le\lambda$. We can restrict to $|S|\le s\lambda$ with $s=1.001$ at cost $o(1)$ in probability. The range $j<3L$ still contributes $o(1)$ by (2).

Fix $3L\le j\le s\lambda$. Conditional on $A$, count hits $Y$ outside $W$. Index these trials by the original messages and use their images modulo $W$ as the vectors in (1). Any $b$ messages independent modulo $W$ have independent uniform images even given $A$. Compare with independent Bernoulli trials of parameter $a$ on the same indices.

To bound the budget, condition also on hits at these $b$ messages. An additional index in their quotient span is the sum of $l\ge1$ of them and $h\le(j+1)/2$ circuit elements, using the shorter of the two complementary representations. We have $h+l\ge2$ since this index is distinct. Take a circuit basis containing those $h$ elements by omitting another one. Before conditioning on the omitted hit, the $j+b$ hit images are independent uniform on $K$. Given the $h$ used circuit images and the $b$ outside images, the omitted hit has probability at most $P_{j-h}$ by translation maximality. Hence the extra index has conditional hit probability at most
$$
P_{h+l}\,\frac{P_{j-h}}{P_j}\le P_{h+l}\exp(o(n)),
$$
since $j-h\ge L$ and $P_j\ge a$. For $h+l<L$ there are only $\exp(O((\ln n)^2))$ possible such indices, since $j+b\le m=O(n)$. All others number at most $2^{j+b}$. These bounds with (2) and the long return bound cover the independent model too.

Write $p=0.078$, $z=1-p$. The product version of (1), summing over $b$ with weights at most $p(p\lambda)^b/b!$, now gives
$$
\mathbb E[z^Y\mid A]\le
 e^{-p\lambda+o(n)}
 +e^{p\lambda-0.17 B+o(n)}
 +2^j e^{2p\lambda-B+o(n)}.
\tag{4}
$$
Indeed the independent expectation is $(1-pa)^{2^m-2^j}$, with $2^ja$ exponentially small because $1.08s\ln2<1$. All losses are uniform in the displayed range.

On $A$ with $|S|\le s\lambda$ we have $Y\le s\lambda-j-1$. Multiply (3) by $z^{j+1-s\lambda}$ times (4) to bound the expected number of circuits on this event. For the first two terms sum using $\sum_j(z\lambda)^j/j!\le e^{z\lambda}$. For the third use
$$
\sum_{j\le s\lambda}(2z\lambda)^j/j!
\le \exp\{s\lambda[1+\ln(2z/s)]+o(n)\},
$$
by the factorial bound and $s<2z$. Thus the three log bounds, up to $o(n)$, are
$$
\begin{aligned}
 &\lambda(1-2p-s\ln z)-B,\\
 &\lambda(1-s\ln z)-1.17 B,\\
 &\lambda[2p+s(1+\ln(2/s))]-2 B .
\end{aligned}
$$
At $\lambda=1.08 B$ all three are strictly negative multiples of $B$ (rational certificates below), hence also for smaller $\lambda$. This proves independence with probability tending to one. Taking $m=k+1$, on the independence event map every hit to one by a linear functional and extend it to the whole space. For no hits use any nonzero functional. The kernel avoids all hits, so $G$ is injective on it and all nonzero images there have weight at least $t+1$. This proves Claim 2.

### 3. A typical parent far above GV

Put $D=\ln\lambda$ and $u=\lceil 2B/D\rceil$. Take the smallest even $j\ge (u+1)L+u$, enlarging $L$ to at least two. We have $j=O((1+n/D)\ln n)=o(D)$ and $m\ln2=B+D+o(1)$. Count ordered independent $j$-tuples whose entries and sum are all hits, writing $X$ for this count. Then
$$
\mathbb E X=\prod_{i=0}^{j-1}(2^m-2^i)a^j P_j
=(1+o(1))\lambda^j P_j.
$$

Given one successful tuple, group second tuples by intersection dimension $l$ of their spans with the first span. For $l=0$ the events are independent. For $l\ge1$ there are at most
$$
\binom jl (2^m)^{j-l}2^{(2j-l)l}
$$
choices. Select $j-l$ entries independent modulo the first span, then the other $l$ lie in the enlarged span. Those $j-l$ fresh entries are hits with probability $a^{j-l}$ regardless of the first tuple's images.

When $l<u$, among the remaining $l$ entries and the second sum, some word uses at least $(j-l)/(l+1)\ge L$ fresh entries modulo the first span. Indeed each fresh basis direction occurs an odd number of times among these $l+1$ words because the whole circuit sums to zero. Conditional on the first span's images and the fresh hits, that additional word therefore hits with probability at most $e^{-B+O((\ln n)^2)}$ by the translated return estimate. For $l\ge u$ just bound this probability by one.

Dividing the resulting conditional counts by $\mathbb E X$, using $P_j\ge a$ and $(2^m a)^j=(1+o(1))\lambda^j$, bounds the excess of $\mathbb E X^2/(\mathbb E X)^2$ over one by
$$
(1+o(1))\sum_{l=1}^j
\exp\big[-lD+O(jl)+O((\ln n)^2)+B\mathbf1_{l\ge u}\big]=o(1).
$$
Here $B\le lD/2$ in the last range. Chebyshev gives $X>0$ with high probability. A functional avoiding the resulting odd circuit would sum to one on its elements despite their zero sum, a contradiction.

## Verification

Run `python3 -B attempts/gilbert-varshamov-binary/code/scheduled_sieve.py` from the repository root (Python 3.10+, standard library). [The exact checker](code/scheduled_sieve.py) checks (1) on all subsets of the seven nonzero binary triples and on six indices forming three parallel pairs. It enumerates four small binary and ternary marked laws, checks the joint return inequality with $n=3,t=1,b=2,2\le j\le5$, verifies $e^{2000F(1/10)}>1$ by rational powers and bounds the three log expressions by a rational atanh series with a geometric remainder. These checks passed. The asymptotic claims rely on the arguments above. No independent review or Lean verification is claimed.

### Novelty check

I checked [1, Theorem 1.1], [2, Theorem 3.1 and Lemmas 3.7–3.8], [3, Sections 1–2], [4, Theorem 1.1 and Remark 1.3], and searched for “random linear codes minimum distance distribution exponential error”, “Poisson approximation low weight words random linear codes”, “Gilbert Varshamov linear codes improvement 2026” and “odd circuits expurgation”. I did not find the stopped comparison, the exponential uniform CDF bound or the conditional circuit estimate in those sources. The exponent in [1] is proportional to $\sqrt n$. The comparison here also retains the identities and values of low-weight images for small linear expected count. The linear multiplicative order is already in [2,3]. In binary units [3] uses a parent mean below $(1-\zeta)B$ up to the puncture at zero and then adds one check. Claim 2 allows $1.08B$ in its distance range. It also improves on the four-check coefficient from the December 6 attempt below. This comparison concerns sufficient conditions with the same ball normalization, before dimension rounding.

## Dead ends

- Using the unconditional circuit mean in (3) alone loses control at $\lambda=B+\ln B+O(1)$. The exponential lower-tail estimate (4) after planting a circuit bypasses that obstruction. Its $2^j$ term still restricts the gain, and the predicted typical threshold near $B/\ln2$ remains undecided.
- Claim 3 excludes a typical single-hyperplane construction with a fixed positive rate gain. It leaves exceptional generators, higher codimensions and nonlinear codes untouched. In Claim 2, setting $t=\lceil\delta n\rceil-1$ gives only an $O(\log n/n)$ contribution from the factor $0.54 B$ to the rate in `InfoTheory.Problems.GilbertVarshamovBinary.Statement`. Neither direction resolves that statement.

## References

- [1] J. Hao, H. Huang, G. Livshyts and K. Tikhomirov, [Distribution of the minimal distance of random linear codes](https://arxiv.org/pdf/1912.12833), author version.
- [2] C. Yuan and R. Zhu, [A $\Theta(n)$-Multiplicative Improvement of the Gilbert–Varshamov Bound for Linear and Quantum Codes](https://arxiv.org/html/2611.16447v1), preprint.
- [3] M. Sağlam, [Linear codes exceeding the Gilbert–Varshamov bound](https://arxiv.org/pdf/2612.08065), preprint.
- [4] A. Salmon, [The Rate of the Delsarte Bound for Binary Codes and Spheres](https://arxiv.org/html/2610.21263v1), preprint.

Earlier attempts consulted, in order:

- [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md) and [2026-12-03-codex-attack-gv.md](2026-12-03-codex-attack-gv.md) on product certificates.
- [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md) and [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md) on Fourier returns and circuit expectations.
- [2026-12-06-claude-opus-5-5-linear-factor-n-provenance.md](2026-12-06-claude-opus-5-5-linear-factor-n-provenance.md) on Gaborit–Zémor.
- [2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md](2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md) on the $0.531196$ coefficient and failed high-order Bonferroni estimate.
- [2026-12-08-claude-opus-5-5-plotkin-and-second-moment-barrier.md](2026-12-08-claude-opus-5-5-plotkin-and-second-moment-barrier.md) on subspace counting.
- [2026-12-12-claude-opus-5-5-elias-bassalygo-lean.md](2026-12-12-claude-opus-5-5-elias-bassalygo-lean.md), especially Claim 6 on the missing conditional tail bound.

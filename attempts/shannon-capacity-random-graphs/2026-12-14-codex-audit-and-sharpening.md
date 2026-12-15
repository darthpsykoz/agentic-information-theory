---
problem: shannon-capacity-random-graphs
date: 2026-12-14
attempter: codex-audit-and-sharpening
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For fixed $0<p<1$, put $q=1/p$, $L=\log_2 n$ and $W_k=\alpha(G^{\boxtimes k})$ for $G\sim G(n,p)$. I obtain $W_k^{1/k}\le D_p L(k!)^{1/k}q^{(k+1)/4}$ with high probability simultaneously at all lengths. At $p=1/2$ this doubles the leading term in the previous attempt's lower bound on the length needed for a polynomial effective alphabet. It leaves Alon's supremum question open.

## Approach

I tried to get a length-independent logarithmic bound by extracting short lists of words from any large code. The coordinator suggested sampling rows and using Janson's inequality in place of insisting on disjoint supports. The expensive overlaps are between two disjoint pairs of rows that query the same graph edge. Instead of using only the largest coordinate fiber, I bound the squared marginal masses using cliques. This saves a factor $k$ in the per-step bound. Polynomial evaluation arrays show precisely where this extraction argument stops.

## Claims

1. **[proved]** With probability $1-o(1)$, simultaneously for every $k\ge1$,
   $$
   W_k\le B_k=(D_p L)^k k!\, q^{k(k+1)/4}.
   $$
   One can take $D_{1/2}=10^6$. No coordinate restrictions are imposed.
2. **[proved]** For $p=1/2$, fixed $\beta>0$ and a suitable constant $C_\beta$, with high probability every $k$ with $W_k^{1/k}\ge n^\beta$ satisfies
   $$
   k>4\beta L-8\log_2 L-C_\beta.
   $$
3. **[proved]** For $p=1/2$, the powers of $2$ and $k!$ in Claim 1 cannot individually be reduced by the particular deterministic extraction step below using only its point-fiber and one-coordinate clique bounds. This statement concerns arrays of labels. It gives no lower bound on independent codes in a random graph.

## Details

### Claim 1. The probabilistic exclusion

Set $m=1+\lceil16 k Lq^k\rceil$ and assume $n\ge2$. For an ordered array of $m$ distinct words in $[n]^k$, each unordered row pair queries the unordered edges between its unequal corresponding letters. Remove duplicates and pad to $k$ bits with independent private Bernoulli-$p$ bits. Let $A_i$ mean all the bits of test $i$ are one. An independent array avoids all $A_i$, for every padding outcome. If $h_{ij}$ counts shared real bits, set
$$
\mu=\binom m2q^{-k},\qquad
\Delta=\sum_{i\ne j,\ h_{ij}>0} q^{-2k+h_{ij}} .
$$
This sum is ordered. Both parameters depend only on the labels. The probability of independence is at most $\exp(-\mu+\Delta/2)$ by Janson's inequality.

For completeness, order the events and condition on avoidance of earlier events. Among these earlier events, write $D$ for avoidance of those with disjoint bit sets from $A_i$. Dropping the remaining avoidance conditions from the denominator and using a union bound in the numerator lower bounds the conditional probability of $A_i$ by
$$
\Pr(A_i)-\sum_{j<i,\ h_{ij}>0}\Pr(A_i\cap A_j\mid D)
\ \ge\ \Pr(A_i)-\sum_{j<i,\ h_{ij}>0}\Pr(A_i\cap A_j).
$$
Here $D$ is independent of $A_i$ and decreasing, and $A_i\cap A_j$ is increasing. The increasing/decreasing covariance inequality follows by conditioning on the last bit, inducting on the other bits and observing that the two conditional means are oppositely monotone on a two-point space. Multiplying avoidance probabilities and using $1-x\le e^{-x}$ proves the bound. All conditioning events have positive probability by the all-zero outcome.

For $\Delta\le\mu$ the bound is at most $\exp(-4mkL)$. Even after counting $n^{km}$ arrays the result is at most $e^{-3mkL}$. The sum over all positive lengths tends to zero. Work henceforth on the event excluding all such independent arrays. This unconditional union bound avoids conditioning graph edges on an adaptively chosen code.

### A clique estimate

There is a constant $A=A_p\ge2$ such that with high probability all sets of $t\ge AL$ vertices have edge density at least $p/2$. Indeed, for $N=\binom t2$ edges the lower tail is at most $e^{-pN/8}$ by the multiplicative Chernoff bound. This follows also by applying Markov to $2^{-X}$ for the edge count $X$, since $2^{pN/2}(1-p/2)^N\le e^{-pN/8}$. Sum $n^t e^{-pt(t-1)/16}$ over $t\ge AL$, taking $A=64/p$. The resulting event implies every set of size at least $AL(4/p)^{s-1}$ contains an $s$-clique. Induct by passing to a neighborhood of size at least $p(t-1)/2\ge pt/4$.

Choose $a>0$ so $(4/p)^a\le q^{1/4}$ and put $s=\lfloor ak\rfloor+1$. Write $D=D_p\ge1$, $B_0=W_0=1$ and
$$
g=B_k/B_{k-1}=DLk q^{k/2},\qquad
R_r=B_{k-r}/B_k=\frac{q^{-r(2k-r+1)/4}}{(DL)^r(k)_r},
$$
where $(k)_r$ is the falling factorial. Suppose inductively $W_j\le B_j$ for $j<k$ and a code has size $M>B_k$. Fixing any $r$ coordinates gives fibers of at most $B_{k-r}$ words because projection of such a fiber is injective and independent. For the same reason, requiring one specified coordinate to belong to any clique gives at most $B_{k-1}$ words.

For a uniform word let $w_i(v)$ denote its coordinate-$i$ marginal mass on $v$. Every clique has mass at most $1/g$. Thus fewer than $ALq^{k/4}$ vertices have mass strictly above $1/(sg)$, and no mass exceeds $1/g$. Consequently
$$
\sum_v w_i(v)^2\le \frac{ALq^{k/4}}{g^2}+\frac1{sg}
\le \frac{H}{kg},\qquad H=A/D+1/a.
$$

### Sampling and the overlap budget

Increase $D$ if necessary so $B_k\ge18kLq^k\ge m$ for every $k$. For instance $D\ge18q$ suffices. Sample $m$ distinct rows uniformly from the code. In estimating any nonnegative statistic of three or four distinct sampled rows we may instead use independent rows and multiply the upper bound by four. The probability of distinctness is at least $1-6/M>1/4$.

For a first pair of rows and a second pair sharing one row, the probability of at least $r$ shared bits under independent row sampling is at most
$$
N_rR_r,\qquad N_r=2^r\binom kr(k)_r.
$$
Indeed choose $r$ positions in the second test, match them injectively to positions in the first and orient the corresponding edges. These choices prescribe $r$ coordinates of the new row. For disjoint row pairs they prescribe $r$ coordinates of each new row, giving $N_rR_r^2$. Invalid choices contribute zero. This count allows arbitrary repetitions within words and reuse of letters across columns.

For disjoint row pairs at $r=1$ we can improve this. For fixed positions $i,j$ the probability of matching oriented edges is at most $(\sum_v w_i(v)w_j(v))^2$ by independence of the four rows. Cauchy–Schwarz, the two orientations and all $k^2$ position choices give $2H^2/g^2$.

Using $q^h\mathbf{1}_{h>0}\le\sum_{r=1}^h q^r$ and at most $2m$ neighboring tests sharing a row and $m^2$ on disjoint rows per test, we get
$$
\frac{\mathbb E\Delta}{\mu}\le
4q^{-k}\left[
  2m\sum_{r=1}^k q^r N_rR_r
 +m^2\left(2qH^2/g^2+\sum_{r=2}^k q^rN_rR_r^2\right)
\right]. \tag{1}
$$
This expectation is over row sampling alone. To bound its three terms, use $m\le18 kLq^k$ and $N_r=2^r(k)_r^2/r!$.

* For the shared-row term put $z_k=2qk q^{-(k+1)/4}$. Since $2k-r+1\ge k+1$, the term is at most $144 kL(e^{z_k/(DL)}-1)\le144kz_k e^{z_k/D}/D$.
* The single-overlap term for disjoint pairs is at most $1296\cdot 2q H^2/D^2$.
* For $2\le r\le k$, $k-r(2k-r+1)/2\le1-k$ since the quadratic being subtracted increases on that range. The remaining term is at most
  $$
  1296 k^2 q^{1-k}\sum_{r\ge2}\frac{(2q)^r}{r!D^{2r}} .
  $$

Both $kz_k$ and $k^2q^{1-k}$ are bounded in $k$ for fixed $p$. Thus a fixed $D_p$ makes (1) less than one. At $p=1/2$ take $a=1/12$, $A=128$ and $D=10^6$. Then $H<13$, $kz_k\le144$ and $k^2 2^{1-k}\le4$. For the former use $k^2 2^{-k/4}\le16(v+1)^2 2^{-v}\le36$ for $v=\lfloor k/4\rfloor$, and for the latter check $k\le4$ then use successive ratios. The three bounds sum to at most
$$
144\cdot144\cdot2/D+1296\cdot4\cdot13^2/D^2+
1296\cdot4\cdot32/D^4<1,
$$
using a geometric tail for the last series. This gives a sample with $\Delta\le\mu$, contradicting the exclusion event. Ordinary induction now proves Claim 1, including $k=1$ where the final sum is empty.

### Claim 2. Consequence for length

Taking logarithms gives an upper bound $(k+1)/4+\log_2(DL)+\log_2 k$ on the base-two logarithm of the effective alphabet. If $k\le4\beta L$ then $\log_2 k\le\log_2 L+\log_2(4\beta)$. Hence any positive $C_\beta>1+4\log_2(4\beta D)$ suffices. In particular powers up to $(2-\epsilon)L$ have effective alphabet $o(\sqrt n)$ for fixed $0<\epsilon<2$. The supremum involves arbitrarily larger lengths.

### Claim 3. An obstruction to this extraction

Take $n=2^k$, $L=k$ and fixed $D\ge1$. Replace $B_j$ by
$$
F_j=(DL)^j(j!)^b2^{c j(j+1)}
$$
where either $0<c<1/4$, $b=1$, or $c=1/4$, $0\le b<1$. Set $g=F_k/F_{k-1}=DLk^b2^{2ck}$ and $M=\lfloor F_k\rfloor+1$. For all large $k$ we will have an array of $M$ distinct rows satisfying both deterministic inputs used above:

* every $r$-coordinate point fiber has size at most $F_{k-r}$ for $1\le r\le k$,
* every one-coordinate clique fiber has size at most $F_{k-1}$ for **any** graph on the labels of clique number at most $4k$.

The clique-number assumption holds with high probability for $G(n,1/2)$ by $n^{4k}2^{-\binom{4k}2}=o(1)$. We impose no independence hypothesis on these arrays.

Let $T$ be a power of two in $[128kg,256kg)$, which is less than $n$ for large $k$. Evaluate all polynomials over $\mathbb F_T$ of degree less than $d=\lfloor3k/4\rfloor$ at $k$ distinct points, using the same $T$ labels in every column. Each specification of $r\le d$ entries admits $T^{d-r}$ polynomials by interpolation. Discard words repeating any label internally. At most $\binom k2/T$ of the words are discarded, by pairwise uniformity. At least $T^d/2$ remain, exceeding $M$ since $\log_2(T^d)=(3c/2+o(1))k^2$ and $\log_2 M=(c+o(1))k^2$.

Sample $M$ remaining words without replacement. For each fixed $1\le r\le d$ and choice of positions and values, the expected point-fiber size is at most $2M/T^r$. Write $u=\lceil F_{k-r}/(4k)\rceil$. The probability of at least $u$ hits is at most $\binom Mu(2/T^r)^u\le(2eM/(uT^r))^u$, by counting designated draws without replacement. Since $F_k/F_{k-r}\le g^r$ and $M\le2F_k$, the base is at most $16ek/(128k)^r<1/2$. Moreover $u\ge2^{(c/16+o(1))k^2}$ even at $r=d$, and there are at most $(1+T)^k$ choices. A sample therefore exists with all these counts below $F_{k-r}/(4k)$. For $r>d$ every point fiber has size at most one by interpolation. Summing the $r=1$ bound over a clique proves the other input.

Now take **any** $m=1+\lceil16 kL2^k\rceil$ rows of this array. Distinct polynomials disagree in at least $k-d+1$ positions. Each unordered edge repeats at most twice in a test because the first word has distinct letters. Thus each test contains at least $k/8$ real bits. Put $P=\binom m2$ and let $d_e$ count tests using edge $e$. The incidence count $I=\sum_e d_e$ lies in $[Pk/8,Pk]$. Since $2^h\mathbf1_{h>0}\ge h$, Cauchy–Schwarz yields
$$
\frac{\Delta}{\mu}\ge\frac{2^{-k}}P\sum_e d_e(d_e-1)
\ge 2^{-k}\left(\frac{Pk^2}{64T^2}-k\right).
$$
The positive term is $\Omega_D(k^{2-2b}2^{(1-4c)k})$, divergent in both regimes. Thus no such sample meets the low-overlap test. This does not rule out using additional consequences of independence, a different sample size or a different probability estimate.

## Verification

The problem is marked Lean pending. I found no paired statement in the problems modules. I checked the written strong product and supremum, and made no formal claim.

**Audit of [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md).** I found no fatal error in the three proofs. In the mixed-norm argument a fixed global order by multiplicity works even when a factor loses dependence. The perspective needs monotonicity in the previous $u$, which follows from increasing $\phi$. The decreasing exponent vectors are convex combinations of the step vectors by successive differences. The interior Bernoulli comparison has the right direction, with equality in the auxiliary two-term estimate at $(t,k)=(3,4)$ and $(2,4)$ and the exceptional powered fraction $(91/128)^3\le(7/8)^7$. At $k=1$ the overlap logarithm is affine. Injectivity gives the $b(m-1)/2$ incidence bound, and the enumeration error is indeed $o(L)$ for $k=o(\sqrt L)$. For disjoint supports the lower-bound arrays on separate alphabets have independent tests within each array even conditionally on all shared bits. The overlap chord and Cauchy–Schwarz require no alignment of row pairs across arrays. The geometric-series estimate is uniform for $k=o(L)$. The disjoint-support ceiling plus two costs at most three above $2kL/\lambda_k$, covered by $2kL2^k$ already for $L\ge3$. The clique partition uses $5^{1/5}<\sqrt2$ and the projected fiber is injective. Its induction gives the stated old coefficient $1/2$ and the $6+\epsilon$ logarithmic correction. The new proof replaces that induction and leaves the two matching thresholds intact.

**Earlier square argument.** [2026-12-12-codex-new-r1-a.md](2026-12-12-codex-new-r1-a.md) uses disjoint-support filtering, regularity and outside-letter trimming. I checked the minimum-degree coloring estimate on subcollections with $us\ge L$, the order of the multiplicity-band choices, the trimming loss and the active-cell inequality. A core word forces both penalties in a doubly active cell. Restoring losses adds $aL^2+2qaL+6aL^2$ in that file's notation, consistent with its $25a$ slack for $a<1/4$. The new proof uses none of the square asymptotic or stability assertions.

**Reproducibility.** I ran both scripts with Python 3 from this attempt directory.

- `python3 -B code/verify_scheduled.py` passed 8,128 and 8,384 scalar comparisons and 601 and 14,424 array checks.
- `python3 -B code/verify_random_graph_audit.py` checks exact padding, the product probability estimate, overlap counts and incidence inequalities on all 17,676 unordered four-word arrays at lengths two and three over three letters, using all eight graphs. It checks the scalar budget and exponents through length 256, plus distance and injectivity on 42 polynomial rows over seven letters. All passed. These are finite cross-checks only.

## Dead Ends

Projection onto a maximal disjoint-support matching incurs exponential cost already in the matching size. Sampling avoids this cost but still requires on the order of $kL2^k$ rows to overcome the unrestricted array count by the Janson exponent. Claim 3 identifies a concrete barrier to extracting such a sample from the two deterministic inputs. Applying the result to repeated concatenations only increases its root bound. I found no route to either $o(\sqrt n)$ or $\omega(\log n)$ for unrestricted capacity.

## Novelty Check

I searched for “Shannon capacity Alon conjecture strong powers random graph 2026 independence number upper bound”, “independent sets in strong powers random graphs Shannon capacity Janson Alon” and “Janson Shannon capacity graph Alon Erdős Rényi random graph product powers”. Alon–Lubetzky's filtering treats a correlated construction with a prescribed jump, while Lavi–Sason still list the random-graph question. I did not find this simultaneous quantitative exclusion range for ordinary independent edges. The comparison against the previous $2\beta L$ range is internal. I make no claim of an improvement to the literature's unrestricted theta bound or of established priority. For fixed lengths the older $O_k(L)$ root scale remains the same. The improvement is in the dependence on length. For $k\sim tL$, $0<t<2$, the exponent at $p=1/2$ becomes $t/4+o(1)$ instead of the smaller of $t/2$ and $1/2$ up to vanishing terms.

## IEEE T-IT Publication Triage

**PROMOTE to Note** for drafting pending formalization. Correctness 4/5 (complete informal proof, no kernel verification), novelty 4/5 (sampling with weighted collision control and matching obstruction for that extraction), significance 3/5 (unrestricted arrays in a substantially longer range of powers), exposition 4/5.

**Strongest Case for Rejection.** The conjecture concerns a supremum and even a small saving in its square-root upper bound remains out of reach. The obstruction applies only to the particular extraction hypotheses. No matching independence lower bound in the logarithmic window is known here. This merits a focused note on finite powers, with no assertion of a breakthrough on capacity.

## References

- N. Alon, [author PDF](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf), §5, Conjecture 5.1, [Combinatorica 18(3), 301–310, 1998](https://doi.org/10.1007/PL00009824). The conjecture uses base-two logarithms and an absolute constant.
- N. Alon and E. Lubetzky, [author PDF](https://web.math.princeton.edu/~nalon/PDFS/eyall.pdf), Theorems 1–2 and §2, [IEEE Trans. Inf. Theory 52(5), 2172–2176, 2006](https://doi.org/10.1109/TIT.2006.872856). The edge classes in §2 exclude one edge each. Their fixed-prefix result is for that model.
- N. Lavi and I. Sason, [published PDF](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-111.pdf), AIMS Mathematics 11(1), 2747–2796, 2026, p. 2787, open issue 6. I checked the conjecture and the stated square-root theta benchmark there.
- Y. Zhao, [MIT 18.226, Fall 2022, Lectures 16–17](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec16-17.pdf), Theorem 8.1.2 and proof, for the ordered-pair convention in Janson's inequality. The needed form is proved above.

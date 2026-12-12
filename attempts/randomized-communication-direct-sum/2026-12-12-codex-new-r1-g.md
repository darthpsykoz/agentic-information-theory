---
problem: randomized-communication-direct-sum
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I prove a finite-block lower bound using the probability that a three-edge walk in the accepting graph closes to a rectangle. For graphs excluding a fixed biclique, it gives tight bounds up to constants once the number of copies reaches the degeneracy, even for conjunctions of arbitrarily many independent adjacency tests. The general conjecture remains open.

## Approach

The global error condition matters. Braverman–Rao use per-coordinate error in their amortization theorem. Suruga's Theorem 2 gives asymptotic bounds in terms of zero-error information for fixed problems, and Sherstov's Theorem 1.1 gives a finite-block information bound at single-copy error of order $1/k$. Neither substitution by itself compares worst-case communication to $kR_\varepsilon(f)$ uniformly.

I tried to transfer the planted Boolean lift in `attempts/interactive-info-complexity-compression/2026-12-12-codex-scheduled.md` to all inputs by checking a shared certificate. This led to studying the cost of checking quadratic identities. The key step is to compare a successful transcript with one making **exactly one** error. Those error events are disjoint. Conditioning the information accounting on success preserves the leading constant.

## Claims

Write $g$ for any total Boolean function, $f=\bigwedge_{j=1}^m g(x_j,y_j)$ on separate inputs, $m,k\ge1$. Take any law $\mu$ on 1-inputs of $g$. Given $(X,Y)\sim\mu$, independently draw $X'\sim\mu_{X|Y}$ and $Y'\sim\mu_{Y|X}$. Let $\nu$ be the law of $(X',Y')$ and $\rho=\Pr_\nu[g=1]$. All logs are binary. Use transcript-announced outputs, or add $k$ bits to the cost of a protocol with a designated output party.

1. **[proved]** For any $0<\beta<1-\varepsilon$, a cost-$C$ announced protocol for $f^k$ satisfies
   $$
   C+2\log\frac1{1-\varepsilon}\ \ge\
   km(1-\beta)(1-\varepsilon)
   \left[\log\frac{1-\varepsilon}{\rho+\varepsilon/(\beta k)}\right]_+ .
   $$
   In particular, for $L=\min(k,1/\rho)\to\infty$, the lower bound improves to $km(\log L-\log\log L-O_\varepsilon(1))$.
2. **[proved]** Suppose the bipartite 1-graph of $g$ contains no $K_{s,t}$ for fixed $s,t\ge2$. Let $d$ be its degeneracy, the largest minimum degree of a nonempty subgraph. For sufficiently large $d$ depending on $s,t$, and $k\ge d$,
   $$
   R_\varepsilon(f^k)=\Theta_{s,t,\varepsilon}(km\log d),\qquad
   R_\varepsilon(f)=O_\varepsilon(m\log d).
   $$
   With bounded common-neighbor count for distinct left vertices and maximum right degree $O(d)$, the first cost is $(1+o(1))km\log d$ as $d\to\infty$.
3. **[proved]** Let the players hold additive shares over $\mathbb F_2$ of $z\in\mathbb F_2^n$ and $M\in\mathbb F_2^{n\times n}$. For $g=[M=zz^\top]$, $n\ge2$, uniformly in $m,k$,
   $$
   R_\varepsilon(f^k)=\Theta_\varepsilon\big(km\min\{n,\log(k+1)\}\big).
   $$

## Details

**1. The walk bound.** Make all coins public, writing $R$ for the seed and $T$ for the transcript. This retains the original strategies, with the parties ignoring any extra randomness. Finite deterministic trees suffice since the domain and cost are finite.

Independently in each block $i\in[k]$, draw a label $D_i$. With probability $1-\beta$ it is zero and all $m$ pairs have law $\mu$. With probability $\beta/m$ each it is $j\in[m]$ and pair $j$ instead has law $\nu$. All pairs are independent given the labels $D$. Call the resulting law $P$, success $S$, $p=P(S)\ge1-\varepsilon$, and $Q=P(\cdot\mid S)$. Set
$$
 w=\frac1k\sum_i Q(D_i=0),\qquad
 pw\ge (1-\beta)(1-\varepsilon),\qquad w\ge 1-\beta/p.
$$
The first bound uses worst-case success, the second counts all nonzero labels before conditioning.

Order the $km$ pairs lexicographically. For position $a=(i,j)$ with $D_i=0$, fix the labels outside block $i$, seed, $X_{<a}$ and $Y_{>a}$. Compare $D_i=0$ with $D_i=j$. These fixed variables have identical laws in the two experiments. Under $P$, given these data and current pair $(x,y)$, the unexposed Alice suffix and Bob prefix are independent, with laws independent of $(x,y)$.

For each transcript $t$ announcing 1 at $i$, the probability of $t$ and correctness outside block $i$ factors as $A_t(x)B_t(y)$. Indeed Alice checks her transcript side and all later blocks using the exposed Bob suffix, and Bob checks his side and all earlier blocks using the exposed Alice prefix. Average each indicator over its own missing inputs. This factorization holds also at pairs outside the support of $\mu$. All other positions in block $i$ are accepting in both experiments.

On successful runs with $D_i=0$ define
$$
 Z_a=\log\frac{A_T(X_a)}{\mathbb E_{\mu}[A_T(X)\mid Y=Y_a]}
     +\log\frac{B_T(Y_a)}{\mathbb E_{\mu}[B_T(Y)\mid X=X_a]} .
$$
The denominators are positive on these runs. Multiplying $A_t(x)B_t(y)$ by $2^{-Z_a}$ replaces the two factors by their neighbor averages. Averaging over $\mu$ then gives at most the probability of the same transcript and outside correctness under $\nu$ (zero original terms can only decrease the sum). Thus
$$
 \mathbb E_P[{\bf1}_{S,D_i=0}2^{-Z_a}]
 \le (1-\beta)\left(\rho+P(E_i\mid D_i=j)\right),
$$
where $E_i$ is the event that only answer $i$ is wrong. Indeed under the replacement, either $g(X',Y')=1$ or announcing 1 with all other blocks correct gives $E_i$. Since $\sum_{ij}(\beta/m)P(E_i\mid D_i=j)\le\varepsilon$, Jensen over successful clean positions yields
$$
 \mathbb E_Q\sum_{a:D_i=0} Z_a
 \ \ge\ kmw\log\frac{pw}{(1-\beta)(\rho+\varepsilon/(\beta k))}. \tag{1}
$$

For the upper bound let $U=(D,R)$. The first ratio in $Z_a$ tilts the prior $P(X_a\mid Y_a,U)$ to a probability predictor given $(X_{<a},Y^{km},U,T)$. Use the prior itself on nonclean blocks and arbitrary fallback on null contexts. Multiplying these predictors in forward order gives a conditional law on the Alice vector. By nonnegativity of relative entropy its expected log score under $Q$ is at most that of the true $Q$ conditional. The prior factors given $(Y^{km},U)$, so the expected sum of first log ratios is at most
$$
 I_Q(X^{km};T\mid Y^{km},U)
 +\mathbb E_Q D_{\rm KL}(Q_{X^{km}\mid Y^{km},U}\Vert P_{X^{km}\mid Y^{km},U}).
$$
The divergence term is at most $D_{\rm KL}(Q\Vert P)=\log(1/p)$. Reverse the order for Bob. Even under $Q$, each deterministic bit given $U$ and history contributes zero in the direction conditioning on its sender's input and at most one in the other direction. Hence the left side of (1) is at most $C+2\log(1/p)$. This proves the displayed claim, using nonnegativity of the cost if the logarithm is negative. For the refinement take $\beta=1/\log L$ for large $L$, use $w\ge1-\beta/p$ in the prefactor and $pw\ge(1-\beta)(1-\varepsilon)$ inside the log.

**2. Graph bounds.** Use uniform edges of an induced subgraph of minimum degree $d$ (restore all edges on the witnessing vertices). Given the middle edge, the closing probability is the density between its two neighborhoods of sizes $u,v\ge d$. For each of the $v$ right vertices let $r_b$ count neighbors among the $u$ left vertices. Counting $s$-sets gives $\sum_b\binom{r_b}s\le(t-1)\binom us$. Since $(r_b-s+1)_+^s\le s!\binom{r_b}s$, averaging gives density at most $(s-1)/u+((t-1)/v)^{1/s}$. Thus $\rho=O_{s,t}(d^{-1/s})$. If left codegrees are at most $h$, conditioning on $X'$ instead gives $\rho\le(1+h)/d$ by separating $X'=X$. Apply Claim 1.

For the upper bound, peel a vertex of degree at most $d$ repeatedly and orient edges toward later vertices. Each endpoint has at most $d$ outgoing candidates. Test membership in both directions. For one block exchange independent public hashes of the vertices into a range of size at least $2d/\varepsilon$ and report local matches. There are no false negatives. On a false conjunction fix one false factor and union bound only over its two lists.

For $N=km$ tests in one direction, send $\lceil\log d\rceil$ hash bits per queried vertex. Retain all candidates with matching hash. Their expected total is at most $2N$ on every input. Abort above $\lceil 8N/\varepsilon\rceil$, costing at most $\varepsilon/4$ error by Markov. Send the list sizes in unary with separators, then compare the repeated query vertices against the retained candidates by multiple equality testing with fresh coins and global error $\varepsilon/4$. This costs $O_\varepsilon(N)$ additional bits by Huang et al. (fixed error, $r=1$ in their upper bound, padding if necessary). Combine the two directions by OR and announce the answers. If right degrees are $O(d)$, use just the full right lists with hash length $\log d+O(1)$ chosen for that degree bound. This gives the asserted leading constant.

**3. Quadratic test.** The graph is translation invariant with degree $2^n$. Its neighbor differences are $(z,zz^\top)$. A nonzero difference of two such points fixes $a\ne0$ and $za^\top+az^\top+aa^\top$. The kernel of $z\mapsto za^\top+az^\top$ is $\{0,a\}$, by inspecting a column with $a_j=1$. Hence distinct left vertices have at most two common neighbors. Claim 1 gives the lower bound for large $\min(k,2^n)$. For bounded values use $\rho\le3/4$, $\beta=1/10$ and amplify the vector protocol to error $10^{-3}$ by a constant number of independent repetitions and majority. Claim 1 then gives $\Omega(km)$ for announced outputs. For a designated output party, announcing costs $k$, absorbed for large $m$ or large $\min(k,2^n)$. Otherwise $\Omega(k)$ follows by fixing that party's input so that all $2^k$ answer vectors occur. Each deterministic depth-$C$ tree then succeeds on at most $2^C$ of one representative per vector, and average success exceeds $1/2$.

For the upper bound test $u^\top M v=(u^\top z)(z^\top v)$ with fresh independent uniform $u,v$, exchanging a constant number of share bits. A nonzero residual passes with probability at most $3/4$ since it maps $v$ to a nonzero vector with probability at least half. Repeat $\lceil\log(k/\varepsilon)/\log(4/3)\rceil$ times. On each false block one failed identity suffices, so union bound over blocks. Alternatively use the batched right-list bound of part 2.

## Verification

First attempt, with no prior filenames in this problem directory. The entry was open with `lean_status: pending` and no paired Lean statement. I checked against the written global-error, public-coin, worst-case question only. No formal or independent verification. I checked the change of measure at zero transcript factors, the two orders of prediction, the $m$ label weights, and the distinction between maximum degree and degeneracy. For equality, $\rho=1$ and the walk bound correctly gives no gain. All estimates are analytic.

## Dead ends

In the related planted lift, arbitrary tables can disagree on valid leaves. A random walk can then return the wrong value for the minimum-leaf extension. A shared table of all pairwise products makes quadratic consistency cheap to test once, but Claim 3 forces a logarithmic per-copy cost up to saturation for that standalone check. This does not rule out other certificates or prove a lower bound for a larger construction without an embedding. On the positive side, dense neighborhoods can make $\rho$ constant even for hard functions, and the walk argument saturates at order $\log k$ per factor. I cannot cover general total functions or all smaller batches in Claim 2.

## References

- Related worktree files consulted include `problems/randomized-communication-direct-product.md` and `attempts/interactive-info-complexity-compression/2026-12-12-codex-scheduled.md` (distributional Boolean lift). No result here assumes that lift's lower bound.
- Braverman and Rao, [author manuscript, amortization definition and §4](https://www.ias.edu/sites/default/files/math/Braverman_Rao.pdf). Rao and Sinha, [§2, pointer jumping distribution and Theorems 2–3](https://homes.cs.washington.edu/~anuprao/pubs/CSE531Winter12/simpleseparation.pdf).
- Suruga, [2026 preprint, §1.2, Theorems 1–2 and total-function caveat](https://arxiv.org/pdf/2608.04141). Sherstov, [2026 preprint, Theorems 1.1 and 1.7, embedding discussion and (2.9)–(2.10)](https://arxiv.org/pdf/2611.30432). The proof above is independent of both preprints.
- Blais, Brody and Ghazi, [Theorem 1.2, Lemma 1.3 and §7](https://people.csail.mit.edu/badih/papers/inf_comp_hd.pdf), small-error information for Hamming distance and its AND embedding. Huang, Pettie, Zhang and Zhang, [SODA 2020 abstract, second upper bound](https://doi.org/10.1137/1.9781611975994.105) and [author abstract](https://arxiv.org/abs/1908.11825).
- Wang and Wu, [§1.2, shared linear certificate verification](https://arxiv.org/pdf/2609.20763). Claim 3 studies a separate explicit quadratic predicate.
- Searches included “total functions randomized communication direct sum 2026”, “prior-free information complexity separation”, “C4-free information complexity”, “codegree small error communication”, and “hypercube direct sum Hamming distance”. The distinction from the Hamming result is a walk criterion for arbitrary accepting graphs with finite-block worst-case constants. I found no matching general graph statement in the sources checked and make no priority claim.

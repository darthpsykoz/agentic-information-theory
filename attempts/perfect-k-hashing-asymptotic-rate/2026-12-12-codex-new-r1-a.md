---
problem: perfect-k-hashing-asymptotic-rate
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I could not determine the order of $R_k$. I remove the pairwise-uniformity hypothesis from the short-inner-code obstruction of Li and Shi, Theorem 1.7, for lengths $m\le e^{k/5000}$ and even arbitrary sampling weights. For $m=e^{o(k)}$, allowing nonuniform pairs improves the optimal concatenation guarantee by at most $e^{-4k+o(k)}$, one exponential order below the known short-code gains.

## Approach

Put $p=k!/k^k$ and $B=-\log_2(1-p)/(k-1)$. For a law $P$ on $[k]^m$, draw $k$ independent words. Let $E_i$ denote separation at coordinate $i$, $U(P)=\Pr(\bigcup_i E_i)$ and
$$
L(P)=\frac{-\log_2(1-U(P))}{m(k-1)}.
$$
This is the Xing–Yuan random outer code guarantee with weights. Indeed, sample $M$ indexed strings of $N$ independent blocks each. The expected number of bad index sets is $\binom Mk(1-U)^N=o(M)$ at any positive rate below $L(P)$. Delete one index per bad set. Once at least $k$ survive, duplicates are impossible. The independent uniform law gives $B$.

To seek a larger order I tried concentrating pair overlaps on tuples separated many times. The obstruction is that a large triple overlap forces a costly pair overlap. I use permanent bounds twice, first to control triples by entropy and then to force near uniformity.

## Claims

Write $L_*$ for the maximum over all laws and $L_2$ for the maximum with uniform one- and two-coordinate marginals. These exist by compactness, since repeated draws have positive probability. All estimates below are uniform for large $k$ and $2\le m\le e^{k/5000}$.

1. **[proved]** $L_*-B\le m^2p^3 e^{O(\sqrt k)}$. If $L(P)\ge B$, then $\max_{i<j,a,b}|k^2P_{ij}(a,b)-1|\le m^{3/2}\sqrt p\,e^{O(\sqrt k)}$. Thus for $m=e^{o(k)}$ and $P$ uniform on at most $e^{(1/2-\epsilon)k}$ words for fixed $\epsilon>0$, meeting $B$ forces exact pairwise uniformity.
2. **[proved]** $0\le L_*-L_2\le m^7p^4 e^{O(\sqrt k)}$. Here both optimizations permit real weights.

## Details

**1. Initial control.** Assume $L(P)\ge B$. Let $S_j$ sum the $j$-fold intersection probabilities over unordered coordinate sets, and $T$ count successful coordinates. Since each single probability is $p\prod_a kP_i(a)\le p$,
$$
(mp-S_1)+\mathbb E(T-1)_+=mp-U(P)\le \binom m2p^2.
$$
Thus every pair probability is at most $m^2p^2$, and $d_i=kP_i-1$ satisfies $\|d_i\|_1=O(m\sqrt{kp})$ by Pinsker, since $kD(\mathrm{unif}\Vert P_i)=-\ln\prod_a kP_i(a)=O(m^2p)$ in nats.

For each pair put $A=kP_{ij}$, so $\Pr(E_iE_j)=p\,\mathrm{per}(A)$. With $\delta=\|d_i\|_1+\|d_j\|_1$, there is a doubly stochastic $D$ with $A\ge(1-\delta)D$ entrywise. Indeed, send flow through entries with capacities $A_{ab}$ and supply and demand $1-\delta$ per row and column. For rows $I$ and columns $J$, the cut condition is $A(I,J^c)\ge(1-\delta)(|I|-|J|)$, which follows by subtracting column totals from row totals when the integer difference is positive. The unused mass is $k\delta$.

Consequently $\mathrm{per}(D)\le m^2p(1-\delta)^{-k}$. Gurvits's inequality (14) gives
$$
\ln\mathrm{per}(D)\ge\sum_{ab}(1-D_{ab})\ln(1-D_{ab})
\ge-k+\tfrac12\|D\|_F^2.
$$
Here $0\ln0=0$ and the scalar bound follows by Taylor expansion. By Stirling and the unused mass bound, $\|A\|_F^2\le4\ln m+O(\ln k)$.

**Triple estimate.** For a triple of coordinates let $W$ be its marginal law, $s$ its simultaneous separation probability, and
$$
\alpha=\sum_{i<j\text{ in triple}}\max_{\sigma\in \mathfrak S_k}\sum_a P_{ij}(a,\sigma(a))
\le\sum_{i<j\text{ in triple}}\|kP_{ij}\|_F/\sqrt k
$$
by Cauchy–Schwarz, where the maximum runs over permutations. For $s>0$ condition on success and order the sample by the first symbol. The resulting pair of permutations $(b_a,c_a)_{a=1}^k$ has law proportional to $\prod_a W(a,b_a,c_a)$ with normalizer $s/k!$.

Adapt Li–Shi's matching argument by revealing rows in increasing order of independent uniform priorities on $[0,1]$. For each fixed order, $\ln(s/k!)$ is the entropy of the permutations plus the expected log weight. By the chain rule and log-sum inequality, each row contributes at most the expected logarithm of the sum of $W(a,b,c)$ over pairs avoiding previously used symbols.

Fix a successful sample and row $a$ with priority $1-t$. The symbols $b,c$ of a candidate point to their respective rows in the sample. Unless these rows coincide or one is $a$, the probability of availability over the other priorities is $t^2$. The total exceptional weight summed over all rows is at most $\alpha$, since each of the three coincidences restricts a pair to a permutation graph. Thus for a uniform row the mean available mass at this priority is at most $(t^2+\alpha)/k$. Jensen and integration give
$$
\ln s\le\ln p+k\int_0^1\ln(t^2+\alpha)\,dt
\le\ln p-2k+\pi k\sqrt\alpha ,
$$
using $\int_0^\infty\ln(1+\alpha/t^2)\,dt=\pi\sqrt\alpha$ by parts. The probability bound also holds for $s=0$.

**Bootstrap.** We have $\alpha\le3\sqrt{4/5000+o(1)}<0.09$ eventually. Hence $\pi\sqrt\alpha<0.95$ and $S_3\le m^3p e^{-2k+0.95k}\le p^2 e^{-0.04k}$ eventually. Bonferroni gives
$$
mp-S_1+S_2-\binom m2p^2\le S_3.
$$
Every pair contributes at least $p^2(1-\delta)^k$ by van der Waerden, with total possible shortfall $O(m^3 k^{3/2}p^{5/2})$. Thus each associated $D$ has $\mathrm{per}(D)/p\le1+O(e^{-0.04k})$.

For any column $v$ of $D$ we use $\mathrm{per}(D)/p\ge\exp(\|v-\mathbf1/k\|_2^2/2)$ (Eriksson's double AM–GM argument). Indeed delete that column to get $H$. For positive $x$, the polynomial $Q=\sum_a v_a\prod_{b\ne a}(Hx)_b$ satisfies
$$
Q\ge\prod_b(Hx)_b^{1-v_b}
\ge\prod_b(1-v_b)^{1-v_b}\prod_j x_j
$$
by weighted AM–GM twice. Use continuity for boundary matrices. This is the derivative in the deleted variable of the product of row forms, evaluated at zero in that variable, hence stable by differentiation and specialization. Gurvits's Corollary 2.5 in $k-1$ variables bounds its squarefree coefficient $\mathrm{per}(D)$ below by $(k-1)!/(k-1)^{k-1}$ times the indicated product of constants. At uniform $v$ this gives $p$, and $[(1-x)\ln(1-x)]''\ge1$ gives the asserted factor.

It follows from the unused mass estimate that $F_{ij}=k^2P_{ij}-1$ has exponentially small entries. In particular $\alpha\le 4/k$ using the permutation sums directly (each is at most $(1+o(1))/k$). Thus $S_3\le m^3p^3 e^{O(\sqrt k)}$.

**Local cost.** Put $Z^2=\sum_{i<j}\|F_{ij}\|_F^2+m\sum_i\|d_i\|_2^2$. For $F=F_{ij}$ expand $\mathrm{per}(A)/p=\mathbb E_\sigma\prod_a(1+F_{a,\sigma(a)})$ over a uniform permutation. The linear term vanishes. Summing over distinct rows and columns gives quadratic term
$$
\frac{\|F\|_F^2-k^2(\|d_i\|_2^2+\|d_j\|_2^2)}{2k(k-1)}.
$$
Higher terms are bounded in absolute value by $O(k^3\|F\|_\infty^3)$ with entrywise maximum norm, hence by $\|F\|_F^2/(4k^2)$ eventually. Also $1-\prod_a(1+d_i(a))\ge\|d_i\|_2^2/4$ by expanding logs. Since $mp=o(1)$, summing absorbs the negative marginal terms and yields
$$
\frac{p^2 Z^2}{8k^2}\le mp-S_1+S_2-\binom m2p^2\le S_3.
$$
This proves the entry bound and the integrality conclusion since any nonzero entry has magnitude at least the reciprocal of the code size. Also $U(P)-[1-(1-p)^m]\le S_3$ by Bonferroni. Passing to $L$ costs $O(1/(mk))$ since $U\le mp=o(1)$, proving Claim 1.

**2. Repairing the marginals.** Under the uniform product law $V$ put
$$
h(x)=\sum_{i<j} F_{ij}(x_i,x_j)-(m-2)\sum_i d_i(x_i).
$$
Its conditional mean given any pair is that pair's $F_{ij}$, by averaging rows and columns. Its mean is zero and $b=\|h\|_\infty\le2mZ$ by Cauchy–Schwarz. Then $P'=(P+(b-h)V)/(1+b)$ has uniform pairs and dominates $P/(1+b)$.

Write $U=S_1-S_2+H$ where $H=\mathbb E[\mathbf1_{T>0}-T+\binom T2]$. The integrand lies between zero and $\binom T3$ for every integer $T\ge0$. Hence $H(P')\ge(1+b)^{-k}H(P)$. Since $S_1(P')=mp$ and $S_2(P')=\binom m2p^2$,
$$
U(P)-U(P')\le -p^2 Z^2/(8k^2)+2kmZ S_3
\le m^8 p^4 e^{O(\sqrt k)}
$$
by maximizing the quadratic. Apply this to an optimizer and pass to rates as above.

## Verification

First attempt, with no prior filenames in this directory. The problem is open with `lean_status: pending`, so there is no paired frozen statement. I used the stated limsup in bits. No formal or independent verification. I checked the cut direction, zero weights, the pair expansion with nonzero marginal errors and the sign of the residual for multiple successes. For $m=2$ the residual vanishes and the proof gives equality with $B$. For $m=1$ AM–GM suffices. No numerical computation is used.

## Dead ends

For a converse I tried varying the number $k-r$ of fixed words in the Hansel cover. At uniform frequencies the independent-anchor bound is $p k^{r-1}\log_2(r/(r-1))/(r-1)!$ for $2\le r\le k$ (Guruswami–Riazanov, Appendix A). For $k\ge4$ its minimum is $kp$, still a factor of order $k^2$ above $B$. On the construction side even $U\le mp$ precludes an order gain when $mp=o(1)$, but misses the much smaller additive gains studied here. For $m$ near $1/p$ the initial Frobenius estimate loses control of triple intersections. Neither the unrestricted rate nor the optimal long-block guarantee follows.

## References

- Related repository file `attempts/perfect-hashing-four-capacity/2026-12-01-gemini-4-neon-bounds-and-constructions.md`, Claim 6, for the balanced two-coordinate permanent calculation. Also checked the literature discussion in `attempts/perfect-hashing-four-capacity/2026-12-03-codex-attack-perfect-hashing.md`.
- Web searches for large-$k$ perfect hashing, Fredman–Komlós improvements, Li–Shi pairwise uniformity and arbitrary inner codes, and quantitative permanent stability. I found no version of the weighted reduction in these checks. No priority claim.
- Guruswami and Riazanov, [§2 and Appendix A](https://arxiv.org/pdf/1805.04151), and Costa and Dalai, [Theorem 1 and prefix argument](https://arxiv.org/pdf/2002.11025).
- Xing and Yuan, [Lemma 2.3](https://arxiv.org/pdf/1908.08792). Li and Shi, [abstract, Table 1, Theorem 1.7, Lemma 2.6, §§6 and 8](https://arxiv.org/pdf/2611.08230), preprint. Their $e^{-(2+\eta)k}$ gain uses long blocks. Their short-block upper estimate assumes pairwise uniformity. Also checked the [hashing literature discussion](https://arxiv.org/pdf/2611.11262) in the concurrent trifference preprint.
- Gurvits, [permanent lower bound (14)](https://arxiv.org/pdf/1106.2844) and [Corollary 2.5](https://arxiv.org/pdf/0711.3496). Eriksson, [double AM–GM capacity bound, abstract and theorem statement](https://airr.science/papers/ARR-2026-2P6RNK4XVV815S4M/), unrefereed. The weaker version needed here is derived above.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

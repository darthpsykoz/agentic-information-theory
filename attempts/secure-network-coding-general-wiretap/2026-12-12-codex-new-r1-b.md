---
problem: secure-network-coding-general-wiretap
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: reduction
status: unverified
---

## Summary

Uniform approximation of weak capacity is equivalent to uniform Hausdorff computation of bounded almost-entropic cones. For either secrecy definition, deciding whether the capacity supremum equals four is undecidable even for two disjoint four-edge taps leaving the source and capacity promised at most four. The approximation question remains open.

## Approach

I tried to get matching effective bounds by charging for violations of local encoding and decoding directly in the entropy objective. This gives an explicit continuous optimization for weak secrecy. In the reverse direction I use the basis and dependence tests of matroidal network coding with a single reusable random symbol, adapting Chan–Grant's two-tap construction. This keeps the tap size independent of the number of matroid elements at fixed rank.

## Claims

Write $K_m=\overline{\Gamma_m^*}$ for the closed convex cone of almost-entropic vectors in bits, and $K_m(b)=K_m\cap\{h([m])\le b\}$. Assume at least one sink. Include the empty tap for convenience.

1. **[proved]** For $m=1+|E|$, with variables $U,Y_E$, define
   $$
   D(h)=\sum_{e:\operatorname{tail}(e)\ne s}h(Y_e\mid Y_{\rm in(tail(e))})
        +\sum_{t\in T}h(U\mid Y_{\rm in(t)}).
   $$
   Then
   $$
   C_s^{\rm w}=\max_{h\in K_m(2|E|)}
   \frac{\min_Z h(U\mid Y_Z)-D(h)}
        {\max(\{1\}\cup\{h(Y_e):e\in E\})}.
   $$
   Every positive rate strictly below this value admits zero error and vanishing **total** leakage.
2. **[proved]** For a loopless matroid on $a$ elements of rank $r\ge1$ with rank function $\rho$, let $d=\operatorname{dist}_\infty(\rho,K_a)$. Let $k$ count pairs $(i,J)$ with $J$ independent, $i\notin J$ and $\rho(J+i)=|J|$. An effective unit-edge DAG with two disjoint source taps of size $L=r+1$ satisfies
   $$
   \frac{d}{14a}\le L-C_s^{\rm w}\le L-C_s^{\rm p}
   \le \frac{(r+1+2k)d}{1+d}.
   $$
3. **[proved]** Exact comparison at four under the above promise is undecidable for each capacity. Uniform weak-capacity approximation, even restricted to two disjoint source taps of arbitrary size, is equivalent to uniform Hausdorff computation of $K_m(b)$ for positive rational $b$, equivalently to Kupavskii–Terekhov Conjecture 10.2 (non-almost-entropic matroids are recursively enumerable). Uniform perfect-capacity approximation implies these conditions.

## Details

**1.** For the converse use the code entropies divided by blocklength with $U=M$. Fano gives vanishing decoding terms and bounds the limiting rate by $|E|$. Thus a subsequential limit belongs to the indicated compact set, with denominator one, zero penalty and objective equal to the rate.

For achievability take quasi-uniform vectors with entropies $H/t\to h$, $t\to\infty$ (all projections uniform on their supports). This follows directly by approximating finite laws by rational laws and taking uniform joint type classes of sufficiently large multiple lengths. Each projection is uniform by permutation symmetry and Stirling's formula gives convergence. Diagonalize over finite laws approaching $h$.

For each conditional entropy $H(F\mid G)$ in $D$, index $F$ within its fiber over $G$. Each fiber has size $2^{H(F\mid G)}$. Fix the most frequent joint index tuple, an event of probability at least $2^{-D(H)}$, and condition on it, obtaining law $P$. All relay functions and decoders now exist exactly on support. The source can realize any supported tuple by choosing its outgoing symbols, by topological induction. For every tap,
$$
\sum_z\max_u P(u,z)\le 2^{D(H)-H(U\mid Y_Z)},
$$
where $z$ denotes the observation. Indeed conditioning multiplies atom probabilities by at most $2^{D(H)}$ and the original pair was quasi-uniform.

Assign each $u$ independently to one of $2K$ uniform bins. The expected $\ell_1$ distance of the bin and observation law from uniform times $P_Z$ is at most
$\sqrt{2K\sum_z\max_u P(u,z)}$.
For each bin and $z$ the variance is bounded by $\sum_u P(u,z)^2/(2K)$, then sum standard deviations and apply Cauchy–Schwarz over $z$. Take
$n=\lceil\max(t,\max_e H(Y_e))\rceil$ (ignore absent edges) and $K=2^{\lceil nR\rceil}$ for a positive rate strictly below the displayed quotient at $h$. The bound is exponentially small simultaneously in expectation summed over the fixed family. Fix a map with this bound. At least $K$ bins have summed row errors at most twice the average, hence are nonempty and after normalization have each tap law exponentially close to $P_Z$ (divide by the target mass $1/(2K)$ and use the triangle inequality for the mass discrepancy). Use these bins equiprobably and sample conditionally at the source. Each sink recovers $U$ and thus the bin. Entropy continuity on alphabets of log size $O(n)$ gives vanishing total leakage. If all sufficiently large lengths are required, for each target length first fix a rational approximant with strict rate slack, then use the largest multiple type length fitting the edge budgets with a small fixed multiplicative margin. Specifically take $t$ rounded down from $n/(\max(1,\max_e h(Y_e))+\epsilon)$ to a multiple of its denominator, choosing the law within $\epsilon/2$ of $h$ in entropy and $\epsilon$ sufficiently small. This also covers rounding of the message size.

**2. Construction.** A signal of width $b$ uses $b$ parallel unit edges into a dedicated relay that fans out to each use over $b$ unit edges. The converse grants users the entire signal since actual copies can only be functions of it. Unspecified widths are one. Each displayed function denotes a fresh node with exactly those inputs and arbitrary deterministic encoding. Every sink demands $M$.

- The source emits $A=(X,Y)$ and $B=(P,Q)$, the only two taps, with $X,P$ each of width $r$. A sink receives $A,B$.
- Make $V_i=f_i(X)$ and $W_i=g_i(V_i,Y)$. For every basis $F$ add a sink receiving $(B,Y,V_F)$ and for every $i\in F$ another receiving $(B,Y,V_{F-i},W_i)$.
- Make $C=c(Y,Q)$. For each counted pair make $D_{iJ}=f_{iJ}(W_i,V_J,Q)$. For each signal $S$ among $C,D_{iJ}$ add a sink receiving $S$ and a fresh untapped width-$r$ signal directly from the source.

**Extraction.** Work with a limit of normalized code entropies at weak capacity, using compactness and Fano as in Claim 1. Write $H$ for this limit and $\delta=L-H(M)$. The first sink and secrecy imply $H(A\mid B),H(B\mid A)\ge L-\delta$, so $\delta\ge0$, $I(A;B)\le\delta$ and $H(Y\mid X)\ge1-\delta$. The basis sinks and secrecy from $B$ give
$$
H(V_F)\ge r-\delta,\qquad H(W_i\mid Y)\ge1-\delta
$$
by subtracting the other input capacities. Every element lies in a basis. Hence $H(V_i\mid W_i,Y)\le\delta$ by determinism.

Each last sink forces $H(S)\ge1-\delta$ and $H(S\mid M)\le\delta$ by its total width. Fix $D=D_{iJ}$ and $U'=(W_i,V_J)$. Since $I(M;Q)=0$, $H(C\mid Q)\ge1-2\delta$, so $H(Y\mid C,Q)\le2\delta$. Also
$$
H(C,D)\le H(Q)+I(C,D;A)\le1+2\delta
$$
because both are functions of $(A,Q)$ and $I(C,D;A)\le I(M;A)+H(C,D\mid M)\le2\delta$. Thus $H(C\mid D)\le3\delta$ and $H(Y\mid U',Q)\le5\delta$. Removing $Q$ costs $I(Y;Q\mid U')\le I(Y,U';Q)\le I(A;B)\le\delta$ since $(Y,U')$ is a function of $A$.

Now $H(W_i\mid X)\ge H(Y\mid X)-H(Y\mid W_i,X)\ge1-7\delta$. Consequently $I(V_i;W_i\mid V_J)\le7\delta$, and
$$
H(V_i\mid V_J)\le 7\delta+H(Y\mid U')+H(V_i\mid W_i,Y)\le14\delta.
$$
For any set take a maximal independent subset $J$. Extending it to a basis gives $H(V_J)\ge |J|-\delta$. Adding the remaining elements costs at most $14a\delta$ in total. The projected vector is almost entropic, proving the lower bound on the deficit.

**Perfect code.** Take a nearest point in $K_a$ (closedness and finite dimension) and approximate by quasi-uniform variables as above. Their full support has log size at least $t(r-d-o(1))$, singletons at most $t(1+d+o(1))$. Fix joint fiber indices for all $k$ dependencies $V_i\mid V_J$ as in Claim 1, losing at most $t(2kd+o(1))$ bits of log support. On the retained set each basis determines the whole tuple and every tested dependence holds exactly.

Choose blocklength $n/t\to1+d$ large enough for all singleton alphabets. Index a subset of retained tuples by $b$ bits $X$, with $b\le rn$ and $b/t\to [r-(1+2k)d]_+$, using one tuple if necessary. Choose independent uniform pads $X,Y$ with $Y$ of length $n$. Split a padded message into $b$ and $n$ bits. Send their XORs with $X,Y$ as $P,Q$ respectively, padding $P$ to width $r$. Both taps are individually independent of the message. Send the indexed tuple as $V$, and $W_i=V_i\oplus Y$ using fixed $n$-bit labels. Basis sinks recover $X,Y$. The last nodes can all send $Y\oplus Q$ since $V_J$ recovers $V_i$, and their extra source links carry the first message part. This gives rate approaching $1+[r-(1+2k)d]_+/(1+d)$, sufficient for the bound. Repeat a fixed code and pad for any strictly smaller rate. No uniformity of the retained coordinate projections is needed.

**3.** By Claim 2, having capacity equal to $L$ for either capacity is equivalent to almost-entropicity. Yashfe's Theorem 1 proof (§7.2 and Construction 24) uses finite computable families of rank-three matroids, with at least one almost entropic exactly for a nontrivial group element in the undecidable word problem there. Delete loops, which can be restored as constants. This gives the fixed threshold and tap sizes. A precision oracle for either capacity would semidecide strict deficit and hence enumerate non-almost-entropic matroids of arbitrary rank (rank zero is trivial).

For clarity, the remaining computability steps follow the December 8 network attempt below. By Matúš's free expansion theorem (Kupavskii–Terekhov, Theorems 2.4 and 2.7), after checking polymatroid axioms and clearing denominators, the natural matroid of an integer polymatroid is almost entropic iff the polymatroid is, with the reverse implication by grouping. Thus rational points outside $K_m$ would be enumerable.

In nonempty coordinates the vectors $\mathbf1[A\cap S\ne\emptyset]$ indexed by nonempty $S$ form a rational basis by subset inversion and are entropic by copying one bit. Their sum $u$ therefore has a computable rational interior radius $\eta>0$ in sup norm (use the inverse matrix). List balls of radius $s\eta$ centered at rational $x$ whenever $s>0$ is rational and $(x+su)/(1+s)$ is certified exterior. Convexity makes each ball exterior, since a cone point in it could be averaged with a point within $\eta$ of $u$ to give the tested point. They cover the exterior by taking small $s$ then $x$ sufficiently near the desired point. Inside $[0,b]^{2^m-1}$ enumerate also balls of requested small radius around dense computable cone points from rational finite laws with total entropy strictly below $b$ (scale inward first for boundary points). Search for finite coverage by both lists using rational inner boxes. Compactness guarantees termination and the latter centers, rounded with slack, give a Hausdorff net. Conversely nets semidecide positive distance for matroid ranks. Finally Claim 1's quotient has a computable modulus on the box by elementary interval bounds since its denominator is at least one. Thus nets suffice for weak capacity.

## Verification

First attempt. The problem file has status open and lean_status pending. No frozen statement exists, so I checked against the mathematical formulation only. I rechecked the loss from removing $Q$, the use of one shared $Y$ across all tests, zero-width message parts, and the case of no dependencies. With no sinks the reliability requirement is vacuous and capacity unbounded under that convention. No numerical or formal verification is claimed.

## Dead ends

Exact undecidability cannot supply a computable positive gap on every deficient instance. Such a gap combined with an approximation oracle would decide the exact test, but the reduction only detects a strictly positive distance. Enumerating finite laws gives lower bounds in Claim 1 without a stopping rule for upper bounds. Binning controls marginal discrepancies without forcing them to be zero, so neither general perfect-capacity sufficiency nor weak versus perfect equality follows. Trying to reuse a basis coordinate as $Y$ also breaks the extraction step $H(Y\mid X)\ge1-\delta$.

## References

- No earlier file for this problem. Related files under attempts/network-coding-capacity-decidability/ consulted for the deficit argument and computability bridge were 2026-12-03-codex-attack-network-computability.md, 2026-12-06-gemini-4-neon-index-colocated-equivalence.md and 2026-12-08-claude-opus-5-5-kupavskii-terekhov-bridge.md.
- Chan and Grant, [Network Coding Capacity Regions via Entropy Functions](https://arxiv.org/pdf/1201.1062), Propositions 3.1–3.2, §VI, Theorem 7.3 and Appendix C. Their reduction already uses two taps. Here one pad serves all matroid dependence tests and the deficit estimate controls near saturation.
- Jalali and Ho, [On Capacity Region of Wiretap Networks](https://arxiv.org/pdf/1212.3859), abstract and Theorems 2–3 on secrecy and entropy bounds. Claim 1 uses only source randomness.
- El Rouayheb, Sprintson and Georghiades, [A New Construction Method for Networks from Matroids](https://eceweb1.rutgers.edu/~csi/docs/MatroidalNet.pdf), introduction and scope of the vector-linear reduction.
- Yashfe, [On the recognition problem for limits of entropy functions](https://arxiv.org/pdf/2509.06302), Theorem 1, Construction 24 and §7.2. Kupavskii and Terekhov, [Almost entropic matroids and (k,L)-systems](https://arxiv.org/pdf/2610.27892), free expansion, Appendix A and §10.
- Web searches covered “secure network coding” with “almost entropic”, “colocated”, “weak perfect secrecy”, “matroids undecidable capacity”, and 2026 entropy-cone approximation. I found no fixed four-edge comparison or explicit penalty formula in the sources checked. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

---
problem: quantum-ldpc-rate-distance
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For binary CSS codes with checks of fixed weight at most $w\ge4$, any fixed rate above
$(w-4)(w-2)/(w^2+2)$ forces distance $O(\log n)$. In particular a CSS family with linear distance needs redundancy at least $6(w-1)/(w^2+2)$ asymptotically. I also get $5/(w+2)$ for arbitrary binary stabilizer codes. Neither argument needs a bound on the number of checks meeting a qubit.

## Approach

I checked the attempted resolution against the [problem](../../problems/quantum-ldpc-rate-distance.md) and the [Lean statement](../../lean/InfoTheory/Problems/QuantumLdpcRateDistance.lean). The reviewed construction fixes a high-rate base family before amplification, then fixes the block width before the length cutoff. A pure logical occupies linearly many base blocks, so the local symbol distance and the cut condition force it onto many output blocks. The same condition bounds the number of low-support stabilizers, as required by the [formal mixing criterion](../../lean/InfoTheory/PaperProofs/QuantumLdpcCssBlockMixing.lean). I tried to bypass the high-rate base input by using blocks with only local checks. A logical on one such block survives the permutation and final mixing on at most a constant number of bits. I found no way to obtain the requisite unbounded-length outer witnesses in Lean this way. I found no gap in the reviewed mathematical achievability argument.

I therefore pursued Claim 5 of [the weight converse](2026-12-12-claude-opus-5-5-weight-rate-converse.md). There is stronger prior art than that attempt recorded. Wei et al., Theorem 4, (12) and (15), already give $2/(1-R)$ for distance two and $(3+R)/(1-R)$ for CSS distance at least three, as lower bounds on $w$. In particular their result alone implies the conjectured absolute improvement over $2/w$ for large $w$.

I asked how much growing distance strengthens that bound. Weight-two syndrome columns give graph edges. The cycles can represent stabilizers. The main step is to bound how many independent stabilizers can be spent on those edges while the opposite sector still protects the logical qubits. A second step tracks the cost of lifting errors through deleted coordinates, so a very high qubit degree causes no difficulty.

## Claims

Let $n$ denote the initial blocklength, $k$ the encoded dimension, $r=n-k$, and $d$ the distance. Fix an integer $w\ge4$. Assume a generating set of checks of weight at most $w$. In the CSS case use pure checks, as in the problem. Even if mixed generators were supplied for a CSS stabilizer, their pure projections would suffice.

1. **[proved]** For binary CSS codes with $d/\log n\to\infty$,
   $$
   \limsup\frac{k}{n}\le\frac{(w-4)(w-2)}{w^2+2}.
   $$
   This gives $0,1/9,4/19$ at $w=4,5,6$. A weight witnessing the positive-rate case of the frozen statement must satisfy
   $$
   w\ge5,\qquad 2h_2(\delta)+\varepsilon\ge\frac{6(w-1)}{w^2+2}.
   $$
   Thus the leading necessary coefficient in $w\ge (6-o(1))/(2h_2(\delta)+\varepsilon)$ is six as the denominator tends to zero.
2. **[proved]** For general binary stabilizer codes with $d/\log n\to\infty$,
   $$
   \limsup\frac{k}{n}\le\frac{w-3}{w+2}.
   $$
   For either claim a fixed positive rate excess above its ceiling implies $d=O_{w,\mathrm{excess}}(\log n)$. Explicit finite inequalities are given below.

## Details

### Common estimates

Work modulo Pauli phases. A stabilizer $S$ is an isotropic binary space of dimension $r$. A logical is a vector in $S^\perp\setminus S$ under the symplectic pairing. A syndrome lists the pairings with an independent generating set chosen from the given checks. For CSS codes the two pure exclusions in the problem suffice for this distance convention. A mixed logical has at least one nontrivial pure component, whose support is contained in the mixed support.

Fix a positive integer $T$ and set
$$
B=(w+1)^T,\qquad M=B^3,\qquad E=n/B.
$$
For the rest of the proof suppose
$$
d\ \ge\ 8 B^4\ln(2n). \tag{1}
$$
Give each site a positive cost, initially one. The cost of an error is the sum on its support. We maintain logical cost at least $d$. A light site has cost at most $M$. Each of at most $2T$ rounds multiplies total cost by at most $w+1$, so at every stage at most $E$ sites are heavy. Use the original $n$ in all error terms.

**Graph estimate.** Take independent *error vectors* of cost at most $M$ whose syndrome columns each have weight two. Independence here is in the binary Pauli space, before taking syndromes. Make one edge per vector on the check vertices, allowing parallel edges. In any application there are at most $n$ vertices. Let $l$ be the number of edges, $a$ the binary incidence rank, and $t$ the dimension of the stabilizers in the span of the chosen errors. Then
$$
0\le l-a-t\le 2E. \tag{2}
$$
Indeed the cycle space is the kernel of the incidence matrix and the error map is injective. Delete one edge of a cycle of length $<g=8B\ln(2n)$ while possible, including two-cycles. Every such cycle gives a stabilizer by (1). They are independent in deletion order, since a removed edge never reappears. Each deletion decreases cycle dimension by one.

The remaining simple graph has girth at least $g$. On a connected component with a cycle and $v$ vertices, write $u$ for the average degree. The irregular Moore bound of Alon–Hoory–Linial, Theorem 1, gives $v\ge(u-1)^{\lfloor(g-1)/2\rfloor}$ (use the actual integer girth in the theorem). The exponent is at least $g/4$, so $u-1\le\exp(1/(2B))\le1+1/B$. The cycle dimension there is at most $v/(2B)+1$, and there are at most $n/g$ cyclic components. Forests contribute zero. This proves (2), even if some remaining cycles are also stabilizers. For a classical parity-check matrix with minimum nonzero word cost at least $d$, the same argument on weight-two columns has $t=0$.

**Quantum deletion rounds.** At a current stage mark a light qubit bad if some nonidentity single-site Pauli has syndrome of weight zero or one. Denote the number by $b$. In a CSS code such a Pauli can always be taken pure since the two component syndromes occupy disjoint row sets. One round removes at least $b/(w+1)$ sites, preserving $k$, the row bound and the lower bound on logical cost.

* A site admitting a zero syndrome has a single-site stabilizer by (1). All such sites can be removed at once. Every check restricts there to identity or that stabilizer's local Pauli. Projection drops the rank by exactly the number of removed sites and a subset of projected rows gives a basis. Zero extension lifts each remaining logical, with unchanged cost.
* On each of the other bad sites choose one unit syndrome and its Pauli $P_i$. Keep one site per distinct syndrome row $a_i$. This retains at least a $1/w$ fraction of these sites, since the row must meet each of them. Remove the chosen sites and their rows simultaneously. At site $i$ all surviving rows act by identity or $P_i$, so their restrictions still commute. They remain independent. Otherwise a nonzero old row combination of surviving rows would be supported on the deleted sites as a product of the $P_i$. Its syndrome must vanish, impossible for a nonempty product by the distinct unit syndromes.

  For a reduced normalizer $v$, extend by identity and add $P_i$ exactly when the extension anticommutes with row $a_i$. This cancels all missing syndrome bits. If the lift were a stabilizer, pairing with each $P_i$ shows its expansion uses no removed row. Its projection would then be a reduced stabilizer. Thus a logical lifts to a logical. For surviving $j$, set
  $$
  c'_j=c_j+\sum_{i:\ j\in\operatorname{supp}(a_i)}c_i .
  $$
  Each added Pauli is paid for by at least one site of $v$ in that row. Summing these costs uses each deleted cost at most $w$ times. This proves the total-cost bound and preserves the required distance in the new costs.

Use whichever of these two operations removes more sites. Both preserve CSS form when applicable. Repeating for $T$ rounds, possibly with empty rounds, gives some **pre-round** stage with
$$
b\le (w+1)n/T.
$$
Use this stage throughout. Write $m$ for its length and $s=m-k\le r$ for its stabilizer rank. Call a light site good if it is not bad. The number of sites outside the light good set is at most $D=E+(w+1)n/T$. Every nonidentity Pauli on a light good site has syndrome weight at least two.

**Classical estimate.** Suppose a binary classical code of length at most $n$ and dimension $K$ has parity checks of weight at most $w$, rank $p$, initial total cost at most $Bn$, and minimum nonzero word cost at least $d$. Then
$$
3K\le (w-2)p+F,\qquad F=5E+2n/T. \tag{3}
$$
Choose independent checks. Light zero columns are impossible. Light weight-one columns occupy distinct rows, since a coincident pair would give a nonzero word of cost at most $2M<d$. Delete all these columns and their rows. The remaining checks are independent, and each reduced word extends uniquely by the missing parity bits. The same cost update as above pays for these bits. Dimension stays $K$. After at most $T$ additional rounds, use a pre-round stage with at most $n/T$ light weight-one columns. Write $p'\le p$ for its rank. By (2) there are at most $p'+2E$ light weight-two columns. Counting the ones in the matrix gives
$$
wp'\ge 3(K+p')-3E-2n/T-(p'+2E).
$$
Rearranging and using $p'\le p$ proves (3).

### Claim 1. Retaining dimension outside the graph

Let $X,Z$ be the remaining independent CSS check matrices of ranks $x,z$ with $x+z=s$. Let $A$ consist of the light good sites where the column of $X$ has weight two. Write
$$
l_X=|A|,\quad a=\operatorname{rank} X_A,\quad
t_Z=\dim\{v\in\operatorname{row}Z:\operatorname{supp}v\subseteq A\},
\quad h=l_X-a-t_Z .
$$
Applying (2) to single-site $Z$ errors gives $0\le h\le2E$.

**Projection argument.** Put $H=[m]\setminus A$. Starting with the column span of $X_A$, extend to full rank with a set $P$ of $x-a$ columns from $H$. Keep $J=H\setminus P$. The classical matrix $Z_J$ has rank **exactly** $z-t_Z$. Indeed projection onto $H$ has this rank. If a row combination of $Z$ vanishes on $J$, then its coefficients on the coordinates in $P$ must be zero by orthogonality to $X$ and independence of $X_P$ modulo the span of $X_A$. Hence the second projection does not reduce rank.

Every nonzero word in $\ker Z_J$ extends by zero to an $X$ logical. It commutes with $Z$ and cannot be a nonzero $X$ stabilizer, since $X_{A\cup P}$ has full row rank. Thus it has cost at least $d$. Its classical code has dimension
$$
|J|-(z-t_Z)=m-l_X-(x-a)-z+t_Z=k-h .
$$
This is the point of keeping track of *cycle dimension modulo stabilizers*. Discarding all of $A$ costs only $h$ logical dimensions in this classical reduction. The usual CSS shortening on an information set corresponds to $A=\varnothing$.

By (3),
$$
3(k-h)\le(w-2)(z-t_Z)+F.
$$
Substitute into $l_X=a+t_Z+h$, using $a\le x$, to obtain
$$
l_X\le s-\frac{3k}{w-2}+2E+\frac{6E+F}{w-2}.
$$
The identical estimate holds for $l_Z$ with the sectors exchanged. The light good sites contribute at least $6(m-D)-l_X-l_Z$ incidences in total. Since there are at most $ws$ incidences, substituting $m=k+s$ yields
$$
\left(6+\frac6{w-2}\right)k
\le (w-4)r+6D+4E+\frac{12E+2F}{w-2}. \tag{4}
$$
Here $w\ge4$ permits replacing $s$ by $r$. Divide by $n$ and send $T$ to infinity after the length limit. The resulting inequality gives Claim 1. For a positive target in the frozen statement, the actual dimension is at least the requested $k$, and $d\ge\delta n$ satisfies (1) eventually for each fixed $T$. Weights below four are covered by the weight-four ceiling by monotonicity. Rearrangement gives the asserted necessary weight bound.

### Claim 2. Local Pauli choices

At a light good site, let $q$ be the number of checks acting nontrivially, with local Pauli multiplicities $u_X,u_Y,u_Z$. The syndrome weights are $q-u_X,q-u_Y,q-u_Z$, all at least two. Thus $q\ge3$. When $q=3$ the multiplicities are all one, giving two independent local errors of syndrome weight two. When $q=4$ some multiplicity is two, giving one such error. Select these two or one respectively, and none for $q\ge5$.

The selected Paulis are independent over the binary field, including at sites contributing two. Their number $l$ satisfies $l\ge5(m-D)-ws$. In (2) both $a$ and $t$ are at most $s$, so $l\le2s+2E$. Consequently
$$
5k\le(w-3)r+5D+2E . \tag{5}
$$
The same limits give Claim 2. For a fixed positive rate excess in either claim, choose $T$ so the errors in (4) or (5) divided by $n$ are smaller than the excess times the coefficient obtained after moving all $k$ terms to the left. Then (1) must fail, giving the logarithmic distance conclusion.

## Verification

The proofs are unrefereed and have not been formalized in Lean. The [standalone checker](2026-12-12-codex-scheduled.py) uses Python 3.10+ and exact binary and rational arithmetic. From the repository root run

```sh
python3 -B attempts/quantum-ldpc-rate-distance/2026-12-12-codex-scheduled.py
```

- It enumerates all ordered orthogonal pairs of binary subspaces on five sites, with one reduced basis each, and all 32 choices of $A$. All 184,608 projections passed the rank, dimension and logical tests. In 45,747 both $t_Z$ and $h$ were positive.
- On the $4\times4$ toric code it omits the origin star and one face and takes all 28 weight-two star columns. The check gives $t_Z=12$ and $h=2$. This example tests the projection identity for arbitrary $A$, without imposing (1) or the light-good restriction.
- For the five-qubit perfect code with two $X$ ancillas controlling CNOTs into the same data qubit, it tests every nonempty compatible group of unit-syndrome pivots and every reduced normalizer word. All 3,956 lifts passed with site costs $(1,4,3,1,2,5,7)$.
- It checks the final rational rate identities and strict comparisons for $4\le w\le500$. These finite tests do not establish an asymptotic bound.

**Prior art.** I searched for “quantum LDPC rate bound check weight CSS codes”, “stabilizer check weight asymptotic bound Wei Han Li”, “classical LDPC upper bound degree two variable nodes” and “CSS quantum codes classical shortening distance”. In [Wei et al. v2](https://arxiv.org/html/2601.19848v2), Theorem 4 and Appendix F, the CSS ceiling at distance at least three is $1-4/(w+1)$, sharp at distance three. Their general ceiling at distance at least four is $1-3/w$. In the superlogarithmic regime (4) and (5) improve these by $2(w^2-7)/((w+1)(w^2+2))$ and $2(w-3)/(w(w+2))$, respectively. These comparisons concern the rate bounds alone. [Wang et al. v1](https://arxiv.org/html/2601.15446v1) also treat low weights and finite-length LP constraints. I found no general fixed-weight formula there giving these conclusions. [Sarvepalli–Klappenecker, Lemma 2](https://arxiv.org/pdf/0812.2674#page=3) already extract two classical codes from a CSS pair. The added step here chooses an entire graph edge set before extending the pivots and charges the stabilizer rank lost to that graph. I found no matching asymptotic argument in the sources checked.

## Dead ends

- Using a direct sum of fixed local inner codes in place of the high-rate base fails even after the final block maps. A logical initially confined to one left block reaches at most $\Delta$ right blocks of fixed width. This leaves the formal high-rate input and amplification construction open.
- Forbidding short cycles outright would assume away degeneracy. The toric example illustrates the scale of the error. Even charging each sector the entire opposite stabilizer rank gives only $6m\le(w+2)s+o(n)$ in the limiting argument. The projection in Claim 1 reserves rank for actual encoded information.
- Multiplying distance losses by the maximum qubit degree in every deletion round gives no row-only result when that degree grows with length. Tracking total lift cost allows exceptional heavy sites to be omitted in the counts.

The optimal weight as a function of the GV parameters remains undetermined. The lower bound permits the weight to depend on $\delta,\varepsilon$ as required by the statement. It supplies no disproof and does not certify the existing achievability proof in Lean.

## References

- All earlier attempts consulted in this directory, in chronological order
  - [Preprint audit](2026-11-28-claude-opus-5-5-preprint-verification.md)
  - [CSS construction](2026-12-02-codex-open-codes.md) and [asymmetric construction and hashing](2026-12-02-codex-solve-first.md)
  - [Cut and scalar simplification](2026-12-03-codex-attack-qldpc.md) and [independent review](2026-12-06-claude-opus-5-5-review-css-gv-proof.md)
  - [CSS transport](2026-12-08-claude-opus-5-5-css-transport-lean.md) and [finite block mixing](2026-12-08-codex-scheduled.md)
  - [Distance-two converse and Claim 5](2026-12-12-claude-opus-5-5-weight-rate-converse.md)
- F. Wei, Z. Han, A. Y. He, Z. Li and Z.-W. Liu, [Theory of low-weight quantum codes](https://arxiv.org/html/2601.19848v2), Theorems 4 and 25.
- L. Wang, A. Z. Liu, R. Li, A. Kubica and S. Gu, [Check-weight-constrained quantum codes](https://arxiv.org/html/2601.15446v1), §§III–IV.
- P. Sarvepalli and A. Klappenecker, [Degenerate quantum codes and the quantum Hamming bound](https://arxiv.org/pdf/0812.2674), Lemma 2.
- N. Alon, S. Hoory and N. Linial, [The Moore bound for irregular graphs](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf), Theorem 1.
- A. Leverrier and G. Zémor, [Efficient decoding up to a constant fraction of the code length for asymptotically good quantum codes](https://arxiv.org/pdf/2206.07571), Theorem 10.
- T. Mittal, S. Srivastava, M. Tulsiani and M. Wootters, [Random quantum LDPC codes approaching the Gilbert–Varshamov bound](https://arxiv.org/pdf/2610.02648), §5.1.

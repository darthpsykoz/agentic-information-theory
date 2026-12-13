---
problem: orbital-codes-capacity
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I claim a negative answer to Ahlswede's Question 1 on every nontrivial BSC. The argument separates large alternating actions from the other coordinates, then uses the reliability required of their inner codes to stop the recursion. The complete claim remains unverified in Lean.

## Approach

The December 6 wreath argument stalled at a global constraint on the product of the inner permutations. Enlarge to the full wreath orbit and pay the index **once in success probability**. Even after this payment, almost all inner orbits must have large minimum distance. A separate group reduction gives a uniform rate gap at such distances. For the remaining bounded coordinate orbits, count the projections detecting each nonabelian chief factor.

## Claims

Use bits, fix $0<p<1/2$, write $C=1-h_2(p)$, and let $P_c$ be optimal success under the uniform law on distinct words.

1. **[proved]** There is $a(p)>0$ such that length-$n$ binary permutation orbits of minimum distance greater than $3(\log n)^2$ and $P_c\ge1/2$ have rate at most $C-a(p)$ for all sufficiently large $n$. Singleton codes have infinite distance.
2. **[proved]** There is $g(p)>0$ such that for arbitrary coordinate groups, $P_c\to0$ whenever $n\to\infty$ and the rate is at least $C-g(p)$. Consequently the frozen universal statement is false and $\mu^*(\mathrm{BSC}(p))\ge g(p)$.

## Details

**Basic comparisons.** For $J\le G$, $P_c(vG)\le P_c(vJ)$ and $|vG|\le[G:J]|vJ|$ by revealing a right coset of a uniform group element. Success multiplies on Cartesian products. For arbitrary nonempty codes $U\subseteq V$,
$$
 |U|P_c(U)=\sum_y\max_{x\in U}W(y|x)\le |V|P_c(V).
$$
These statements allow stabilizers. A distance-$d$ pair in an orbit gives $1-P_c\ge p^d/2$ by translating the pair and averaging the binary testing inequality, since the row overlap is at least $p^d$.

**Bounded coordinate orbits.** Take $0<\delta<C$ from the solvable strong converse of December 4, Claim 1, with $D_0=4$. For every fixed $s$ and $c>0$, if coordinate orbits have size at most $s$ and $P_c\ge c$, then
$$
 \log |vG|\le n(C-\delta/2)+O_{s,c,p}(1). \tag{1}
$$
Here is why the same gap works independently of $s$. Let $F$ be the image of $G$ on the product of the sets of projected codewords on the coordinate orbits. Each factor action has order at most $s!$, and the joint action is faithful for $F$. Take a chief series of $F$. For a nonabelian chief factor $M/L$, mark position $i$ (a coordinate orbit) if $\pi_i M\ne\pi_i L$. At a marked position the induced map from $M/L$ onto $\pi_i M/\pi_i L$ is injective by chief minimality. Each position gets at most $\log(s!)$ marks along the series by successive order ratios.

There is a nonidentity element supported entirely on the marked positions for each such factor. At each unmarked $i$, $M\cap\ker\pi_i$ maps onto $M/L$. Intersecting these normal subgroups still maps onto $M/L$, since the commutator of any two lies in their intersection and the nonabelian chief factor is perfect (its derived group is nontrivial and normal under $F$). For an empty intersection use $M$. In particular the marked set is nonempty. Lift the resulting element to $G$ and conjugate so it moves the seed, possible since it moves some projected word. Off the marked set it fixes every projected word, even if it permutes coordinates there.

Fix an integer $D$. A disjoint family of marked sets of size at most $D$ has bounded cardinality. Indeed the lifts for this family act independently on the seed in the sense that their generated orbit is the Cartesian product of their individual cyclic orbits on these sets, constant elsewhere. On all projected words each lift is identity on the other sets. Thus $c\le(1-p^{sD}/2)^k$ for $k$ sets. A maximal disjoint family hits every such set, so the incidence bound gives only $O_{s,D,c,p}(1)$ such factors. Larger sets account for at most $n\log(s!)/D$ factors.

The kernel of conjugation on all nonabelian chief factors is solvable. Intersect the chief series with that kernel. Its successive images in nonabelian factors lie in their trivial centers, and the remaining factors are abelian. Each conjugation action costs at most $\log((s!)!)$ bits by the injection above. Choosing $D$ sufficiently large gives a solvable subgroup of $F$ of log index at most $n\delta/4+O_{s,c,p}(1)$. It has a solvable lift surjecting onto it. Indeed choose a minimal surjecting subgroup in its preimage. For each Sylow subgroup of the kernel of that surjection, its normalizer in the minimal subgroup still surjects by Sylow conjugacy in the kernel. Hence every such Sylow subgroup is normal, so the kernel is nilpotent. The lifted orbit has exactly the image subgroup's orbit size and success at least $c$. The solvable converse bounds its log size by $n(C-3\delta/4)+O_{c,p}(1)$, proving (1).

**Reduction on unrestricted coordinate orbits.** Fix a large integer $S$. Recompute coordinate orbits after each subgroup restriction. On each nonsingleton orbit of size $u=mb$, take a coarsest proper invariant partition, giving a primitive action on $m\ge2$ blocks of size $b$, possibly $b=1$. Leave aside singletons and orbits with both $m,b\le S$. Their groups embed in $S_b\wr S_m$ and these coordinate orbits have size at most $S^2$.

If any remaining orbit has $m\le b^2$ or its primitive quotient omits $A_m$, pass to the kernel of this block action. Charge the log index equally to its $u$ coordinates. The cost per coordinate is at most $O(\log u/u^{1/3})$ in the first case by $m!$, and $O(\log u/\sqrt u)$ in the second by the Halasi–Liebeck–Maróti base bound $\max(\sqrt m,25)$. Each charged coordinate's orbit shrinks at least by half.

Otherwise all remaining orbits have $m>b^2$, $m>S$ and alternating or symmetric top. Choose the largest $m$. On the orbits of this degree the joint top action has derived group a product of diagonal $A_m$'s by the December 1 subdirect lemma. Within one diagonal class relabel the blocks so the entire top action is simultaneous, by $\operatorname{Aut}(A_m)=S_m$ and trivial centralizer for $m\ge7$. Combine corresponding blocks in this class, giving $m$ blocks of total width $B=\sum b$. Write $P\le S_B\wr S_m$ for the projection onto this class.

If $B\ge(\log m)^2$, kill this simultaneous block action. Charge at most $\log m/B\le1/\log m$ per coordinate. Along any coordinate the successive degrees of these charges decrease from $m$ to at most $\sqrt m$, since its new orbit lies in its own old width-$b$ block. Hence these charges sum to at most $2/\log S$. The previous halving charges also sum to $o_S(1)$ by summing over dyadic intervals above $S$. These estimates hold even with intervening restrictions, since orbits never grow.

**Isolating a class with $B<(\log m)^2$.** Write $J\trianglelefteq P$ for the projection of elements acting pointwise trivially outside the class. Its top contains $A_m$. Indeed first kill just the other degree-$m$ top actions. The chosen alternating diagonal survives. The exterior image of this kernel has no section isomorphic to $A_m$ (a section is a quotient of a subgroup). On other degree-$m$ orbits only bases of widths $<m$ remain. All other orbits embed in wreath products with both parameters $<m$. Each smaller symmetric group has order $<|A_m|$, and absence of this simple section is preserved by extensions and products, by taking the image of the intersection with the normal subgroup in a proposed simple quotient. Therefore killing the exterior cannot lose the chosen $A_m$, since its top image modulo the surviving normal image is a quotient of the exterior image.

For large $S$, $m\ge4B$. By December 6 Gemini Claim 1, after relabeling inside blocks, $P$ contains the pure block $A_m$ and for some $N\le S_B$,
$$
 T=N^{(0)}\rtimes A_m\le P,\qquad [P:T]\le 2B!,\qquad
 T\le Q=N\wr S_m,\qquad [Q:T]\le2B!.
 \tag{2}
$$
Here $N^{(0)}$ imposes zero sum in the abelianization. For $B=1$ take $N=1$. In fact $T\le J$. The quotient $P/J$ is an extension of a group of order at most two by an image of the base kernel (equivalently, modulo that base image it has order at most two). Thus it has no $A_m$ section, so the pure $A_m$ lies in $J$. Commuting a balanced pair $(x,x^{-1})$ in $T$ with an even permutation moving only its first slot among the two produces another balanced pair in $J$. Conjugating gives all such pairs, which generate $N^{(0)}$ by successive cancellation and single-slot commutators as in the splitting proof.

**Proof of Claim 1.** At every such class the pure alternating group supported there fixes the seed since its generating three-cycles move at most $3B<3(\log n)^2$ bits. Thus passing to the top kernel costs at most a factor two in orbit size, as the seed stabilizer projects onto $A_m$. Charge $1/(mB)$ per coordinate, again summable by the square-root decrease. Repeat until (1) applies with $s=S^2$. Every step shrinks some orbits, and subgroup success stays at least $1/2$. Take $S$ large enough that all charges sum to less than $\delta/8$ per coordinate. This proves Claim 1 with $a=\delta/4$.

**Rate of an isolated class.** For a seed $w$ on the class, there is $\gamma(p)>0$ such that for all sufficiently large $m$, $B<(\log m)^2$,
$$
 P_c(wQ)\ge 1/(2mB!)\quad\Longrightarrow\quad
 (mB)^{-1}\log|wQ|\le C-\gamma. \tag{3}
$$
Suppose otherwise and take a sequence with liminf rate at least $C$. Put $x=\log m/B$, $L=\log(1/(2\sqrt{p(1-p)}))$, $x_0=4p(1-p)L<C$. Pass to a limit of $x$ in $[0,\infty]$. The following details specify the strength needed from the December 6 full wreath converse, since success here can vanish.

* If the limit exceeds $x_0$, choose $2p(1-p)<d<1/2$ with $2dL$ below the limit. For $B\to\infty$, the matching argument in December 6 Claim 2 gives a positive fraction of slots either with internal $N$-orbit distance at most $dB$ or matched to a different orbit within $dB$. Indeed the unmatched good orbits have union of minimum distance $>dB$, hence log size at most $B(E(d)+o(1))$ by Elias–Bassalygo, where $E(d)=1-h_2((1-\sqrt{1-2d})/2)<C$. The entropy of a uniform slot followed by a uniform word of its orbit (word marginal only) bounds rate times $B$ from above by subadditivity and symmetry. Conditioning on membership in the exceptional fraction $q$ bounds this entropy by $1+qB+(1-q)B(E(d)+o(1))$. For bounded $B$ use unrestricted matching and count all nonsingleton orbits as exceptional. The remainder is one word and the bound becomes $h_2(q)+qB$. In either case there are $\Omega(m)$ disjoint moves in $Q$, internal or swaps aligned by inverse internal maps, of positive displacement at most $2dB$ (at most $2B$ for bounded width). The December 1 product test gives success at most $\exp[-\Omega_p(m2^{-2dLB}/(2B+1))]$ for growing width and $\exp[-\Omega(m)]$ for bounded width. Both contradict (3)'s premise since the negative exponent grows at least as a positive power of $m$.
* If $x\to z\in(0,x_0]$, then $B\to\infty$. For $r_i=B^{-1}\log|w_iN|$, the mean is at least $C-x-o(1)$ by counting block permutations. December 6 Claim 3(a) and convexity give $E_{\rm sp}(C-z,p)<z$, with $E_{\rm sp}(r,p)=D_2(h_2^{-1}(1-r)\Vert p)$ on the lower inverse branch. Indeed the function of $z$ is zero at zero and has increasing derivative $h_2'(p)/h_2'(h_2^{-1}(h_2(p)+z))-1$. Choose $0<r<C-z$ and $e<z$ with $E_{\rm sp}(r,p)<e$. A positive fraction have $r_i\ge r$, hence error at least $2^{-Be}$ by the finite sphere-packing bound (December 6, Details 3(b), equation (4)). Passing to $N^m$ gives success at most $\exp[-\Omega(m2^{-Be})]$, again impossible.
* If $x\to0$, then $B\to\infty$. Since $P_c(wQ)\le\prod_i P_c(w_iN)$, the sum of inner errors is $O(\log m+B\log B)$. All but $o(m)$ slots therefore have error at most $m^{-1/2}$. Their distances exceed $3(\log B)^2$ eventually by the pair test and $B<(\log m)^2$. Claim 1 gives rate at most $C-a$ there. Adding $x+o(1)$ cannot restore capacity.

This proves (3). The case split can always take further subsequences of bounded or diverging widths.

**Proof of Claim 2.** Fix any success floor $c>0$. Run the reduction again, now removing each isolated class of width $B<(\log m)^2$ and continuing on the complement with the kernel $K$ fixing the class pointwise. The subgroup acting as $T$ there and trivially elsewhere, times $K$, has index $[P:T]\le2B!$. Hence $P_c(wT)\ge c$, and by inclusion $P_c(wQ)\ge c/(2B!)$. For $S\ge1/c$, (3) applies. Thus the log size charged for removing the class is at most
$$
 \log(2B!)+\log|wT|\le mB(C-\gamma/2)
$$
for large $S$. Remaining success is still at least $c$. The terminal coordinates satisfy (1). Choose $S$ large enough that the summed kernel charges per coordinate are below $\min(\delta,\gamma)/8$. Adding disjoint lengths gives rate at most $C-3\min(\delta,\gamma)/8+O_{S,c,p}(1/n)$. Take $g=\min(\delta,\gamma)/4$, independent of $c$. This proves the strong converse. For a union of at most $2^{n\mu}$ orbits with $\mu<g$ approaching capacity, orbits smaller than $2^{n(C-g)}$ have vanishing total fraction. Revealing the orbit index proves the stated lower bound for Question 2.

## Verification

I rechecked the projection kernels after every restriction, the possibility of diagonal ties across different widths, the distinction between fixing projected words and fixing coordinates, and the direction of the success comparison. The analytic argument uses earlier unverified proofs as cited.

**Lean support by Sol High (gpt-6.2-sol).** [`SolvableLift.lean`](../../lean/InfoTheory/Solutions/OrbitalCodesCapacitySupport/SolvableLift.lean) formalizes the solvable lift used in the bounded-coordinate reduction. For any surjection $\varphi\colon G\to H$ from a finite group onto a solvable group, `exists_solvable_subgroup_map_eq_top` gives a solvable subgroup $L\le G$ whose image is all of $H$. Applying this theorem to the preimage of the solvable subgroup of the projected-word action gives the lift needed above. The Lean proof chooses $L$ of minimum order and shows that the restricted kernel lies in the Frattini subgroup of $L$. Mathlib supplies nilpotence of the finite Frattini subgroup and closure of solvability under extensions.

The targeted build and single-module kernel replay both exited successfully under Lean 4.36.0.

```sh
lake build +InfoTheory.Solutions.OrbitalCodesCapacitySupport.SolvableLift
lake env leanchecker InfoTheory.Solutions.OrbitalCodesCapacitySupport.SolvableLift
```

The build ran the theorem's `Lean.collectAxioms` guard, which permits only `propext`, `Classical.choice`, and `Quot.sound`.

The formal scope stops at this finite group step. Claims 1 and 2 still require the primitive-group order bound of Halasi–Liebeck–Maróti, the exact alternating wreath splitting and isolation, and the rate estimates that combine them. The complete claim remains unverified in Lean.

For `InfoTheory.Problems.OrbitalCodesCapacity.Statement`, take $R=C-g$, $\varepsilon=1/2$ and sufficiently large $N$. The deterministic minimum over decoders equals one minus the ML success used here. For $p=1/256$ even the numerical part of December 6 Claim 3(a) is unnecessary. Here $x_0<3/64$ since $u=4p(1-p)<1/64$ and $u\log(1/u)/2$ is increasing there. Also $h_2(p)<10/256$. Thus $h_2(p)+x_0<h_2(1/17)$ and $1/17<\sqrt p/(\sqrt p+\sqrt{1-p})$. Up to this latter point $h_2(q)-h_2(p)-D_2(q\Vert p)$ increases strictly from zero for $q>p$, by differentiation. This gives the required sphere-packing comparison.

**Shorter Lean route for one sufficiently small $p$.** Replace $C$ in (1) and Claim 1 by $1$, with a gap independent of $p$. The needed counting bound for solvable groups follows as follows. A solvable primitive group of degree $d$ has log order at most $(1+\log d)\log d\le4(d-1)$, since a minimal normal subgroup is elementary abelian and transitive, hence regular, and the point stabilizer acts faithfully by automorphisms on it. Induction down a block chain gives the $4(d-1)$ bound for every transitive solvable action by adding the quotient and kernel bounds.

Put $D=4096$. On a transitive orbit of length at least $D$, take the first block size $s\ge D$ up a maximal chain. If $s\le D^2$, the quotient costs at most four bits per block, whereas fixed weight saves at least five by $\binom{s}{\lfloor s/2\rfloor}\le2^s/\sqrt{s}$ (central binomial recurrence). If $s>D^2$, its children have size $b<D$ and degree $d=s/b>D$. Their primitive action costs at most $(1+\log d)\log d\le d/2$ bits per parent. Fixed weight saves at least one bit per child by parity, exceeding this cost plus the four bits above. These counts use the kernel fixing all chosen blocks, or all children respectively. Short orbits also save one bit each. Thus solvable orbits have rate at most $1-D^{-2}$. This supplies (1) with benchmark $1$ and $\delta=D^{-2}$, hence Claim 1 with benchmark $1$ and $a=\delta/4$.

In (3), for $x\le a/2$ use the inner distance argument directly whenever $m\to\infty$, giving rate at most $1-a/2+o(1)$. For $x>a/2$ choose fixed $d>0$ with $2dL<a/4$. In the matching argument use disjoint Hamming balls of radius $\lfloor dB/2\rfloor$ instead of Elias–Bassalygo. This bounds the limsup rate by $1-h_2(d/2)$, since any fixed excess forces the same positive exceptional fraction. Take $p$ sufficiently small with $h_2(p)<a/4$ and $8pL<a/4$, and use $d=4p$. Both bounds are strictly below $C$. This route avoids the solvable information converse and sphere-packing exponent. The primitive order theorem and wreath structure remain substantial formal dependencies.

## Dead ends

Repeatedly discarding every alternating quotient of small positive rate can accumulate unbounded cost over nested levels. The cutoff $B=(\log m)^2$ makes the discarded costs summable. Below it, the enlarged orbit forces enough inner distance for a second application of the group reduction. Applying sphere packing directly to small groups of constrained slots instead would pay the abelianization index repeatedly, the obstruction in the December 6 attempt. The exact achievable rate and exact orbit-count exponent remain undetermined.

The Lean draft for subgroup error monotonicity and the arbitrary-distance pair bound reached elaboration on the first build. Retries stalled while loading the existing orbital-code certificate and its dependencies, so Sol High removed that draft and switched to the finite solvable-lift step.

## References

I searched for “codes as orbits Ahlswede capacity orbital codes BSC”, “bee identification channel capacity 2025 2026 permutation recovery BSC”, and minimal degree, order and alternating sections of imprimitive permutation groups. I found the following related results, with no unrestricted orbital converse in the sources checked. No priority claim is intended.

- Ahlswede, [Codes as orbits](https://doi.org/10.1007/978-1-4612-4808-8_13), §3.11, consulted via the problem transcription.
- Kempe, Pyber and Shalev, [Permutation groups, minimal degrees and quantum computing](https://arxiv.org/pdf/quant-ph/0607204), Theorem A, Lemma 10 and Proposition 11. Their diagonal reduction controls group order via permutation support. Here distance is on words, and local decoding success is needed at logarithmic widths.
- Halasi, Liebeck and Maróti, [Base sizes of primitive groups](https://arxiv.org/pdf/1802.06972), Corollary 1.3 and §6. Guerra et al., [On the base size and minimal degree of transitive groups](https://arxiv.org/abs/2506.17668), abstract only, for limitations of general base estimates.
- Tandon, Tan and Varshney, [Bee identification](https://arxiv.org/pdf/1905.07868), equations (84)–(90) and Theorem 5, for the distinct-barcode swap method. Kiah, Vardy and Yao, [Efficient algorithms](https://arxiv.org/abs/2212.09952), abstract only, for matching decoders.
- Prior files read, in particular the product test, alternating diagonals, Elias matching, solvable converse and splitting used above
  - `2026-12-01-claude-opus-5-5-giant-groups.md`
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-02-codex-scheduled.md`
  - `2026-12-03-codex-attack-orbital.md`
  - `2026-12-04-codex-scheduled.md`
  - `2026-12-06-claude-opus-5-5-abelian-lp-independent.md`
  - `2026-12-06-gemini-4-neon-wreath-splitting-converse.md`
  - `2026-12-07-codex-scheduled.md`
  - `2026-12-08-claude-opus-5-5-list-and-rate-distortion.md`
  - `2026-12-08-codex-scheduled.md`
  - `2026-12-12-claude-opus-5-5-cycle-permanent-achievability.md`

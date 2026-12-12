---
problem: zero-error-mac-adder
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt makes the exact optimum at length three, $M(3)=\max|A||B|=14$, a kernel-checked Lean
theorem about the frozen predicate `IsAdderMACCode`. As a consequence, the capacity is
**unconditionally (in Lean) not attained at $n=3$**, and the frozen `Statement` implies attainment
at some $n\ge4$. The earlier Lean reduction of
`2026-12-08-claude-opus-5-5-small-length-non-attainment.md` needed $M(3)\le14$ as an external
hypothesis. Here it is a theorem.

Two further results:

- The hypotheses left for $n=4,5$ are weakened to the sharp thresholds $M(4)\le38$ and
  $M(5)\le96$. These are the largest values the Lean-certified bound $C\ge\frac16\log_2240$ can
  use.
- For $n=4$ a reproducible computation gives exact clique-cover certificates for every
  configuration that a Lean proof of $M(4)\le36$ needs. This is a concrete plan for the next
  formal step.

The general attainment question remains open.

## Approach

**Direct attack (stalled).** First I reconsidered whether a universal strict-improvement argument
could disprove `Statement`. Every recorded mechanism needs an alternative partner $A'\ne A$ with
a usable exceptional symbol:

- complement gluing (Balogh et al., Yu);
- collision-exact gluing (`2026-11-30-…`);
- nested switches with a strongly-connected-component criterion (`2026-12-03-…`);
- the promotion tower (`2026-12-05-…`);
- interval splitting (`2026-12-11-codex-serial-r1.md`).

The obstruction recorded in `2026-12-08-…` and `2026-12-11-…` still stands. Pairs that are
complement-closed on both sides, such as the second $12\times20$ class of `2026-11-30-…`, have
empty masks. I also checked two shortcuts:

- **Adding coordinates.** Product extensions by short pairs gain factors $M(1)=2$ and $M(2)=6$.
  Per added coordinate these are below $2^{C}\approx2.496$.
- **Exact multiplicativity.** If $C$ is attained at $n$, then $M(kn)=M(n)^k$ for all $k$. This
  contradicts nothing currently known.

Neither closes the gap (see Dead ends). So I followed priority 3 and strengthened the strongest
*formal* statement on attainment. The 2026-12-08 attempt proved non-attainment for $n\le2$ in Lean
and listed "a Lean proof of $M(3)\le14$" as its next step. It judged plain `decide` over all
$2^8\times2^8$ pairs of `Finset`s infeasible. The reduction below makes the kernel check small.

## Claims

1. **[proved]** (Lean, `card_mul_le_fourteen`) Every uniquely decodable pair
   $A,B\subseteq\{0,1\}^3$ has $|A||B|\le14$.
2. **[proved]** (Lean, `exists_card_mul_eq_fourteen`) The pair
   $(\{000,111\},\{0,1\}^3\setminus\{111\})$ is uniquely decodable, so $M(3)=14$.
3. **[proved]** (Lean, `not_attainedAt_three`, `attaining_length_ge_four`) $C$ is not attained
   at $n=3$. Together with the 2026-12-08 Lean results for $n=1,2$, `Statement` implies that some
   pair of length $n\ge4$ attains $C$. This holds with no unproved hypotheses.
4. **[proved]** (Lean, `attaining_length_ge_six_of_weak_bounds`, `thresholds_sharp`) If
   $M(4)\le38$ and $M(5)\le96$, then `Statement` implies attainment at some $n\ge6$. These
   thresholds are sharp for the bound $C\ge\frac16\log_2240$, because
   $38^6<240^4<39^6$ and $96^6<240^5<97^6$. The exhaustive values $M(4)=36$ and $M(5)=90$ of
   `2026-12-08-…` satisfy both with room to spare.
5. **[proved, exhaustive computation]** At $n=4$, the largest partner sizes are $f(3)=10$,
   $f(4)=9$, $f(5)=6$ and $f(6)=6$, where $f(k)=\max\{|T|:(S,T)\text{ UD},|S|=k\}$. This is an
   independent recomputation (different code) that agrees with $M(4)=36$ from `2026-12-08-…`.
   Moreover, for every $S$ with $|S|=3,4,5$, the collision graph $G_S$ has a clique cover with at
   most $12$, $9$ and $6$ cliques respectively. The fixed-order greedy cover already achieves this
   for all $S$ except $588$ of the $4368$ sets with $|S|=5$.
6. **[sketch]** Claim 5 yields a kernel-checkable Lean proof of $M(4)\le36$, along the same
   lines as Claim 1. Every pair with $|S|\le|T|$ and $|S||T|\ge37$ contains a sub-pair of sizes
   $(3,13)$, $(4,10)$ or $(5,7)$: shrink, and use $f(5)\le6$ to reduce $(6,7)$ to $(5,7)$. A
   clique cover of $G_S$ with $c$ cliques bounds every UD partner by $c$, because a clique meets
   $T$ at most once. Not formalized here: the certificate table (6748 sets) and the pigeonhole
   lemma remain to be written.

## Details

**Claim 1.** Words of $\{0,1\}^3$ are encoded as $k\in\{0,\dots,7\}$ by
`code3 a = a₀ + 2a₁ + 4a₂`, and $\mathrm{tern}(k)=\sum_i 3^i\,\mathrm{bit}_i(k)$. Equality of
base-three sums $\mathrm{tern}(a_1)+\mathrm{tern}(b_1)=\mathrm{tern}(a_2)+\mathrm{tern}(b_2)$ forces
equal coordinate sums, because those sums are digits in $\{0,1,2\}$. In Lean this is proved by
`omega` (`coord_of_tern`). So a uniquely decodable pair maps to a pair $(S,T)$ of subsets of
$\{0,\dots,7\}$ satisfying the numeric predicate `UDn`, and the cardinalities are preserved.
`UDn` is closed under taking subsets and is symmetric in $S,T$.

Assume $|S|\le|T|$ and $|S||T|\ge15$. Then $(S,T)$ contains a sub-pair of sizes $(2,8)$, $(3,5)$
or $(4,4)$:

- $|S|\le1$ is impossible, since $|T|\le8$;
- if $|S|=2$, then $|T|=8$;
- if $|S|=3$, then $|T|\ge5$;
- if $|S|\ge4$, then $|T|\ge4$.

Three `decide +kernel` checks (`core28`, `core35`, `core44`) show that none of the
$28$, $56\cdot56$ and $70\cdot70$ pairs of these sizes satisfies `UDn`. The margins
$14^6=7529536<240^3=13824000$ then give Claim 3 through `not_attainedAt_of_card_bound` from
`ZeroErrorMacAdderSmallLength`.

**Claim 4.** The thresholds are pure integer arithmetic (`norm_num`):

- $38^6=3010936384<240^4=3317760000<39^6=3518743761$;
- $96^6=782757789696<240^5=796262400000<97^6=832972004929$.

A length-5 pair with $|A||B|=96$ would still be compatible with excluding $n=5$. So the disputed
"van Tilborg $\frac15\log_296$" entry would not affect this argument even if it were right.

**Claim 5.** `code/length-three-lean/n4_profile_and_covers.py` computes $\alpha(G_S)$ for all $S$
of sizes $3$–$6$ by bitset branch and bound. For each $S$ it then checks the greedy cover, and
where that fails, an exact search for a cover of the required size among cliques of size
$\le5$. The output is in `n4_profile_and_covers.log`.

## Verification

- Lean: `lean/InfoTheory/PaperProofs/ZeroErrorMacAdderLengthThree.lean`. It imports
  `ZeroErrorMacAdderSmallLength` and has an 11-theorem `run_cmd` standard-axiom guard. There is no
  `sorry` and no `native_decide`.
  - `lake build InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree`: succeeds with no
    warnings, in 538 s wall time on a heavily loaded laptop. The `decide +kernel` cores dominate.
    The bridge lemmas use `omega`, not `decide` over function spaces. A first version used
    `decide` over all $8^4$ quadruples of `Fin 3 → Fin 2` for `coord_of_tern` and for
    injectivity. It had not finished after 12 minutes and was replaced; which part was slow was
    not isolated. Swapping the `Finset` cores for `Bool` checks on `List.sublistsLen` would
    probably speed up the build further.
  - `lake env leanchecker InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree`: exits 0, with
    no output, in 4 min 38 s.
- Python: `python3 attempts/zero-error-mac-adder/code/length-three-lean/n4_profile_and_covers.py`
  (about 100 s). It asserts the profile and the existence of all covers.
- The Lean $M(3)\le14$ agrees with both C programs of `2026-12-08-…`.

**Novelty check.** I read all nine prior attempts in `attempts/zero-error-mac-adder/`. The
values $M(3)=14$ and $M(4)=36$ are almost certainly folklore; the novelty is only the formal
certificate against the frozen definitions. The attainment question itself was found unposed
(`2026-11-28-…`). No new literature search was done for this formal step.

## Dead ends

- **Universal improvement for complement-closed pairs.** Not resolved; same obstruction as
  `2026-12-08-…` and `2026-12-11-…` (empty masks, cycles in the cross-collision digraph).
- **Adding coordinates to an attaining pair.** Take the product of a length-$n$ pair with a
  length-$\ell$ pair. This multiplies $|A||B|$ by at most $M(\ell)$. The resulting rate beats
  $C$ only if $M(\ell)>2^{\ell C}$, which is impossible by the definition of $C$. So product
  extensions can never contradict attainment. Non-product extensions that couple the new
  coordinates to the old code are exactly the gluing and switching constructions above. ($M$ is
  supermultiplicative but not submultiplicative, since $M(2)=6>M(1)^2$, so no general
  "append-and-split" bound is available either.)
- **Plain `decide` over `Finset (Fin 3 → Fin 2)` pairs** (65536 pairs), as `2026-12-08-…`
  anticipated, is not needed. Shrinking to the three minimal size profiles cuts the kernel work to
  about 8000 numeric pairs.
- **A kernel-computed greedy clique cover at $n=4$** would not suffice on its own: it fails on
  588 sets of size 5 (Claim 5). Those need explicit certificates.

## References

- Prior attempts: `2026-11-28-claude-opus-5-5-literature-update.md`,
  `2026-11-29-m7mdd77-six-bit-and-weighted-codes.md`,
  `2026-11-30-claude-opus-5-5-collision-exact-gluing.md`, `2026-12-02-codex-open-codes.md`,
  `2026-12-03-codex-attack-binary-adder.md`,
  `2026-12-05-gemini-4-neon-top-level-promotion-tower.md`,
  `2026-12-06-claude-opus-5-5-verify-length-312.md`,
  `2026-12-08-claude-opus-5-5-small-length-non-attainment.md` (extended here),
  `2026-12-11-codex-serial-r1.md`.
- `lean/InfoTheory/PaperProofs/ZeroErrorMacAdderSmallLength.lean`,
  `lean/InfoTheory/Known/Certificates/ZeroErrorMacAdder.lean`.
- T. Kasami and S. Lin, "Coding for a multiple-access channel," IEEE Trans. Inf. Theory 22 (1976).

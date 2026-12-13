---
problem: shannon-capacity-computability
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The frozen `Statement` asks for uniform computability of $\Theta$. It is **not resolved** here. This
attempt makes the small-graph frontier exact and moves one of its graphs:

1. **An SDP-free exact census of all graphs on at most 7 vertices.** Every one of the 1252
   nonempty graphs except the eight already listed in
   `2026-12-06-claude-opus-5-5-small-graph-census.md` has its value $\Theta(G)$ determined
   exactly. The only tools are:
   - $\alpha=\overline\chi$;
   - Shannon's join rule;
   - additivity against a graph with $\alpha=\overline\chi$;
   - the crown reduction;
   - the co-core reduction (the complement retracts onto a smaller graph);
   - a cohomomorphism sandwich with $C_5+\overline K_r$.

   The only non-combinatorial input is Lovász's $\Theta(C_5)=\sqrt5$. The resulting values are
   integers, $\sqrt5$, $1+\sqrt5$ or $2+\sqrt5$. This upgrades Claim 6 of
   `2026-12-08-claude-opus-5-5-crown-kernel.md` from "modulo the numerical census" to a
   theorem. On $\{\tau\le4\}$, $\Theta$ is uniformly computable iff the seven reals
   $\Theta(C_7)$, $\Theta($`Fh_gg`$)$, $\Theta($`FhEK_`$)$, $\Theta($`FlO[O`$)$,
   $\Theta($`FlgGg`$)$, $\Theta($`FhcYG`$)$ and $\Theta($`FhUk_`$)$ are computable.
2. **`FhcYG` has capacity strictly above its independence number.** We have
   $\alpha($`FhcYG`$)=3$ and $\alpha($`FhcYG`$^{\boxtimes2})=9$. The census lower bound was
   therefore just $3$. A 28-word independent set in the strong cube gives
   $\Theta($`FhcYG`$)\ge28^{1/3}>3.0365$. This is Lean-checked:
   `InfoTheory.PaperProofs.ShannonCapacityFhcYGCube`, kernel `decide`, no `native_decide`.
   An exact rational Lovász certificate gives $\vartheta($`FhcYG`$)<613/200$. Together:
   - $\alpha($`FhcYG`$^{\boxtimes3})=28$ exactly;
   - $3.0365<\Theta($`FhcYG`$)<3.065$.

   No scalar Haemers bound can settle this graph: we show it has no fitting matrix of rank
   $3k$ at any block size $k$, over any field. All eight open graphs on at most 7 vertices
   except possibly $\overline{C_7}$ now have $\Theta>\alpha$.

## Approach

The crown-kernel attempt reduced computability on $\{\tau\le t\}$ to finitely many core
graphs. For $t=4$, though, it depended on an SDP census with tolerance $10^{-6}$. I wanted to
make that census exact with the cheapest exact rules, and then to attack the open cores. For
each of the eight graphs left open:
- I looked first for exact Haemers-type certificates;
- then for improved lower bounds, through structured subgraphs of the strong square and
  through local search in the strong cube.

## Claims

1. **[proved — exact finite computation, `code/exact7_census.py`, log `code/exact7_census.log`]**
   Let $G$ be a nonempty graph on at most 7 vertices, not isomorphic to one of `FhCKG`$=C_7$,
   `Fh_gg`, `FhEK_`, `FlO[O`, `FlgGg`, `FhcYG`, `FhUk_` or `FzM]W`$=\overline{C_7}$. Then
   $\Theta(G)$ is determined exactly by the six exact rules (R1)–(R6) listed in Details. In
   particular $\Theta(G)\in\{\alpha(G)\}\cup\{\sqrt5,1+\sqrt5,2+\sqrt5\}$.
   - Counts on 7 vertices: 1006 by $\alpha=\overline\chi$, 14 by co-core, 6 by crown, 5 by
     join, 5 by union with a graph satisfying $\alpha=\overline\chi$, and 8 open.
   - Irrational values: 18 graphs with $\sqrt5$, 11 with $1+\sqrt5$, and 1 with $2+\sqrt5$
     ($C_5+\overline K_2$).
   - Neither the Haemers rule nor the sandwich was ever needed on 7 vertices. The sandwich is
     used once overall, for $C_5$ itself.
2. **[proved, using Claim 1 and the Lean-checked crown reduction]** $\Theta$ is uniformly
   computable on $\{G:\tau(G)\le4\}$ iff each of the seven reals $\Theta(H)$ is computable, for
   $H\in\{C_7,$ `Fh_gg`, `FhEK_`, `FlO[O`, `FlgGg`, `FhcYG`, `FhUk_`$\}$. This is Claim 6 of
   the 2026-12-08 attempt with the numerical caveat removed.
   - The 321 other crown-free 7-vertex cores with $\tau=4$ now have exactly known capacity.
   - So does every crown-free core on at most 6 vertices.
3. **[proved, Lean]** $\alpha($`FhcYG`$^{\boxtimes3})\ge28$, hence
   $\Theta($`FhcYG`$)\ge28^{1/3}>3.0365>3=\alpha($`FhcYG`$)$.
   - Lean theorems: `indepNumber_strongPower_fhcYG_three_ge`,
     `rpow_28_le_shannonCapacity_fhcYG`, `three_lt_shannonCapacity_fhcYG` and
     `indepNumber_fhcYG`. The decimal form is
     `three_point_zero_three_six_five_lt_shannonCapacity_fhcYG`.
   - All are on the exact Core objects `strongPower`, `indepNumber` and `shannonCapacity`.
4. **[proved — exact rational certificate, `code/theta_rational_cert.py`, log
   `code/theta_rational_cert_FhcYG.log`]** $\vartheta($`FhcYG`$)<613/200=3.065$. Consequences:
   - $\alpha($`FhcYG`$^{\boxtimes3})\le\lfloor3.065^3\rfloor=28$, so with Claim 3,
     $\alpha($`FhcYG`$^{\boxtimes3})=28$ exactly.
   - $\Theta($`FhcYG`$)\in[28^{1/3},\,3.065)$, an interval of width below $0.029$.
   - The numerical value is $\vartheta=3.064178$.
5. **[proved]** `FhcYG` has no Haemers fitting matrix of rank 3 over any field. More generally,
   for every $k\ge1$ it has no $k$-blocked fitting matrix of rank $3k$: diagonal blocks
   invertible $k\times k$, zero blocks on non-adjacent pairs. So the integer Haemers bound is at
   least $4$ over every field, and the fractional Haemers ratio $\mathrm{rank}/k$ exceeds 3 at
   every block size $k$. (Whether its infimum equals 3 is not decided.)
6. **[proved — exhaustive exact search, `code/c5_packing_square.py`]** For each of the seven open
   $\tau=4$ cores, take the strong square $G^{\boxtimes2}$ and an induced subgraph of the form
   $kC_5+\overline K_m$ in it. This never gives a better lower bound than
   $\sqrt{\alpha(G^{\boxtimes2})}$. The optimal values of $m$ for $k=1$ and $k=2$ are listed in
   Details. So the "pentagon-packing in the square" route cannot improve any of these bounds.
7. **[numerical — heuristic search, lower bounds only, `code/cube_ils.py`, log
   `code/cube_ils_batch.log`]** Iterated local search (45 s per graph) found independent sets
   in the strong cubes of the following sizes:

   | graph | size found | cube bound | known lower bound |
   |---|---|---|---|
   | `FhEK_` | 30 | | $\sqrt{10}$ |
   | `FlO[O` | 31 | | $\sqrt{10}$ |
   | `FhUk_` | 31 | | $\sqrt{10}$ |
   | `Fh_gg` | 32 | $32^{1/3}$ | |
   | `FlgGg` | 32 | $32^{1/3}$ | |
   | $\overline{C_7}$ | 8 | $=\alpha^3$ | |

   For the first three, the cube bound stays below $\sqrt{10}$. For `Fh_gg` and `FlgGg`, the 32
   equals the 2026-12-06 SAT bound. None of these improves a known bound. That says nothing
   about whether larger sets exist.

## Details

### Claim 1: the rules

Write $G\le H$ for a cohomomorphism: a map sending distinct non-adjacent pairs to distinct
non-adjacent pairs, equivalently a homomorphism $\overline G\to\overline H$. Then
$G\le H\Rightarrow\Theta(G)\le\Theta(H)$. The script applies the following rules recursively,
memoised over isomorphism classes, in this order:

- **(R1)** If $\alpha(G)=\overline\chi(G)$, the clique cover number (computed as the exact
  chromatic number of $\overline G$), then $\Theta(G)=\alpha(G)$.
- **(R3) Union.** Suppose $G=A+B_1+\dots+B_s$, each $B_i$ satisfies (R1), and $\Theta(A)$ is
  exactly known. Then $\Theta(G)=\Theta(A)+\sum\alpha(B_i)$.
  - Each $B_i$ is cohomomorphically equivalent to $\overline K_{\alpha(B_i)}$: map each clique
    of a minimum clique cover to one vertex, and embed a maximum independent set in reverse.
  - Then apply additivity against edgeless graphs: Claim 3 of the crown attempt,
    `capacity_union_bot` in Lean.
- **(R2) Join.** $\Theta(G_1\vee G_2)=\max\Theta(G_i)$ (Shannon 1956), applied when every part
  is exactly known.
- **(R4) Crown.** $\Theta(G)=|C|+\Theta(G-C-N(C))$ (crown attempt, Lean `capacity_crown`).
- **(R5) Co-core.** Suppose there is a homomorphism $\overline G\to\overline G-v$. Then
  $G\le G-v$, and also $G-v\le G$ by induced inclusion. So $\Theta(G)=\Theta(G-v)$.
- **(R6) Sandwich.**
  - *Lower bound:* the maximum of $\alpha(G)$, the exact lower bounds of all vertex-deleted
    subgraphs, and $\sqrt5+r$ whenever $C_5+\overline K_r\le G$.
  - *Upper bound:* the minimum of $\overline\chi(G)$ and $\sqrt5+r$ whenever
    $G\le C_5+\overline K_r$, for $r\le2$.
  - Here $\Theta(C_5+\overline K_r)=\sqrt5+r$ by Lovász and (R3).
- **(R7) Haemers over GF(2).** This rule is implemented but never fired.

**Exactness.** Values are kept as exact pairs $(a,b)$ representing $a+b\sqrt5$. Comparisons
are exact, by squaring with signs. No floating-point number enters any decision.

**Consistency check (not part of the proof).** For every settled graph, the exact value agrees
with the SDP value of $\vartheta$ from the 2026-12-06 census to within $7.1\cdot10^{-8}$. On 6
vertices the counts match the 2026-12-05 exact classification: three graphs with $\sqrt5$, and
$C_5+K_1$ with $1+\sqrt5$.

### Claim 3

**The graph.** `FhcYG` has edges $01,04,12,16,23,34,35,45,56$. Equivalently, it is the
5-cycle $0\,1\,2\,3\,4$ together with vertex 5 adjacent to $3,4,6$ and vertex 6 adjacent to
$1,5$. It contains one triangle, $345$.

**The code.** The 28 words of the Lean file are:

```
005 023 030 036 042 063 111 204 223 236 242 250 265 306
320 362 400 460 466 502 522 526 605 624 640 652 656 664
```

The search used `cube_ils.py FhcYG 28 60 1`. A second seed found a different 28-set.

**The checks.** The Lean file proves three things by kernel evaluation of a Boolean checker
that is proved sound:
- every word is well-formed;
- every pair of words has a coordinate whose letters are distinct and non-adjacent;
- $\alpha=3$.

It then applies `indepNumber_strongPower_rpow_le_shannonCapacity` from `InfoTheory.Known`.

### Claim 4

**The criterion.** Lovász's Theorem 3 (1979) gives
$\vartheta(G)=\min\lambda_{\max}(A)$, over symmetric $A$ with $A_{ij}=1$ whenever $i=j$ or $ij$
is a non-edge. The edge entries of the certificate are rational with denominator $\le10^4$, and
are listed in the log.

**The proof.** Gaussian elimination in exact `Fraction` arithmetic shows that
$\tfrac{613}{200}I-A$ has all pivots positive, so it is positive definite. Hence
$\vartheta<613/200$, and $\alpha(G^{\boxtimes k})\le\vartheta^k$ for every $k$.

### Claim 5

Let $M$ be a $k$-blocked fitting matrix of rank $3k$ over a field $F$. Factor it as
$M_{vw}=X_v^{T}Y_w$, with $X_v,Y_w\in F^{3k\times k}$. Then:
- $X_v^TY_v$ is invertible;
- $X_v^TY_w=0$ whenever $v\ne w$ are non-adjacent, and in particular so is $X_w^TY_v$.

**Step 1: the $X_i$ form a basis.** Take the independent set $I=\{0,2,6\}$. The $3k$ columns
of $X_0,X_2,X_6$ are linearly independent. Indeed, if $\sum_iX_ic_i=0$, multiplying by $Y_j^T$
leaves $Y_j^TX_jc_j=0$, so $c_j=0$. Hence they form a basis of $F^{3k}$.

**Step 2: three complementary subspaces.** For $i\in I$, let $B_i$ be the common kernel of
$X_{i'}^T$ for the two $i'\in I\setminus\{i\}$.
- Each $B_i$ has dimension exactly $k$.
- $B_0\oplus B_2\oplus B_6=F^{3k}$. These are the blocks of the dual basis.

**Step 3: three vertices fill the subspaces.** Each of the following vertices $v$ is
non-adjacent to two vertices $i'$ of $I$. Then $\mathrm{col}(Y_v)$ lies in the corresponding
$B_i$, and it equals $B_i$ because $\mathrm{rank}\,Y_v=k$.
- Vertex 4 is non-adjacent to $2$ and $6$, so $\mathrm{col}(Y_4)=B_0$.
- Vertex 3 is non-adjacent to $0$ and $6$, so $\mathrm{col}(Y_3)=B_2$.
- Vertex 5 is non-adjacent to $0$ and $2$, so $\mathrm{col}(Y_5)=B_6$.

**Step 4: contradiction.** Vertex 1 is non-adjacent to $3,4,5$. So $X_1^T$ vanishes on
$B_0+B_2+B_6=F^{3k}$, which gives $X_1=0$. This contradicts the invertibility of $X_1^TY_1$.

For $k=1$ this is the scalar statement.

### Claim 6

The search in `c5_packing_square.py` is exhaustive. It finds all induced $C_5$'s of
$G^{\boxtimes2}$ (between 1088 and 8856 per graph). For each single cycle, and each pair of
disjoint mutually non-adjacent cycles, it computes the exact independence number of the common
non-neighbourhood.

| graph | best $m$ for $k=1$ | best $m$ for $k=2$ |
|---|---|---|
| `Fh_gg`, `FhEK_`, `FlO[O` | 7 | 4 |
| `FlgGg`, `FhcYG`, `FhUk_` | 6 | 3 or 4 |

- **Why this suffices.** A cohomomorphic (non-induced) copy of $C_5$ with fewer edges already
  has $\alpha\ge3>\sqrt5$, so induced copies are the only relevant ones.
- **What would have been needed.** Every pattern value $k\sqrt5+m$ stays below
  $\alpha(G^{\boxtimes2})$. For `Fh_gg` and `FlgGg`, finding $k=2$, $m=6$ would have proved
  $\Theta=1+\sqrt5=\vartheta$. It does not exist.
- **$C_7$.** The square of $C_7$ has no induced $C_5$ at all.

## Verification

- **Lean.**
  - `lake build InfoTheory.PaperProofs.ShannonCapacityFhcYGCube` succeeds, and
    `lake env leanchecker InfoTheory.PaperProofs.ShannonCapacityFhcYGCube` exits 0.
  - A `run_cmd` guard checks the six main declarations against `propext`,
    `Classical.choice` and `Quot.sound`.
  - There is no `sorry` and no `native_decide`.
- **Python.** All scripts were run on 2026-12-12 with Python 3.14 and networkx 3.x. cvxpy with
  Clarabel was used only for the consistency check and to propose the theta certificate. Claims
  1, 4 and 6 are exact integer or rational computations.
- **Reviews.** No independent reviewer yet. The rule implementations in `exact7_census.py` are
  short and are the thing to audit; the most delicate is the union rule (R3).

## Dead ends

- **Haemers for `FhcYG`.** The best hope for $\Theta=3$ was a rank-3 fitting matrix, and Claim 5
  kills it for every field and every block size. Whether $\Theta($`FhcYG`$)$ is $3$ was moot in
  any case after Claim 3.
- **Pentagon packing in $G^{\boxtimes2}$** (Claim 6). It never beats $\alpha(G^{\boxtimes2})$
  on the seven cores.
- **Cohomomorphisms from $C_5+K_1$ into `FhcYG`.** These would need a vertex whose
  non-neighbourhood carries a $C_5$-type graph. Its non-neighbourhoods have at most 4
  vertices, which is too small.
- **Fourth power of `FhcYG`.** We have $\alpha(G^{\boxtimes4})\ge3\cdot28=84$, and the
  $\vartheta$ bound gives at most $88$. Beating $28^{1/3}$ needs at least $86$. A 300 s local
  search (`cube_ils.py FhcYG 86 300 3 4`, log `code/fourth_power_FhcYG.log`) reached only 83. That is below even the product bound 84, so plain local search on 2401 vertices is too weak here. A SAT or structured search is the natural next step.
- **Uniform computability.** Nothing here touches the frozen `Statement`. The census only
  confirms that every graph on at most 7 vertices outside the eight has a capacity that is an
  explicit algebraic number. The obstruction recorded in the crown attempt stands:
  crown-free cores are as hard as all graphs.

## Novelty check

- **Repository.** I read all seven earlier attempts in this folder.
  - The 2026-12-05 file gives an exact classification for $n\le6$ only.
  - The 2026-12-06 census is numerical (SDP) for $n=7$ and has lower bound $3$ for `FhcYG`.
  - The 2026-12-08 crown file states the numerical caveat that Claim 2 removes.
- **Web search (2026-12-12).** The query was "Shannon capacity all graphs on 7 vertices
  determined except C7 small graphs table". It found only $C_7$-specific sources
  (Polak–Schrijver; Wikipedia) and no table of 7-vertex capacities.
- **Assessment.** I believe the exact 7-vertex census and the bound
  $\Theta($`FhcYG`$)>\alpha$ are not recorded in the literature I could check. Both are small,
  finite facts. Treat them as "probably new, modest".

## What remains open

- The frozen `Statement`.
- The seven $\tau=4$ reals and $\Theta(\overline{C_7})$.
  - Is $\Theta(\overline{C_7})>2$?
  - Current exact or Lean-checked intervals:
    - `FhcYG`: $[3.0365,\,3.065)$;
    - `Fh_gg`, `FlgGg`: $[32^{1/3},\,\vartheta]$, with $\vartheta=1+\sqrt5$ numerically;
    - `FhEK_`, `FlO[O`, `FhUk_`: $[\sqrt{10},\,\vartheta]$, with $\vartheta\approx3.19656$.
  - Only `FhcYG` has a rational $\vartheta$ certificate here. The others are as in the
    2026-12-06 table.
- The census code covers only $n\le7$. Extending it to the $\tau=5$ frontier (crown-free graphs
  on 8–9 vertices) needs a graph generator such as nauty `geng`, which was not available.

## References

- Prior attempts:
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-03-codex-attack-shannon-computability.md`
  - `2026-12-03-codex-next-shannon.md`
  - `2026-12-03-codex-wave-spectrum.md`
  - `2026-12-05-gemini-4-neon-compound-distance-and-tau3.md`
  - `2026-12-06-claude-opus-5-5-small-graph-census.md`
  - `2026-12-08-claude-opus-5-5-crown-kernel.md`
- C. E. Shannon, "The zero error capacity of a noisy channel," *IRE Trans. Inf. Theory* 2(3),
  1956.
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory* 25(1), 1979,
  Theorem 3.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph,"
  *IEEE Trans. Inf. Theory* 25(2), 1979.
- B. Bukh and C. Cox, "On a fractional version of Haemers' bound," *IEEE Trans. Inf. Theory*
  65(6), 2019.
- D. V. Andrade, M. G. C. Resende and R. F. Werneck, "Fast local search for the maximum
  independent set problem," *J. Heuristics* 18, 2012.
- S. C. Polak and A. Schrijver, "New lower bound on the Shannon capacity of C7 from circular
  graphs," *Inf. Process. Lett.* 143, 2019.

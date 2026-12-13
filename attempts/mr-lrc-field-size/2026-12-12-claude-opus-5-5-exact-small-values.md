---
problem: mr-lrc-field-size
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

The first target, $a=1$, $h=3$, constant $r$, is still open. The 2026 Brakensiek–Guruswami survey
confirms this: no superlinear lower bound is known for $r=O(1)$. I did not resolve it. This attempt
contributes three things. (i) I compute exactly the first values of $q^*(n,r,3,1)$ for $r=3$ and
$r=4$. These are the first exact values beyond the trivial cases. All upper bounds come with
exhaustively checked parity-check matrices. (ii) A short parity lemma rules out the extremal case of
the Gopi–Guruswami–Yekhanin (GGY) bound $|A|\le q+3$ on matching collinear triples except when $q=3$.
(iii) The "standard equations" or moment method is provably degenerate here, which is a recorded dead
end. The small exact values are consistent with $q^*(3g,3,3,1)=3g+O(1)$ for $g\le 5$. They say
nothing about the asymptotics.

## Approach

GGY (arXiv:1710.10322, Lemma 6.3) show that for $r=3$, $a=1$, $h=3$, $g\ge2$, an MR-LRC over
$\mathbb F_q$ is equivalent to a set $A\subset\mathrm{PG}(2,q)$ with $g$ *matching collinear triples*.
That means $A$ is partitioned into $g$ collinear triples, and these are its only collinear triples.
The degenerate case $(g,r)=(2,3)$ is an exception, see `2026-12-12-codex-new-r1-g.md`, Verification.
Let $m_3(q)$ be the maximum such $g$. Then $q^*(3g,3,3,1)=\min\{q: m_3(q)\ge g\}$ for $g\ge3$.
For $r=4$, the local elimination in `2026-12-12-codex-new-r1-g.md` makes a group a complete
quadrilateral. That is 4 face lines in general position with 6 vertices. The code is MR iff
(a) no face line of one group contains a vertex of another group, and (b) no line contains vertices
of three distinct groups. Both problems are finite. I encoded them in SAT with sound symmetry breaking
and computed exact values for small $q$. In parallel I looked for a counting proof that $m_3(q)$ is
strictly below $q/3$. That is the route to a superlinear lower bound.

## Claims

1. **[proved]** (Extremal case.) Let $A\subset \mathrm{PG}(2,q)$ have matching collinear triples and
   $|A|=q+3$. Then $q=3$. Consequently $m_3(q)\le\lfloor (q+2)/3\rfloor$ for every prime power $q\ne3$.
   For $g\ge3$ this gives $q^*(3g,3,3,1)\ge 3g-2$. The bound $q\ge 3g-3$ of GGY §6.1 and of the codex
   attempt's Claim 2 at $r=3$ is never attained.
2. **[proved]** (Explicit upper bounds, verified from the definition.) There are MR
   $(n,3,3,1)$-LRCs for $(n,q)=(9,7),(12,11),(15,16)$. The witnesses are in Details. Each one's
   parity-check matrix was checked against *every* erasure pattern in the definition (81, 648 and
   4,050 patterns).
3. **[proved]** $q^*(9,3,3,1)=7$ and $q^*(12,3,3,1)=11$. These follow from Claims 1 and 2 alone; no
   unsatisfiability computation is needed.
4. **[sketch]** (Computer search, no proof certificate.) $m_3(13)=4$, so $q^*(15,3,3,1)=16$.
   Together with Claim 2, this is the first small case where $q^*$ exceeds the counting bound $3g-2$.
   The UNSAT run for $(q,g)=(13,5)$ took 14 s with CaDiCaL 1.5.3. The encoding and the
   symmetry-breaking argument are in Details. No DRAT certificate was produced or checked.
5. **[sketch]** (Same caveat.) $m_3(q)$ for $q\le 13$: $m_3(3)=m_3(4)=m_3(5)=2$,
   $m_3(7)=m_3(8)=m_3(9)=3$, $m_3(11)=m_3(13)=4$, and $m_3(16)\ge5$. The SAT halves are [proved] by
   verified witnesses. The UNSAT halves are computational. $m_3(9)=3$ also follows from Claim 1.
6. **[proved]** $q^*(8,4,3,1)=7$. The witness, $q=7$, has two complete quadrilaterals, verified
   directly. The lower bound is the codex attempt's Claim 2 at $r=4$, $q\ge 6g-5$. That bound is also
   reproduced by my SAT search: UNSAT for $q\le5$. So the codex bound is tight at $g=2$.
7. **[sketch]** (Computer search.) $q^*(12,4,3,1)\ge 13$. SAT reports UNSAT for $g=3$ and
   $q\in\{7,8,9,11\}$, which independently confirms the codex bound $6g-5=13$ at $g=3$. I stopped
   the $q=13$, $g=3$ run before it finished. Whether $q^*(12,4,3,1)=13$, so that $6g-5$ is attained
   again, is open. It is the natural next computation.
8. **[proved]** (Dead end: the moment method is degenerate.) For external points $Q$, count the 3-,
   2- and 1-secants through $Q$. Their first and second moments are exact functions of $(q,|A|)$.
   The Cauchy–Schwarz inequality for the 2-secant count reads $q^5\cdot\frac{c^2}{4}(1-c)(c^2-2c+2)
   +O(q^4)\ge 0$ when $|A|=cq$. The leading term is positive for $c<1$ and vanishes exactly at
   $c=1$, so this inequality can only decide $|A|=q+O(1)$.
9. **[heuristic]** (Numerics for Claim 8.) For every integer $3\le q\le40$, the full moment LP is
   infeasible only for $|A|=q+3$ with $3\mid q$. Here the LP has all ten first and second moments,
   nonnegativity, integrality of the support and the line-count constraint. This is a
   floating-point LP over the reals, not a certified computation. It suggests that counting
   arguments of this kind alone cannot give a superlinear lower bound for $r=3$.

## Details

### Setup and notation

Let $A$ have $g$ matching collinear triples and put $N=|A|=3g$. A line through $P\in A$ and a point
$P'\in A$ outside $P$'s triple meets $A$ in exactly $\{P,P'\}$, since a third point would form a
collinear triple other than a designated one. So through each $P\in A$ pass: one 3-secant, $N-3$
distinct 2-secants, and $d:=q+3-N\ge0$ tangents. This is the GGY bound $N\le q+3$. Every line meets
$A$ in $0,1,2$ or $3$ points. There are $g$ 3-secants, $t_2=N(N-3)/2$ 2-secants and $Nd$ tangents.
For an external point $Q\notin A$ let $x_Q,y_Q,\tau_Q$ be the numbers of 3-, 2- and 1-secants through
$Q$. Since the lines through $Q$ partition $A$, we have $3x_Q+2y_Q+\tau_Q=N$. Let $E$ be the set of
external points, $|E|=q^2+q+1-N$. Two distinct lines meet in exactly one point. Counting incident
pairs gives the following.

- $\sum_E x_Q=g(q-2)$ and $\sum_E x_Q(x_Q-1)=g(g-1)$. Two 3-secants never meet in $A$, because every
  point of $A$ lies on exactly one 3-secant.
- $\sum_E y_Q=t_2(q-1)$ and $\sum_E y_Q(y_Q-1)=t_2(t_2-1)-N(N-3)(N-4)$.
- $\sum_E\tau_Q=Ndq$ and $\sum_E \tau_Q(\tau_Q-1)=Nd(Nd-1)-Nd(d-1)$.
- $\sum_E x_Qy_Q=gt_2-N(N-3)$, $\sum_E x_Q\tau_Q=gNd-Nd$ and $\sum_E y_Q\tau_Q=t_2Nd-N(N-3)d$.

The script `moment_lp.py`, function `check_witness`, checks all ten formulas against direct counts on
the SAT witnesses for $q\in\{7,8,9,11,13\}$.

### Claim 1

Suppose $N=q+3$, so $d=0$ and no point of $A$ lies on a tangent. Then $\tau_Q=0$ for every external
point $Q$, because a tangent contains a point of $A$. Since $3\mid N$, we get $3\mid q$. Then
$2y_Q=N-3x_Q\equiv0\pmod 3$, so $y_Q=3w_Q$ and $x_Q=g-2w_Q\equiv g\pmod 2$.

- *$g$ odd.* Every external point has $x_Q\ge1$, so $g(q-2)=\sum_E x_Q\ge |E|=q^2-2$. With
  $g=(q+3)/3$ this reads $q^2+q-6\ge 3q^2-6$, which is false for $q\ge1$.
- *$g$ even.* Every $x_Q$ is even, so $x_Q(x_Q-1)\ge x_Q$ pointwise. Summing gives
  $g(g-1)\ge g(q-2)$, that is $(q+3)/3\ge q-1$, so $q\le3$.

Hence $q=3$. In that case $g=2$, and the example is two lines of $\mathrm{PG}(2,3)$ with three points
on each, avoiding their common point. For $q\ne 3$ this gives $3g\le q+2$, which is the stated bound
on $m_3$. The bound $3g-3\le q$ holds with equality only if $N=q+3$, so for $g\ge3$ we get
$q\ge3g-2$. The prime-power restriction then gives $q^*(9,3,3,1)\ge7$ and $q^*(12,3,3,1)\ge 11$,
since 10 is not a prime power. $\square$

The reduction from codes to point sets needs the local rows to be all-ones up to column scaling. As
noted in the codex attempt, that holds when the other groups can absorb three extra erasures. For
$r=3$ this means $(g-1)\cdot 2\ge3$, so $g\ge3$. A zero local entry at coordinate $c$ of group $i$
gives a pattern with a zero row: erase $c$, all of a second group, and two coordinates of a third.
The forward direction is GGY Lemma 6.3.

### Claims 2–3: witnesses

These are points of $\mathrm{PG}(2,q)$, with $\mathbb F_q=\mathbb F_p$ for primes. For
$\mathbb F_{16}$, the integer $i=8c_0+4c_1+2c_2+c_3$ stands for $c_0+c_1\alpha+c_2\alpha^2+c_3\alpha^3$,
where $\alpha^4=\alpha+1$. So $8$ is $1$ and $0$ is $0$. This is the internal indexing of `pg2.py`.

- $q=7$, $g=3$: $\{(0{:}1{:}0),(1{:}1{:}0),(1{:}0{:}0)\}$, $\{(2{:}4{:}1),(4{:}3{:}1),(5{:}6{:}1)\}$,
  $\{(0{:}0{:}1),(1{:}5{:}1),(3{:}1{:}1)\}$.
- $q=11$, $g=4$: $\{(0{:}1{:}0),(1{:}1{:}0),(1{:}0{:}0)\}$, $\{(5{:}10{:}1),(6{:}9{:}1),(7{:}8{:}1)\}$,
  $\{(8{:}3{:}1),(9{:}5{:}1),(10{:}7{:}1)\}$, $\{(0{:}0{:}1),(2{:}1{:}1),(4{:}2{:}1)\}$.
- $q=16$, $g=5$: $\{(0{:}8{:}0),(8{:}8{:}0),(8{:}0{:}0)\}$, $\{(10{:}12{:}8),(11{:}4{:}8),(12{:}14{:}8)\}$,
  $\{(9{:}5{:}8),(14{:}15{:}8),(15{:}7{:}8)\}$, $\{(2{:}1{:}8),(4{:}3{:}8),(5{:}11{:}8)\}$,
  $\{(0{:}0{:}8),(1{:}8{:}8),(7{:}10{:}8)\}$.

`mr_check.py` builds the GGY parity-check matrix for each set. Local rows are $(1,1,1)$ and global
columns are $(0,-b_i,c_i)$ after scaling $a_i+b_i+c_i=0$. It then checks full column rank over
$\mathbb F_q$ for *every* pattern with $|E\cap\Gamma_i|=1+e_i$ and $\sum e_i=3$. All pass.

### Claims 4, 5, 7: the SAT encodings

`mct_sat.py` (for $r=3$) uses one variable $x_P$ per point and one $t_L$ per line. It imposes
$|A\cap L|\le3$; $t_L\Rightarrow|A\cap L|\ge3$; $\neg t_L\Rightarrow |A\cap L|\le2$;
$x_P\Rightarrow$ $P$ lies on exactly one $t$-line; and $\sum_L t_L\ge g$. These constraints say
exactly that $A$ is the disjoint union of the points on at least $g$ $t$-lines, with no other
collinear triple.

The symmetry breaking is valid for $g\ge2$, as follows.

- $\mathrm{PGL}(3,q)$ is transitive on pairs (line, ordered 3 points on it), because the line
  stabiliser induces $\mathrm{PGL}(2,q)$, which is sharply 3-transitive. So the first triple is
  $\{(1{:}0{:}0),(0{:}1{:}0),(1{:}1{:}0)\}$ on $z=0$.
- The affine maps $(x,y)\mapsto(\lambda x+a,\lambda y+b)$ fix $z=0$ pointwise. Translations move the
  second triple line through $(0{:}0{:}1)$. Its point at infinity $Q$ is not in $A$, since $Q$ lies on
  two triple lines. Translations along that line and homotheties at the origin then act
  2-transitively on its affine points. So the second triple contains $(0{:}0{:}1)$ and $(d_1{:}d_2{:}1)$,
  where $Q=(d_1{:}d_2{:}0)$ ranges over the $q-2$ admissible points.

The solver is CaDiCaL 1.5.3 via python-sat 1.8, with sequential-counter cardinality encodings.

`quad_sat.py` (for $r=4$) uses variables $y^k_L$ for face lines of group $k$ and $v^k_P$ for vertices
of group $k$. A vertex is a point on exactly two face lines; there are 4 face lines and at most 2
concurrent. Condition (a) is $y^k_L\Rightarrow\neg v^j_P$ for $P\in L$ and $j\ne k$. Condition (b)
is $\neg(h^1_L\wedge h^2_L\wedge h^3_L)$ with $v^k_P\Rightarrow h^k_L$. Group 1 is the dual frame,
since $\mathrm{PGL}(3,q)$ is transitive on ordered frames of lines. Every SAT model is re-verified by
direct incidence checks (`check`). An independent brute-force depth-first search, `quad_search.py`,
agrees for $g=2$ and $q\in\{5,7,8\}$.

### Claims 8–9

Apply Cauchy–Schwarz to $y$: $|E|\sum y^2\ge(\sum y)^2$. Expand with $N=cq$. The $q^6$ terms cancel.
The $q^5$ coefficient is $c^2(-c+\tfrac12+\tfrac34c^2-\tfrac14c^3)=\tfrac{c^2}{4}(1-c)(c^2-2c+2)$,
which is positive for $c<1$ and vanishes at $c=1$. `moment_lp.py` runs the full LP. It takes all
lattice points $(x,y,\tau)\ge0$ with $3x+2y+\tau=N$ and $x+y+\tau\le q+1$, and matches all ten moment
identities. It is infeasible exactly for $N=q+3$ with $3\mid q$, for every $q\le40$ (scipy/HiGHS). It
does not exclude $N=q+3$ for $q=3$, which is consistent with Claim 1. It also cannot exclude $N=q+2$
for $q=13$, which the SAT search excludes. So the obstruction at $q=13$ is genuinely geometric,
not a counting effect.

## Verification

- Every SAT witness is re-verified independently of the encoding. For $r=3$, `verify` recomputes all
  $\ge3$-rich lines. For $r=4$, `check` recomputes vertices, face-line incidences and the three-group
  condition. For $r=3$, `mr_check.py` goes further and checks the definition of MR on the actual
  parity-check matrix.
- The UNSAT results are not certified. They rely on the encoding, the symmetry-breaking argument
  above and the solver. A DRAT proof check (e.g. CaDiCaL with `drat-trim`) would upgrade Claims 4, 5
  and 7 to [proved].
- No Lean formalization. The problem has no frozen statement (`lean_status: pending`). Claim 1 is a
  short counting argument that could be formalized once a projective-plane Core exists.

Reproduction, using python-sat 1.8 and scipy 1.18 in a venv, from `code-claude-opus-5-5/`:
```
python mct_table.py 3 4 5 7 8 9 11 13 16      # m3(q) table (Claims 4-5)
python mr_check.py 7 3; python mr_check.py 11 4; python mr_check.py 16 5   # Claim 2
python quad_sat.py 7 2; python quad_sat.py 5 2; python quad_sat.py 11 3      # Claims 6-7
python moment_lp.py 3 40                        # Claim 8
python find_lb.py 60 17 19 23 25 27 29 31       # lower bounds for larger q (see table)
```

**Larger $q$ (lower bounds only).** `find_lb.py` used Glucose 4 with a 60 s budget per instance and
only the first triple fixed. It found verified witnesses with $m_3(17)\ge5$, $m_3(19)\ge5$,
$m_3(23)\ge5$, $m_3(25)\ge6$, $m_3(27)\ge6$ and $m_3(29)\ge6$. I stopped it before $g=7$ at $q=29$
and before $q=31$. The next value of $g$ timed out for $q=17,19,23,25,27$. The interrupt at $q=27$
took effect only after 971 s. Timeouts establish nothing. Witnesses become hard to find well below the
counting bound $(q+2)/3$, which is $6.3,7,8.3,9,9.7,10.3$ for these $q$. This is weak, solver-dependent
evidence that $m_3(q)$ falls increasingly short of $q/3$. It is **not** evidence about whether
$m_3(q)=\Theta(q)$.

| $q$ | 3 | 4 | 5 | 7 | 8 | 9 | 11 | 13 | 16 | 17 | 19 | 23 | 25 | 27 | 29 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $m_3(q)$ | 2 | 2 | 2 | 3 | 3 | 3 | 4 | 4 | $\ge5$ | $\ge5$ | $\ge5$ | $\ge5$ | $\ge6$ | $\ge6$ | $\ge6$ |
| $\lfloor (q+2)/3\rfloor$ (Claim 1) | 2* | 2 | 2 | 3 | 3 | 3 | 4 | 5 | 6 | 6 | 7 | 8 | 9 | 9 | 10 |

(*) For $q=3$ the bound is $\lfloor(q+3)/3\rfloor=2$, which is attained.

The resulting exact values for $r=3$ are $q^*(9,3,3,1)=7$, $q^*(12,3,3,1)=11$ and
$q^*(15,3,3,1)=16$, where the last one depends on the UNSAT result. For $g=6$ we get $16\le q^*(18,3,3,1)\le 29$. The lower bound is Claim 1. The upper bound is the
verified $q=29$ witness, which has not been put through `mr_check.py`, but it passed `verify`, so by
GGY Lemma 6.3 it gives a code. A run of $(q,g)=(16,6)$ with CaDiCaL and full
symmetry breaking did not finish in 12 CPU-minutes. That case has $|A|=q+2$, so exactly one tangent
at each point.

## Dead ends

- **Counting/variance (moment) arguments** (Claim 8). They are tight to leading order at $|A|=q$, so
  they cannot even show $|A|\le(1-\varepsilon)q$, let alone $o(q)$. Any $\omega(n)$ lower bound for
  constant $r$ must use the field structure beyond line counts, for example polynomial or
  additive-combinatorial methods. GGY's own question (§7) asks for exactly this.
- **Single-cubic constructions** for $r\ge5$ are ruled out by the codex attempt's Claim 3. On one
  cubic curve with group $D$, the triangle condition forces all labels $u_i$ into one coset of
  $D[2]$, and $|E[2]|\le4$. I checked the cuspidal cubic in characteristic 2, where $D[2]=D$. It
  escapes that obstruction, but the needed matching tri-sum sets in $\mathbb F_2^m$ are tricoloured
  sum-free sets. By Kleinberg–Sawin–Speyer they have size at most $2^{0.92m}=q^{0.92}$, so the route
  loses a polynomial factor. **[heuristic]** I see no way to get nearly linear constructions for
  $r\ge5$ from a single plane cubic. GGY's question about $r>3$ remains open beyond the codex $r=4$
  construction.
- **Conic-plus-external-points constructions** for $r=3$. These use triples with two points on a
  conic and one outside. Each external point acts on the conic as a Möbius involution $\sigma$ with
  $|\sigma(S)\cap S|=2$. Then $|S|\le (q+3)/2$, so $g\le q/4$. That is still linear, but the
  involutions of collinear external points share a fixed pair, so $P$ must also avoid such structure.
  I found no family better than random. Random $S$ gives $g\approx\sqrt q$.

## References

- `attempts/mr-lrc-field-size/2026-12-12-codex-new-r1-g.md`. Its local elimination, the $(2,3)$
  exception and its Claim 2 bound $6g-5$ for $r=4$ are used and checked here. Claim 6 above shows
  that $6g-5$ is attained at $g=2$. Claim 1 shows that the $r=3$ instance of its Claim 2,
  $q\ge3g-3$, is never attained for $g\ge3$.
- S. Gopi, V. Guruswami, S. Yekhanin, "Maximally recoverable LRCs: A field size lower bound and
  constructions for few heavy parities," *IEEE Trans. Inf. Theory* 66(10), 2020 (arXiv:1710.10322v3).
  Read: Thm 1.1, Lemma 3.1, §6 (Def. 6.1, Lemma 6.2, Lemma 6.3, the bound $|A|\le q+3$ in §6.1) and
  §7 (open problems, including "$|A|\ge\Omega(q)$?").
- J. Brakensiek, V. Guruswami, "Maximal recoverability: A nexus of coding theory," arXiv:2602.22042
  (2026). Read: §2 (MR LRC field sizes) and §5, which states that "when $r=O(1)$ … we do not know any
  super-linear in $n$ lower bound."
- R. Kleinberg, W. Sawin, D. Speyer, "The growth of tri-colored sum-free sets," *Discrete Analysis*
  2018. Cited for the $\mathbb F_2^m$ obstruction only.
- Novelty check. I searched for "matching collinear triples" projective plane, for MR LRC $h=3$
  constant locality lower bounds, and for subspace direct-sum MR-LRC constructions (arXiv:2111.03244,
  which gives $O(n^{3/2})$ for constant $r$, $h=3$). I also checked the survey above. I found no exact
  values of $q^*(n,r,3,1)$ for $n\ge9$ and no improvement of the GGY bound $|A|\le q+3$. I make no
  priority claim; Claim 1 is elementary.

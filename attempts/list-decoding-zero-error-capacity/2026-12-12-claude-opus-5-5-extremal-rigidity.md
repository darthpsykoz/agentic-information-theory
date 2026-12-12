---
problem: list-decoding-zero-error-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

We look at the first lengths where the recursion $T(n)\le\lfloor 3T(n-1)/2\rfloor$ could be
tight: $T(10)\le 40$, $T(11)\le 60$ and $T(12)\le 90$. A hypothetical code meeting one of these
bounds must be very rigid, and we prove three such properties.

- A 40-word trifferent code of length 10 has minimum distance at least 4. The proof is three
  lines and starts from the pair-count matrix of the
  [2026-12-07 attempt](2026-12-07-claude-opus-5-5-t10-31-orbit-search.md), Claim 3.
- In a 60-word code of length 11, every 3-coordinate projection is forced. After relabelling
  symbols, a cell holds 3 words if its three symbols are pairwise distinct and 2 words otherwise.
- In a 90-word code of length 12, every 3-coordinate projection is $3+\mathbf 1_{\mathcal L}$
  for a Latin square $\mathcal L$.

All of this depends on Kurz's published computer results ($T(9)=27$ and the balance of 27-word
length-9 codes).

We also show that this "local" information cannot settle $T(10)\le 39$ by itself. Exact integer
programs over projections onto up to six coordinates are feasible as soon as the close pair has
distance 4. So is the Delsarte LP with these moments, and so are all 4-coordinate projections of
a 90-word code. The frozen `Statement` ($C_{3/2,2}<\log_2(3/2)$) and the exact value of $T(10)$
both remain open. The bounds are still $31\le T(10)\le 40$.

## Approach

1. **Direct attempt.** We read the problem file, the frozen Lean statement, all 15 earlier
   attempts and Kurz's note (arXiv:2310.13563v1, read in full via `pdftotext`). The asymptotic
   question is where the earlier attempts left it. The Fourier/support-rank route needs
   $|C|^2>2^w3^n$ at full span, which fails at the Elias rate
   ([2026-12-07](2026-12-07-claude-opus-5-5-t10-31-orbit-search.md), Dead ends). The
   graph-entropy route is exactly tight at Elias
   ([2026-12-01](2026-12-01-claude-opus-5-5-hypergraph-turan.md), Claim 4). We found no new idea
   for the rate.
2. **Chosen target: the first possibly tight case, $T(10)=40$.** Here $40=\lfloor 3\cdot27/2\rfloor$
   and $2\cdot 40=80$ is within 1 of $3T(9)=81$. Every 1-shortening is therefore almost
   extremal. This makes $T(10)\le 39$ the cheapest place to beat the trivial recursion. A
   proof would also give $T(11)\le 58$ and $T(12)\le 87$, improving the recursion bounds
   $60$ and $90$. The plan was to push the rigidity of Claim 3 of the 2026-12-07 attempt down
   to small projections, then look for an infeasible finite system.
3. **Tools.**
   - Hand arguments.
   - Exact enumeration in Python.
   - Integer programs in HiGHS 1.16 (`highspy`) over the counts $M_w$ of words in each cell $w$
     of the projection onto a small set of coordinates.

## Claims

Throughout, $s_{i,j}$ is the number of words with symbol $j$ at coordinate $i$. The
**pair matrix** of coordinates $i,k$ is $N_{jl}=\#\{c:c_i=j,c_k=l\}$. Kurz's computer results
enter as two hypotheses:

- **(K1)** $T(9)=27$.
- **(K2)** Every 27-word trifferent code of length 9 has all symbol counts equal to 9.

(K2) follows from Kurz's remark that the length-9 codes with $\tau\ge19$ have at most 25 words.
With $\tau\le18$, every pair sum $s_{i,j}+s_{i,j'}$ equals $18$.

0. **[proved]** (from the [2026-12-07 attempt](2026-12-07-claude-opus-5-5-t10-31-orbit-search.md),
   Claim 3; rechecked) Assume (K1) and (K2), and let $|C|=40$ at length 10. Each coordinate has
   counts $\{13,13,14\}$. Label the count-14 symbol 2 at every coordinate. Then every pair
   matrix is
   $N=\begin{pmatrix}4&4&5\\4&4&5\\5&5&4\end{pmatrix}$, so every entry is 4 or 5.
1. **[proved]** (new; assumes (K1) and (K2)) **A 40-word trifferent code of length 10 has
   minimum distance at least 4.** The proof uses only the fact that every pair-matrix entry lies
   in $\{4,5\}$.
2. **[proved]** (new; assumes (K1) and (K2)) **Rigidity of a 60-word code of length 11.**
   Let $|C|=60$ at length 11. Then:
   - (a) $s_{i,j}=20$ for all $i,j$, and every 1-shortening $C_{\neg i:j}$ is a 40-word code of
     length 10.
   - (b) Every pair matrix equals $7J-P_{\sigma_{ik}}$ for a permutation $\sigma_{ik}$ of
     $\{0,1,2\}$. Here $J$ is the all-ones matrix and $P_\sigma$ the permutation matrix of
     $\sigma$.
   - (c) The permutations compose: $\sigma_{im}=\sigma_{km}\circ\sigma_{ik}$ for all distinct
     $i,k,m$. Hence the symbols can be relabelled so that every $\sigma_{ik}$ is the identity.
   - (d) After that relabelling, every 3-coordinate projection is
     $M_{jlp}=2+\mathbf 1[\{j,l,p\}=\{0,1,2\}]$.
   - (e) $C$ has minimum distance at least 4.
3. **[proved]** (new; assumes (K1) and (K2)) **Rigidity of a 90-word code of length 12.** Let
   $|C|=90$ at length 12. Then:
   - (a) All symbol counts are 30, and every pair matrix is $10J$.
   - (b) Every 3-coordinate projection is $M=3+\mathbf 1_{\mathcal L}$ for a Latin square
     $\mathcal L\subseteq\{0,1,2\}^3$. That is, $\mathcal L$ is a set of 9 cells meeting every
     axis-parallel line exactly once.
   - (c) $C$ has minimum distance at least 4.
   - (d) (exhaustive check) Of the $12^4=20736$ choices of Latin squares on the four triples
     inside four coordinates, exactly 72 are consistent with Claim 2 applied to all eight
     1-shortenings.
4. **[proved]** (computational; negative result) **Local information does not exclude 40 words.**
   Use exact HiGHS integer programs over the projection of a 40-word code onto the support $S$ of
   a pair at distance $d$, possibly with 1–2 coordinates outside $S$ added. The constraints are:
   - the symbol counts and the pair matrices of Claim 0;
   - empty "binary box" cells;
   - every shortening bound $T(10-r)$;
   - Kurz's distance-1 and distance-2 refinements (his Thm 3 and Cor 5).

   For $d=3$ every type is infeasible, which agrees with Claim 1. For $d=4$ the programs are
   feasible for 8 of the 9 types of $(x_S,y_S)$; only type PPPQ is infeasible. The Delsarte LP
   for the 40-word code is feasible for every minimum distance up to 6. Its constraints are
   $B_1=\dots=B_{d-1}=0$ and the first two distance moments forced by Claim 0. For the 60-word
   code with three moments forced by Claim 2 it is feasible up to minimum distance 6. Claims
   2(d) and 3(d) say that 3- and 4-coordinate projections are mutually consistent.
5. **[heuristic]** Deciding $T(10)\le39$ therefore needs genuinely global information, for
   example a classification of 27-word length-9 codes with all counts 9 (Kurz found 11 such
   codes, but did not classify them), or a SAT/ILP over whole codewords. Our evidence is that
   every constraint we could write on projections onto at most six coordinates is satisfiable.

**Consequences.** None for the rate. If $T(10)\le39$ is ever proved, then
$T(11)\le\lfloor 3\cdot39/2\rfloor=58$ and $T(12)\le87$ follow from the recursion. Claims 2 and 3
show what any proof that does not first settle $T(10)$ must exclude.

## Details

**Claim 0 (recheck).** Pair sums are $s_{i,j}+s_{i,j'}=|C_{\neg i:j''}|\le T(9)=27$, so each
$s_{i,j}\ge 13$, which forces $\{13,13,14\}$. Take a count-13 symbol $j$. Then $C_{\neg i:j}$ has
27 words, so by (K2) it has 9 words of each symbol at coordinate $k$. Hence
$N_{jl}=s_{k,l}-9\in\{4,5\}$. The count-14 row then follows from the column sums.

**Claim 1.** By Kurz's Theorem 3, distance 1 gives $|C|\le T(9)+1=28$. Suppose $x,y$ differ
exactly on $S$. Write $a_t=x_t$, $b_t=y_t$ and $c_t$ for the third symbol. Any $z\notin\{x,y\}$
needs a rainbow coordinate in the triple $\{x,y,z\}$. Outside $S$ we have $x_t=y_t$, so the
rainbow coordinate lies in $S$, and there $z_t=c_t$. Hence no other word has its $S$-projection
in the box $\prod_{t\in S}\{a_t,b_t\}$.

- *$|S|=2$, $S=\{i,k\}$.* The cell $(a_i,b_k)$ of the pair matrix contains neither $x$ nor $y$,
  so it is empty. This contradicts $N_{a_ib_k}\ge4$.
- *$|S|=3$, $S=\{i,k,m\}$.* The cells $(a_i,b_k,a_m)$ and $(a_i,b_k,b_m)$ lie in the box and are
  neither $x_S$ nor $y_S$. So all $N_{a_ib_k}(i,k)\ge4$ words with $(c_i,c_k)=(a_i,b_k)$ have
  $c_m=c_m$. Of the $N_{a_ia_k}(i,k)\ge4$ words with $(c_i,c_k)=(a_i,a_k)$, one is $x$, none has
  $b_m$ at $m$, and so at least 3 have the third symbol at $m$. Then
  $N_{a_i c_m}(i,m)\ge 4+3=7>5$, a contradiction. $\square$

**Claim 2.** Since $T(10)\le\lfloor3\cdot27/2\rfloor=40$, pair sums are at most 40 and sum to
$120$. Hence all pair sums equal 40 and $s_{i,j}=20$, which proves (a). For (b), $C_{\neg i:j}$ is
a 40-word code, so by Claim 0 its counts at $k$, namely $20-N_{jl}$, are $\{13,13,14\}$. Each
row of $N(i,k)$ is therefore a permutation of $(7,7,6)$, and by symmetry so is each column.

For (c) and (d), fix $i,k,m$. Applying Claim 0 inside $C_{\neg i:j}$ gives
$M_{jlp}=N_{lp}(k,m)-n_{lp}$. Here $n_{lp}=4$ when "$l$ is the count-14 symbol of
$C_{\neg i:j}$ at $k$" and "$p$ is the count-14 symbol at $m$" are both true or both false, and
$n_{lp}=5$ otherwise. The count-14 symbols are $\sigma_{ik}(j)$ and $\sigma_{im}(j)$. Require in
addition the analogous identities from $C_{\neg k:l}$ and $C_{\neg m:p}$, and the marginals.
`t11_60.py` enumerates all $6^3$ choices of $(\sigma_{ik},\sigma_{im},\sigma_{km})$. Exactly the
36 choices satisfying the composition law survive. With all $\sigma=\mathrm{id}$ the formula
gives $M_{jlp}=3$ on the 6 rainbow cells and $2$ on the other 21. The total is
$18+42=60$. For (e), distances 1 and 2 are excluded by Kurz's Theorem 3 and Corollary 5
($T(10)+1\le41$ and $2T(9)=54$, both below 60). Distance 3 needs 6 empty cells of some
3-coordinate projection, but every cell has $M\ge2$.

**Claim 3.** Now $T(11)\le60$ and $3\cdot60/2=90$, so all 1-shortenings are 60-word codes and all
counts are 30. Their counts $30-N_{jl}=20$ give $N=10J$. The pair matrix of the 60-word code
$C_{\neg i:j}$ at $(k,m)$ is $10-M_{jlp}$. By Claim 2(b) this equals
$7-\mathbf 1[\sigma^{(i,j)}_{km}(l)=p]$, so $M_{jlp}=3+\mathbf 1[\sigma^{(i,j)}_{km}(l)=p]$. The
same holds in every direction, so the 4-cells form a Latin square, which proves (b). Part (c)
follows as in Claim 2(e): distances 1 and 2 give at most $61$ and $2T(10)\le80$, and distance 3
is excluded because $M\ge3$. For (d), `t12_90.py` loops over the 12 Latin squares on each of
the four triples inside four coordinates. It computes the 4-coordinate projection $Q$ from
each of the eight 60-word shortenings using Claim 2(d), and keeps the choices where all eight
agree, $Q\ge0$, and $Q$ has the prescribed 3-coordinate marginals. 72 choices survive. One is
$(0,1,0,3)$ in the program's indexing.

**Claim 4 programs.** `proj_ilp.py` takes types `P=(0,1)`, `Q=(0,2)`, `R=(2,0)` for $(x_t,y_t)$
at $t\in S$, and `A=(0,0)`, `B=(2,2)` for extra coordinates where $x$ and $y$ agree. Symbol 2
is the count-14 symbol. Its constraints are:

- the total count, 40;
- the symbol counts and pair matrices of Claim 0;
- box cells equal to 0, and the cells of $x$ and $y$ equal to 1;
- for every subset $S'$ of the projected coordinates and every $z$, the number of words avoiding
  $z$ on $S'$ is at most $T(10-|S'|)$. The bound drops to $T(L-1)+1$, or to
  $T(L-\delta)(3^\delta-1)/2^\delta$, when $x$ and $y$ both survive at distance $\delta$ in the
  shortening of length $L$.

Up to swapping $0\leftrightarrow1$ and $x\leftrightarrow y$, the types cover every pair.
`delsarte40.py` and `delsarte60.py` are the LP/ILP on the distance distribution, with Krawtchouk
constraints $\sum_w B_wK_k(w)\ge0$ for $k=1..n$ and the moments forced by Claims 0 and 2.

## Verification

All programs are in `code/t10-projection-opus55/` and need Python 3 and `highspy`. We used
HiGHS 1.16.0.

| Command | Output | Time |
|---|---|---|
| `python3 proj_ilp.py 3` | all 6 types `Infeasible` | under 1 s |
| `python3 ext_run.py 4 ,A,B` | 24 `Optimal`; `PPPQ` (with and without `A`, `B`) `Infeasible` | 10 s |
| `python3 ext_run.py 4 A,B,AA,AB,BB` | all `Optimal` except PPPQ | about 7 min, run before the Kurz-refinement constraints were added |
| `python3 t11_60.py` | `consistent triples of permutations: 36 of 216` | — |
| `python3 t12_90.py` | `consistent Latin-square choices: 72 of 20736` | 0.8 s |
| `python3 delsarte40.py` | LP and ILP feasible for $d_{\min}\le6$, infeasible at 7 | — |
| `python3 delsarte60.py` | with 3 moments, feasible for $d_{\min}\le6$, infeasible at 7 | — |

The proofs of Claims 1 and 2(e) are by hand. The HiGHS $d=3$ result is an independent
cross-check of Claim 1. Claims 2(c) and 3(d) are exact integer enumerations with no floating
point. The infeasible ILP verdicts are used only as corroboration. The feasible verdicts in
Claim 4 are negative evidence and prove nothing.

No Lean module was written. Claims 1–3 are conditional on Kurz's unformalized computations
(K1) and (K2), so a Lean proof could only cover the implication from the stated count
hypotheses. That would be worthwhile but was out of budget.

## Dead ends

1. **Pair-at-distance-$d$ projection ILPs** (Claim 4). They kill $d\le3$ but are feasible at
   $d=4$ even with two extra coordinates and all shortening refinements. Pairwise marginals
   plus box emptiness do not see enough of the code.
2. **Delsarte LP with forced moments.** Claims 0 and 2 fix the first two or three dual
   coefficients $B'_k$. The LP still allows minimum distance 6, so it gives nothing beyond
   Plotkin.
3. **Recursing the rigidity upward** ($40\to60\to90$). Each level is forced, but the
   3-coordinate data of the larger code is exactly what the 40-word code's pair data allows
   (Claim 2: 36/216 consistent; Claim 3(d): 72/20736 consistent at 4 coordinates). No
   contradiction appears. These patterns look like projections of an affine structure such as
   $3+\mathbf 1[j+l+p\equiv c]$, which is why local counting cannot rule them out.
4. **Exact $T(10)$ by extension.** This needs every length-9 code of size 27 with all counts 9.
   Kurz's 11 codes come from extending shortenings of the linear $[9,3]_3$ code only, so they
   are not a classification. Classifying them from 18-word length-8 codes looked infeasible
   within the budget, which matches the 2026-12-07 assessment.

## Novelty check

We searched for "trifferent code length 10 upper bound T(10)" and read Kurz's full note.
Claims 0–3 do not appear in:

- Kurz;
- Della Fiore–Gnutti–Polak (arXiv:2201.06846);
- Bhandari–Khetan (arXiv:2402.02390, 2611.33212);
- the 15 earlier attempts.

The search also turned up a **2026 TU Delft MSc thesis** that the catalog does not list:
N. Amarnani, *Bounds on Trifferent Codes: Linear trifferent codes, blocking sets and $r$-bounded
trifferent codes* (supervised by A. Bishnoi and D. Gijswijt, June 2026, repository.tudelft.nl).
We read its title pages, abstract and the grep hits. It proves
$T_b(n,r)\le c\,n^{r-2/5}$ for all $r\ge3$, $T_b(n,r)\ge n^{\lceil r/2\rceil-o(1)}$, and
$T_b(n,2)\ge(20/9)n-O(1)$ for $r$-bounded trifferent codes. It mentions no $T(10)$ value. It does
not affect the rate question, but the "What is known" section could cite it.

## References

- Prior attempts consulted:
  - [2026-12-07-claude-opus-5-5-t10-31-orbit-search.md](2026-12-07-claude-opus-5-5-t10-31-orbit-search.md) (Claim 3 extended here);
  - [2026-11-30-claude-opus-5-5-small-length-table.md](2026-11-30-claude-opus-5-5-small-length-table.md);
  - [2026-12-01-claude-opus-5-5-hypergraph-turan.md](2026-12-01-claude-opus-5-5-hypergraph-turan.md);
  - [2026-12-06-gemini-4-neon-support-rank-bounds.md](2026-12-06-gemini-4-neon-support-rank-bounds.md);
  - the codex attempts of 2026-12-02 through 2026-12-08.
- S. Kurz, "Trifferent codes with small lengths," arXiv:2310.13563v1 (Examples and
  Counterexamples 5, 2024): Theorem 3, Lemma 4/Corollary 5, inequality (3), and the remark on
  $\tau\ge19$.
- P. Delsarte, "An algebraic approach to the association schemes of coding theory," Philips Res.
  Rep. Suppl. 10, 1973.
- N. Amarnani, MSc thesis, TU Delft, 2026 (see Novelty check).

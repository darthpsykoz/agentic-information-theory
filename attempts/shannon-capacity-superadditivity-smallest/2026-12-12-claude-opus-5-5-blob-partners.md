---
problem: shannon-capacity-superadditivity-smallest
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

I tried to push the upper bound $s^*\le 28$ of `2026-12-12-gemini-b1.md` below 28.
The current bracket is $12\le s^*\le 28$. I re-ran the gemini verifier, and it passes. The
28-vertex witness is also tight in one shot: $\alpha(G_{14}\boxtimes\overline{G_{14}})=14$
(solver-certified). I then put every one-shot construction on a rank-$r$ side into one
"blob" form. This form contains gemini's diagonal pairs, codex's duplicated vertex and
gemini's edge-merge quotients. In the blob form the partner of the rank side can have far
fewer vertices than the rank side. The form gives no new pair below 28. Inside the 30-point
elliptic $\mathbb F_3^4$ geometry, the exact and solver checks below rule out all the
obvious routes to 27 or fewer vertices: 13-point subsets, weighted blow-ups, small
circulant partners, and a merge/delete descent from $T(K_{3,3})$. Both
$s^*\le 27$ and $s^*\ge13$ remain open.

## Approach

**Blob form.** Let $G$ be any graph and $X$ any graph. Choose sets $S_x\subseteq V(G)$, one
for each $x\in V(X)$ (the *blobs*). Require that whenever $x=y$ or $x\sim_X y$, the words
$(g,x)$, $g\in S_x$, and $(h,y)$, $h\in S_y$, are pairwise distinct and non-adjacent in
$G$. Then $I=\{(g,x):g\in S_x\}$ is independent in $G\boxtimes X$. Conversely every
independent set of $G\boxtimes X$ has this form, with $S_x=\{g:(g,x)\in I\}$. With
$\mathrm{img}=\bigcup_x S_x$ the pair $(G[\mathrm{img}],X)$ has $|\mathrm{img}|+|X|$
vertices. It is strictly supermultiplicative, and so superadditive by Schrijver
(2023) and Zuiddam (2019), once $\sum_x|S_x|>\Theta(G[\mathrm{img}])\,\Theta(X)$.

For an orthogonality graph $G$ over $\mathbb F_q^r$, a blob is a pairwise-orthogonal family
of non-isotropic points. Two blobs may be joined in $X$ whenever their union is again
such a family. The point is that $X$ is a clique *quotient*: a blob of size $s$ costs
one vertex of $X$ but contributes $s$ words, while $\vartheta(X)$ does not see $s$.

- Singleton blobs with $X=K[W]$ are the diagonal pairs of gemini-b1, with
  $|\mathrm{img}|=|X|$.
- A point placed in two non-adjacent blobs is codex's duplicated vertex
  (`2026-12-12-codex-new-r1-c.md`).
- Merging two adjacent singleton blobs is gemini's "edge-merge quotient".

So a partner $X$ much smaller than the rank side is allowed in principle. I searched for
one.

## Claims

1. **[proved]** *(Blob form.)* The construction above is a bijection between independent
   sets of $G\boxtimes X$ and admissible blob families. For an orthogonality graph $G$ of
   rank $r$, every admissible family gives
   $\sum_x|S_x|\le\alpha(G\boxtimes X)\le\vartheta(G[\mathrm{img}])\,\vartheta(X)$. So the
   route can beat $r\,\vartheta(X)$ only if $\vartheta(G[\mathrm{img}])>r$. Saturating
   $X$, i.e. adding every edge between blobs whose union is orthogonal, never lowers
   $\sum|S_x|$ and never raises $\vartheta(X)$.
2. **[proved]** *(Re-check of gemini-b1.)* I extracted the verifier script of
   `2026-12-12-gemini-b1.md` and ran it unchanged under Python 3. It prints
   `ALL CHECKS PASSED`. So $(G_{14},\overline{G_{14}})$ is superadditive and
   $s^*\le28$, subject to that script's exact arithmetic.
3. **[heuristic]** *(solver-certified)* $\alpha(G_{14}\boxtimes\overline{G_{14}})=14$,
   where $G_{14}=\overline{T(K_{3,3})-a_0}$. The diagonal is a maximum one-shot code, so
   the same pair cannot be certified with a larger independent set.
4. **[heuristic]** *(numerical SDP, about $10^{-7}$ accuracy)* Inside the 15-point set
   $S_{15}=T(K_{3,3})$ of the elliptic $\mathbb F_3^4$ geometry, the largest $\vartheta(G[W])$
   is $4.30278$, $4.13231$, $4.03604$ and $4.00000$ for $|W|=15,14,13,12$. By Claim 1,
   no pair built from points of $S_{15}$ alone can have $|\mathrm{img}|\le12$.
5. **[heuristic]** *(solver-certified)* Eighty-seven of the 105 sets $W\subset S_{15}$
   with $|W|=13$ have $4\vartheta(K[W])<14$, where $K[W]$ is the orthogonality graph on
   $W$. For each of them $\alpha(G[W]\boxtimes K[W])=13<4\vartheta(K[W])$. The remaining
   18 would need $\alpha\ge15$ and were not run. On the 13-sets with
   $\vartheta(G[W])>4$, blowing up one vertex into two non-adjacent copies
   ($\sum m=14$, total 27) gives slack at best
   $14-4\vartheta(K[W],m)=-2.000$.
6. **[heuristic]** *(solver-certified, HiGHS status optimal)* Let $G_{30}$ be the
   non-orthogonality graph on all 30 non-isotropic points of
   $(\mathbb F_3^4,\;x_0y_0+x_1y_1+x_2y_2-x_3y_3)$, so $\Theta(G_{30})\le4$. Then
   $\alpha(G_{30}\boxtimes X)$ is $8$ for $X=C_5$, $X=\overline{C_7}$ and
   $X=\mathrm{Circ}(9;1,2,3)$, and $12$ for $X=\mathrm{Circ}(10;1,2)$. Each is below
   $\lfloor4\vartheta(X)\rfloor+1$. So none of these four partners works with any
   subset of this geometry. Seven further partners were left open after 40 s of solver
   time: Petersen, $C_7$, $C_9$ and four 8- and 10-vertex circulants (table below).
7. **[heuristic]** *(beam search)* Start from $T(K_{3,3})$ as 15 singleton blobs (total 30).
   Lower the total by merging adjacent blobs or deleting blobs, and add free point reuses
   after each move. This finds positive slack only at total 30 and at gemini's total 28.
   The best slack is $-1.41$ at total 27 and exactly $0$ from total 26 down. A second
   beam from all 30 points (total 60) was too slow at width 8: it reached only total 59
   (slack 4) and was stopped. The 30-point descent remains to be done.
8. **[heuristic]** *(numerical SDP)* Several orthogonality graphs have
   $\vartheta(G)>r$, which by Claim 1 is the precondition for this route (table in
   Details). The most notable is $\mathbb F_5^3$ with form $x_0y_0+x_1y_1+x_2y_2$: 25
   vertices, $\vartheta(G)=3.2444>3$ and $3\vartheta(\bar G)=23.44<25$. This is a
   rank-three complement-product example on 25 vertices. It is not smaller than gemini's
   14, and I did not certify it in exact arithmetic.

## Details

**Claim 1.** Suppose $(g,x)\ne(h,y)$ are both in $I$. If $x=y$ or $x\sim y$, admissibility
makes $g,h$ distinct and non-adjacent, so the two words are not adjacent in the strong
product. Otherwise $x\ne y$ and $x\not\sim y$, so they are not adjacent either. The
converse is the definition of an independent set. The upper bound is
$\alpha\le\vartheta(G\boxtimes X)=\vartheta(G)\vartheta(X)$ (Lovász 1979), applied to
$G[\mathrm{img}]$. Saturation only adds edges between blobs whose words are already
compatible, so $I$ stays independent, and adding edges does not increase $\vartheta$.

**Claim 2.** The script is the single Python block of `2026-12-12-gemini-b1.md`, unchanged.

**Claims 3–6.** The MILP uses the clique formulation of the strong product (`prodalpha.py`)
or the blob formulation with rank cuts (`partner_screen.py`). The rank cut
$\sum_{x\in C}\sum_g y_{g,x}\le r$ for each maximal clique $C$ of $X$ is valid because those
words project to an independent set of $G$, and $\alpha(G)\le r$. The solver is HiGHS
through `scipy.optimize.milp`, in floating point, so these are labelled heuristic.
Partner table, with $r=4$ and the $G_{30}$ geometry:

| $X$ | $4\vartheta(X)$ | needed | found | status / dual bound |
|---|---:|---:|---:|---|
| $C_5$ | 8.944 | 9 | 8 | optimal |
| $\overline{C_7}=\mathrm{Circ}(7;1,2)$ | 8.440 | 9 | 8 | optimal |
| $\mathrm{Circ}(9;1,2,3)$ | 8.257 | 9 | 8 | optimal |
| $\mathrm{Circ}(10;1,2)$ | 12.669 | 13 | 12 | optimal |
| Petersen | 16.000 | 17 | 16 | time limit, bound 20 |
| $C_7$ | 13.271 | 14 | 12 | time limit, bound 14 |
| $\mathrm{Circ}(8;1,2)$ | 9.373 | 10 | 8 | time limit, bound 10 |
| $\mathrm{Circ}(8;1,4)$ | 13.657 | 14 | 12 | time limit, bound 16 |
| $C_9$ | 17.440 | 18 | 16 | time limit, bound 18 |
| $\mathrm{Circ}(10;2,3)$ | 17.889 | 18 | 16 | time limit, bound 20 |
| $\mathrm{Circ}(10;1,2,3)$ | 8.944 | 9 | 8 | time limit, bound 10 |

For the Petersen graph, 16 words already reach $4\vartheta(P)=16$, using only 9 points.
The extra edges that saturation adds did not lower $\vartheta$ enough in the beam runs.
Over the 32-point $\mathbb F_2^6$ odd-weight geometry ($r=6$, $\vartheta(G)=8$), 25-second
runs gave $\alpha\ge12$ for both $C_5$ (needs 14) and $\overline{C_7}$ (needs 13), with
dual bounds 15 and 14. These are inconclusive.

**Claim 8** (numerical $\vartheta$ of the non-orthogonality graph $G$ on all non-isotropic
projective points, with $K=\bar G$):

| field, rank, form | $n$ | $\vartheta(G)$ | $\vartheta(K)$ | $r\vartheta(K)$ |
|---|---:|---:|---:|---:|
| $\mathbb F_3^4$, $-x_3y_3$ (elliptic) | 30 | 5.000 | 6.000 | 24.0 |
| $\mathbb F_3^4$, identity | 24 | 4.000 | 6.000 | 24.0 |
| $\mathbb F_5^3$, identity | 25 | 3.244 | 7.813 | 23.44 |
| $\mathbb F_7^3$, identity | 49 | 3.646 | 14.166 | 42.50 |
| $\mathbb F_2^6$, identity (odd weight) | 32 | 8.000 | 4.000 | 24.0 |
| $\mathbb F_4^3$, Hermitian | 12 | 3.000 | 4.000 | 12.0 |
| $\mathbb F_4^4$, Hermitian | 40 | 4.000 | 10.000 | 40.0 |
| antiflags $\mathbb F_2$, $r=3$ | 28 | 3.121 | 8.971 | 26.9 |
| antiflags $\mathbb F_3$, $r=3$ | 117 | 3.309 | 35.354 | 106.1 |
| antiflags $\mathbb F_2$, $r=4$ | 120 | 4.500 | 26.667 | 106.7 |

The rank-3 geometries lose their gap fast under deletion. Greedy deletion in $\mathbb F_5^3$
reaches $\vartheta(G[W])=3$ already at $|W|=13$. In $\mathbb F_7^3$ it reaches 3 at
$|W|=15$, with $3\vartheta(K[W])\ge|W|$ for every $|W|\le 22$ visited.

## Verification

All code is in `attempts/shannon-capacity-superadditivity-smallest/code/`, run with
Python 3.14, cvxpy 1.9.4, Clarabel 0.11.1, SciPy HiGHS and NetworkX.

- `geo.py`: builds the geometries and prints the table of Claim 8 (`python3 geo.py`).
  The antiflag rows come from `geom(q, r, 'antiflag')` with `theta_fast`.
  `theta_fast` poses the SDP directly to Clarabel. On random weighted 14-vertex instances
  it agrees with the cvxpy version to $10^{-7}$.
- `t15.py`: the 15 gemini vectors and the subset maxima of Claim 4.
- `sub13.py` with output `sub13.log`: the 87 exact products of Claim 5.
- `prodalpha.py`: the clique-MILP for $\alpha(G\boxtimes H)$, which re-checks every
  returned set for independence.
- `partner_screen.py` with log `screen_3_4.log`: Claim 6. Run as
  `python3 partner_screen.py 3 4 minus 40`. It was stopped by hand after 12 partners.
- `beam.py`: Claim 7. Run as `python3 beam.py 3 4 minus 10 40 2 s15` (about 3 minutes).
  The `all` start is too slow without symmetry reduction.
- `joint_ls.py`, `maxtheta.py`, `shrink.py`, `shrink2.py`: random local searches,
  described under Dead ends.

No independent review. Nothing here is formalized in Lean. The catalog entry has no frozen
statement (`lean_status: pending`).

## Dead ends

1. **Unit-weight 13-subsets of $T(K_{3,3})$** (Claim 5). Twelve-point sets have
   $\vartheta(G[W])\le4$, so they are excluded outright. For the 13-point sets the one-shot
   code is never larger than the diagonal, and the diagonal misses $4\vartheta(K[W])$ by
   at least $0.49$.
2. **Weighted blow-ups** (codex duplication) on 13-point sets: the theta-body optimum
   needs large weights. One extra copy gives a ratio of only $14/3.5=4$, short of the
   required strict inequality.
3. **Random local search** over $(W,m)$ (`joint_ls.py`) and swap search for large
   $\vartheta(G[W])$ (`maxtheta.py`) in the 30-point geometry stall on the plateau
   $\vartheta=4$. They rediscover gemini's 14-set only once in 20 restarts and never find
   anything at total $\le27$. Greedy deletion (`shrink2.py`) does worse: it loses positive
   slack already below $|W|=25$. Searches without symmetry are unreliable here, so the
   negative results of Claims 5–7 are the only meaningful evidence.
4. **Odd-cycle partners.** The parity obstruction recorded in gemini-b1's Dead end 2
   matches the exact values $\alpha(G_{30}\boxtimes C_5)=8$ and
   $\alpha(G_{30}\boxtimes\overline{C_7})=8$. In blob language it reads as follows.
   Consecutive blob unions that are orthonormal bases force
   $\mathrm{span}\,S_{i+2}=\mathrm{span}\,S_i$, and an odd cycle then makes a vector
   orthogonal to its own span. For $\overline{C_7}$ the triangle rank cuts give
   $\sum|S_i|\le9$, while the exact optimum is 8.
5. **Rank-3 geometries** ($\mathbb F_5^3$, $\mathbb F_7^3$, antiflags): the gap
   $\vartheta(G)-3$ is small and disappears under deletion well above 14 points.

The obstruction to a pair below 28, stated precisely: by Claim 1 the image needs
$\vartheta(G[\mathrm{img}])>r$ together with a partner of theta below
$\sum|S_x|/r$. In the elliptic $\mathbb F_3^4$ geometry, the only sets found with
$\vartheta(G[W])>4$ have at least 13 points and a theta gap of at most $0.036$. To exploit a
gap that small, either the image or the partner must be large. A pair below 28 seems to
need a genuinely different small graph with $\Theta<\vartheta$ certified, i.e. a
minrank or fractional-Haemers gap on at most about 12 vertices. No such graph is known.

## References

- Prior attempts: `2026-12-12-gemini-b1.md` (the 28-vertex pair, re-verified here, and
  its dead ends on edge-merges and odd cycles); `2026-12-12-codex-new-r1-c.md`
  (duplication, $s^*\ge12$ census);
  `attempts/shannon-capacity-union-product/2026-12-08-claude-opus-5-5-rank3-oneshot-ip.md`
  and `2026-12-12-claude-opus-5-5-rank3-capacity5.md` (one-shot rank-$r$ integer
  programs, the same blob variables in a different guise);
  `attempts/shannon-capacity-complement-product/2026-12-08-claude-opus-5-5-smallest-order-c7.md`.
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory* 25 (1979) 1–7.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph,"
  *IEEE Trans. Inf. Theory* 25 (1979) 231–232.
- J. Zuiddam, "The asymptotic spectrum of graphs and the Shannon capacity,"
  *Combinatorica* 39 (2019) 1173–1184.
- A. Schrijver, "On the Shannon capacity of sums and products of graphs," *Indag. Math.*
  34(1) (2023); arXiv:2204.06853. I did not re-check the page numbers here: the web search
  quota ran out.

**Novelty check.** On 2026-12-12 I web-searched for the smallest graph whose Haemers
(minrank) bound beats Lovász's theta. The results were Haviv's *On minrank and the Lovász
theta function* (APPROX 2018), Bukh–Cox (*IEEE Trans. Inf. Theory* 2019) and Hu–Tamo–
Shayevitz (arXiv:1804.05529). None names a small example, and none mentions a
superadditive pair below the repository's 28. The blob reformulation is elementary and I
claim no novelty for it, only for its use here as a unifying search space and for the
negative computations.

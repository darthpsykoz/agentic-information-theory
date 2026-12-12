---
problem: lrc-availability-distance
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For every $2\le t\le r$ and $k\ge2$, I obtain the exact large-field distance at **every sufficiently large length**, with an explicit threshold exponential in $k$ for fixed $r,t$. In the reverse direction, at $k\equiv1\pmod{r-1}$ equality in the Kruglik–Frolov bound forces exponential length except for a six-coordinate block case. This also gives an exact short-length result for $r=t=2$.

## Approach

Write $j=\lceil(k-1)/(r-1)\rceil$ and $D=n-k+2-j$ for $k,r,t\ge2$. Kruglik–Frolov, Corollary 1, gives $d\le D$. I tried to characterize equality by the sizes of unions of local checks. A short cycle saves a coordinate in such a union. Conversely, in a high-girth incidence graph a minimal obstruction to generic parity-check completion must branch exponentially. This makes the two arguments comparable even when $k$ grows.

## Claims

1. **[proved]** Suppose $2\le t\le r$. Choose any integer $h\ge\max(2,j)$ with
   $$ (r+1-t)r^{\lfloor h/2\rfloor}\ge tk+r. $$
   If $nt>2(r+1)\sum_{i=0}^{2h}(r+1)^i$, then $d_{\max}=D$. In this range the displayed problem bound is attained exactly when $t(k-1)+1>(j-1)(t(r-1)+1)$.
2. **[proved]** Suppose $t\ge2$, $k=1+j(r-1)$ and
   $$ n<B:=1+tr\sum_{i=0}^{\lfloor j/2\rfloor-1}[r(t-1)]^i. $$
   A code with $d=D$ exists exactly when $r=t=2$, $6\mid n$, $k\le n/2$ and $3\nmid j$. For $r=t=2$, $6\mid n$, $k\le n/2$ in this range, the exact answer is $D-\mathbf1_{3\mid j}$.

## Details

**Common converse.** Take all nonzero dual checks of weight at most $r+1$, up to scaling, and split their check-coordinate incidence graph into connected components. Each coordinate occurs, including zero coordinates. In a component with $v$ coordinates and check rank $m$, choose a basis from these checks. Its matrix has nonzero, pairwise nonproportional columns. Indeed for each pair there is a local check through the first avoiding the second by disjoint repair. Hence at most $m$ columns are singletons and
$$2v-m\le (r+1)m,\qquad v\le (r+2)m/2\le rm.$$
In particular $k\le(r-1)\sum m$, so at least $j$ independent checks exist.

Within a component grow independent checks starting anywhere, adding a check meeting the union and introducing a fresh coordinate whenever the union is incomplete (connectivity), then completing to a basis as needed. A prefix of $a>0$ checks covers at most $ra+1$ coordinates. Whole components cost at most $rm$ each. Thus $j-1$ independent checks cover at most $r(j-1)+1$ positions of generator rank at most $(r-1)(j-1)+1\le k-1$. Extend to rank $k-1$ by adding columns. The resulting hyperplane contains at least $k-1+j-1$ positions, giving $d\le D$. Likewise **any** $j$ independent checks covering at most $k+j-1$ positions imply $d\le D-1$.

**Claim 1.** Use $m=\lceil nt/(r+1)\rceil$ check vertices of degree $r+1$ and $n$ coordinate vertices of degree $t$, increasing $b=m(r+1)-nt\le r$ distinct degrees by one. The length inequality gives $n\ge (r+1)r^{\lfloor h/2\rfloor}$, so $n\ge b$ and $(r+1-t)n\ge (r+1)k$, giving $m\le n-k$.

There is a simple bipartite realization of girth $>2h$. Pair stubs arbitrarily, counting parallel edges as a 2-cycle. If the shortest cycle has length $g\le2h$, take an edge $xy$ on it and an edge $x'y'$ with both endpoints outside the radius-$2h$ balls of $x,y$, with $x,x'$ on the same side. Such an edge exists by the degree bound $r+1$ and the strict size inequality. Switch to $xy',x'y$. A new cycle using one switched edge needs a long cross path. One using both either has cross paths or has alternate paths between the old endpoint pairs, each of length at least $g-1$. Thus no new cycle of length $\le g$ appears. Repeating decreases the count at each successive shortest length until done.

For a set $U$ of $u$ check vertices let $N(U)$ be its coordinate neighbors. I claim
$$ |N(U)|\ge u+k\quad(u\ge j). $$
At $u=j$ the induced incidence graph on $U\cup N(U)$ is a forest, giving $|N(U)|\ge ru+1\ge u+k$. A smallest violator therefore has $u>j$. No check in it has a private neighbor, since deleting that check would preserve violation. From one check, the nonbacktracking tree to depth $2\lfloor h/2\rfloor$ has distinct vertices by girth. Every coordinate branches to at least one further check, every nonroot check to $r$ further coordinates. Hence $u\ge r^{\lfloor h/2\rfloor}$. Now $(r+1)u\le t|N(U)|+b$ contradicts violation by the choice of $h$.

Make the incidence pattern the first $m$ rows of a parity-check matrix and add $n-k-m$ dense rows. All allowed entries are distinct indeterminates. The local rows can be matched into the columns by Hall (for $0<u<j$ use the same forest count), then the dense rows can be matched too. After deleting **any** $k+j-1$ columns, every local row subset has Hall deficiency at most $j-1$, by the displayed expansion for $u\ge j$ and trivially otherwise. Adding $j-1$ dummy columns adjacent to all local rows proves that at least $m-j+1$ local rows can be matched to surviving columns. Dense rows thus suffice to match all $n-k-j+1$ survivors.

Each matching gives a nonzero minor polynomial by its distinct monomial. Multiply one such minor for full row rank and one per deletion pattern, and all allowed entries. This nonzero polynomial has a nonvanishing evaluation over sufficiently large finite fields (take field size above its degree). Every $D-1$ columns are independent. The kernel thus has dimension $k$, distance at least $D$, and disjoint repairs from the incident rows by exclusion of 4-cycles. Finally the ceiling in the question is at most $j$ since $k-1\le j(r-1)$ and $j\ge1$. Testing when it equals $j$ gives Claim 1.

**Claim 2.** Here $k+j-1=rj$. Assume equality. A component of rank $m\le j$ must have $v=rm$, since otherwise taking it first and growing to $j$ checks saves at least one coordinate against $rj+1$. Such a component forces $r=2$. In a component of rank $>j$, any check of weight $\le r$ would give the same saving by starting with it. All checks there have weight $r+1$ and distinct supports (cancel a common entry if supports coincide).

Such a large component has girth $>2j$. Indeed a shortest cycle through $a\le j$ checks covers at most $ra$ coordinates in their union. For $a=2$ the checks are independent by distinct supports. For $a\ge3$ each has a private coordinate among those checks, since any extra intersection beyond the consecutive cycle incidences gives a shorter cycle, and $r+1\ge3$. Grow these independent checks to $j$ within the component to contradict equality. But the tree from a coordinate to depth $2\lfloor j/2\rfloor$ in this component has at least $B$ coordinates, since the coordinate degrees are at least $t$ and the check degrees are $r+1$. This excludes all large components.

In a remaining component $r=2$, $v=2m$. Equality in the basis count forces every basis row to have weight three, one singleton per row, and all other columns of weight two. This holds for any local basis, so every local check has weight three. Regard doubletons as edges on basis rows, forming a 2-regular multigraph without loops. A local check through a singleton at row $x$ uses at most three basis rows, including $x$, because their singletons survive. With two rows it must have exactly one nonsingleton position, so the rows must be joined by two parallel edges (otherwise at least two edges leave the pair). Such checks all share the other singleton and each meets the basis check also on an edge. With three rows there can be no outgoing edge, hence the rows form a triangle. Thus disjoint repairs rule out parallel pairs and force every row into a triangle. All local checks stay inside triangles, so each component has six coordinates and rank three. Two helpers per repair force $t=2$. Consequently $6\mid n$, $k\le n/2$, and $3\mid j$ is impossible since $j/3$ components would cover $2j$ positions with $j$ independent checks.

For sufficiency take independent copies of the six edge columns $e_a-e_b$ of $K_4$ ($a<b$), each block of rank three. Each edge has two disjoint triangle repairs. Project the direct sum generically to dimension $k$ over a sufficiently large finite field, preserving independence of every independent set of at most $k$ columns by the same finite product of minors argument. In a block, ranks $0,1,2,3$ allow at most $0,1,3,6$ columns respectively (a forest is independent). A set of projected rank at most $j=k-1$ therefore has original rank at most $j$ and size at most $2j$, with equality possible only for $3\mid j$. This gives distance at least $n-2j+\mathbf1_{3\nmid j}$, matching both converses.

## Verification

The problem was open with no prior attempt directory. Its Lean status is pending and there is no frozen statement to check. I used the written all-symbol linear definition and maximized over fields. I rechecked the switch for parallel edges, the minimal violator at $u=j$, the zero-coordinate case in the converse, and the parallel-pair exception in the basis graph. No computation or formal verification is claimed.

## Dead ends

The union test suffices for generic independent checks but need not describe a code with dependent checks. In particular at $t\ge r+1$ the incidence construction already demands at least $n$ rows. The cycle saving of one only excludes equality at the stated congruence, and the two exponential thresholds leave a gap. General parameters and fixed small fields remain open here.

## References

- No prior filenames for this problem. The repository search for related locality and availability attempts found only a quantum comparison in `attempts/quantum-ldpc-rate-distance/2026-12-12-claude-opus-5-5-weight-rate-converse.md`.
- [Tamo, Barg and Frolov](https://arxiv.org/pdf/1506.07196), §II, cite the question's ceiling bound as earlier work in (10). Their Theorem A (14) is a different floor sum. [Balaji and Kumar](https://arxiv.org/pdf/1611.00159), (43)–(50), also distinguish these bounds and use dual generalized weights.
- [Kruglik and Frolov](https://arxiv.org/pdf/1702.01314), Theorem 2, Corollary 1 and §IV. The upper bound and use of sparse incidence matrices precede this attempt. Their Theorem 3 gives an asymptotic expander estimate. The contribution sought here is exact finite-length matching for all lengths above the threshold and a reverse girth obstruction. The [2019 journal article](https://ieeexplore.ieee.org/document/8635485/) was inaccessible beyond indexing.
- [Prakash et al.](https://arxiv.org/pdf/1401.2422), §VI, (18)–(19), use Turán graphs for two-erasure reconstruction at special lengths. [Kang et al.](https://arxiv.org/pdf/2609.39230), abstract and Theorem 3.2, develop alphabet-dependent multi-view LP constraints.
- Web searches included “availability codes minimum distance bound high girth graph”, “Kruglik minimum distance optimal low rate all symbol availability”, and “2026 optimal minimum distance locally recoverable codes availability”. I did not locate these exact ranges in the material checked. Priority is unverified.

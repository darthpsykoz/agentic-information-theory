---
problem: lrc-availability-distance
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

First, an independent line-by-line audit of `2026-12-12-codex-new-r1-a.md` verifies its common
converse, Claim 1, and Claim 2 completely. Second, we push strictly beyond `2026-12-12-codex-new-r1-a.md`
in four directions:
(1) for every $r \ge 2$ and **arbitrary** availability $t \ge 2$ — including the $t \ge r+1$ regime
abandoned as a dead end in `2026-12-12-codex-new-r1-a.md` — we determine the exact large-field
distance $d_{\max}(n, r+1, r, t) = n - r - 1 = D = d_{\mathrm{TBF}}$ for all $n \ge 2tr + 1$ (and
$n \ge 2t + 3$ odd / $2t + 4$ even when $r = 2$) via an explicit cyclic-subgroup determinant code;
(2) we sharpen Claim 2's converse threshold for odd $j = 2s + 1$ to the exact bipartite Moore bound
$B^*(r, t, 2s+1) = (r+1)\sum_{i=0}^s [r(t-1)]^i$ (raising it by a factor $\approx \frac{(r+1)(t-1)}{t}$)
and prove it is **exact to the single coordinate** at $t = 2, j = 3$ for every $r \ge 2$ via
$K_{r+1, r+1}$;
(3) we improve Claim 1's finite-length achievability threshold exponentially — replacing
$2(r+1)\sum_{i=0}^{2h}(r+1)^i \sim 2(r+1)^{2h+1}$ by $2(r+1)(t+b)\sum_{i=0}^{h-1}[r(t-1)]^i$
together with a tighter odd/even violator-tree bound (shrinking concrete thresholds by $50\times$
to $> 10^6\times$); and
(4) we determine the exact maximum dimension $k_{\max}(n, 2, 2)$ for all $n \ge 1$ over all fields.

## Approach

Let $j = \lceil (k-1)/(r-1) \rceil$ and $D = n - k + 2 - j$ (Kruglik–Frolov bound).
Auditing `2026-12-12-codex-new-r1-a.md` exposed four concrete structural improvements:
1. **Breaking the $t \le r$ barrier via algebraic group laws:** Sparse bipartite parity-check
   matrices force $m = \lceil nt/(r+1) \rceil \ge n$ when $t \ge r+1$, making independent local
   checks impossible. Instead, dependent checks arise naturally from an evaluation curve whose
   $k \times k$ minors factor as Vandermonde $\times (1 - \prod u_i)$. Taking evaluation points
   to be the $n$-th roots of unity in $\mathbb{F}_q^\times$ (for any prime $q \equiv 1 \pmod n$)
   turns disjoint repair sets into disjoint zero-sum $r$-subsets in $\mathbb{Z}/n\mathbb{Z}$,
   which exist greedily whenever $n \ge 2tr + 1$ regardless of how large $t$ is compared to $r$.
2. **Exact bipartite Moore bound for odd $j$:** In a bipartite graph of girth $\ge 2j + 2$ with
   check degree $r+1$ and coordinate degree $\ge t$, rooting the BFS tree at a *check* vertex
   rather than a coordinate vertex when $j = 2s + 1$ is odd reaches depth $2s + 1$ without closing
   a cycle, increasing the coordinate lower bound from $1 + tr\sum_{i=0}^{s-1}[r(t-1)]^i$ to
   $(r+1)\sum_{i=0}^s [r(t-1)]^i$. At $j = 3, t = 2$ this yields $n \ge (r+1)^2$, which is
   attained identically by the incidence matrix of $K_{r+1, r+1}$ (plus $r^2 - 3r + 1$ generic
   dense rows for $r \ge 3$, or the signed cycle code for $r = 2$).
3. **Biregular switching and odd-$h$ violator trees:** In Claim 1 of `2026-12-12-codex-new-r1-a.md`,
   using the alternating degrees $(t\text{ or }t+1,\, r+1)$ inside $B_{2h-1}(x)$ and $B_{2h-1}(y)$
   (instead of bounding every degree by $r+1$ on $B_{2h}$) cuts the switching exponent in half
   and drops the base from $r+1$ to $r(t-1)$. Simultaneously, rooting the minimal-violator tree
   at a coordinate vertex for odd $h$ improves the lower bound on $u$ from $r^{\lfloor h/2 \rfloor}$
   to $2(r^{\lfloor h/2 \rfloor + 1} - 1)/(r-1)$.
4. **Unconditional $r = t = 2$ component structure:** The $v = 2m \implies (v, m) = (6, 3)$
   classification in Claim 2 of `2026-12-12-codex-new-r1-a.md` does not use $d = D$ or $n < B$
   at all, immediately yielding $k_{\max}(n, 2, 2)$ for every $n \ge 1$.

## Claims

1. **[proved]** *(Independent audit of `2026-12-12-codex-new-r1-a.md`)* The common converse, Claim 1,
   and Claim 2 of `2026-12-12-codex-new-r1-a.md` are all mathematically valid (noting that at $j = 1$
   the empty sum makes $n < B = 1$ vacuous, and zero coordinates satisfy $v = 1 = 2m - 1$).
2. **[proved]** *(Exact distance for $k = r+1$ and arbitrary availability $t \ge 2$, including $t > r$)*
   For every $r \ge 2$ and every $t \ge 2$, at $k = r + 1$ we have $D = d_{\mathrm{TBF}} = n - r - 1$.
   Whenever $n \ge 2tr + 1$ (and for $r = 2$, whenever $n \ge 2t + 3$ is odd or $n \ge 2t + 4$ is even),
   $$d_{\max}(n, r+1, r, t) = n - r - 1 = D = d_{\mathrm{TBF}}.$$
   In particular, for $r = 2, k = 3$ and every $t \ge 2$, this matches the converse threshold
   $n \ge 2t + 1$ within $+2$ (odd $n$) or $+3$ (even $n$).
   *(Also, for $2 \le k \le r$ and all $t \ge 1$, any $[n, k, n-k+1]_q$ MDS code with $n \ge tk + 1$
   attains $d_{\max}(n, k, r, t) = n - k + 1 = D = d_{\mathrm{TBF}}$.)*
3. **[proved]** *(Sharp odd-$j$ bipartite Moore converse and exact tightness at $t = 2, j = 3$)*
   Let $t \ge 2$, $r \ge 2$, $k = 1 + j(r - 1)$ with $j \ge 1$, and define
   $$B^*(r, t, j) := \begin{cases} 1 + tr\displaystyle\sum_{i=0}^{s-1}[r(t-1)]^i & (j = 2s\text{ even}), \\[10pt] (r+1)\displaystyle\sum_{i=0}^s [r(t-1)]^i & (j = 2s+1\text{ odd}). \end{cases}$$
   If $n < B^*(r, t, j)$, then an $(n, k, r, t)_q$ code attaining $d = D$ exists if and only if
   $r = t = 2$, $6 \mid n$, $k \le n/2$, and $3 \nmid j$; for $r = t = 2, 6 \mid n, k \le n/2$ in this
   range, $d_{\max}(n, k, 2, 2) = D - \mathbf{1}_{3 \mid j}$.
   Moreover, at $t = 2, j = 3$ ($k = 3r - 2$), the threshold $B^*(r, 2, 3) = (r+1)^2$ is **exact**
   for every $r \ge 2$:
   $$d_{\max}\bigl((r+1)^2,\, 3r - 2,\, r,\, 2\bigr) = r^2 - r + 2 = D.$$
4. **[proved]** *(Exponentially sharper finite-length achievability for $2 \le t \le r$)*
   Suppose $2 \le t \le r$ and $k \ge 2$, with $j = \lceil(k-1)/(r-1)\rceil$. Define
   $$U_{\min}(r, h) := \begin{cases} 1 + (r+1)\dfrac{r^s - 1}{r - 1} & (h = 2s\text{ even}), \\[8pt] 2\dfrac{r^{s+1} - 1}{r - 1} & (h = 2s+1\text{ odd}). \end{cases}$$
   Choose any integer $h \ge \max(2, j)$ with $(r + 1 - t) U_{\min}(r, h) \ge t(k - 1) + r + 1$.
   Set $b := \lceil nt/(r+1)\rceil(r+1) - nt \in \{0, 1, \dots, r\}$. If
   $$n t + b \ge 2(r+1)(t+b)\sum_{i=0}^{h-1}[r(t-1)]^i$$
   (in particular, for all $n$ with $nt \ge 2(r+1)(t+r)\sum_{i=0}^{h-1}[r(t-1)]^i$, or for all
   divisible lengths $(r+1) \mid nt$ with $n \ge 2(r+1)\sum_{i=0}^{h-1}[r(t-1)]^i$), then
   $d_{\max}(n, k, r, t) = D$.
5. **[proved]** *(Exact maximum dimension for $r = t = 2$ at all lengths)*
   For every $n \ge 1$, the largest dimension $k_{\max}(n, 2, 2)$ of any linear $(n, k, 2, 2)_q$ code
   (over any finite field $\mathbb{F}_q$) is
   $$k_{\max}(n, 2, 2) = \begin{cases} 0 & (n \le 2), \\ n/2 & (n \ge 6,\; 6 \mid n), \\ \lfloor (n-1)/2 \rfloor & (n \ge 3,\; 6 \nmid n). \end{cases}$$
   Furthermore, when $6 \mid n$ and $k = n/2$, every $(n, n/2, 2, 2)_q$ code is a direct sum of $n/6$
   copies of the $K_4$ graphic-check block, and $d_{\max}(6c, 3c, 2, 2) = 3 = D$ for all $c \ge 1$.

## Details

### Proof of Claim 1 (Audit of `2026-12-12-codex-new-r1-a.md`)

We checked every step of `2026-12-12-codex-new-r1-a.md`:
- *Common converse:* Every coordinate (including zero coordinates via $e_i \in C^\perp$) lies in a
  connected component of weight-$\le (r+1)$ dual checks. Disjoint repair ($t \ge 2$) ensures any
  local basis of a component has nonzero, pairwise nonproportional columns, so singletons $s \le m$
  and $2v - m \le (r+1)m \implies v \le \frac{r+2}{2}m \le rm$. Connectivity yields $j - 1$
  independent checks covering $\le r(j-1)+1$ coordinates (rank $\le (r-1)(j-1)+1 \le k-1$,
  including $j=1$ where $0$ checks give the Singleton bound), hence $d \le D$; and any $j$
  independent checks covering $\le k + j - 1$ coordinates give $d \le D - 1$. Valid.
- *Claim 1:* The switching argument forbids at most $2(r+1)\sum_{i=0}^{2h}(r+1)^i$ edges, ensuring
  $\operatorname{dist}(\{x, y\}, \{x', y'\}) \ge 2h + 1$, so switching $xy, x'y'$ to $xy', x'y$
  creates no cycle of length $\le g$ (even for $g = 2$, since $2 + 2(g-1) = 2g = 4 > 2$). In a
  minimal violator $U$ ($u > j$), every vertex of $N(U)$ has degree $\ge 2$ in $G[U \cup N(U)]$;
  since $2 \cdot (2\lfloor h/2 \rfloor) \le 2h < \operatorname{girth}(G)$, the nonbacktracking tree
  has distinct vertices and $u \ge 1 + (r+1)\frac{r^{\lfloor h/2 \rfloor}-1}{r-1} > r^{\lfloor h/2 \rfloor}$.
  Hall deficiency $\le j - 1$ after deleting any $k + j - 1$ columns and Schwartz–Zippel over large
  $\mathbb{F}_q$ complete the proof. Valid.
- *Claim 2:* Every component of rank $m \le j$ must have $v = rm$ (forcing $r = 2$ and $v = 2m$);
  every component of rank $> j$ has all checks of weight $r+1$, distinct supports, and girth $> 2j$
  (for $a \ge 3$, each cycle check has a private coordinate since a chord gives a cycle of length
  $\le 2\lfloor a/2 \rfloor + 2 < 2a$), forcing $v \ge B$. In a $(r=2, v=2m)$ component, every
  local check has weight $3$, the doubletons form a $2$-regular multigraph on basis rows, disjoint
  repairs exclude parallel pairs and force triangles ($v = 6, m = 3, t = 2$), and generic projection
  of $n/6$ copies of the $K_4$ edge matroid attains $D - \mathbf{1}_{3 \mid j}$. Valid.

### Proof of Claim 2 (Cyclic-Subgroup Determinant Code for $k = r + 1$, Arbitrary $t \ge 2$)

First note that at $k = r + 1$ ($r \ge 2, t \ge 2$), $j = \lceil r/(r-1) \rceil = 2$, so
$D = n - r - 1$. Meanwhile $t(r-1) + 1 < tr + 1 \le 2(t(r-1) + 1)$ (since $2t - 1 \le tr$), so
$\lceil \frac{t(k-1)+1}{t(r-1)+1} \rceil = 2$ and $d_{\mathrm{TBF}} = n - r - 1 = D$.

Given any $n \ge r + 1$, by Dirichlet's theorem choose a prime $q \equiv 1 \pmod n$, and let
$H = \{\omega^0, \omega^1, \dots, \omega^{n-1}\} \le \mathbb{F}_q^\times$ be the cyclic
multiplicative subgroup of order $n$. Define the $k \times n$ generator matrix $G$ whose columns
are $P(u) := \bigl(1 + (-1)^k u^k,\; u,\; u^2,\; \dots,\; u^{k-1}\bigr)^T \in \mathbb{F}_q^k$ for
$u \in H$.

1. **Dimension and minimum distance ($d = n - k = n - r - 1$):** Every nonzero row combination
   $a_0(1 + (-1)^k u^k) + \sum_{i=1}^{k-1} a_i u^i$ is a nonzero polynomial of degree $\le k$, so
   it has at most $k$ roots in $H$. Hence every nonzero codeword has weight $\ge n - k$ (and
   $\operatorname{rank}(G) = k$). By the Kruglik–Frolov upper bound $d \le D = n - k$, once we verify
   locality $r$ and availability $t$ we obtain $d = n - r - 1 = D$.
2. **Exact characterization of weight-$k$ dual checks:** Expanding the determinant along the first row
   gives, for any $k$ distinct elements $u_1, \dots, u_k \in H$,
   $$\det\bigl(P(u_1), \dots, P(u_k)\bigr) = \det\bigl(V(u_1, \dots, u_k)\bigr)\cdot \bigl(1 - u_1 u_2 \cdots u_k\bigr),$$
   where $V(u_1, \dots, u_k)$ is the Vandermonde matrix with entries $u_b^{a-1}$. Thus
   $P(u_1), \dots, P(u_k)$ are linearly dependent iff $u_1 \cdots u_k = 1$. Moreover, any $r = k - 1$
   distinct columns $P(u_1), \dots, P(u_r)$ are linearly independent: if they were dependent, then
   $\det(P(u_1), \dots, P(u_r), P(w)) = 0$ for all $w \in H \setminus \{u_1, \dots, u_r\}$,
   contradicting $n \ge r + 2$ (which provides $w$ with $w \ne (u_1 \cdots u_r)^{-1}$). Therefore,
   every $r$-subset $R \subset H \setminus \{u\}$ with $u \prod_{v \in R} v = 1$ is a valid repair
   set for coordinate $u$.
3. **Disjoint repair sets via $\mathbb{Z}/n\mathbb{Z}$:** Identifying $(H, \cdot) \cong (\mathbb{Z}/n\mathbb{Z}, +)$,
   fix any $u \in \mathbb{Z}/n\mathbb{Z}$.
   - *Case $r = 2$:* The involution $x \mapsto -u - x$ partitions $\mathbb{Z}/n\mathbb{Z}$ into
     at most $2$ fixed points (at most $1$ if $n$ is odd) and pairs $\{x, -u - x\}$. Removing $u$
     and its partner $-2u$ destroys at most $1$ pair, leaving at least $(n - 3)/2$ (for $n$ odd)
     or $\lfloor(n - 4)/2\rfloor$ (for $n$ even) pairwise disjoint repair pairs for $u$. Thus
     $n \ge 2t + 3$ (odd) or $n \ge 2t + 4$ (even) yields availability $\ge t$.
   - *General $r \ge 2$:* Greedily construct $R_1, \dots, R_t$ in $\mathbb{Z}/n\mathbb{Z} \setminus \{u\}$.
     Having picked $s \le t - 1$ disjoint $r$-sets, the remaining pool has size $n - 1 - sr$.
     Choose any $r - 2$ elements $x_1, \dots, x_{r-2}$ from the pool, leaving a subset $A'$ of size
     $n - 1 - sr - (r - 2) \ge n + 1 - tr$, and set $w := -u - \sum_{i=1}^{r-2} x_i \pmod n$.
     The involution $y \mapsto w - y$ partitions $\mathbb{Z}/n\mathbb{Z}$ into $\le 2$ fixed points
     and $\ge (n - 2)/2$ pairs. By pigeonhole, whenever $|A'| > \frac{n + 2}{2}$ (equivalently
     $n + 1 - tr > (n + 2)/2 \iff n \ge 2tr + 1$), $A'$ contains a complete pair $\{y, w - y\}$
     with $y \ne w - y$, yielding the next disjoint repair set $R_{s+1} = \{x_1, \dots, x_{r-2}, y, w-y\}$.

*(For $2 \le k \le r$ and $n \ge tk + 1$, every $k$ columns of an $[n, k, n-k+1]_q$ MDS code form a
basis, so partitioning $[n] \setminus \{i\}$ into $\lfloor(n-1)/k\rfloor \ge t$ disjoint $k$-subsets
gives locality $k \le r$, availability $\ge t$, and $d = n - k + 1 = D = d_{\mathrm{TBF}}$.)*

### Proof of Claim 3 (Odd-$j$ Bipartite Moore Bound and $K_{r+1, r+1}$ Tightness)

**Converse ($n < B^*(r, t, j)$):** Following the verified proof of Claim 2 in
`2026-12-12-codex-new-r1-a.md`, assuming $d = D$ at $k = 1 + j(r - 1)$, any component of check
rank $> j$ has all local checks of weight $r + 1$, distinct supports, coordinate degrees $\ge t$,
check degrees $r + 1$, and bipartite girth $\ge 2j + 2$.
- For $j = 2s$ even, rooting a BFS tree at a coordinate vertex to depth $2s$ gives
  $v \ge 1 + tr\sum_{i=0}^{s-1}[r(t-1)]^i = B^*(r, t, 2s)$.
- For $j = 2s + 1$ odd, root a BFS tree at a **check vertex** $c_0$ to depth $2s + 1 = j$. Any
  coincidence or cross-edge among vertices at depth $\le j$ would create a cycle of length
  $\le 2j < 2j + 2 = \operatorname{girth}$, impossible. Counting coordinate vertices (at odd depths
  $1, 3, \dots, 2s + 1$): depth $1$ has $r + 1$ coordinates; each coordinate branches to $\ge t - 1$
  checks and each check to $r$ coordinates, so depth $2i + 1$ has $\ge (r+1)[r(t-1)]^i$ coordinates
  for $i = 0, 1, \dots, s$. Summing yields $v \ge (r+1)\sum_{i=0}^s [r(t-1)]^i = B^*(r, t, 2s+1)$.

Thus $n < B^*(r, t, j)$ excludes all components of rank $> j$. Every remaining component has rank
$\le j$, hence $v = rm$, $r = 2$, and by the $K_4$-block classification $t = 2$, $6 \mid n$,
$k \le n/2$, and $3 \nmid j$; sufficiency and $d_{\max} = D - \mathbf{1}_{3 \mid j}$ follow from
generic projection of $n/6$ copies of $K_4$.

**Exact sharpness at $t = 2, j = 3$ ($n = (r+1)^2 = B^*(r, 2, 3)$):**
Here $k = 3r - 2$ and $D = (r+1)^2 - (3r-2) + 2 - 3 = r^2 - r + 2$.
- *Case $r = 2$ ($n = 9, k = 4, D = 4$):* Take the binary (or signed, over any field) vertex-edge
  incidence matrix $H$ of $K_{3, 3}$ ($6$ vertices, $9$ edges). Since $K_{3,3}$ is connected and
  bipartite, $\operatorname{rank}(H) = 5$, so $k = 9 - 5 = 4$. The dual checks are the $6$ vertex
  stars of weight $3$ (simple graph $\implies$ disjoint repairs, $r = t = 2$), and $\ker(H)$ is
  the cycle space of $K_{3, 3}$, whose minimum weight is $\operatorname{girth}(K_{3, 3}) = 4 = D$.
- *Case $r \ge 3$:* Let $H$ be the $(n - k) \times n$ matrix over $\mathbb{F}_q$ ($q$ large) whose
  first $m = 2(r+1)$ rows have the vertex-edge incidence pattern of $K_{r+1, r+1}$ with distinct
  indeterminates on incident entries, and whose remaining $n - k - m = r^2 - 3r + 1 \ge 1$ rows
  are dense indeterminates. Because $K_{r+1, r+1}$ is simple, each edge has two disjoint weight-$r$
  repair sets (its two endpoints). For any subset $U$ of $u = a + b$ vertices ($0 \le a, b \le r+1$)
  of $K_{r+1, r+1}$, the number of incident edges is $|N(U)| = (a+b)(r+1) - ab$.
  - For $u \in \{1, 2\}$, $|N(U)| \ge 2(r+1) - 1 > u$ (and $r+1 > 1$).
  - For $u \ge 3$, we need $|N(U)| \ge u + k = u + 3r - 2 \iff f(a, b) := (a+b)r - ab \ge 3r - 2$.
    Since $f$ is bilinear (affine in $a$ and in $b$ separately), its minimum on
    $\{(a, b) \in [0, r+1]^2 : a + b \ge 3\}$ is attained on the boundary:
    - on $a + b = 3$: $ab \le 2 \implies f(a,b) \ge 3r - 2$ (attained at $(2, 1)$);
    - on $a = r+1$ (or $b = r+1$): $f(r+1, b) = r^2 + r - b \ge r^2 - 1 \ge 3r - 2$ for all $r \ge 3$;
    - on $a = 0, b \ge 3$ (or $b = 0, a \ge 3$): $f(0, b) = br \ge 3r > 3r - 2$.
  Thus $|N(U)| \ge u + k$ for all $u \ge 3$. By the same Hall-deficiency ($\le j - 1 = 2$) and
  Schwartz–Zippel argument as in Claim 1, over sufficiently large $\mathbb{F}_q$, $H$ has full row
  rank $n - k$ and every $D - 1 = r^2 - r + 1$ columns are linearly independent, giving $d = D$.

### Proof of Claim 4 (Exponentially Tighter Biregular Switching + Odd/Even Violator Tree)

Let $m = \lceil nt/(r+1) \rceil$ and $b = m(r+1) - nt \in \{0, \dots, r\}$. Construct a bipartite
multigraph $G = (L, R, E)$ with $|L| = m$ check vertices of degree $r+1$ and $|R| = n$ coordinate
vertices ($n - b$ of degree $t$ and $b$ of degree $t+1$). Put $q := r(t - 1) \ge 2$.

1. **Check $n \ge b$ and $m \le n - k$:** Since $h \ge 2$ and $t \le r$,
   $nt + b \ge 2(r+1)(t+b)\sum_{i=0}^{h-1} q^i$ implies $n > r \ge b$. Moreover,
   $U_{\min}(r, h) \le 2\sum_{i=0}^{h-1} q^i$ for all $h \ge 2$ (at $h = 2$: $r + 2 < 2(1 + r(t-1))$;
   at $h = 3$: $2(r+1) \le 2(1 + q + q^2)$; at $h \ge 4$: $\lfloor h/2 \rfloor \le h - 2$). Also
   $t(n - b) + (t+1)b = nt + b \ge 2(r+1)(t+b)\sum_{i=0}^{h-1} q^i$, so
   $n \ge 2(r+1)\sum_{i=0}^{h-1} q^i \ge (r+1) U_{\min}(r, h)$. Multiplying by $(r + 1 - t)$ gives
   $(r+1-t)n \ge (r+1)(t(k-1) + r + 1) \ge (r+1)(2k - 2 + r + 1) > (r+1)k + r$, hence $m \le n - k$.
2. **Biregular switching to girth $> 2h$:** Suppose the shortest cycle in $G$ has even length
   $g \le 2h$, containing an edge $xy$ ($x \in L, y \in R$). We seek an edge $x'y'$ ($x' \in L, y' \in R$)
   with $y' \notin B_{2h-1}(x)$ and $x' \notin B_{2h-1}(y)$. Since distances between opposite parts
   are odd, this guarantees $\operatorname{dist}_G(x, y') \ge 2h + 1$ and
   $\operatorname{dist}_G(y, x') \ge 2h + 1$, whence also $\operatorname{dist}_G(x, x') \ge 2h$ and
   $\operatorname{dist}_G(y, y') \ge 2h$. Switching $xy, x'y'$ to $xy', x'y$ destroys the $g$-cycle
   through $xy$ and creates no cycle of length $\le g$ (one switched edge requires length $\ge 2h+2$;
   both switched edges with cross paths require $\ge 4h + 2$; both switched edges with old-endpoint
   paths require $\ge 2 + 2(g-1) = 2g > g$; and $xy', x'y \notin E(G)$ so no new $2$-cycle arises).

   To count forbidden edges $x'y'$:
   - *Touching $R \cap B_{2h-1}(x)$:* Let $R_i = \{v \in R : \operatorname{dist}(x, v) = 2i+1\}$
     ($0 \le i \le h - 1$) and $b_i$ be the number of degree-$(t+1)$ vertices in $R_i$ ($\sum b_i \le b$).
     Then $|R_0| \le r+1$ and $|R_{i+1}| \le r\bigl((t-1)|R_i| + b_i\bigr)$, so by induction
     $|R_i| \le (r+1)q^i + r\sum_{\ell=0}^{i-1} b_\ell q^{i-1-\ell}$. The number of incident edges is
     $$\sum_{i=0}^{h-1}(t|R_i| + b_i) \le t(r+1)\sum_{i=0}^{h-1} q^i + \sum_{\ell=0}^{h-1} b_\ell\left(1 + tr\sum_{j=0}^{h-2-\ell} q^j\right).$$
     Since $t \le (r+1)(t-1)$ for all $r, t \ge 2$, we have $1 + tr\sum_{j=0}^{h-2} q^j \le (r+1)\sum_{i=0}^{h-1} q^i$,
     bounding the total by $(r+1)(t+b)\sum_{i=0}^{h-1} q^i$.
   - *Touching $L \cap B_{2h-1}(y)$:* Let $L_i = \{u \in L : \operatorname{dist}(y, u) = 2i+1\}$
     and $R'_i = \{v \in R : \operatorname{dist}(y, v) = 2i\}$ ($0 \le i \le h - 1$), with $b'_i$
     degree-$(t+1)$ vertices in $R'_i$ ($\sum b'_i \le b$). Then $|L_0| \le t + b'_0$ and
     $|L_{i+1}| \le q|L_i| + b'_{i+1}$, so $|L_i| \le tq^i + \sum_{\ell=0}^i b'_\ell q^{i-\ell}$
     and $\sum_{i=0}^{h-1}|L_i| \le (t+b)\sum_{i=0}^{h-1} q^i$. Multiplying by check degree $r+1$
     gives at most $(r+1)(t+b)\sum_{i=0}^{h-1} q^i$ edges.
   - Since $xy$ is counted in both sets, at most $2(r+1)(t+b)\sum_{i=0}^{h-1} q^i - 1 < nt + b = |E|$
     edges are forbidden, so a valid switch always exists.
3. **Improved violator-tree expansion ($|N(U)| \ge u + k$ for $u \ge j$):** For $0 < u \le j$, girth
   $> 2h \ge 2j$ implies $G[U \cup N(U)]$ is a forest, so $|N(U)| \ge ru + 1$ (which is $\ge u + k$
   at $u = j$). Let $U$ be a smallest violator ($u > j$, $|N(U)| \le u + k - 1$); every coordinate
   in $N(U)$ has degree $\ge 2$ in $H := G[U \cup N(U)]$.
   - If $h = 2s$ is even, the nonbacktracking BFS tree in $H$ from a check $c_0 \in U$ to depth $2s$
     has distinct vertices (cycle $\le 4s = 2h < \operatorname{girth}$) and contains at least
     $1 + (r+1)\sum_{i=0}^{s-1} r^i = U_{\min}(r, 2s)$ checks in $U$.
   - If $h = 2s + 1$ is odd, the nonbacktracking BFS tree in $H$ from a coordinate $v_0 \in N(U)$
     to depth $2s + 1$ has distinct vertices (cycle $\le 4s + 2 = 2h < \operatorname{girth}$):
     depth $1$ has $\ge 2$ checks, and each check branches to $r$ coordinates while each coordinate
     branches to $\ge 1$ check, giving $\ge 2\sum_{i=0}^s r^i = U_{\min}(r, 2s+1)$ checks in $U$.
   Hence $(r+1-t)U_{\min}(r, h) \le (r+1-t)u = (r+1)u - tu \le t|N(U)| + b - tu \le t(k-1) + b \le t(k-1) + r$,
   contradicting the choice of $h$. The Hall-deficiency and Schwartz–Zippel completion then yields
   $d_{\max}(n, k, r, t) = D$.

### Proof of Claim 5 (Exact $k_{\max}(n, 2, 2)$ for All $n \ge 1$)

**Converse:** For $n \le 2$, no nonzero coordinate can have two disjoint nonempty repair sets, so
$k = 0$. For $n \ge 3$, consider the connected components of weight-$\le 3$ dual checks of any
$(n, k, 2, 2)_q$ code. By the common converse, every component $(v, m)$ satisfies $v \le 2m$.
Moreover, the basis-multigraph proof in Claim 2 of `2026-12-12-codex-new-r1-a.md` uses *only*
$r = 2$, $t = 2$, and $v = 2m$ (neither $d = D$ nor $n < B$): equality $v = 2m$ forces every local
check to have weight $3$, one singleton per basis row, doubletons forming a $2$-regular multigraph,
and disjoint repairs ruling out parallel pairs and forcing every row into a triangle, hence
$(v, m) = (6, 3)$ (a $K_4$ check block). Every other component (including zero-coordinate components
with $v = 1, m = 1$) satisfies $v \le 2m - 1$.

Let $p$ be the number of components with $v \le 2m - 1$, and $M = \sum m \le n - k$ be the total
local check rank. Then $n \le 2M - p$, so $M \ge (n + p)/2$.
- If $6 \mid n$: $M \ge n/2 \implies k \le n/2$. Equality $k = n/2$ forces $M = n/2$ and $p = 0$,
  so every component is a $(6, 3)$ $K_4$-block; the code is a direct sum of $n/6$ copies of a
  $[6, 3]$ $K_4$-cut code (minimum distance $3$, since any vertex star of $K_4$ yields a weight-$3$
  codeword), giving $d_{\max}(6c, 3c, 2, 2) = 3 = D$.
- If $6 \nmid n$: necessarily $p \ge 1$, so $2M \ge n + 1 \implies M \ge \lceil(n+1)/2\rceil$, hence
  $k \le n - \lceil(n+1)/2\rceil = \lfloor(n-1)/2\rfloor$.

**Achievability:** For $n = 3, 4$, the repetition codes $[3, 1, 3], [4, 1, 4]$ attain $k = 1$.
For $n = 5$, any $[5, 2, 4]_q$ MDS code ($q \ge 4$) has $r = t = 2$ and $k = 2$. For $n \in \{6, 7, 8, 9, 10\}$,
the signed vertex-edge incidence matrices of the simple graphs $K_4$ ($6$ edges, $k=3$), $1$-subdivided
$K_4$ ($7$ edges, $k=3$), $2$-subdivided $K_4$ ($8$ edges, $k=3$), $K_{3,3}$ ($9$ edges, $k=4$), and
$1$-subdivided $K_{3,3}$ ($10$ edges, $k=4$) all have maximum degree $3$ (hence disjoint repairs of
size $\le 2$ from the two endpoints of each edge) and attain $k_{\max}(n, 2, 2)$. For every $n \ge 11$,
write $n = 6c + r_0$ with $r_0 \in \{5, 6, 7, 8, 9, 10\}$ and take the direct sum of $c$ copies of
$K_4$ with the $r_0$-coordinate block, achieving $k = 3c + k_{\max}(r_0, 2, 2) = k_{\max}(n, 2, 2)$.

## Verification

- **Prior attempt `2026-12-12-codex-new-r1-a.md`:** Independently audited every step of the common
  converse, Claim 1, and Claim 2. Verdict: **VERIFIED**.
- **Finite-field & combinatorial verification script `attempts/lrc-availability-distance/code/verify_lrc_bounds.py`:**
  Executed with exit code 0, checking:
  1. Cyclic-subgroup determinant LRCs for $(r, t, n) \in \{(2,3,9), (2,3,10), (2,4,11), (2,5,13), (3,4,25), (3,5,31), (4,5,41)\}$
     over explicit prime fields $\mathbb{F}_q$ ($q = 19, 11, 23, 53, 101, 311, 83$): confirmed full
     dimension $k = r+1$, exact minimum distance $d = n - r - 1 = D = d_{\mathrm{TBF}}$ (exhaustively
     over all $\binom{n}{k+1}$ column subsets for $n \le 13$), and explicit $t$ pairwise disjoint
     repair sets of size $r$ for every coordinate.
  2. Sharpness of $B^*(r, 2, 3) = (r+1)^2$: exhaustively checked all $\binom{9}{3} = 84$ triples in
     $K_{3,3}$ over $\mathbb{F}_2$ ($d = 4 = D$) and all $\binom{16}{7} = 11{,}440$ 7-subsets in
     $K_{4,4} + 1$ dense row over $\mathbb{F}_{1009}$ ($d = 8 = D$).
  3. All $r = t = 2$ building-block graphs and direct-sum coverage of $k_{\max}(n, 2, 2)$ for $3 \le n \le 30$.
  4. All $252$ parameter tuples $(r, t, k)$ with $2 \le t \le r \le 9$ in Claim 4: verified $n \ge b$,
     $m \le n - k$, and strict improvement over `2026-12-12-codex-new-r1-a.md` (e.g., at
     $(r, t, k) = (2, 2, 4)$: $n_{\text{ours}} = 180$ (divisible: $90$) vs $193{,}710{,}244$, a
     $1.08\times 10^6$-fold reduction; at $(5, 2, 9)$: $252$ (divisible: $72$) vs $12{,}093{,}235$,
     a $4.8\times 10^4$-fold reduction).
- **Publication assessment:** Strong candidate for an *IEEE Trans. Inf. Theory* Correspondence/Note
  (pending primary-source access to the 2019 Kruglik–Frolov IEEE T-IT journal version and Cai–Miao–Schwartz–Tang
  rate-optimality papers to confirm exact priority on the $r = t = 2$ rate characterization; the
  cyclic-subgroup determinant construction for $k = r+1$, $t > r$, the exact odd-$j$ Moore bound
  with $K_{r+1, r+1}$ sharpness, and the exponential sharpening of the biregular switching threshold
  form a cohesive finite-length contribution).
- **Novelty check:** Searched web/arXiv for `"locally recoverable codes" availability "k = r + 1"`,
  `"n - r - 1"`, and `"r = 2" "t = 2" "K_4"`. Rate-optimal $K_4$ constructions for $r = t = 2$
  are known in the binary/polyhedral LRC literature (e.g., Tamo–Barg–Frolov / graphic LRC works);
  we found no prior appearance of the exact $k = r + 1$, arbitrary-$t$ cyclic-subgroup determinant
  code achieving $d_{\mathrm{TBF}}$ for $t > r$, nor of the sharp odd-$j$ Moore threshold
  $B^*(r, 2, 3) = (r+1)^2$ with $K_{r+1, r+1}$ tightness, though priority against paywalled IEEE
  articles remains unverified.

## Dead ends

- **Extending the cyclic-subgroup determinant curve to $k > r + 1$ with $t > r$:** On a rational
  curve $P(u) \in \mathbb{F}_q^k$, any $k - 1$ points are generically independent, so minimal
  linear dependencies have size $k = r + 1$; achieving smaller locality $r < k - 1$ with $t > r$
  requires embedding multiple low-degree sub-curves (or higher-dimensional varieties/designs) while
  preserving global hyperplane intersection bounds, which remains open.
- **Closing the remaining gap between $B^*(r, t, j)$ and $2(r+1)(t+b)\sum_{i=0}^{h-1}[r(t-1)]^i$:**
  Even after cutting the switching exponent roughly in half, for growing $k$ the switching threshold
  scales as $[r(t-1)]^h$ (with $h \ge j$) while the Moore converse scales as $[r(t-1)]^{j/2}$,
  leaving a quadratic gap in $n$ for general $(r, t, k)$ with $j \ge 4$.
- **Fixed small fields ($q = 2$):** Claims 2, 3 ($r \ge 3$), and 4 all use large finite fields
  (Dirichlet primes $q \equiv 1 \pmod n$ or Schwartz–Zippel). Only the $K_{3,3}$ sharpness example
  ($r = t = 2, j = 3$) and the graph-block constructions in Claim 5 (except $n \equiv 5 \pmod 6$,
  which uses $q \ge 4$) work over $\mathbb{F}_2$.

## References

- Prior attempt audited and extended: `attempts/lrc-availability-distance/2026-12-12-codex-new-r1-a.md`.
- Verification script: `attempts/lrc-availability-distance/code/verify_lrc_bounds.py`.
- I. Tamo, A. Barg, and A. Frolov, "Bounds on the parameters of locally recoverable codes," *IEEE Trans. Inf. Theory*, 2016 (arXiv:1506.07196).
- S. Kruglik and A. Frolov, "Bounds on parameters of locally recoverable codes with availability," arXiv:1702.01314 (and 2019 journal version, inaccessible beyond abstract).
- P. Gopalan, C. Huang, H. Simitci, and S. Yekhanin, "On the locality of codeword symbols," *IEEE Trans. Inf. Theory*, 2012.
- A. Wang, Z. Zhang, and M. Liu, "Achieving arbitrary locality and availability in binary codes," *IEEE ISIT*, 2015.

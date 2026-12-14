---
problem: shannon-capacity-c9
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

This note reports an independent line-by-line mathematical and computational audit of
`2026-12-13-codex-scheduled.md` (Attempt 2) and `2026-12-12-codex-new-r1-g.md` (Attempt 1),
together with three concrete sharpenings proved by exact algebraic arguments and independent
integer verification (`attempts/shannon-capacity-c9/code/verify_c9_audit.py`). All stated
theorems and counts in both prior attempts are mathematically sound and reproduce exactly,
though Attempt 2 leaves substantial slack in its product local optimality argument and omits
a sharpness upper bound. Pushing past that slack, we (i) classify and count all $78$-word
independent sets in $C_9^{\boxtimes 3}$ ($11{,}747{,}592$ total; $1{,}527{,}984$
inclusion-maximal), (ii) sharpen the local optimality radius of $Q = B_1 \times \cdots \times B_k$
in $C_9^{\boxtimes 3k}$ from $|Q \setminus S| \le 17$ to the exact $3$-block barrier
$|Q \setminus S| \le 26$ with local $(81^k - 1)$-rigidity ($S \not\subseteq Q \implies |S| \le 81^k - 2$)
and prove a universal sharpness ceiling $|Q \setminus S| = 54$ achieving $|S| = 81^k$ for
every $k \ge 1$, and (iii) prove a purely algebraic octant-clique deficit inequality for
unrestricted independent sets in $C_{2^d + 1}^{\boxtimes dk}$ for all $d \ge 2$ and $k \ge 1$.
Under the *IEEE T-IT* rubric, Attempt 2 standalone is **Hold / Do Not Paper**, and even the
combined package is **Hold / Do Not Paper** at present.

## Approach

We first audited every proof step, symmetry reduction, bitmask invariant, and boundary case in
Attempt 1, Attempt 2, and `attempts/shannon-capacity-c9/code/verify_cube_stability.py`, and
wrote a standalone verifier `attempts/shannon-capacity-c9/code/verify_c9_audit.py` using
independent checks (including explicit orbit verification of the 72 maximum planes, exhaustive
slope-intersection checking, and a 3-orbit reduction of the two-block neighborhood search).

The audit identified four sources of unexploited structure in Attempt 2:
1. For two-block outsiders $w, w'$ with distinct overlapping outside-block pairs
   ($|I(w) \cap I(w')| = 1$), Attempt 2 bounded $|N_Q(w) \cap N_Q(w')| \le 3$, whereas
   nonconfusability in the shared block actually forces $|N_Q(w) \cap N_Q(w')| \le 2$.
2. Attempt 2 stopped at deletion budget $|Q \setminus S| \le 17$ because $9 + 9 = 18$ allows
   disjoint two-block neighborhoods, rather than decomposing $X_2$ into connected overlap
   components and decoupling one-block outsiders via line discharging.
3. Every $U \subseteq P$ of size $|U| \le 8$ has a clique cover of $A(U) = \{x \notin P : N_P(x) \subseteq U\}$
   of size at most $a_1(|U|)$ admitting pairwise distinct anchors in $U$, which replaces brute-force
   two-block enumeration in $C_9^{\boxtimes 6}$ with a fast exact projection bound valid up to
   the $3$-block threshold $3^3 - 1 = 26$.
4. The $2^d$ octant cliques around each plane point in $C_{2^d + 1}^{\boxtimes d}$ cover every
   nonzero syndrome with exact uniform multiplicity $2^d - 1$, yielding a clean unrestricted
   deficit inequality across all dimensions $d \ge 2$ and all powers $k \ge 1$.

## Audit of Prior Attempts

### Line-by-line audit of `2026-12-13-codex-scheduled.md` (Attempt 2)

- **Basic plane geometry and intersection bound (lines 45–63):** Verified. The 72 planes
  $B_{a,b,t} = \{(x,y,z) \in \mathbb{Z}_9^3 : x + ay + bz \equiv t \pmod 9\}$ with
  $\{\{\pm a\}, \{\pm b\}\} = \{\{\pm 2\}, \{\pm 4\}\}$ are independent of size $81$, form a
  single orbit under $D_9 \wr S_3$, meet every two-layer slice in $18$ points, and intersect
  pairwise in $\{0, 9, 27\}$ points.
- **Claim 1 and `verify_cube()` (lines 65–100; script lines 25–128):** Verified.
  - Band-index dihedral action: under $x \mapsto -x + c \pmod 9$, the band $\{j, j+1\}$ maps to
    $\{-j + c - 1, -j + c\}$, so starting indices transform by $j \mapsto -j + (c - 1) \pmod 9$.
    Since $c - 1$ ranges over $\mathbb{Z}_9$, the induced action on starting indices is indeed
    the standard dihedral action $j \mapsto sj + k \pmod 9$, validating the reduction to the $7$
    canonical triples.
  - Full projections: $r_i + r_{i+1} \le 4$ summed over $\mathbb{Z}_9$ gives $r_i = 2$ for all
    $i$ by odd cyclicity, so `maximal_projections()` enumerates all $36$ size-$18$ independent
    sets in $C_9^{\boxtimes 2}$.
  - Propagation and branching invariants in `impose_full_slices()` and `check_outsiders()`:
    `available != group` with `available != 0` guarantees popcount $1$ (valid lookup in `closed`),
    and `allowed & chosen == 0` is preserved at every branch because `closed[point]` contains
    `point`. Surviving leaves at target $79$ are exactly $(77, 2)$ ($7{,}414$), $(78, 1)$
    ($28{,}470$), and $(81, 0)$ ($6{,}048$), confirming that every $80$-word set lies in a unique
    plane ($5{,}832$ total) and every $79$-word set has a unique plane with at least $77$ points
    ($285{,}768$ total; $52{,}488$ inclusion-maximal).
- **Claim 2 and `verify_neighborhoods()` (lines 102–170; script lines 130–187):** Verified, with
  three non-fatal tightness/clarity catches:
  1. *Non-tight pairwise intersection bound:* Lines 131–136 bound $|N_Q(w) \cap N_Q(w')| \le 3$
     when $I(w) \ne I(w')$ and $|N_Q(w)| = 9$. In fact, any common neighbor $u \in N_Q(w) \cap N_Q(w')$
     forces $w, w'$ to be confusable in every block outside $I(w) \cap I(w') = \{i\}$, hence
     *nonconfusable* in block $i$, so $|N_Q(w) \cap N_Q(w')| = |N_P(w_i) \cap N_P(w'_i)| \le 2$
     (not $3$). Attempt 2's proof remains valid because $\le 3$ is weaker, but misses this gain.
  2. *Unexploited symmetry in `verify_neighborhoods()` (lines 169–171):* The linear maps
     $\varphi(x, y, z) = (-z, x, y)$ and $\nu(x, y, z) = (-x, -y, -z)$ preserve $C_9^{\boxtimes 3}$
     and $P = B_{2,4,0}$ and act on syndromes by multiplication by $2$ and $-1 \pmod 9$,
     reducing the $64$ anchor pairs $(r, s) \in \{1,\dots,8\}^2$ to just $3$ orbits:
     $(1, 1), (1, 3), (3, 3)$. Re-running the budget-$17$ search on these $3$ orbits confirms
     maximum cardinality $4$. (Note also that line 175's `if not overlap_x: continue` is valid
     strictly because `DELETE_LIMIT = 17 < 18` and must not be reused unchanged at budgets $\ge 18$.)
  3. *Missing sharpness ceiling and local rigidity:* Attempt 2 does not observe that a single-line
     plane switch yields $|S| = 81^k$ at $|Q \setminus S| = 54$ for every $k \ge 1$, nor that
     $S \not\subseteq Q$ already forces $|S| \le 81^k - 2$.

### Line-by-line audit of `2026-12-12-codex-new-r1-g.md` (Attempt 1)

- **Claim 1 (margin $> 6$ for $|S| \ge 78$ and $77$-word sharpness):** Verified. The shortcut
  `(U | X).bit_count() <= 4` in `check()` is sound: if $k = |S \setminus B| \le 4$, then
  $|B \setminus S| \le 81 - (78 - k) = 3 + k$, so every slice $D$ has margin
  $|S \cap D \cap B| - |(S \cap D) \setminus B| \ge (18 - (3 + k)) - k = 15 - 2k \ge 7 > 6$.
  Our independent verifier also checks every $78$-word leaf *without* the $k \le 4$ shortcut and
  confirms margin $\ge 7$ on all $27$ slices, while confirming the $77$-word witness has exact
  best minimum margin $6$ (achieved on axis $1$, start $6$).
- **Claim 2 ($\alpha(C_9^{\boxtimes 4}) \le 346$ and $\alpha(C_9^{\boxtimes 5}) \le 1557$):**
  Verified. Exhaustive enumeration over all distinct unit slopes $m_1 \ne m_2 \pmod 9$ and unit
  intercept gaps confirms $\max |L \cap L'| = 4$ when $m_1 - m_2 \in \mathbb{Z}_9^\times$ and
  $\max |L \cap L'| = 6$ when $m_1 - m_2 \in \{3, 6\}$, matching the proof in lines 79–82.
  Thus at most two directions can contain a slice of size $\ge 78$, giving
  $\alpha(C_9^{\boxtimes 4}) \le \lfloor 9 \cdot 77 / 2 \rfloor = 346$ and
  $\alpha(C_9^{\boxtimes 5}) \le \lfloor 9 \cdot 346 / 2 \rfloor = 1557$.
- **Dead-end Fourier obstruction (lines 186–194):** Verified. Setting $c = \cos(\pi/9)$ and
  $g(j) = (c + \cos(8\pi j/9))/(1 + c)$, we have $g(0) = 1$, $g(\pm 1) = (c + \cos(8\pi/9))/(1 + c) = 0$
  (since $\cos(8\pi/9) = -\cos(\pi/9) = -c$), and $\hat{g}(k) \ge 0$ for all $k \in \mathbb{Z}_9$
  with $\hat{g}(0) = c/(1 + c)$. Hence any positive-definite kernel $f$ supported on
  $\{-1, 0, 1\}^m$ with $f(0) = 1$ satisfies $1 = \sum f g^{\otimes m} \ge (\sum f)(c/(1 + c))^m$,
  giving $9^m / \sum f \ge (9c/(1+c))^m = \vartheta(C_9)^m$.

## Claims

1. **[proved]** *(Audit verification of Attempts 1 and 2).* All claims in
   `2026-12-12-codex-new-r1-g.md` ($\alpha(C_9^{\boxtimes 4}) \le 346$,
   $\alpha(C_9^{\boxtimes 5}) \le 1557$, $78$-word margin $> 6$, $77$-word sharpness) and
   `2026-12-13-codex-scheduled.md` ($5{,}832$ sets of size $80$, $285{,}768$ of size $79$,
   $52{,}488$ inclusion-maximal of size $79$, and local optimality for $|Q \setminus S| \le 17$)
   are mathematically valid and independently reproduced by exact arithmetic.
2. **[proved]** *(Complete classification and exact count of $78$-word independent sets in
   $C_9^{\boxtimes 3}$).* Every $78$-word independent set $S \subseteq C_9^{\boxtimes 3}$ has a
   unique maximum plane $B$ satisfying $|S \cap B| \ge 72$ (i.e., $|S \setminus B| \le 6$).
   Whenever $X = S \setminus B$ is nonempty, $X$ is connected under $N_B$-neighborhood overlap.
   Relative to a fixed plane $P = B_{2,4,0}$, the outsider degrees are $|N_P(x)| = 4$ iff
   $\sigma(x) \equiv \pm 3 \pmod 9$ ($162$ vertices) and $|N_P(x)| = 3$ otherwise ($486$ vertices),
   and there are exactly $11{,}747{,}592$ independent sets of size $78$ in $C_9^{\boxtimes 3}$,
   of which exactly $1{,}527{,}984$ are inclusion-maximal. Consequently, the single-block
   trade-off function $a_1(d) = \max\{|X| : X \subseteq C_9^{\boxtimes 3} \setminus P \text{ indep.},\, |N_P(X)| \le d\}$
   satisfies $a_1(0)=a_1(1)=a_1(2)=0$, $a_1(3)=1$, $a_1(4)=2$, $a_1(5)=2$, $a_1(6)=3$,
   $a_1(7)=4$, $a_1(8)=5$, $a_1(9)=6$, $a_1(d) \le d - 4$ for $10 \le d \le 47$, $a_1(d) \le d - 3$
   for $5 \le d \le 51$, and $a_1(d) \le d - 2$ for $3 \le d \le 53$.
3. **[proved]** *(Local optimality and $(81^k - 1)$-rigidity up to the $3$-block barrier $26$,
   plus universal sharpness ceiling $54$).* Let $k \ge 1$ and let $Q = B_1 \times \cdots \times B_k$
   be any product of maximum planes in $C_9^{\boxtimes 3k}$. If $S \subseteq C_9^{\boxtimes 3k}$
   is an independent set with $|Q \setminus S| \le 26$, then:
   - if $S \ne Q$, then $|S| < 81^k$;
   - moreover, if $S \not\subseteq Q$, then $|S| \le 81^k - 2$ (equivalently, every independent
     set of size at least $81^k - 1$ with $|Q \setminus S| \le 26$ satisfies $S \subseteq Q$).
   Conversely, for every $k \ge 1$, there exists an independent set $S \ne Q$ in
   $C_9^{\boxtimes 3k}$ with $|S| = 81^k$ and $|Q \setminus S| = 54$. Thus the true local
   optimality radius lies in $[26, 53]$ for every $k \ge 1$ and equals $53$ for $k = 1$.
4. **[proved]** *(Universal octant-clique deficit inequality for $C_{2^d + 1}^{\boxtimes dk}$).*
   For every integer $d \ge 2$, let $n = 2^d + 1$ and let $Q = B_1 \times \cdots \times B_k \subseteq C_n^{\boxtimes dk}$
   be any product of maximum planes (each equivalent to $\{x \in \mathbb{Z}_n^d : \sum_{i=0}^{d-1} 2^i x_i \equiv 0 \pmod n\}$,
   of size $n^{d-1}$). For every unrestricted independent set $S \subseteq C_n^{\boxtimes dk}$,
   writing $X = S \setminus Q$, $D = Q \setminus S$, and $I(w) = \{r \in [k] : w_r \notin B_r\}$,
   $$\sum_{w \in X} \left(\frac{2^d - 1}{2^d}\right)^{|I(w)|} \le |D|.$$
   Furthermore, for any independent set $X_2 \subseteq (C_n^{\boxtimes d} \setminus P)^2$ with
   $D_2 = \bigcup_{(x, y) \in X_2} (N_P(x) \times N_P(y))$ and row sizes $d_u = |\{v \in P : (u,v) \in D_2\}|$,
   $$|X_2| \le \frac{2^d}{2^d - 1} \sum_{u \in P} a_1^{(d)}(d_u),$$
   where $a_1^{(d)}(m)$ is the maximum size of an independent set in $C_n^{\boxtimes d} \setminus P$
   with at most $m$ neighbors in $P$.

## Details

### Claim 1
Verified by direct inspection above and by executing both the original verifier
`attempts/shannon-capacity-c9/code/verify_cube_stability.py` and the independent script
`attempts/shannon-capacity-c9/code/verify_c9_audit.py`.

### Claim 2
**Algebraic degree characterization for $P = B_{2,4,0}$.**
Let $\sigma(x, y, z) = x + 2y + 4z \pmod 9$. For any $v \notin P$, a plane point $u \in P$ is
confusable with $v$ iff $d = v - u \in \{-1, 0, 1\}^3$ satisfies $\sigma(d) \equiv \sigma(v) \pmod 9$.
As $d$ ranges over $\{-1, 0, 1\}^3$, the integer values $m = d_0 + 2d_1 + 4d_2 \in [-7, 7]$ have
generating function
$$q^{-7}(1 + q + q^2)(1 + q^2 + q^4)(1 + q^4 + q^8) = \sum_{m=-7}^{7} c(m) q^m,$$
with coefficients $(c(-7), \dots, c(7)) = (1, 1, 2, 1, 3, 2, 3, 1, 3, 2, 3, 1, 2, 1, 1)$.
Folding modulo $9$ gives $|N_P(v)| = \sum_{m \equiv \sigma(v) \pmod 9} c(m)$:
- $\sigma(v) \equiv 0$: $c(0) = 1$ (confirming $P$ is independent);
- $\sigma(v) \equiv 1, 8$: $c(\pm 1) = 3$;
- $\sigma(v) \equiv 2, 7$: $c(\pm 2) + c(\mp 7) = 2 + 1 = 3$;
- $\sigma(v) \equiv 4, 5$: $c(\pm 4) + c(\mp 5) = 1 + 2 = 3$;
- $\sigma(v) \equiv 3, 6$: $c(\pm 3) + c(\mp 6) = 3 + 1 = 4$.
Since each nonzero syndrome coset has $81$ vertices, there are $6 \cdot 81 = 486$ outsiders of
degree $3$ and $2 \cdot 81 = 162$ of degree $4$. Moreover, the maps
$\varphi(x,y,z) = (-z, x, y)$ and $\nu(x,y,z) = (-x, -y, -z)$ belong to
$\operatorname{Aut}(C_9^{\boxtimes 3}, P)$ and multiply $\sigma$ by $2$ and $-1 \pmod 9$,
respectively, so $\operatorname{Aut}(C_9^{\boxtimes 3}, P)$ acts transitively on the $486$
degree-$3$ outsiders and transitively on the $162$ degree-$4$ outsiders.

**Exact $78$-word classification and counts.**
Any $78$-word independent set $S \subseteq C_9^{\boxtimes 3}$ has total band deficit
$\sum_{j=0}^8 (18 - |S \cap D_{i,j}|) = 162 - 156 = 6$ in each direction $i$, hence at least
three full bands per direction. Running the exact full-slice search at target $78$ without
shortcuts (`audit_attempt1_and_78_leaves`) yields $6{,}048$ surviving full-slice assignments
and leaves $(|A|, |X|)$ exclusively in
$$\{(72, 6), (73, 5), (74, 4), (75, 3), (76, 2), (77, 1), (77, 2), (78, 1), (81, 0)\}.$$
Thus every $78$-word set has a plane $B$ with $|S \cap B| \ge 72$ and $|S \setminus B| \le 6$.
Uniqueness of $B$ follows from $|B_1 \cap B_2| \le 27$: two distinct planes with $\ge 72$ points
of $S$ would overlap in at least $72 + 72 - 78 = 66 > 27$ points.

Fix $B = P$ and let $X = S \setminus P$ with $k = |X| \in \{0, \dots, 6\}$ and $f = |N_P(X)|$.
Since $|S \cap P| = 78 - k$, we have $f \le |P \setminus S| = k + 3 \le 9$.
If $X \ne \emptyset$ decomposed into $r \ge 2$ connected components $C_1, \dots, C_r$ under
$N_P$-overlap, each component would satisfy $|N_P(C_j)| \le 9 \le 53$, hence
$|N_P(C_j)| - |C_j| \ge 2$ (by the $80$-word classification and $|B' \cap P| \le 27 < 81 - 53$).
Summing gives $f - k \ge 2r \ge 4 > 3$, a contradiction. Therefore every nonempty outsider set
$X$ of a $78$-word set is connected under $N_P$-overlap.

Exact enumeration of all connected independent sets $X \subseteq C_9^{\boxtimes 3} \setminus P$
with $1 \le k \le 6$ and $f \le k + 3$ (`audit_attempt2_and_classify_78`) gives:

| $(k, f)$ | Connected sets $X$ | Extra deletions $(3+k)-f$ | $78$-word sets per plane | Inclusion-maximal? |
|---:|---:|---:|---:|---|
| $(0, 0)$ | $1$ | $3$ | $\binom{81}{3} = 85{,}320$ | No |
| $(1, 3)$ | $486$ | $1$ | $486 \cdot 78 = 37{,}908$ | No |
| $(1, 4)$ | $162$ | $0$ | $162$ | Yes |
| $(2, 4)$ | $243$ | $1$ | $243 \cdot 77 = 18{,}711$ | No |
| $(2, 5)$ | $7{,}047$ | $0$ | $7{,}047$ | Yes |
| $(3, 6)$ | $8{,}748$ | $0$ | $8{,}748$ | Yes |
| $(4, 7)$ | $4{,}050$ | $0$ | $4{,}050$ | Yes |
| $(5, 8)$ | $972$ | $0$ | $972$ | Yes |
| $(6, 9)$ | $243$ | $0$ | $243$ | Yes |

Summing over all $72$ planes (disjoint by plane uniqueness) gives
$72 \cdot 163{,}161 = 11{,}747{,}592$ independent sets of size $78$.
For maximality: if $f < 3 + k$, reinserting a deleted point of $P \setminus N_P(X)$ extends
$S$ to size $79$. If $f = 3 + k$, no point of $P$ can be added, and adding an outsider $y$
would yield a $79$-word set with $k + 1 \ge 2$ outsiders and $f = (k + 1) + 2$; by Attempt 2's
$79$-word classification, this is possible only if $k + 1 = 2$ and $f = 4$ (two degree-$3$
outsiders), whereas $(k, f) = (1, 4)$ consists of a single degree-$4$ outsider whose union
with any nonconfusable outsider has size at least $5$. Hence all $72 \cdot 21{,}222 = 1{,}527{,}984$
sets with $f = 3 + k$ are inclusion-maximal (also verified directly by checking every outsider
$y$ in `verify_c9_audit.py`).

**Consequences for $a_1(d)$.**
Exact values for $d \le 9$ follow directly from the $78$-, $79$-, and $80$-word tables above:
$a_1(0) = a_1(1) = a_1(2) = 0$, $a_1(3) = 1$, $a_1(4) = 2$, $a_1(5) = 2$ (since $a_1(5) \ge 3$
would yield a $79$-word set with $\ge 3$ outsiders), $a_1(6) = 3$, $a_1(7) = 4$, $a_1(8) = 5$,
$a_1(9) = 6$. For larger $d$, let $X \subseteq C_9^{\boxtimes 3} \setminus P$ be independent
with $|N_P(X)| = d$ and set $S = (P \setminus N_P(X)) \cup X$, of size $81 - d + |X|$.
- If $3 \le d \le 53$ and $|X| \ge d - 1$, then $|S| \ge 80$, so $S \subseteq B$ for a unique
  plane $B$; since $|P \cap B| \ge 81 - d \ge 28 > 27$, $B = P$, contradicting $X \ne \emptyset$.
  Thus $a_1(d) \le d - 2$.
- If $5 \le d \le 51$ and $|X| \ge d - 2$, then $|X| \ge 3$ and $|S| \ge 79$, so some plane $B$
  satisfies $|S \setminus B| \le 2$; if $B \ne P$ then $81 - d \le |P \cap B| + 2 \le 29$,
  forcing $d \ge 52$, contradiction; if $B = P$ then $|X| \le 2$, contradiction. Thus $a_1(d) \le d - 3$.
- If $10 \le d \le 47$ and $|X| \ge d - 3$, then $|X| \ge 7$ and $|S| \ge 78$, so some plane $B$
  satisfies $|S \setminus B| \le 6$; if $B \ne P$ then $81 - d \le |P \cap B| + 6 \le 33$,
  forcing $d \ge 48$, contradiction; if $B = P$ then $|X| \le 6$, contradiction. Thus $a_1(d) \le d - 4$.

### Claim 3
By blockwise automorphisms, assume $Q = P^k$. Let $X = S \setminus Q$ and $D = Q \setminus S$
with $|D| \le 26$. Since every $w \in X$ with $|I(w)| \ge 3$ satisfies
$|N_Q(w)| \ge 3^{|I(w)|} \ge 27 > 26$, we have $X = X_1 \sqcup X_2$, where
$X_r = \{w \in X : |I(w)| = r\}$. Let $D_1 = \bigcup_{w \in X_1} N_Q(w)$ and
$D_2 = \bigcup_{w \in X_2} N_Q(w)$.

If $X = \emptyset$ and $S \ne Q$, then $S \subsetneq Q$, so $|S| \le 81^k - 1 < 81^k$.
If $X_2 = \emptyset$ and $X_1 \ne \emptyset$, partition $X_1$ into $\ell \ge 1$ nonempty
one-block groups $G_1, \dots, G_\ell$ by $(I(w), w_{-I(w)})$. As in Attempt 2, the sets
$N_Q(G_r)$ are pairwise disjoint with sizes $f_r \le 26 \le 53$, so $f_r - |G_r| \ge 2$ for
every $r$. Hence $|D| - |X| \ge |D_1| - |X_1| \ge 2\ell \ge 2$, giving $|S| \le 81^k - 2$.

Now assume $X_2 \ne \emptyset$ (so $9 \le |D_2| \le |D| \le 26$).

**Step 1 (Line-Slice and Line-Discharging Lemmas).**
Let $L \subseteq Q$ be any combinatorial line varying in block $i$ with fixed coordinates in
all other blocks. For every $u \in L \cap D_2$, pick $w \in X_2$ with $u \in N_Q(w)$ and
pick $j \in I(w) \setminus \{i\}$. Then $N_Q(w) \cap \{v \in Q : v_i = u_i\}$ contains a
copy of $N_P(w_j)$ and therefore has size at least $3$. Since distinct points $u \in L \cap D_2$
lie in pairwise disjoint hyperplanes $\{v_i = u_i\}$, we obtain
$$3 |L \cap D_2| \le |D_2| \implies |L \cap D_2| \le \lfloor |D_2| / 3 \rfloor \le 8.$$
For each nonempty one-block group $G_r$ ($r = 1, \dots, \ell$), let $a_r = |G_r| \ge 1$,
$f_r = |N_Q(G_r)| \le 26$, and $c_r = |N_Q(G_r) \cap D_2| \le \min(f_r, 8)$.
Since $f_r \le 26 \le 51$, Claim 2 yields $f_r - a_r \ge 2$ always and $f_r - a_r \ge 3$
whenever $a_r \ge 3$. Also $c_r - (f_r - a_r) = a_r - (f_r - c_r) \le a_r$. Checking every
$c_r \in \{0, \dots, 8\}$ gives:
- for $c_r \le 4$: $c_r - (f_r - a_r) \le c_r - 2 \le \frac{5}{8} c_r$;
- for $c_r \in \{5, 6, 7, 8\}$: $c_r - (f_r - a_r) \le \max(2, c_r - 3) \le \frac{5}{8} c_r$
  (values $2, 3, 4, 5$ against $\frac{5}{8} c_r = 3.125, 3.75, 4.375, 5$).
Because $N_Q(G_1), \dots, N_Q(G_\ell)$ are pairwise disjoint, $\sum_{r=1}^\ell c_r = |D_1 \cap D_2| \le |D_2|$,
and therefore
$$|D| - |X_1| \ge |D_1 \cup D_2| - |X_1| = |D_2| - \sum_{r=1}^\ell \big(c_r - (f_r - a_r)\big) \ge |D_2| - \frac{5}{8}|D_2| = \frac{3}{8}|D_2|.$$
It therefore suffices to prove $8|X_2| \le 3|D_2| - 9$, which implies
$|D| - |X| = (|D| - |X_1|) - |X_2| \ge \frac{9}{8} > 1$, hence $|D| - |X| \ge 2$ and
$|S| \le 81^k - 2$.

**Step 2 (Distinct-Anchor Clique Cover Lemma and single two-block group bound).**
For any $U \subseteq P$, set $A(U) = \{x \in C_9^{\boxtimes 3} \setminus P : N_P(x) \subseteq U\}$.
We claim that for every $U \subseteq P$ of size $|U| \le 8$, $A(U)$ can be covered by
$q \le a_1(|U|)$ cliques $C_1, \dots, C_q$ of $C_9^{\boxtimes 3}$ admitting pairwise distinct
anchors $u_1, \dots, u_q \in U$ with $u_j \in \bigcap_{x \in C_j} N_P(x)$.
Indeed, replacing $U$ by $U' = \bigcup_{x \in A(U)} N_P(x) \subseteq U$ and decomposing $A(U')$
into connected components under $N_P$-overlap partitions $U' = U_1 \sqcup \cdots \sqcup U_r$
into disjoint connected neighborhood-unions. By transitivity of $\operatorname{Aut}(C_9^{\boxtimes 3}, P)$
on degree-$3$ and degree-$4$ outsiders, each $U_i$ is equivalent to one of the $18{,}823$
connected neighborhood-unions of size $\le 8$ containing $N_P(1,0,0)$ or $N_P(3,0,0)$.
`certify_sharpening2_radius26` verifies the distinct-anchor clique cover for all $18{,}823$
masks with zero failures; disjointness of $U_1, \dots, U_r$ preserves anchor distinctness, and
superadditivity of $a_1$ on $\{0,\dots,8\}$ gives $\sum a_1(|U_i|) \le a_1(|U'|) \le a_1(|U|)$.
In addition, among all $4$-element masks $U$ (just $7$ masks up to symmetry), the unique mask
with $\alpha(A(U)) = 2$ satisfies $|A(U)| = 2$ (two degree-$3$ nonconfusable outsiders).

Now let $K \subseteq X_2$ be any single two-block group (all words sharing a fixed pair
$I(K) = \{i, j\}$ and fixed coordinates outside $\{i, j\}$), with $D(K) \subseteq P^2$ of size
$s \le 26$. Let $U = \{u \in P : d_u \ge 3\}$ and $W = \{v \in P : e_v \ge 3\}$ where $d_u, e_v$
are the row and column counts of $D(K)$. Every $(x, y) \in K$ has $x \in A(U)$ and $y \in A(W)$,
$3 \le m = |U| \le \lfloor s/3 \rfloor \le 8$, $3 \le n = |W| \le \lfloor s/3 \rfloor \le 8$,
and $s \le mn$ (so $s \notin \{10, 11\}$). Covering $A(U)$ by $q \le a_1(m)$ cliques
$C_1, \dots, C_q$ with distinct anchors $u_1, \dots, u_q \in U$, each slice
$Y_t = \{y : \exists x \in C_t,\, (x, y) \in K\}$ is independent in $C_9^{\boxtimes 3} \setminus P$
with $N_P(Y_t) \subseteq D(K)_{u_t}$, hence $|Y_t| \le a_1(d_{u_t})$. Since the remaining
$m - q$ vertices of $U$ satisfy $d_u \ge 3$, we have
$$|K| \le \sum_{t=1}^q a_1(d_{u_t}), \qquad 3 \le d_{u_t} \le n,\qquad \sum_{t=1}^q d_{u_t} \le s - 3(m - q),$$
and symmetrically with $(m, n)$ swapped. In the special case $m = n = 4$ and $s \le 15$:
if $\alpha(A(U)) = 1$ or $\alpha(A(W)) = 1$, then $|K| \le 1 \cdot 2 = 2$; otherwise
$|A(U)| = |A(W)| = 2$ (two degree-$3$ outsiders each), so $4$ pairs force $|D(K)| = 4 \cdot 4 = 16$
and $3$ pairs force $|D(K)| \ge 16 - 1 = 15$, whence $|K| \le 2$ for $s \le 14$ and $|K| \le 3$
for $s = 15$. Maximizing over all valid $(m, n)$ (`certify_sharpening2_radius26`) yields
$|K| \le b(s)$, where
$$b = \{9{:}1,\, 12{:}2,\, 13{:}2,\, 14{:}2,\, 15{:}3,\, 16{:}4,\, 17{:}4,\, 18{:}4,\, 19{:}4,\, 20{:}5,\, 21{:}6,\, 22{:}6,\, 23{:}7,\, 24{:}7,\, 25{:}8,\, 26{:}8\}.$$

**Step 3 (Multi-group overlap graph analysis).**
Partition $X_2$ into nonempty two-block groups $K_1, \dots, K_M$ with neighborhood unions
$D(K_a)$ of size $s_a \in \operatorname{dom}(b)$, and form the overlap graph $G$ on $\{1, \dots, M\}$
with edge $ab$ iff $D(K_a) \cap D(K_b) \ne \emptyset$. Decomposing $G$ into connected components
reduces the desired inequality $8|X_2| \le 3|D_2| - 9$ to proving $8|X_2(H)| \le 3|D(H)| - 11$
for every connected component $H$ on $m = |V(H)|$ groups with $|D(H)| \le 26$.

For any overlapping pair $K_a, K_b$ ($a \ne b$):
- $I(K_a) \ne I(K_b)$ (otherwise different fixed coordinates make $D(K_a), D(K_b)$ disjoint)
  and $I(K_a) \cap I(K_b) \ne \emptyset$ (otherwise any common neighbor makes the words confusable),
  so $|I(K_a) \cap I(K_b)| = 1$.
- $D(K_a) \cap D(K_b)$ lies in a single combinatorial line, so by Step 1
  $|D(K_a) \cap D(K_b)| \le \min(\lfloor s_a/3 \rfloor, \lfloor s_b/3 \rfloor)$. Moreover, if
  $s_a = s_b = 9$, then $|K_a| = |K_b| = 1$ (single words $w, w'$), and nonconfusability in
  the shared block gives $|D(K_a) \cap D(K_b)| \le 2$. Let $\operatorname{mi}(s_a, s_b)$ denote
  this bound ($2$ if $s_a = s_b = 9$, else $\min(\lfloor s_a/3 \rfloor, \lfloor s_b/3 \rfloor)$).

We claim $H$ is $K_4$-free. Indeed, if four distinct groups $K_1, \dots, K_4$ pairwise overlap,
their outside-block pairs $I(K_1), \dots, I(K_4)$ are four distinct pairwise-intersecting
$2$-sets, hence must form a star $\{1, 2\}, \{1, 3\}, \{1, 4\}, \{1, 5\}$ (up to relabeling).
Pairwise overlaps force all four groups to agree on every shared fixed coordinate, yielding a
common block-$1$ line $L_0$ with $|L_0 \cap D(K_1)| \ge 3$ and four pairwise disjoint off-line
sets $E_a = \{v \in N_Q(w^{(a)}) : v_{a+1} \ne u_{a+1}\}$ ($a = 1, 2, 3, 4$) each of size at
least $3 \cdot 2 = 6$, all disjoint from $L_0$. Thus $|\bigcup_{a=1}^4 D(K_a)| \ge 3 + 24 = 27 > 26$,
contradiction.

Now analyze $m = |V(H)|$:
- **$m = 1$:** $\max_{s \in \operatorname{dom}(b)} (8b(s) - 3s) = -11$ (at $s = 25$).
- **$m \ge 2$:** Every vertex $a \in V(H)$ has a neighbor $b \in V(H)$, so
  $s_a \le |D(H)| - (s_b - \operatorname{mi}(s_a, s_b)) \le 26 - \lceil 2s_b/3 \rceil \le 20$,
  hence $s_a \in \{9, 12, 13, \dots, 20\}$ for every $a \in V(H)$.
- **$m \ge 5$ is impossible:** Any $5$-vertex induced subgraph $H' \subseteq H$ is $K_4$-free,
  hence a spanning subgraph of one of the two non-isomorphic edge-maximal $K_4$-free graphs on
  $5$ vertices (degree sequences $(2,2,2,4,4)$ and $(3,3,3,3,4)$). For any ordering
  $\pi = (v_1, \dots, v_5)$, sequential addition gives
  $$|D(H)| \ge \sum_{i=1}^5 \max\Big(0,\; s_{v_i} - \sum_{j < i,\, v_j v_i \in E(H')} \operatorname{mi}(s_{v_j}, s_{v_i})\Big),$$
  which can only decrease when edges are added. Exhaustive evaluation over all $10^5$ tuples
  $s \in \{9, 12, \dots, 20\}^5$ (`certify_sharpening2_radius26`) shows that for both maximal
  graphs, $\max_\pi \text{lb}(s, \pi) \ge 28 > 26$, contradiction.
- **$m \in \{2, 3, 4\}$:** $H$ is a spanning subgraph of the unique edge-maximal $K_4$-free
  graph on $m$ vertices ($K_2, K_3, K_4 - e$). Exhaustive evaluation over all tuples
  $s \in \{9, 12, \dots, 20\}^m$ with $\max_\pi \text{lb}(s, \pi) \le 26$ confirms
  $8 \sum b(s_a) - 3 \max_\pi \text{lb}(s, \pi) \le -22$ ($m = 2$), $\le -24$ ($m = 3$), and
  $\le -30$ ($m = 4$). Since $|D(H)| \ge \max_\pi \text{lb}(s, \pi)$, every component satisfies
  $8|X_2(H)| \le 3|D(H)| - 11$, completing the proof of $|S| \le 81^k - 2$.

**Sharpness ceiling $54$.**
Take $B' = B_{5,7,0}$, which satisfies $|P \cap B'| = 27$ and $|P \setminus B'| = |B' \setminus P| = 54$.
Fix any $p \in P^{k-1}$ and set
$$S = \big(P^k \setminus ((P \setminus B') \times \{p\})\big) \cup \big((B' \setminus P) \times \{p\}\big).$$
Any $(x, p) \in (B' \setminus P) \times \{p\}$ is nonconfusable with every $(u, q) \in P^k$
having $q \ne p$ (since $p, q \in P^{k-1}$ are distinct and hence nonconfusable in some block
$\ge 2$), and nonconfusable with every $(u, p) \in B' \times \{p\}$ (since $B'$ is independent).
Thus $S$ is independent in $C_9^{\boxtimes 3k}$ with $S \ne P^k$, $|S| = 81^k$, and
$|P^k \setminus S| = 54$. For $k = 1$, every maximum independent set in $C_9^{\boxtimes 3}$ is
one of the $72$ planes (Bohman–Holzman–Natarajan 2009), whose pairwise overlaps lie in
$\{0, 9, 27\}$, so $|P \setminus S| \le 53 \implies |S| < 81$ is exact.

### Claim 4
Fix $d \ge 2$ and $n = 2^d + 1$. By blockwise automorphisms, assume $Q = P^k$ where
$P = \{x \in \mathbb{Z}_n^d : \sigma(x) \equiv 0 \pmod n\}$ and
$\sigma(x) = \sum_{i=0}^{d-1} 2^i x_i \pmod n$. Note that $P$ is independent in
$C_n^{\boxtimes d}$ because $\sum_{i=0}^{d-1} 2^i c_i \in [-(n-2), n-2]$ for
$c \in \{-1, 0, 1\}^d$, vanishing mod $n$ only if $c = 0$.

For each $u \in Q$ and $\vec\varepsilon = (\varepsilon_1, \dots, \varepsilon_k) \in (\{-1, 1\}^d)^k$,
define the $2^{dk}$-element clique in $C_n^{\boxtimes dk}$
$$K(u, \vec\varepsilon) = \prod_{r=1}^k \Big(u_r + \prod_{i=0}^{d-1} \{0, \varepsilon_{r,i}\}\Big).$$
Every $K(u, \vec\varepsilon)$ is a clique, so $|X \cap K(u, \vec\varepsilon)| \le 1$.
For a fixed $w \in X$, if $w \in K(u, \vec\varepsilon)$ with $u \in Q$, then $u$ is confusable
with $w$, forcing $u \in N_Q(w) \subseteq D$. Count the pairs
$(u, \vec\varepsilon) \in D \times (\{-1, 1\}^d)^k$ such that $w \in K(u, \vec\varepsilon)$:
the condition factors across the $k$ blocks.
- If $r \notin I(w)$, then $w_r \in P$ forces $u_r = w_r$ ($1$ choice) and leaves $\varepsilon_r$
  arbitrary ($2^d$ choices).
- If $r \in I(w)$, then $w_r - u_r \in \prod_{i=0}^{d-1} \{0, \varepsilon_{r,i}\}$ uniquely
  determines $u_r \in P$ once $\varepsilon_r$ is fixed iff $\sigma(w_r)$ lies in the sumset
  $$R(\varepsilon_r) = \Big\{\sum_{i=0}^{d-1} 2^i c_i \varepsilon_{r,i} \bmod n : c \in \{0, 1\}^d\Big\}.$$
  Writing $\{0, \varepsilon_{r,i}\} = \frac{\varepsilon_{r,i} - 1}{2} + \{0, 1\}$, we get
  $$R(\varepsilon_r) = \Big( -M(\varepsilon_r) + \{0, 1, \dots, 2^d - 1\} \Big) \bmod n,
  \qquad M(\varepsilon_r) = \sum_{i : \varepsilon_{r,i} = -1} 2^i \in \{0, \dots, 2^d - 1\}.$$
  Thus $R(\varepsilon_r)$ omits the single residue
  $r_{\mathrm{miss}}(\varepsilon_r) \equiv -1 - M(\varepsilon_r) \pmod n$, which ranges
  bijectively over $\{1, 2, \dots, 2^d\} = \mathbb{Z}_n \setminus \{0\}$ as $\varepsilon_r$
  ranges over $\{-1, 1\}^d$. Consequently, every nonzero syndrome $\sigma(w_r) \in \mathbb{Z}_n \setminus \{0\}$
  belongs to $R(\varepsilon_r)$ for *exactly* $2^d - 1$ choices of $\varepsilon_r$, yielding
  exactly $2^d - 1$ pairs $(u_r, \varepsilon_r)$.

Double-counting pairs $(w, (u, \vec\varepsilon))$ with $w \in X \cap K(u, \vec\varepsilon)$ gives
$$\sum_{w \in X} (2^d - 1)^{|I(w)|} (2^d)^{k - |I(w)|} \le |D| \cdot (2^d)^k,$$
and dividing by $(2^d)^k$ yields $\sum_{w \in X} ((2^d - 1)/2^d)^{|I(w)|} \le |D|$.

For the single-pair projection bound on $X_2 \subseteq (C_n^{\boxtimes d} \setminus P)^2$, apply
the same identity in the first block only: each $(x, y) \in X_2$ lies in
$W(u, \varepsilon) = \{(x, y) \in X_2 : x \in u + \prod_{i=0}^{d-1} \{0, \varepsilon_i\}\}$
for exactly $2^d - 1$ pairs $(u, \varepsilon) \in P \times \{-1, 1\}^d$. For fixed
$(u, \varepsilon)$, the first coordinates form a clique, so $\{y : (x, y) \in W(u, \varepsilon)\}$
is an independent set in $C_n^{\boxtimes d} \setminus P$ whose $P$-neighborhood lies in
$D_2(u) = \{v \in P : (u, v) \in D_2\}$, giving $|W(u, \varepsilon)| \le a_1^{(d)}(d_u)$.
Summing over $u \in P$ and $\varepsilon \in \{-1, 1\}^d$ yields
$(2^d - 1)|X_2| \le 2^d \sum_{u \in P} a_1^{(d)}(d_u)$.

## Verification

1. Re-ran `python3 attempts/shannon-capacity-c9/code/verify_cube_stability.py` (duration 15s,
   exit code 0): reproduced `6048`, `[((77, 2), 7414), ((78, 1), 28470), ((81, 0), 6048)]`,
   `285768`, `5832`, and `4`.
2. Ran independent audit and sharpening script
   `python3 attempts/shannon-capacity-c9/code/verify_c9_audit.py` (Python 3.13, assertions
   enabled, duration 46s, exit code 0, zero warnings), certifying:
   - `[Audit 1]` `6048` full-slice assignments at target $78$, exact leaf distribution for
     targets $78$ and $79$, margin $> 6$ on all $27$ slices without the $k \le 4$ shortcut,
     $77$-word best min margin $= 6$, exhaustive slope intersections $4$ (unit diff) and $6$
     (nonunit diff), and $346^3 < 81^4$;
   - `[Audit 2]` $5{,}832$ ($80$-word), $285{,}768$ ($79$-word; $52{,}488$ maximal), syndrome
     degree table, pairwise intersection bounds, and budget-$17$ max $= 4$ via $3$-orbit reduction;
   - `[Sharpening 1]` exact $78$-word connected counts, $11{,}747{,}592$ total, $1{,}527{,}984$
     inclusion-maximal (with direct verification that zero $(k, k+3)$ sets extend by any outsider);
   - `[Sharpening 2]` Distinct-Anchor Clique Cover across all $18{,}823$ connected masks of size
     $\le 8$, $4$-element $U$ rigidity, exact single-group upper bound $b(s)$, connected
     component margins $\max(8|X_2| - 3|D_2|) \le -11, -22, -24, -30$ for $m = 1, 2, 3, 4$,
     impossibility of $m \ge 5$ (minimum union $\ge 28 > 26$ on both maximal $K_4$-free $5$-vertex
     graphs), and explicit $54$-deletion sharpness witness verified for $k = 1, 2$;
   - `[Sharpening 3]` octant-clique covering identity explicitly checked for $d = 2, 3, 4, 5$
     ($n = 5, 9, 17, 33$).

## Dead ends

- **Pushing Attempt 1's fourth-power bound below $346$ via layer parity:** If
  $|S| = 346$ in $C_9^{\boxtimes 4}$, any direction with all slices $\le 77$ has slice counts
  $(77, 77, 77, 77, 77, 77, 77, 77, 76)$, which solves uniquely to layer sizes
  $(38, 39, 38, 39, 38, 39, 38, 39, 38)$ — completely consistent with $\alpha(C_9^{\boxtimes 3}) = 81$.
  Lowering the margin threshold from $78$ to $77$ is blocked by Attempt 1's $77$-word example
  (min margin $6$), and while a pair of slices with margins $(7, 6)$ still forces slope
  agreement ($\lceil (7+6)/2 \rceil = 7 > 6$), ruling out $346$ when *all four* directions have
  max slice $\le 77$ would require classifying $77$-word sets in $C_9^{\boxtimes 3}$ (where
  total band deficit $8$ only guarantees one full band per direction, blowing up the slice
  enumeration).
- **Direct connected-component brute-force search for two-block outsiders up to budget $26$:**
  Extending Attempt 2's anchor search to connected two-block sets at budget $B \ge 20$ suffers
  combinatorial explosion because non-anchor pairs need not overlap the anchor directly; this
  obstruction motivated the Distinct-Anchor Clique Cover Lemma, which certifies budget $26$ in
  seconds.
- **Using the octant-clique deficit inequality to prove $\alpha(C_9^{\boxtimes 3k}) = 81^k$
  globally:** Because $((2^d - 1)/2^d)^{|I(w)|} < 1$, Claim 4 cannot by itself rule out
  $|S| > (2^d + 1)^{(d-1)k}$ (and indeed any linear bound valid for all $S$ must allow equality
  $|X| = |D|$ on switched planes $(B')^k$). Similarly, for the single-pair projection bound
  $|X_2| \le \frac{8}{7}\sum a_1(d_u)$, at $d_u = 4$ the factor $\frac{8}{7} \cdot \frac{2}{4} = \frac{4}{7}$
  exceeds the $\frac{3}{8}$ line-discharging budget, so it alone could not replace the
  Distinct-Anchor Clique Cover Lemma.
- **Pushing local optimality past the $3$-block barrier $26$ toward $53$:** For $27 \le |Q \setminus S| \le 35$,
  at most one $3$-block outsider can exist (since two nonconfusable $3$-block outsiders have
  union at least $27 + 27 - 2\cdot 3\cdot 3 = 36$), and Claim 2's bound $a_1(d) \le d - 4$ still
  gives line discharging $|D| - |X_1| \ge \frac{1}{3}|D_{\ge 2}|$ up to $|D| \le 38$. However,
  extending the Distinct-Anchor Clique Cover check from $|U| \le 8$ to $|U| \le 11$ grows the
  number of connected masks rapidly and still would not settle $\alpha(C_9^{\boxtimes 6})$ or
  $\Theta(C_9)$.

## Publication Triage (*IEEE T-IT* Rubric)

We evaluate both Attempt 2 standalone and the combined package (Attempt 1 + Attempt 2 + this
note) against the four-axis *IEEE T-IT* editorial rubric (Correctness must be `5/5`, Full Paper
requires `>= 4` on all axes, Note requires `>= 3` on all axes, and `<= 2` on Novelty or
Significance warrants rejection/holding).

### 1. Attempt 2 standalone (`2026-12-13-codex-scheduled.md`)

| Axis | Score | Justification |
|---|---:|---|
| Correctness | **5/5** *(unformalized)* | Proofs and integer verifier are mathematically sound and reproducible; note Lean 4 formalization is still absent. |
| Novelty | **2/5** | Directly reuses Attempt 1's slice-search framework for $79$/$80$-word counts; Bohman–Holzman–Natarajan (2009, 2013) already cite unpublished near-maximum $C_9^{\boxtimes 3}$ stability, making Claim 1 priority uncertain; Claim 2 uses elementary casework with loose bounds ($17$ vs $26$, no sharpness ceiling). |
| Significance | **2/5** | Does not move $\Theta(C_9)$ or any finite independence number $\alpha(C_9^{\boxtimes m})$. Proving local optimality inside a constant-size ball $|Q \setminus S| \le 17$ of an $81^k$-element code is too local to constrain $\alpha(C_9^{\boxtimes 6})$ or asymptotic capacity. |
| Exposition | **4/5** | Concise and readable, though it omits the simple algebraic proof of the degree distribution and omits the sharpness ceiling $54$. |

- **Disposition for Attempt 2 standalone:** **`Hold / Do Not Paper`**.

### 2. Combined package (Attempt 1 + Attempt 2 + Attempt 3)

| Axis | Score | Justification |
|---|---:|---|
| Correctness | **5/5** *(unformalized)* | Every theorem and exact count is proved and independently verified in exact integer arithmetic. (Still blocked by the Lean 4 formalization gate prior to any manuscript.) |
| Novelty | **3/5** | Strictly improves the best known fourth- and fifth-power upper bounds ($\alpha(C_9^{\boxtimes 4}) \le 346$ vs BHN unpublished $350$ and Lovász $361$; $\alpha(C_9^{\boxtimes 5}) \le 1557$ vs $1575$); introduces the exact $78$-word classification, the Distinct-Anchor Clique Cover + line-discharging method pushing local rigidity to the $3$-block barrier $26$ (with exact ceiling $54$), and the general $C_{2^d+1}^{\boxtimes dk}$ octant-clique deficit inequality. |
| Significance | **2/5** *(borderline 3/5)* | The Shannon capacity interval $81^{1/3} \approx 4.32675 \le \Theta(C_9) \le \vartheta(C_9) \approx 4.36009$ is completely unchanged; $346$ improves BHN's unpublished $350$ by only $4$ (and $350^{1/4} < 81^{1/3}$ already ruled out beating $81^{1/3}$ at power $4$); $\alpha(C_9^{\boxtimes 4}) \in [324, 346]$ remains open; and constant-radius local optimality ($26$ out of $81^k$) cannot obstruct global improvements in $C_9^{\boxtimes 6}$. |
| Exposition | **4/5** | Clean modular architecture if organized around the stability, fourth-power bound, and local-rigidity methods, with finite enumerations relegated to appendices. |

- **Strongest Case for Rejection:** Even pooling all three attempts, the main open question
  ($\Theta(C_9) < \vartheta(C_9)$, or improving the 1971 lower bound $\Theta(C_9) \ge 81^{1/3}$)
  is completely untouched. The only quantitative benchmark improvements are small finite-power
  upper bounds ($\alpha(C_9^{\boxtimes 4}) \le 346$ vs $350$, $\alpha(C_9^{\boxtimes 5}) \le 1557$
  vs $1575$) on a single graph $C_9$ via computer-assisted casework whose near-maximum $C_9^{\boxtimes 3}$
  basis overlaps unpublished work already referenced by Bohman–Holzman–Natarajan (2009, 2013).
  Meanwhile, the local optimality result holds only for a constant number of deletions ($\le 26$,
  with an absolute ceiling of $54$) out of $81^k$ vertices, and the $C_{2^d+1}^{\boxtimes dk}$
  octant-clique inequality has sub-unit weights $((2^d-1)/2^d)^{|I(w)|} < 1$ that cannot yield
  a global capacity bound. Finally, none of the proofs are yet kernel-verified in Lean 4.
- **Disposition for Combined Package:** **`Hold / Do Not Paper`** right now. Revisit for a
  **`Note Preprint`** *only* if accompanied by (a) a sharper breakthrough—such as determining
  $\alpha(C_9^{\boxtimes 4})$ exactly, improving a lower bound on $\alpha(C_9^{\boxtimes m})$
  for $m \ge 4$, proving local optimality up to the sharp ceiling $53$ or extending the
  fourth-power stability method to beat $\vartheta$ on a broader family $C_{2^d+1}^{\boxtimes (d+1)}$—and
  (b) full Lean 4 formalization.

## References

- Prior attempts consulted: `attempts/shannon-capacity-c9/2026-12-12-codex-new-r1-g.md`,
  `attempts/shannon-capacity-c9/2026-12-13-codex-scheduled.md`, and
  `attempts/shannon-capacity-c9/code/verify_cube_stability.py`.
- L. D. Baumert, R. J. McEliece, E. Rodemich, H. C. Rumsey, R. Stanley, and H. Taylor,
  "A combinatorial packing problem," in *Computers in Algebra and Number Theory*, SIAM–AMS
  Proc., vol. 4, pp. 97–108, 1971.
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, vol. 25, no. 1,
  pp. 1–7, Jan. 1979.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph,"
  *IEEE Trans. Inf. Theory*, vol. 25, no. 2, pp. 231–232, Mar. 1979.
- T. Bohman, "A limit theorem for the Shannon capacities of odd cycles. I," *Proc. Amer. Math.
  Soc.*, vol. 131, no. 11, pp. 3559–3569, 2003.
- T. Bohman, R. Holzman, and V. Natarajan, "Maximum independent sets in certain powers of odd
  cycles," *Electron. J. Combin.*, vol. 16, #N26, 2009.
- T. Bohman, R. Holzman, and V. Natarajan, "On the independence numbers of the cubes of odd
  cycles," *Electron. J. Combin.*, vol. 20, no. 3, #P10, 2013.
- K. A. Mathew and P. R. J. Östergård, "New lower bounds for the Shannon capacity of odd
  cycles," *Des. Codes Cryptogr.*, vol. 84, pp. 13–22, 2017 (arXiv:1504.01472).
- S. C. Polak and A. Schrijver, "New lower bound on the Shannon capacity of $C_7$ from circular
  graphs," *Inf. Process. Lett.*, vol. 143, pp. 37–40, 2019.
- B. Bukh and C. Cox, "On a fractional version of Haemers' bound," *IEEE Trans. Inf. Theory*,
  vol. 65, no. 6, pp. 3340–3348, Jun. 2019.
- P. Buys, S. C. Polak, and J. Zuiddam, "A group-theoretic approach to Shannon capacity of
  graphs and a limit theorem from lattice packings," arXiv:2506.14654, 2025; and "Lean-verified
  lower bounds for the Shannon capacity of odd cycles," arXiv:2607.29681, 2026.
- N. Itty, C. D. Rosin, C. Carstensen, and D. Reichman, "Improved lower bounds for the Shannon
  capacity of odd cycles," arXiv:2607.21517, 2026.

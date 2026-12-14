---
problem: higher-order-mds-field-size
date: 2026-12-14
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

This attempt performs a line-by-line mathematical and computational audit of both prior attempts (`2026-12-12-codex-new-r1-e.md` and `2026-12-13-codex-scheduled.md`) and their verification code, and establishes four sharpened or generalized theorems:
1. A generalization of the reciprocal-product polynomial interpolation method to **all dimensions $k \ge 3$** for $[n, k]_q$ $\mathrm{MDS}(3)$ codes, yielding an additive $\Omega_k(n^{1/(k-1)})$ lower-bound improvement over $q \ge 1 + \binom{n-2}{k-1}$ for all prime fields (and all prime powers $q = p^h$ with $p \nmid (\binom{n-2}{k-2}-1)$), together with a sharp hypersurface-intersection bound.
2. In dimension $k = 3$, extending the interpolation theorem down to $n \ge 5$ (analytically excluding $[6, 3]_7$), improving the even-$q$ degree constant from $c = 2$ to the sharp value **$c = 10/9$**, and tightening the degree-$e$ curve bound from $e(J+1)$ to the exact Hilbert-function difference $\binom{J+2}{2} - \binom{\max(J-e+2,0)}{2}$.
3. Tightening the rational-chord twisted-cubic projection bound from $\binom{n-2}{2} \le 2(q-1)$ to **$\binom{n-1}{2} \le 2(q-1)$**, tightening the char-2 rational-tangent bound to $\binom{n-1}{2} \le 2(q-1)$, and adding a fourth center class: **tangents at quadratic-conjugate points in odd characteristic**, which force $|S| \le (q+5)/2$ over any extension $K/\mathbb{F}_q$.
4. **Doubling the density loss** for the quadratic-extension Pavese–Riet characteristic-two family from $|S| \le 15q/16$ ($q \ge 16$) to **$|S| \le 7q/8$ for all $q = 2^h \ge 8$** via an explicit Kloosterman parametrization $a^4 = r^3/(r^2+r+1)$ producing $q/8$ **pairwise vertex-disjoint** concurrent 6-tuples, while flagging that the unqualified full-family degree-$\ge 3$ characterization in `2026-12-13-codex-scheduled.md` fails at the small boundary fields $q = 2$ and $q = 4$.

The central exponent gap $\Omega(n^2) \le q^*(n, 3, 3) \le O(n^3)$ remains open.

## Approach

We first verified the exact scope of `problems/higher-order-mds-field-size.md` (which currently has `lean_status: pending` and no frozen Lean statement) and checked primary literature through late 2026. We then audited every algebraic step, sign identity, edge case, and line of C++/Python code in the prior two attempts. Examining the exact obstructions in both proofs led directly to four sharpenings:
- In `2026-12-12-codex-new-r1-e.md`, the $k = 3$ reciprocal product over $\binom{n-1}{2}$ non-incident secants extends naturally to the $\binom{n-1}{k-1}$ non-incident hyperplanes of an $[n, k]_q$ $\mathrm{MDS}(3)$ code, with a general alternating-sign identity for $H_{A, t}(B)$ and a base-$p$ Kummer/Lucas degree bound $j = (\lfloor t/p^r \rfloor + 1) p^r \le D_k$. For $k = 3$ and even $q$, rewriting $2q = d(d+1) + 2(t+1)$ as $D + 2T + 1 = 2b(2^{2m+1} - D^2) \ge 14b$ eliminates $T \in \{0, 2\}$ completely.
- In `2026-12-13-codex-scheduled.md`, inspecting the affine trace hyperplanes $U_s$ and $U_t$ of vertices participating in concurrent $(s, s, t)$ triples revealed that setting $a^4 = r^3/(r^2+r+1)$ forces the exact identities $R^2 = r + r^{-1}$ and $\mu_s = \mu_1$ while shifting the constant terms by $\operatorname{tr}(\delta) = 1$, making $U_s \cap U_t = \emptyset$ and rendering all $q/8$ concurrent 6-tuples pairwise vertex-disjoint. Existence of $r$ for all $q = 2^h \ge 16$ follows from the Weil bound on binary Kloosterman sums.

## Audit of Prior Attempts

| Source | Item | Audit Verdict | Findings & Notes |
|---|---|---|---|
| `2026-12-12-codex-new-r1-e.md` | Claim 1 (interpolation in degree $J$ for $k=3, n \ge 7$) | **Verified (sharpenable)** | Every algebraic step (arc equivalence, distinct $v_{CD}$, diagonal binomial coefficient, Case 2 sign $(-1)^{t+n}D_A/D_B$, $\ker(J_n-I_n) \subseteq \operatorname{span}\{\mathbf{1}\}$, Case 3 $p=2$ valuation & Lucas mod 2) is airtight. Two sharpenings: (i) $j \le d$ always (not merely $\le 2d$), extending the theorem to $n \ge 5$; (ii) in Case 3, $T \in \{0,2\}$ is impossible for $n \ge 7$, reducing $c=2$ to $c=10/9$. |
| `2026-12-12-codex-new-r1-e.md` | Claim 2 ($n \le \binom{J+2}{2}$ and curve bound $m \le e(J+1)$) | **Verified (sharpenable)** | Valid under Claim 1's $n \ge 7$ (and true for all existing $[n,3]_q$ $\mathrm{MDS}(3)$ codes with $n \ge 4$). Curve bound tightens strictly for all $e \ge 2$ to the exact Hilbert-function difference $eJ + \frac{e(3-e)}{2}$ (for $e \le J$). |
| `2026-12-13-codex-scheduled.md` | Claim 1 (chord & rational-tangent twisted-cubic projections) | **Verified (sharpenable)** | Proofs of all three inequalities are sound. Two sharpenings: (i) on an $F$-rational chord, both endpoints $D(0), D(\infty)$ project to the **same** point $(0:0:1)$, so an arc contains at most one of them, tightening $\binom{n-2}{2} \le 2(q-1)$ to $\binom{n-1}{2} \le 2(q-1)$; (ii) in char 2, $s = u+v \ne 0$ for distinct $u, v$, tightening the rational-tangent bound from $2q$ to $2(q-1)$. |
| `2026-12-13-codex-scheduled.md` | Claim 2 (Pavese–Riet char-2 family over $\mathbb{F}_{q^2}$, $|S| \le 15q/16$ and full-family degree $\ge 3$) | **Verified under $q \ge 16$; boundary caveat & major sharpening** | The affine-subspace proof of $|S| \le 15q/16$ for $q \ge 16$ is completely sound (and $R = 0$ is automatically excluded by $\operatorname{tr}(c')=1$, already extending to $q=8$). **Boundary catch:** the final sentence ("For the full $q+1$-point family... holds exactly when $\lambda$ has degree at least three") holds for $q \ge 8$, but is **false for $q = 4$** (every degree-2 $\lambda \in \mathbb{F}_{16} \setminus \mathbb{F}_4$ gives a valid $5$-point $\mathrm{MDS}(3)$ arc) and **$q = 2$** (even degree 1 gives a $3$-point basis). Major sharpening: Theorem 4 below doubles the loss to $|S| \le 7q/8$ for all $q \ge 8$. |
| `2026-12-13-codex-scheduled.md` | Claim 3 ($q^*(6..9,3,3) = 11, 23, 32, 61$) | **Verified** | All prime powers between secant/heredity lower bounds and witnesses are covered. All 4 witnesses verified against the **literal** subspace-intersection $\mathrm{MDS}(3)$ definition (all $13{,}244$ triples for $n=6$, all $45{,}760$ triples for $n=7$, all disjoint-pair triples for $n=8,9$); $n=6, 7$ exclusions independently re-verified in pure Python. |
| `code/exhaust_small_arcs.cpp` | Exhaustive projective-frame search | **Verified (bug-free)** | Line-by-line audit of `Field` (including base-$p$ modulus reduction and invertibility check), `cross`, `index` vs `line_masks`, `candidates`, $S_4$ + 5th-vertex-swap symmetry breaking (`frame_orbits`), lexicographical ordering in `extend`, and incremental double-point/forbidden-line propagation in `add_vertex`: mathematically sound with zero bugs. |
| `code/check_projection_and_witnesses.py` | Witness & projection replay script | **Verified** | Re-ran directly: exited 0 ("Verified four finite witnesses and 2576 quadratic-projection tests"). Only tests the geometric reformulation for witnesses; `code/verify_homds_audit.py` adds the literal subspace-intersection check. |

## Claims

1. **[proved]** **(General-dimension $k \ge 3$ Reciprocal-Product Interpolation for $\mathrm{MDS}(3)$ Codes.)** Let $k \ge 3$, $n \ge 2k - 1$, $q = p^h$, and suppose an $[n, k]_q$ $\mathrm{MDS}(3)$ code exists. Put
   $$t := q - 1 - \binom{n - 2}{k - 1} \ge 0, \qquad D_k := \binom{n - 2}{k - 2} - 1.$$
   If $t < D_k$, then homogeneous polynomials of degree $j$ in $k$ variables over $\mathbb{F}_q$ interpolate arbitrary values on fixed nonzero representatives of the $n$ columns, where:
   - $j = t + 1$ whenever $\binom{D_k}{t+1} \not\equiv 0 \pmod p$ or $\binom{D_k - 1}{t} \equiv 0 \pmod p$ (in particular, whenever $p \nmid D_k$, which holds automatically for every prime field $q = p$);
   - $j = \big(\lfloor t / p^r \rfloor + 1\big) p^r \le D_k$ with $r = v_p(D_k) \ge 1$ otherwise.
   Consequently, for every prime field $q = p$ (and every prime power $q = p^h$ with $p \nmid D_k$) and all $n \ge 2k - 1$, every $[n, k]_q$ $\mathrm{MDS}(3)$ code satisfies
   $$n \le \binom{t + k}{k - 1}, \qquad \text{hence } q \ge 1 + \binom{n - 2}{k - 1} + \Omega_k\!\left(n^{1/(k-1)}\right),$$
   and if $m$ columns lie on a nonzero hypersurface of degree $e \ge 1$ in $\mathrm{PG}(k-1, q)$, then
   $$m \le \binom{t + k}{k - 1} - \binom{\max(t + k - e, 0)}{k - 1}.$$
   In particular, for $k = 4$, no $[7, 4]_{11}$, $[13, 4]_{167}$, or $[24, 4]_{1543}$ $\mathrm{MDS}(3)$ code exists, even though each parameter triple satisfies $q \ge 1 + \binom{n-2}{3}$.

2. **[proved]** **(Sharpened Dimension-3 Interpolation, Even-$q$ Constant $c = 10/9$, and Exact Hilbert Curve Bound.)** Let $k = 3$, $n \ge 5$, $d = n - 3$, $q = p^h$, and $t = q - 1 - \binom{n-2}{2}$.
   - Claim 1 applies to every $[n, 3]_q$ $\mathrm{MDS}(3)$ code with $n \ge 5$ and $t < d$ (since $j \le d < q - 1$ for all $n \ge 5$). In particular, $q^*(6, 3, 3) \ge 8$ follows purely analytically without search.
   - For $n \ge 7$ and even $q$, if an $[n, 3]_q$ $\mathrm{MDS}(3)$ code exists with $t < d$, then degree $j \le \lfloor \frac{10}{9}(t + 1) \rfloor$ interpolates arbitrary values on the columns (improving `2026-12-12-codex-new-r1-e.md`'s $J = 2(t + 1)$ to $c = 10/9$; the ratio $j/(t+1) = 10/9$ is attained arithmetically at $(n, q, t, j) = (13, 64, 8, 10)$).
   - Setting $J = t + 1$ for odd $q$ ($c = 1$) and $J = \lfloor \frac{10}{9}(t + 1) \rfloor$ for even $q$ ($c = 10/9$), every $[n, 3]_q$ $\mathrm{MDS}(3)$ code with $n \ge 7$ satisfies $n \le \binom{J+2}{2}$, hence
     $$q \ge 1 + \binom{n - 2}{2} + \frac{\sqrt{8n + 1} - 3}{2c} - 1,$$
     and if $m$ columns lie on a nonzero homogeneous plane curve of degree $e \ge 1$, then
     $$m \le \binom{J + 2}{2} - \binom{\max(J - e + 2, 0)}{2} = eJ + \frac{e(3 - e)}{2} \quad (\text{for } e \le J),$$
     which strictly improves $e(J + 1)$ for every $e \ge 2$ (e.g., $2J + 1$ for conics, $3J$ for cubics).

3. **[proved]** **(Sharpened Twisted-Cubic Projection Obstructions and Odd-$q$ Conjugate Tangents.)** Let $F = \mathbb{F}_q$, let $K / F$ be any finite extension, and let $D(t) = (1:t:t^2:t^3)$, $D(\infty) = (0:0:0:1)$ be the twisted cubic. Suppose projection of $D(S)$ ($S \subseteq \mathbb{P}^1(F)$, $|S| = n \ge 4$) from a center $O \in \mathrm{PG}(3, K) \setminus D(F)$ yields an $[n, 3]_K$ $\mathrm{MDS}(3)$ arc.
   - If $O$ lies on an $F$-rational chord of $D$ ($O \notin D(F)$), then both chord endpoints project to the same point, so $|S|$ contains at most one of them and $\binom{n - 1}{2} \le 2(q - 1)$ (tightening `2026-12-13-codex-scheduled.md`'s $\binom{n - 2}{2} \le 2(q - 1)$).
   - If $O$ lies on a tangent at an $F$-rational point in characteristic $2$, then $\binom{n - 1}{2} \le 2(q - 1)$ (tightening $2q$ in characteristic $2$).
   - If $q$ is **odd** and $O$ lies on the tangent line to $D$ at a quadratic-conjugate point $D(\alpha)$ ($\alpha \in \mathbb{F}_{q^2} \setminus \mathbb{F}_q$), then $n \le \frac{q + 5}{2}$ (and if $O = D(\alpha)$, $\binom{n}{2} \le 2(q + 1)$).

4. **[proved]** **(Disjoint Concurrent 6-Tuples and $|S| \le \frac{7}{8} q$ in the Quadratic Pavese–Riet Characteristic-Two Family.)** Let $q = 2^h \ge 8$, $K = \mathbb{F}_{q^2}$, and $\lambda \in K \setminus \mathbb{F}_q$. If the points $(1 : u^2 : u^3 + \lambda u)$ for $u \in S \subseteq \mathbb{F}_q$ (with or without $(0 : 0 : 1)$) form an $\mathrm{MDS}(3)$ arc, then
   $$|S| \le \frac{7}{8} q,$$
   doubling the density loss from `2026-12-13-codex-scheduled.md`'s $q/16$ to $q/8$ and extending from $q \ge 16$ down to $q = 8$. Moreover, for the full $(q + 1)$-point family over any finite extension of $\mathbb{F}_q$:
   - For all $q = 2^h \ge 8$, it is $\mathrm{MDS}(3)$ if and only if $[\mathbb{F}_q(\lambda) : \mathbb{F}_q] \ge 3$.
   - For $q = 4$, every degree-2 element $\lambda \in \mathbb{F}_{16} \setminus \mathbb{F}_4$ yields a $5$-point $\mathrm{MDS}(3)$ arc; for $q = 2$, even degree-1 elements $\lambda \in \mathbb{F}_2$ yield a $3$-point $\mathrm{MDS}(3)$ arc.

## Details

### Proof of Claim 1 (General-dimension $k \ge 3$ reciprocal-product interpolation)

Let $G \in \mathbb{F}_q^{k \times n}$ generate an $[n, k]_q$ $\mathrm{MDS}(3)$ code with ordered columns $g_1, \dots, g_n \in \mathbb{F}_q^k$ ($k \ge 3$, $n \ge 2k - 1$). Fix the ordering $1 < 2 < \dots < n$. For any column $X \in \mathbb{F}_q^k$ and any $(k - 1)$-subset $S = \{s_1 < \dots < s_{k-1}\} \subseteq [n]$, write $[X, S] := \det(X, g_{s_1}, \dots, g_{s_{k-1}})$.

**Step 1 (Distinctness of hyperplane intersections on a line).** Fix distinct columns $A, B \in [n]$. Since $G$ is MDS, $[A, S] \ne 0$ and $[B, S] \ne 0$ for every $(k - 1)$-subset $S \subseteq [n] \setminus \{A, B\}$, so $v_S := [B, S] / [A, S] \in \mathbb{F}_q^*$. Suppose $v_{S_1} = v_{S_2} = v$ for two distinct $(k - 1)$-subsets $S_1 \ne S_2$ of $[n] \setminus \{A, B\}$. Set $P := g_B - v g_A \ne 0$. Then $[P, S_1] = [P, S_2] = 0$, so $0 \ne P \in V_{\{A, B\}} \cap V_{S_1} \cap V_{S_2}$. We verify that for a generic $k \times n$ matrix $Z$, $\dim(W_{\{A, B\}} \cap W_{S_1} \cap W_{S_2}) = 0$: let $r = |S_1 \cap S_2| \in \{0, \dots, k - 2\}$ and specialize $g_A = e_1$, $g_B = e_2$, the $r$ columns of $S_1 \cap S_2$ to $e_3, \dots, e_{r+2}$, the $k - 1 - r$ columns of $S_1 \setminus S_2$ to $e_1, e_{r+3}, \dots, e_k$, and the $k - 1 - r$ columns of $S_2 \setminus S_1$ to $e_2, e_{r+3}, \dots, e_k$. At this specialization, each of $G_{\{A, B\}}$, $G_{S_1}$, $G_{S_2}$ has full column rank, and $V_{\{A, B\}} \cap V_{S_1} \cap V_{S_2} = \operatorname{span}\{e_1, e_2\} \cap \{x_2 = 0\} \cap \{x_1 = 0\} = \{0\}$. Hence the $2k \times 2k$ block matrix of $(x_1, x_2, x_3) \mapsto (G_{\{A, B\}} x_1 - G_{S_1} x_2, G_{\{A, B\}} x_1 - G_{S_2} x_3)$ has nonzero determinant at this specialization, so its determinant over $\mathbb{F}_q(Z)$ is nonzero and $\dim(W_{\{A, B\}} \cap W_{S_1} \cap W_{S_2}) = 0$, contradicting $\mathrm{MDS}(3)$.

Thus all $\binom{n - 2}{k - 1}$ elements $v_S \in \mathbb{F}_q^*$ are pairwise distinct, so $t := q - 1 - \binom{n - 2}{k - 1} \ge 0$, and the complement $T_{AB} := \mathbb{F}_q^* \setminus \{v_S : S \subseteq [n] \setminus \{A, B\}, |S| = k - 1\}$ has size $t$. Note $t < q - 1$ since $\binom{n-2}{k-1} \ge 1$.

**Step 2 (Reciprocal-product series).** Assume $t < D_k := \binom{n - 2}{k - 2} - 1$. For each $A \in [n]$, define homogeneous polynomials $H_{A, j}(X) \in \mathbb{F}_q[x_1, \dots, x_k]_j$ by the formal power series
$$\sum_{j \ge 0} H_{A, j}(X) u^j = \prod_{\substack{S \subseteq [n] \setminus \{A\} \\ |S| = k - 1}} \left(1 - u \frac{[X, S]}{[A, S]}\right)^{-1}.$$
At $X = g_B$ ($B \ne A$), every factor with $B \in S$ equals $1$ (since $[B, S] = 0$), and the remaining factors yield
$$\sum_{j \ge 0} H_{A, j}(g_B) u^j = \prod_{S \subseteq [n] \setminus \{A, B\}} (1 - u v_S)^{-1} = \frac{\prod_{z \in T_{AB}} (1 - z u)}{1 - u^{q - 1}}.$$
Hence $H_{A, j}(g_B) = 0$ for all $B \ne A$ whenever $t < j < q - 1$, and at $j = t$, $H_{A, t}(g_B) = (-1)^t \prod_{z \in T_{AB}} z$.

At $X = g_A$, every factor equals $(1 - u)^{-1}$, and the number of factors is
$$M = \binom{n - 1}{k - 1} = \binom{n - 2}{k - 1} + \binom{n - 2}{k - 2} = (q - 1 - t) + (D_k + 1) = q + D_k - t.$$
Since $(1 - u)^{-q} = (1 - u^q)^{-1}$ in $\mathbb{F}_q[[u]]$ and $D_k - t \ge 1$, the coefficient of $u^j$ in $(1 - u)^{-M}$ for any $j < q$ is
$$H_{A, j}(g_A) = \binom{D_k - t + j - 1}{j} \pmod p.$$
Moreover, since $n \ge 2k - 1$, we have $\binom{n - 2}{k - 2} \le \binom{n - 2}{k - 1}$, so $D_k = \binom{n-2}{k-2} - 1 < \binom{n-2}{k-1} \le q - 1$. Thus every degree $j \le D_k$ automatically satisfies $j < q - 1$.

**Step 3 (Three cases for the interpolation degree $j$).**
- **Case 1 ($\binom{D_k}{t+1} \not\equiv 0 \pmod p$).** Take $j = t + 1 \le D_k < q - 1$. The evaluation matrix $(H_{A, t+1}(g_B))_{A, B}$ is a nonzero scalar multiple of the identity, so degree $t + 1$ forms interpolate arbitrary values on the $n$ columns.
- **Case 2 ($\binom{D_k - 1}{t} \equiv 0 \pmod p$).** Take $j = t$ (note $t \ge 1$ since $\binom{D_k - 1}{0} = 1$). Then $H_{A, t}(g_A) = \binom{D_k - 1}{t} = 0$. Define
  $$P_A := \prod_{\substack{S \subseteq [n] \setminus \{A\} \\ |S| = k - 1}} [A, S], \qquad D_A := (-1)^{a \binom{n - 3}{k - 3}} P_A,$$
  where $a \in \{1, \dots, n\}$ is the position of $A$. For $a < b$, the factors in $P_A / P_B$ not appearing in $\prod_{S \subseteq [n]\setminus\{A,B\}} [A, S]/[B, S]$ are indexed by $(k - 2)$-subsets $R \subseteq [n] \setminus \{A, B\}$, contributing $[A, R \cup \{B\}] / [B, R \cup \{A\}]$. If $R$ has $u$ elements $< a$ and $v = |R \cap (a, b)|$ elements strictly between $a$ and $b$, moving $B$ past $u + v$ elements gives $[A, R \cup \{B\}] = (-1)^{u+v} \det(g_A, g_B, g_R)$, while moving $A$ past $u$ elements and swapping $A, B$ gives $[B, R \cup \{A\}] = (-1)^{u+1} \det(g_A, g_B, g_R)$, so each $R$ contributes $(-1)^{v+1}$. Summing $v + 1$ over all $(k - 2)$-subsets $R \subseteq [n] \setminus \{A, B\}$ yields
  $$\sum_{R} (|R \cap (a, b)| + 1) = (b - a - 1)\binom{n - 3}{k - 3} + \binom{n - 2}{k - 2}.$$
  Including $(-1)^{(a - b)\binom{n-3}{k-3}}$ from $D_A / D_B$ cancels $b - a$ and leaves $(-1)^{\binom{n-2}{k-2} - \binom{n-3}{k-3}} = (-1)^{\binom{n-3}{k-2}}$. By symmetry ($a \leftrightarrow b$ inverts both sides and the sign is $\pm 1$), this holds for all $A \ne B$. Using $\prod_{z \in \mathbb{F}_q^*} z = -1$ gives
  $$H_{A, t}(g_B) = (-1)^t \prod_{z \in T_{AB}} z = (-1)^{t+1} \prod_{S \subseteq [n]\setminus\{A,B\}} \frac{[A, S]}{[B, S]} = (-1)^{t + 1 + \binom{n - 3}{k - 2}} \frac{D_A}{D_B}.$$
  After invertible row and column scalings, the evaluation matrix $(H_{A, t}(g_B))_{A, B}$ equals $J_n - I_n$. Its kernel satisfies $v_i = \sum_\ell v_\ell$ for all $i$, so $\ker(J_n - I_n) \subseteq \operatorname{span}\{\mathbf{1}\}$, and every proper subset of $n - 1$ columns is linearly independent. For any target $A_0$, omit one point $B_0 \ne A_0$, interpolate $1$ at $A_0$ and $0$ on $[n] \setminus \{A_0, B_0\}$ by a degree-$t$ combination of $\{H_{A, t}\}$, and multiply by a linear form $L(X) = [X, B_0, C_1, \dots, C_{k-2}]$ (for any $k - 2$ other columns $C_i \notin \{A_0, B_0\}$) rescaled by $L(g_{A_0})^{-1}$. This yields degree-$(t + 1)$ separators for every $A_0$.
- **Case 3 ($p \mid \binom{D_k}{t+1}$ and $p \nmid \binom{D_k - 1}{t}$).** The identity $(t + 1)\binom{D_k}{t+1} = D_k \binom{D_k - 1}{t}$ forces $r := v_p(D_k) > v_p(t + 1) \ge 0$, so $r \ge 1$ (and $p \mid D_k$). Put $m := D_k - t - 1 \ge 0$, so $m + t = D_k - 1$. Since $p \nmid \binom{m+t}{t}$, Kummer's theorem implies that adding $m$ and $t$ in base $p$ has no carries: $m_i + t_i = (D_k - 1)_i \le p - 1$ for all $i \ge 0$. Because $r = v_p(D_k)$, $(D_k - 1)_r = (D_k / p^r \bmod p) - 1 \le p - 2$, so $m_r + t_r \le p - 2$ and in particular $t_r \le p - 2$. Define $j := (\lfloor t / p^r \rfloor + 1) p^r$. Since $t_r \le p - 2$, adding $1$ to $\lfloor t / p^r \rfloor$ produces no carries, so $j$ has base-$p$ digits $j_i = 0$ ($i < r$), $j_r = t_r + 1$, and $j_i = t_i$ ($i > r$). Thus $m_i + j_i \le p - 1$ for every $i \ge 0$, so by Kummer's theorem $\binom{D_k - t + j - 1}{j} = \binom{m+j}{j} \not\equiv 0 \pmod p$. Clearly $t < j$, and writing $D_k = M p^r$ with $t < M p^r$ gives $\lfloor t / p^r \rfloor \le M - 1$, hence $j \le D_k < q - 1$. Therefore $(H_{A, j}(g_B))_{A, B}$ is a nonzero scalar multiple of the identity, giving degree-$j$ interpolation.

**Step 4 (Prime-field and $p \nmid D_k$ consequences).** For any prime field $q = p$, $1 \le D_k < q = p$, so $p \nmid D_k$; hence Case 3 cannot occur and $j = t + 1$ holds whenever $t < D_k$. Surjectivity of $\mathbb{F}_q[x_1, \dots, x_k]_{t+1} \to \mathbb{F}_q^n$ gives $n \le \binom{t + k}{k - 1}$. If $m$ columns vanish on a nonzero degree-$e$ form $f$, then $f \cdot \mathbb{F}_q[x_1, \dots, x_k]_{t + 1 - e}$ lies in the kernel of evaluation on those $m$ columns, giving
$$m \le \binom{t + k}{k - 1} - \binom{\max(t + k - e, 0)}{k - 1}.$$
When $t \ge D_k = \binom{n-2}{k-2} - 1$ (with $k \ge 3, n \ge 2k - 1$), we have $t + k \ge n$, so $\binom{t+k}{k-1} \ge n$; for $e = 1$, a hyperplane meets an MDS code in at most $k - 1 \le \binom{k}{2} \le \binom{t+k-1}{k-2}$ points; for $e \ge 2$, if $t + k - e \le k - 2$ the RHS is $\binom{t+k}{k-1} \ge n$, and otherwise the RHS is at least $\binom{t+k-1}{k-2} + \binom{t+k-2}{k-2} \ge (t+k-1) + (t+k-2) \ge (n-1) + (n-2) = 2n - 3 \ge n$. Thus both inequalities hold for all $t \ge 0$. For $k = 4$:
- $(n, p) = (7, 11)$: $\binom{5}{3} = 10$, $t = 0$, $n = 7 > \binom{4}{3} = 4$.
- $(n, p) = (13, 167)$: $\binom{11}{3} = 165$, $t = 1$, $n = 13 > \binom{5}{3} = 10$.
- $(n, p) = (24, 1543)$: $\binom{22}{3} = 1540$, $t = 2$, $n = 24 > \binom{6}{3} = 20$. $\square$

### Proof of Claim 2 (Dimension-3 sharpening and $c = 10/9$ for even $q$)

For $k = 3$, $2k - 1 = 5$ and $D_3 = d = n - 3$, so Claim 1 applies for all $n \ge 5$ with $j \le d < q - 1$. In particular, for $n = 6, q = 7$: $t = 7 - 1 - 6 = 0 < d = 3$ and $7$ is prime, so $6 \le \binom{3}{2} = 3$, contradiction; hence $q^*(6, 3, 3) \ge 8$.

Now assume $n \ge 7$ and $q = 2^h$ is even, and suppose an $[n, 3]_q$ $\mathrm{MDS}(3)$ code exists with $t < d$ falling in Case 3 of Claim 1. As shown in `2026-12-12-codex-new-r1-e.md` (and verified in our audit), $2q = d(d+1) + 2(t+1)$ with $q > d$ forces $v_2(d) = v_2(t+1) + 1$. Write $b = 2^{v_2(t+1)} \ge 1$, $d = 2b D$ with $D \ge 1$ odd, and $t + 1 = 2b T + b$ with $T \ge 0$ even (every set bit of $T$ is in $D - 1$, and $t < d \implies T \le D - 1$). Then Claim 1 gives $r = v_2(d) = v_2(2b)$, so $j = (\lfloor t / (2b) \rfloor + 1)(2b) = 2b(T + 1) = t + 1 + b$, and interpolation forces $n = 2b D + 3 \le \binom{j + 2}{2}$.

Substituting $d = 2b D$ and $t + 1 = b(2T + 1)$ into $2q = d(d+1) + 2(t+1)$ yields
$$\frac{q}{b} = 2b D^2 + D + 2T + 1.$$
Since $q/b$ is a power of $2$ strictly larger than $2b$, we may write $q/b = 2b \cdot 2^k$ for an integer $k \ge 1$, giving
$$D + 2T + 1 = 2b(2^k - D^2).$$
- If $k = 1$, then $2 - D^2 > 0 \implies D = 1$, so $T \le D - 1 = 0$, $2 = 2b \implies b = 1$, $d = 2$, $n = 5 < 7$, contradiction.
- If $k = 2m$ ($m \ge 1$) is even, then $D < 2^m$ is odd, so $2^m - D \ge 1$ and $2^m + D \ge 2D + 1$, giving $2b(2^{2m} - D^2) \ge 2(2D + 1) = 4D + 2 > 3D - 1 \ge D + 2T + 1$, contradiction.
- Hence $k = 2m + 1$ with $m \ge 1$. Then $2^{2m+1} \equiv 0 \pmod 8$ and $D^2 \equiv 1 \pmod 8$, so $2^{2m+1} - D^2 \equiv 7 \pmod 8$ and $2^{2m+1} - D^2 > 0$, forcing $2^{2m+1} - D^2 \ge 7$. Therefore
  $$D + 2T + 1 \ge 14 b.$$

We now rule out $T = 0$ and $T = 2$:
- **If $T = 0$:** $D \ge 14 b - 1$, so $n = 2b D + 3 \ge 28 b^2 - 2b + 3$. Meanwhile $j = 2b$ gives $\binom{j+2}{2} = 2b^2 + 3b + 1$. Since $(28 b^2 - 2b + 3) - (2b^2 + 3b + 1) = 26 b^2 - 5b + 2 > 0$ for all $b \ge 1$, this contradicts $n \le \binom{j+2}{2}$.
- **If $T = 2$:** Since bit $1$ of $T = 2$ lies in $D - 1$, $D \equiv 3 \pmod 4$.
  - If $b = 1$: $D + 5 \equiv 0 \pmod 4$, whereas $2(2^{2m+1} - D^2) \equiv 2 \pmod 4$, contradiction.
  - If $b \ge 2$: $D \ge 14 b - 5$, so $n = 2b D + 3 \ge 28 b^2 - 10 b + 3$. Meanwhile $j = 6b$ gives $\binom{j+2}{2} = 18 b^2 + 9b + 1$, and $(28 b^2 - 10 b + 3) - (18 b^2 + 9b + 1) = 10 b^2 - 19 b + 2 > 0$ for all $b \ge 2$, contradicting $n \le \binom{j+2}{2}$.

Since $T$ is even, we must have $T \ge 4$. Hence $t + 1 = b(2T + 1) \ge 9b$, so $b \le (t + 1)/9$ and
$$j = t + 1 + b \le \left\lfloor \frac{10}{9}(t + 1) \right\rfloor.$$
At $(n, q) = (13, 64)$, $d = 10$, $\binom{11}{2} = 55$, $t = 8$, $b = 1$, $D = 5$, $T = 4$, and $j = 10 = \frac{10}{9}(t + 1)$, showing sharpness of $c = 10/9$ for the interpolation degree. Solving $n \le \binom{J+2}{2}$ and applying the Hilbert-function subtraction for $e \ge 1$ (identical to Step 4 of Claim 1 with $k = 3$ and $J \ge t + 1$) completes the proof. $\square$

### Proof of Claim 3 (Twisted-cubic projection sharpenings & odd-$q$ conjugate tangents)

1. **Rational chord:** After moving the $F$-rational chord endpoints to $0, \infty$ via $\mathrm{PGL}_2(F)$, the center is $O = (1:0:0:\gamma)$ ($\gamma \in K \setminus F$), and the projection $(X_0:X_1:X_2:X_3) \mapsto (X_1:X_2:X_3 - \gamma X_0)$ sends both $D(0) = (1:0:0:0) \mapsto (0:0:-\gamma) = (0:0:1)$ and $D(\infty) = (0:0:0:1) \mapsto (0:0:1)$ to the **same** projective point. Because an arc has no repeated points, $|S \cap \{0, \infty\}| \le 1$, so $|S \cap F^*| \ge n - 1$. By the product-pencil argument of `2026-12-13-codex-scheduled.md` (at most two pairs per product $p \in F^*$), $\binom{n - 1}{2} \le 2(q - 1)$.
2. **Characteristic-2 rational tangent:** In `2026-12-13-codex-scheduled.md`'s rational-tangent proof, at most two unordered pairs in $S \cap F$ can share any given sum $s = u + v \in F$. In characteristic $2$, $u \ne v \implies u + v \ne 0$, so only the $q - 1$ elements of $F^*$ occur as sums, yielding $\binom{n - 1}{2} \le 2(q - 1)$.
3. **Odd-$q$ tangent at a quadratic-conjugate point $D(\alpha)$ ($\alpha \in \mathbb{F}_{q^2} \setminus \mathbb{F}_q$):** Pass to the compositum $K \cdot \mathbb{F}_{q^2}$ (preserving linear dependence and concurrency). If $O = D(\alpha)$, then $O$ lies on the imaginary chord $D(\alpha) D(\alpha^q)$, so $\binom{n}{2} \le 2(q + 1)$ by `2026-12-13-codex-scheduled.md`, Claim 1. Otherwise, apply the Möbius map $\phi(t) = (t - \alpha^q)/(t - \alpha) \in \mathrm{PGL}_2(\mathbb{F}_{q^2})$, sending $\alpha \mapsto \infty$, $\alpha^q \mapsto 0$, and $\mathbb{P}^1(F)$ bijectively onto the norm-one subgroup $U_{q+1} = \{u \in \mathbb{F}_{q^2}^* : u^{q+1} = 1\}$. The tangent at $D(\infty)$ has $O = (0:0:1:\gamma)$ ($\gamma \in K \cdot \mathbb{F}_{q^2}$), and every $u \in U_{q+1}$ projects to affine coordinates $(u, u^3 - \gamma u^2)$. As computed in `2026-12-13-codex-scheduled.md`, the secant through $u \ne v$ with sum $s = u + v$ and product $p = uv$ is $y = (s^2 - p - \gamma s) x + p(\gamma - s)$. Since $q$ is odd, $q + 1$ is even, so $-1 \in U_{q+1}$ and $U_{q+1}$ partitions into $(q + 1)/2$ pairwise disjoint antipodal pairs $\{u, -u\}$. Every antipodal pair has $s = 0$, so its secant $y = -p(x - \gamma)$ passes through the fixed point $(\gamma, 0)$. By $\mathrm{MDS}(3)$, at most $2$ of these $(q + 1)/2$ disjoint pairs can be contained in $\phi(S)$, so at least $(q + 1)/2 - 2 = (q - 3)/2$ elements of $U_{q+1}$ must be omitted, giving $n \le (q + 1) - (q - 3)/2 = (q + 5)/2$. $\square$

### Proof of Claim 4 (Pairwise vertex-disjoint 6-tuples and $|S| \le \frac{7}{8} q$)

Write $F = \mathbb{F}_q$ ($q = 2^h$), and normalize $\lambda \in \mathbb{F}_{q^2} \setminus F$ as in `2026-12-13-codex-scheduled.md` so that $\lambda^2 = \lambda + \delta$ with $\delta \in F$ and $\operatorname{tr}(\delta) = 1$.

**Case $q = 8$.** Pick any root $r \in \mathbb{F}_8 \setminus \{0, 1\}$ of $X^3 + X^2 + 1 = 0$ (so $\operatorname{tr}(r) = 1$, while $r^{-1}$ satisfies $X^3 + X + 1 = 0$ and has $\operatorname{tr}(r^{-1}) = 0$) and set $a = r$. Then $\operatorname{tr}(r + a) = \operatorname{tr}(0) = 0$ and $\operatorname{tr}((1 + a)/r) = \operatorname{tr}(r^{-1} + 1) = \operatorname{tr}(r^{-1}) + \operatorname{tr}(1) = 0 + 1 = 1$. Also $a^2 \ne r$ and $a^4 \ne r$ since $r \notin \{0, 1\}$. Thus $(s, t) = (1/a, r/a)$ satisfies the hypotheses of `2026-12-13-codex-scheduled.md`, §2, giving $q/8 = 1$ concurrent triple of disjoint secants; hence $|S| \le 7 = \frac{7}{8} q$.

**Case $q = 2^h \ge 16$.** Let $K_q := \sum_{z \in F^*} (-1)^{\operatorname{tr}(z + z^{-1})}$ be the binary Kloosterman sum, which satisfies the Weil bound $|K_q| \le 2\sqrt{q}$ (Lidl–Niederreiter, Theorem 5.45; Carlitz 1969). For $a, b \in \mathbb{F}_2$, character orthogonality gives
$$N(a, b) := \#\{z \in F^* : \operatorname{tr}(z) = a,\ \operatorname{tr}(z^{-1}) = b\} = \frac{(q - 1) - (-1)^a - (-1)^b + (-1)^{a+b} K_q}{4}.$$
- If $h$ is even ($\operatorname{tr}(1) = 0$), then $z = 1$ is not counted in $N(1, 0)$, and for all $q \ge 16$:
  $$N(1, 0) = \frac{q - 1 - K_q}{4} \ge \frac{q - 1 - 2\sqrt{q}}{4} \ge \frac{7}{4} > 0,$$
  so there exists $z \in F \setminus \{0, 1\}$ with $\operatorname{tr}(z) = 1$ and $\operatorname{tr}(z^{-1}) = 0 = \operatorname{tr}(1)$.
- If $h$ is odd ($\operatorname{tr}(1) = 1$), then $q \ge 32$ and
  $$N(1, 1) = \frac{q + 1 + K_q}{4} \ge \frac{(\sqrt{q} - 1)^2}{4} > 5 > 1,$$
  so discarding $z = 1$ still leaves at least one $z \in F \setminus \{0, 1\}$ with $\operatorname{tr}(z) = 1$ and $\operatorname{tr}(z^{-1}) = 1 = \operatorname{tr}(1)$.

Fix such a $z \in F \setminus \{0, 1\}$. Set $y := z + 1 \in F \setminus \{0, 1\}$ and $u := y^{-1} + 1 \in F \setminus \{0, 1\}$. Then:
$$\frac{1}{u} = \frac{y}{1 + y} = 1 + z^{-1} \implies \operatorname{tr}\!\left(\frac{1}{u}\right) = \operatorname{tr}(1) + \operatorname{tr}(z^{-1}) = 0,$$
$$\frac{u}{u + 1} = 1 + y = z \implies \operatorname{tr}\!\left(\frac{u}{u + 1}\right) = \operatorname{tr}(z) = 1.$$
Since $\operatorname{tr}(1/u^2) = \operatorname{tr}(1/u) = 0$, the quadratic $X^2 + u X + 1 = 0$ has two distinct roots $r, r^{-1} \in F \setminus \mathbb{F}_4$ (as $u \notin \{0, 1\}$ excludes $r \in \{0, 1\}$ and $r^2 + r + 1 = 0$). For either root $r$, define $a \in F^*$ as the unique fourth root of
$$a^4 := \frac{r^3}{r^2 + r + 1} = \frac{r^2}{u + 1},$$
and set $s = 1/a$, $t = r/a$, $R = st + 1 = (r + a^2)/a^2$, $c = R/s^2 = r + a^2$, $c' = R/t^2 = r^{-1} + a^2/r^2$. Then:
1. $R^2 = \frac{r^2}{a^4} + 1 = (u + 1) + 1 = u = r + r^{-1} \ne 0$, so $R \ne 0$.
2. $c^2 = r^2 + a^4 = r^2 \frac{u}{u+1}$ and $(c')^2 = r^{-2} + \frac{a^4}{r^4} = r^{-2} \frac{u}{u+1}$. Summing gives
   $$c^2 + (c')^2 = (r^2 + r^{-2})\frac{u}{u+1} = \frac{u^3}{u+1} = (u^2 + u) + \frac{u}{u+1},$$
   so $\operatorname{tr}(c) + \operatorname{tr}(c') = \operatorname{tr}(c^2 + (c')^2) = \operatorname{tr}(u/(u+1)) = 1$. Since replacing $r$ by $r^{-1}$ preserves $u$ and swaps $c^2$ with $(c')^2$, exactly one of the two roots $\{r, r^{-1}\}$ satisfies $\operatorname{tr}(c) = 0$ and $\operatorname{tr}(c') = 1$; choose that root as $r$.
3. $a^4 \ne r$ because $r^3/(r^2+r+1) = r \iff r^2 + r = 0$, impossible for $r \notin \{0, 1\}$.

Thus $(s, t)$ satisfies all hypotheses of `2026-12-13-codex-scheduled.md`, §2, giving $q/8$ concurrent triples $(s, s, t)$ of disjoint secants at $x = R + \lambda$, corresponding to the common affine intersection $W_s \cap W_t$ in scaled coordinates $Z = \frac{s}{R^2} Y$.

We now prove that the sets $U_s \subseteq F$ (vertices whose $s$-pair lands in $W_s \cap W_t$) and $U_t \subseteq F$ (vertices whose $t$-pair lands in $W_s \cap W_t$) are **disjoint**. Write $\wp(x) = x^2 + x$. For any $u_0 \in F$, its $s$-pair has product $p = u_0^2 + s u_0$ and scaled ordinate $Z_s(p) = \frac{s^2 R + \delta}{R^2} + \wp(p/R)$; its $t$-pair has product $p' = u_0^2 + t u_0$ and scaled ordinate $Z_t(p') = \frac{st R + \delta r^{-1}}{R^2} + r^{-1} \wp(p'/R)$.
- The condition $Z_s(p) \in W_t$ is $\operatorname{tr}(r Z_s(p)) = \operatorname{tr}(r \frac{st R + \delta r^{-1}}{R^2})$, which using $r s^2 = st$ becomes
  $$\operatorname{tr}\!\left(r \wp\!\left(\frac{u_0^2 + s u_0}{R}\right)\right) = C_s := \operatorname{tr}\!\left(\frac{r + 1}{R^2}(st R + \delta)\right).$$
- A necessary condition for $Z_t(p') \in W_s$ is $\operatorname{tr}(Z_t(p')) = \operatorname{tr}(\frac{s^2 R + \delta}{R^2})$, which using $s^2 = r^{-1} st$ becomes
  $$\operatorname{tr}\!\left(r^{-1} \wp\!\left(\frac{u_0^2 + t u_0}{R}\right)\right) = C_1 := \operatorname{tr}\!\left(\frac{1 + r^{-1}}{R^2}(st R + \delta)\right).$$

Using $\operatorname{tr}(\alpha \wp(x)) = \operatorname{tr}((\alpha^{q/2} + \alpha) x)$ and $\operatorname{tr}(w(u_0^2 + \sigma u_0)) = \operatorname{tr}((w^{q/2} + \sigma w) u_0)$, the two left-hand sides equal $\operatorname{tr}(\mu_s u_0)$ and $\operatorname{tr}(\mu_1 u_0)$ with
$$w_s = \frac{r^{q/2} + r}{R},\quad \mu_s = w_s^{q/2} + s w_s; \qquad w_1 = \frac{r^{-q/2} + r^{-1}}{R},\quad \mu_1 = w_1^{q/2} + t w_1.$$
Squaring (an automorphism of $F$) and substituting $s = 1/a$, $t = r/a$, $a^2 R = r + a^2$:
$$\mu_s^2 = w_s(1 + s^2 w_s) = \frac{r^{q/2} + r}{R} \cdot \frac{r^{q/2} + a^2}{r + a^2}, \qquad \mu_1^2 = w_1(1 + t^2 w_1) = \frac{r^{-1 - q/2}(r^{q/2} + r)}{R} \cdot \frac{r^{2 - q/2} + a^2}{r + a^2}.$$
Canceling the nonzero factor $(r^{q/2} + r)/(R(r + a^2))$ and using $r^{1-q} = 1$:
$$\mu_s = \mu_1 \iff r^{q/2} + a^2 = 1 + r^{-1 - q/2} a^2 \iff a^2(r^{1 + q/2} + 1) = r^{1 + q/2}(r^{q/2} + 1).$$
Squaring again gives $a^4(r^3 + 1) = r^3(r + 1)$, which divides by $r + 1 \ne 0$ to $a^4 = r^3 / (r^2 + r + 1)$ — our exact choice of $a$! Hence $\mu_s = \mu_1$.

Finally, summing the constants $C_s$ and $C_1$ and using our identity $R^2 = r + r^{-1}$ together with $\operatorname{tr}(st R) = \operatorname{tr}((st)^2 + st) = 0$:
$$C_s + C_1 = \operatorname{tr}\!\left(\frac{r + r^{-1}}{R^2}(st R + \delta)\right) = \operatorname{tr}(st R + \delta) = \operatorname{tr}(\delta) = 1.$$
Therefore every $u_0 \in U_s$ satisfies $\operatorname{tr}(\mu_s u_0) = C_s$, while every $u_0 \in U_t$ satisfies $\operatorname{tr}(\mu_s u_0) = C_1 = C_s + 1$; hence $U_s \cap U_t = \emptyset$. Since every vertex in $U_s$ (resp. $U_t$) belongs to a unique $s$-pair (resp. $t$-pair) and hence a unique triple, the $q/8$ concurrent 6-subsets of $F$ are **pairwise vertex-disjoint**. Every $\mathrm{MDS}(3)$ subset $S \subseteq F$ must omit at least one vertex from each of them, forcing $|S| \le q - q/8 = \frac{7}{8} q$.

For the full $(q+1)$-point family: for $q \ge 8$, degree $1$ fails the secant count $q - 1 \ge \binom{q-1}{2}$, degree $2$ fails by $|S| \le \frac{7}{8} q < q$, and degree $\ge 3$ succeeds by the degree-$\le 2$ testing-determinant argument of `2026-12-13-codex-scheduled.md` together with Pavese–Riet (arXiv:2611.41680, Theorem 2.3). For $q = 4$, any $\lambda \in \mathbb{F}_{16} \setminus \mathbb{F}_4$ gives a $5$-point arc (no three collinear by distinct slope $\lambda$-coefficients $1/(u+v)$ and distinct $u^2$), which has no $3$ disjoint secants and is therefore $\mathrm{MDS}(3)$. For $q = 2$, $\lambda = 0$ gives the basis $\{(1:0:0), (1:1:1), (0:0:1)\}$. $\square$

## Novelty Check

We searched primary literature on higher-order MDS field size bounds: Roth (*IEEE Trans. Inf. Theory*, 2022), Brakensiek–Gopi–Makam (STOC 2023), Brakensiek–Dhar–Gopi (*IEEE Trans. Inf. Theory*, 2024, arXiv:2212.11262), Guo–Zhang (FOCS 2023), Alrabiah–Guo–Guruswami–Li–Zhang (arXiv:2304.09445, 2023/2025), Brakensiek–Guruswami (arXiv:2602.22042, 2026), Nagy–Weiner (arXiv:2610.28541, 2026), Pavese–Riet (arXiv:2611.41680, 2026), Feneux–Neri–Santonastaso (arXiv:2612.07795, 2026), and Simeon Ball's polynomial method for arcs and the MDS conjecture.
- **What is known:** BDG (2024) gives the general lower bound $q \ge 1 + \binom{n-2}{k-1}$ for $[n, k]_q$ $\mathrm{MDS}(3)$ codes (and explicit $O(n^3)$ constructions for $k = 3$ in char $\ge 5$); Pavese–Riet (2026) and Feneux–Neri–Santonastaso (2026) extend explicit $O(n^3)$ dimension-3 constructions to all characteristics, and FNS prove $q \ge n^2 - 7n + 11$ specifically for Reed–Solomon (conic) codes. For general arcs, the best published lower bound remains the secant count $q \ge 1 + \binom{n-2}{2}$.
- **What appears new here (building on Attempts 1–2):** (i) The general-$k$ reciprocal-product interpolation theorem (Claim 1) and the sharp even-$q$ constant $c = 10/9$ + exact Hilbert curve bound (Claim 2); (ii) the odd-$q$ conjugate-tangent obstruction $|S| \le (q+5)/2$ and sharpened rational-chord bound (Claim 3); (iii) the Kloosterman vertex-disjoint 6-tuple construction doubling the Pavese–Riet char-2 quadratic-extension loss to $|S| \le \frac{7}{8} q$ for all $q \ge 8$ (Claim 4). Full priority against unindexed 2026 preprints (such as Eriksson's airr.science preprint cited in Attempt 2) is not claimed.

## Verification

We re-ran `python3 attempts/higher-order-mds-field-size/code/check_projection_and_witnesses.py` (passed, 4 witnesses + 2,576 quadratic-projection tests) and ran our independent stdlib-only verification script:

```sh
python3 attempts/higher-order-mds-field-size/code/verify_homds_audit.py
```

It exited with status `0` and verified:
1. **Small-field witnesses & literal $\mathrm{MDS}(3)$ check:** All $13{,}244$ subset triples for $[6, 3]_{11}$ and all $45{,}760$ subset triples for $[7, 3]_{23}$ match the literal generic intersection dimension; all disjoint-pair triples and geometric conditions pass for $[8, 3]_{32}$ and $[9, 3]_{61}$; pure-Python exhaustive search independently confirms $q^*(3,3,3) = 2$, $q^*(4,3,3) = 2$, $q^*(5,3,3) = 4$, and excludes $n = 6$ ($q = 7, 8, 9$) and $n = 7$ ($q = 11, 13, 16, 17, 19$).
2. **Claim 1 (general $k$):** Exact reciprocal-product off-diagonal sign identity $H_{A, t}(B) = (-1)^{t+1+\binom{n-3}{k-2}} D_A/D_B$ and diagonal coefficients verified on $[5, 3]_4$ (plus direct degree-2 evaluation rank $= 5$), $[6, 3]_{11}$, $[7, 3]_{23}$, $[7, 4]_{29}$, and $[7, 4]_{32}$; Kummer/Lucas Case-3 formula verified across $2{,}950$ tuples for $p \in \{2, 3, 5, 7\}$; prime-field analytical exclusions verified for $(3,6,7), (3,7,11), (3,8,17), (4,7,11), (4,13,167), (4,24,1543)$.
3. **Claim 2 ($k = 3$ sharpening):** Exhaustive check of $D + 2T + 1 = 2b(2^{2m+1} - D^2)$ for $r \le 14, m \le 21$ found only two Case-3 solutions with $n \le \binom{j+2}{2}$ ($(13, 64, 8, 10)$ and $(47, 1024, 33, 36)$), confirming $T \ge 4$ and tightness at $j/(t+1) = 10/9$; Hilbert curve bound verified against $e(J+1)$.
4. **Claim 3 (twisted cubic):** Verified rational-chord collapse $\pi_O(D(0)) = \pi_O(D(\infty)) = (0:0:1)$ over $\mathbb{F}_{25}, \mathbb{F}_{49}$ and the antipodal $(q+1)/2$-line concurrency pencil at $(\gamma, 0)$ for odd-$q$ conjugate tangents at $q = 5, 7, 11$.
5. **Claim 4 (Pavese–Riet char-2):** Verified boundary counterexamples at $q = 2$ (deg 1) and all $12$ degree-2 elements at $q = 4$; verified Weil bound $|K_q| \le 2\sqrt{q}$, $R^2 = r + r^{-1}$, and $\mu_s = \mu_1$ for $q = 16, 32, 64, 128, 256$; directly verified $q/8$ pairwise vertex-disjoint 6-tuples across **all** $q/2$ trace-1 values of $\delta$ at $q = 8, 16, 32, 64$. Also computed exact maximum $\mathrm{MDS}(3)$ finite subset sizes: $|S|_{\max} = 4$ ($q = 4$), $7$ ($q = 8$), $9$ ($q = 16$).

## Dead ends

1. **Closing the quadratic-to-cubic gap $\Omega(n^2) \le q^*(n, 3, 3) \le O(n^3)$ via reciprocal-product interpolation.** Even in general dimension $k \ge 3$, the reciprocal-product matrix becomes diagonal only at degree $j > t = q - 1 - \binom{n-2}{k-1}$, and the dimension $\binom{t+k}{k-1}$ of the ambient space of degree-$(t+1)$ homogeneous polynomials already exceeds $n$ as soon as $t = \Theta_k(n^{1/(k-1)})$. Thus this polynomial-interpolation rank obstruction cannot improve the leading constant $\frac{1}{(k-1)!}$ in $q \ge 1 + \binom{n-2}{k-1}$, let alone raise the exponent of $n$.
2. **Eliminating the $c = 10/9$ factor down to $c = 1$ for even $q$ in $n \le \binom{t+3}{2}$.** Although our search over $r \le 14, m \le 21$ found zero Case-3 solutions with $\binom{t+3}{2} < n \le \binom{j+2}{2}$, proving no such solution exists reduces to showing that the generalized Pell equation $(4b D + 1)^2 - 2(4b \cdot 2^m)^2 = 1 - 8(t+1)$ has no solutions with $t + 1 \approx \sqrt{2b D} \approx \sqrt{n}$, i.e., ruling out extraordinarily close rational approximations of $\{2^m \sqrt{2}\}$ to $1 + \frac{1}{4b}$. This is a Diophantine barrier well beyond elementary $2$-adic valuation arguments.
3. **Proving a sublinear bound $|S| = o(q)$ for the quadratic-extension Pavese–Riet characteristic-two family.** Averaging over all valid $(s, t)$ pairs yields $\Theta(q^3)$ concurrent 6-tuples (and full concurrency enumeration at $q = 16$ reveals $432$ concurrent 6-tuples across all $x$-$\lambda$-coefficients, including $28$ multiplicity-$4$ points, reducing $|S|_{\max}$ to $9 = 0.5625 q$). However, any first-moment / vertex-cover argument on $6$-uniform hyperedges cannot beat $|S| \le \frac{5}{6} q$, and proving $|S| = o(q)$ requires a genuine $6$-uniform hypergraph Turán / supersaturation or algebraic-incidence theorem for this family — which we could not establish.
4. **Extending the rational-tangent bound to characteristic-2 quadratic-conjugate tangents.** For $u, v \in U_{q+1}$, $s = u + v \ne 0$ satisfies $s^q = s/p$, so $p = s^{1-q}$ is uniquely determined by $s$; hence each nonzero sum $s$ corresponds to at most one pair $\{u, v\} \subseteq U_{q+1}$. In odd characteristic, $s = 0$ still gives $(q+1)/2$ concurrent antipodal pairs (yielding Claim 3's $|S| \le (q+5)/2$), whereas in characteristic $2$, $s = 0$ cannot occur for distinct $u \ne v$, so the fixed-$s$ pencil gives no obstruction at all (even though computation at $q = 8$ shows $\ge 3$ concurrent triples still occur for every $\gamma \in \mathbb{F}_{64}$).

## Publication Triage

Evaluating the combined body of results across `2026-12-12-codex-new-r1-e.md`, `2026-12-13-codex-scheduled.md`, and this attempt against the *IEEE Transactions on Information Theory* bar:

- **Correctness:** **5 / 5** (all proofs audited and complete; exact computational checks pass; note that any future manuscript would first require kernel-verified Lean 4 formalization under `lean/InfoTheory/PaperProofs/` per the Lean gate).
- **Novelty:** **3.5 / 5** (the general-$k$ reciprocal-product polynomial interpolation theorem, the Kloosterman vertex-disjoint 6-tuple construction doubling the Pavese–Riet quadratic-extension loss, and the exact $q^*(6..9, 3, 3)$ table are genuinely new technical contributions; the twisted-cubic chord/tangent bounds partially overlap with Eriksson's 2026 full-set obstructions).
- **Significance:** **2.5 / 5** (the main $\Omega(n^2)$ vs $O(n^3)$ gap — and even the leading constant $\frac{1}{2}$ in $q \ge 1 + \binom{n-2}{2}$ for general $[n, 3]_q$ $\mathrm{MDS}(3)$ codes — remains completely untouched; the interpolation lower bound is an additive lower-order $+\Omega_k(n^{1/(k-1)})$ term; and $|S| \le \frac{7}{8} q$ still leaves linear-size subsets $n = \Theta(q)$, hence $Q = q^2 = O(n^2)$, open inside the Pavese–Riet char-2 family).
- **Exposition:** **4 / 5** (clean, short, self-contained finite-field and algebraic proofs).

**Strongest Case for Rejection:** A strict *IEEE T-IT* referee would argue that this package collects three modest, loosely connected partial observations rather than resolving a central question: (1) adding $\Omega(\sqrt{n})$ to $\frac{1}{2} n^2$ (or $\Omega_k(n^{1/(k-1)})$ to $\binom{n-2}{k-1}$) does not improve even the leading constant of the known lower bound, and on conics it is already superseded by Feneux–Neri–Santonastaso's $n^2 - 7n + 11$; (2) ruling out $q/8$ points of a single quadratic-extension twisted-cubic projection does not rule out achieving $Q = O(n^2)$ via a constant-density subset of that same family; and (3) exact field-size minima for $n \le 9$ are computational benchmarks that do not settle the asymptotic order of $q^*(n, 3, 3)$.

**Recommendation:** **`HOLD / DO NOT PAPER`** (borderline *IEEE T-IT* Correspondence/Note; currently below the clean `>= 3` Significance bar for standalone publication). **Promotion triggers:** promote to a Correspondence/Note (suggested slug: `homds3-interpolation-obstructions`, after Lean 4 formalization) if follow-up work achieves at least one of: (a) a strict leading-constant improvement $q^*(n, 3, 3) \ge (\frac{1}{2} + \varepsilon) n^2$ for unrestricted $[n, 3]_q$ $\mathrm{MDS}(3)$ codes; (b) a sublinear bound $|S| = o(q)$ ruling out $O(n^2)$ field size in the quadratic Pavese–Riet family (or across all quadratic-extension twisted-cubic projections); or (c) an explicit sub-cubic construction $q^*(n, 3, 3) = o(n^3)$.

## References

- Prior attempts consulted: `2026-12-12-codex-new-r1-e.md`, `2026-12-13-codex-scheduled.md`, `code/check_projection_and_witnesses.py`, `code/exhaust_small_arcs.cpp`.
- R. M. Roth, "Higher-order MDS codes," *IEEE Trans. Inf. Theory*, vol. 68, no. 12, pp. 7798–7816, Dec. 2022.
- J. Brakensiek, S. Gopi, and V. Makam, "Generic Reed–Solomon codes achieve list-decoding capacity," *Proc. STOC*, 2023.
- J. Brakensiek, M. Dhar, and S. Gopi, "Improved field size bounds for higher order MDS codes," *IEEE Trans. Inf. Theory*, vol. 70, no. 10, pp. 6950–6960, Oct. 2024 (arXiv:2212.11262).
- O. Alrabiah, Z. Guo, V. Guruswami, R. Li, and Z. Zhang, "Random Reed–Solomon codes achieve list-decoding capacity with linear-sized alphabets," arXiv:2304.09445, 2023/2025.
- J. Brakensiek and V. Guruswami, "Maximal recoverability: A nexus of coding theory," arXiv:2602.22042, 2026.
- Z. L. Nagy and Zs. Weiner, "Extremal secant size distributions in projective planes," arXiv:2610.28541, 2026.
- F. Pavese and A.-E. Riet, "Higher order MDS codes from normal rational curves," arXiv:2611.41680, 2026.
- E. Feneux, A. Neri, and P. Santonastaso, "Explicit higher order MDS codes of dimension three in every characteristic," arXiv:2612.07795, 2026.
- R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge Univ. Press, 1997 (Theorem 5.45, Weil bound for Kloosterman sums).
- L. Carlitz, "Kloosterman sums and finite field extensions," *Acta Arith.*, vol. 16, pp. 179–193, 1969.
- S. Ball, "On sets of vectors of a finite vector space in which every subset of basis size is a basis," *J. Eur. Math. Soc.*, vol. 14, no. 3, pp. 733–748, 2012.

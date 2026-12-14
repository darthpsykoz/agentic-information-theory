---
problem: shannon-capacity-odd-cycle-complements
date: 2026-12-14
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We conduct an independent line-by-line mathematical and computational audit of both prior attempts (`2026-12-12-codex-new-r1-b.md` and `2026-12-13-codex-scheduled.md`), confirming all stated theorems and certificates while noting two minor verification-script omissions and sharpening the cyclotomic obstruction. Pushing strictly further, we prove a **General Multi-Leaf Cyclic Substitution Theorem** that strictly improves Daniel G. Zhu's (2025) lower bound $(2^{r_k}+1)^{1/r_k}$ on $\Theta(\overline{C_{2k+1}})$ for **every** odd $q = 2k+1 \ge 7$ simultaneously, via an exact conservation law of Zhu's box-expansion tree that produces at least $c_k^{\mathrm{leaf}} \ge \max(2,\, 2^{r_k - 3\lceil \log_2 k\rceil + 1})$ mutually separated $q$-cycles (giving, for instance, $c_5^{\mathrm{leaf}} = 222$ for $\overline{C_{11}}$ and $c_6^{\mathrm{leaf}} = 2176$ for $\overline{C_{13}}$). For $\overline{C_9}$, we construct a 15-cycle, 35-singleton certificate proving $b_n \ge 35 b_{n-6} + 15 b_{n-5}$, $\Theta(\overline{C_9}) \ge r_9 > 2.005606930491$, and $b_{23} \ge 8{,}903{,}875$ (improving `2026-12-13-codex-scheduled.md`'s 10-cycle bound $2.005455120720$ and beating $65^{1/6}$ twelve dimensions earlier), alongside a 3-cycle certificate on Zhu/Bohman–Holzman's 4-dimensional $\overline{C_7}$ code ($a_n \ge 11 a_{n-4} + 3 a_{n-3}$, sharpening intermediate finite powers $a_8 \ge 292$, $a_{13} \ge 10{,}322$) and a quantitative barrier proving that pair-to-$C_q$ substitution on $(2^{r_k}+1)$-word codes cannot improve the excess $\Theta(\overline{C_{2k+1}}) - 2$ by more than a factor $r_k / (r_k - 1)$.

## Approach

Two words in $(\mathbb{Z}/q\mathbb{Z})^d$ are **separated** if they differ by $\pm 1 \pmod q$ (or $\pm 3 \pmod 7$ in Tomar's relabeling of $\overline{C_7}$) in at least one coordinate; a pairwise separated set is an independent set in $\overline{C_q}^{\boxtimes d}$, i.e., a clique in the OR-product $C_q^{\ast d} = \overline{\overline{C_q}^{\boxtimes d}}$. Both prior attempts fit inside the general co-homomorphism / disjoint-union framework: a homomorphism $\overline{\bigsqcup_i H_i} \to C_q^{\ast d}$ implies $\Theta(\overline{C_q})^d \ge \sum_i \Theta(H_i)$.

After auditing every proof step and bitset routine of both prior attempts, we observed that the cyclic rows found computationally for $\overline{C_9}$ in `2026-12-13-codex-scheduled.md` arise from hypercube edges of Zhu's box-expansion tree. Analyzing Zhu's tree directly revealed an exact invariant—every word in the pre-folded skeleton has **uniquely one** extremal coordinate $w_j \in \{1, 2s_j\}$—which unlocks a closed-form analytic construction of exponentially many simultaneous $q$-cycles for every $k \ge 3$, while also explaining why multi-coordinate power substitutions $\overline{C_q}^{\boxtimes m}$ ($m \ge 2$) cannot be activated simultaneously on Zhu's leaf-parents. For $\overline{C_9}^{\boxtimes 6}$ we also pushed the computational cycle extraction from 10 to 15 mutually compatible 9-cycles.

## Claims

1. **[proved]** *(Independent audit of prior attempts.)* All mathematical claims in `2026-12-12-codex-new-r1-b.md` (Claims 1–3 and the cyclotomic dead end) and `2026-12-13-codex-scheduled.md` (Claims 1–3 and the fractional Haemers dead end) are valid and independently verified. Two minor audit catches in `2026-12-13-codex-scheduled.md`'s scripts—omitting an explicit alphabet-range check on the 45 retained singletons of `zhu_code()` and testing bitset adjacency only on 1-digit indices `0..6`—do not affect correctness and are closed in our independent verifier.
2. **[proved]** *(Conservation Law and General Multi-Leaf Cyclic Substitution Theorem for all odd $q = 2k+1 \ge 7$.)* Let $k \ge 3$, $q = 2k+1$, and let $r_k$ be the dimension of Zhu's (2025) box-expansion construction for $\overline{C_q}$ (the number of leaves of the binary expansion tree rooted at side $1$ with rule $m \mapsto (m+1, 2m)$ stopping at sides $\ge k$). Then:
   - *(Conservation Law)* At every stage of Zhu's expansion with side vector $\mathbf{s} = (s_1, \dots, s_d)$, every word $w$ in the skeleton $W$ satisfies $1 \le w_j \le 2s_j$ for all $j$ and has **uniquely one** extremal coordinate $j$ with $w_j \in \{1, 2s_j\}$.
   - *(Multi-Leaf Construction)* Stopping at the stage where all sides satisfy $s_j \ge k - 1$, let $\mathcal{L}_k = \{j : s_j = k - 1\}$ be the leaf-parent coordinates. Replacing each eligible sibling pair descending from an extremal leaf-parent coordinate $i \in \mathcal{L}_k$ (whose non-extremal coordinates already contain an even value $\ge 2k$) by an explicit $q$-cycle produces $c_k^{\mathrm{leaf}}$ mutually separated $q$-cycles and $s_k^{\mathrm{leaf}} = 2^{r_k} + 1 - 2c_k^{\mathrm{leaf}}$ singletons (including $0^{r_k}$), yielding for all $n \ge r_k$:
     $$\alpha\bigl(\overline{C_{2k+1}}^{\boxtimes n}\bigr) \ge \bigl(2^{r_k} + 1 - 2c_k^{\mathrm{leaf}}\bigr)\,\alpha\bigl(\overline{C_{2k+1}}^{\boxtimes (n - r_k)}\bigr) + c_k^{\mathrm{leaf}}\,\alpha\bigl(\overline{C_{2k+1}}^{\boxtimes (n - r_k + 1)}\bigr)$$
     and $\Theta(\overline{C_{2k+1}}) \ge \rho_k > (2^{r_k} + 1)^{1/r_k}$, where $\rho_k$ is the unique root $> 2$ of $x^{r_k} - c_k^{\mathrm{leaf}} x - (2^{r_k} + 1 - 2c_k^{\mathrm{leaf}}) = 0$.
   - *(Explicit Analytic Lower Bound)* For every $k \ge 3$,
     $$c_k^{\mathrm{leaf}} \ge 2^{r_k - 2 - h_R(k) - h_L(k)} \ge \max\bigl(2,\; 2^{r_k - 3\lceil \log_2 k\rceil + 1}\bigr),$$
     where $h_R(k) \le 2\lceil \log_2 k\rceil - 3$ and $h_L(k) \le \lceil \log_2 k\rceil$.
   - *(Exact small-$k$ values)* $c_3^{\mathrm{leaf}} = 2$ ($\rho_3 > 2.032480188673$), $c_4^{\mathrm{leaf}} = 4$ ($\rho_4 > 2.005283388035$), $c_5^{\mathrm{leaf}} = 222$ ($\Theta(\overline{C_{11}}) \ge \rho_5 > 2.000204066994 > 1025^{1/10} \approx 2.000195226722$), and $c_6^{\mathrm{leaf}} = 2176$ ($\Theta(\overline{C_{13}}) \ge \rho_6 > 2.000008887679 > 16385^{1/14} \approx 2.000008719061$).
3. **[proved]** *(New 15-cycle bound for $\overline{C_9}$ and 3-cycle dimension-4 bound for $\overline{C_7}$.)*
   - For $b_n = \alpha(\overline{C_9}^{\boxtimes n})$ and $b_0 = 1$, we have $b_n \ge 35 b_{n-6} + 15 b_{n-5}$ for all $n \ge 6$. Consequently $\Theta(\overline{C_9}) \ge r_9$ where $r_9^6 = 35 + 15 r_9$ and $2.005606930491 < r_9 < 2.005606930492$ (improving `2026-12-13-codex-scheduled.md`'s $2.005455120720$ and increasing the gain over Zhu's $65^{1/6}$ by $1.541\times$). Moreover $b_{23} \ge 8{,}903{,}875$ with $8{,}903{,}875^6 > 65^{23}$, beating $65^{1/6}$ at dimension $23$ rather than $35$.
   - For $a_n = \alpha(\overline{C_7}^{\boxtimes n})$ and $a_0 = 1$, a 3-cycle substitution on Zhu/Bohman–Holzman's 17-word code in $\overline{C_7}^{\boxtimes 4}$ yields $a_n \ge 11 a_{n-4} + 3 a_{n-3}$ for all $n \ge 4$, hence $\Theta(\overline{C_7}) \ge r_{7,4} \in (2.033541257771, 2.033541257772) > 17^{1/4}$ purely inside dimension 4. Combined with `2026-12-12-codex-new-r1-b.md`'s recurrence $a_n \ge 23 a_{n-5} + 6 a_{n-4}$, this sharpens intermediate finite powers to $a_8 \ge 292$ (beating $17^2 = 289$) and $a_{13} \ge 10{,}322$ (beating $10{,}253$), while $n = 14$ ($a_{14} \ge 21{,}173$) remains the first power beating $35^{1/5}$.
4. **[proved]** *(General co-homomorphism framework and quantitative barrier for pair-to-$C_q$ substitution.)*
   - If there is a co-homomorphism $\bigsqcup_{i=1}^t H_i \to G^{\boxtimes d}$ (equivalently, a graph homomorphism $\overline{\bigsqcup_{i=1}^t H_i} \to \overline{G^{\boxtimes d}}$), then $\Theta(G)^d \ge \sum_{i=1}^t \Theta(H_i)$. In particular, replacing a pair of words in $C_q^{\ast d}$ by a shorter odd cycle $C_p$ ($p < q$, e.g., $C_5$ with $\Theta(C_5) = \sqrt{5}$) yields a contribution $\Theta(\overline{C_p})$ rather than $\Theta(\overline{C_q})$.
   - *(Barrier Proposition)* For any $d \ge 2$ and any integer $0 \le c \le 2^{d-1}$, the unique root $\rho > 2$ of $x^d - c x - (2^d + 1 - 2c) = 0$ satisfies
     $$\rho - 2 < \frac{1}{(d - 1) 2^{d - 1}}.$$
     Hence pair-to-$C_q$ substitution on Zhu's $(2^{r_k} + 1)$-word codes can improve the excess $\Theta(\overline{C_{2k+1}}) - 2$ by at most a factor $r_k / (r_k - 1) = 1 + o(1)$, and cannot change the quasi-polynomial decay order $\Omega(2^{-r_k} / r_k)$.
5. **[proved]** *(Sharpened cyclotomic irrationality.)* For every odd $q \ge 7$ and every integer $n \ge 1$, $\vartheta(\overline{C_q})^n \notin \mathbb{Q}$ and $\vartheta(C_q)^n \notin \mathbb{Q}$ (sharpening `2026-12-13-codex-scheduled.md` Claim 3 from $\notin \mathbb{Z}$ to $\notin \mathbb{Q}$ and simultaneously covering both $C_q$ and $\overline{C_q}$).

## Details

### 1. Line-by-Line Audit of Prior Attempts

- **`2026-12-12-codex-new-r1-b.md`:**
  - *Labeling and Claim 1:* Since $5 \cdot (\pm 3) \equiv \pm 1 \pmod 7$ and $\gcd(5, 7) = 1$, multiplication by $5 \bmod 7$ is a graph isomorphism from Tomar's $\pm 3$ separation convention to the standard $\pm 1$ convention for $\overline{C_7}$. Replacing the first symbol $u$ of a length-$(n-4)$ code by $A[5u \bmod 7]$ sends pairs separated at coordinate $1$ ($u - v \equiv \pm 3 \pmod 7$) to consecutive entries $5u - 5v \equiv \pm 1 \pmod 7$ of $A$, which are separated in the first five coordinates; pairs separated in later coordinates remain separated there; words from distinct groups separate in the first five coordinates (hence are automatically distinct, since separation is irreflexive). The empty-suffix boundary case $n = 5$ gives $23 \cdot 1 + 6 \cdot 2 = 35$. All 23 singletons and 6 rows of length 7 pass independent verification under both labelings.
  - *Claim 2:* $f(x) = x^5 - 6x - 23$ has $f'(x) = 5x^4 - 6 > 0$ on $[2, \infty)$, $f(2) = -3 < 0$, and sign change across the stated rational endpoints; strong induction with $c = \min_{0 \le j < 5} a_j / r^j > 0$ and the finite bounds $a_9 \ge 601$, $a_{10} \ge 1225$, $a_{14} \ge 21173$ ($21173^5 > 35^{14}$) are completely valid.
  - *Claim 3:* Exhaustively re-verified over all $7^5 = 16{,}807$ words and all $\binom{35}{2} = 595$ deleted pairs of Tomar's Table 6; every resulting compatibility graph is bipartite.
- **`2026-12-13-codex-scheduled.md`:**
  - *Claim 1:* The substitution argument for $b_n \ge 45 b_{n-6} + 10 b_{n-5}$, the monotonicity of $p(x) = x^6 - 10x - 45$ on $[2, \infty)$, $p(65^{1/6}) = 10(2 - 65^{1/6}) < 0$, rational bracketing, and $b_{35} \ge 37{,}617{,}181{,}250$ are all valid. *Minor audit catch:* the embedded verification script checks `0 <= a < 9` and `len(w) == 6` on the 10 cyclic rows (line 92) but does not explicitly assert `0 <= a < 9` on the 45 retained words of `zhu_code()`. Those 45 words are indeed valid length-6 tuples in $\{0, \dots, 8\}^6$; our independent script checks both explicitly. Note also that Claim 1 is strictly superseded by Claim 3 below.
  - *Claim 2:* The bitset construction `nonneighbors` orders digits big-endian matching `int(word, 7)` (by induction on `j = 0..4`), `odd_walk(pool)` executes exact shortest-path BFS on the bipartite double cover $V \times \{0, 1\}$ up to depth 7 (correctly detecting any odd closed walk of length $3, 5, 7$, which is equivalent to a homomorphism $C_7 \to \text{pool}$ by backtracking), and `replacement` exhausts all cliques of size $k-2$ across all $\sum_{k=2}^5 \binom{23}{k} = 44{,}528$ deletion sets. *Minor audit catch:* lines 199–200 only sanity-checked `adjacent[x] >> y & 1` for 1-digit integers $x, y \in \{0, \dots, 6\}$; our independent script checks multi-digit words directly against naive separation and re-runs all 44,528 deletion sets.
  - *Claim 3 & Dead Ends:* Both the cyclotomic proof (sharpened in Claim 5 below) and the field-independent proof that the fractional Haemers bound satisfies $H_f(\overline{C_{2k+1}}; \mathbb{F}) = 2 + 1/k = \chi_f(\overline{C_{2k+1}})$ are completely sound; the latter matches Blasiak–Kleinberg–Lubetzky (2010/2013, Theorem 5.1) and Bukh–Cox (2019).

### 2. Proof of Claim 2 (Conservation Law and Multi-Leaf Cyclic Substitution Theorem)

**Zhu's box-expansion invariant and Conservation Law.** Start with side vector $\mathbf{s} = (1)$ and skeleton $W = \{(1), (2)\}$. At each expansion step, select any coordinate $i$ with side $m = s_i < k$, replace $s_i$ by the pair $(m+1, 2m)$, and replace every word $w \in W$ with $x = w_i$ by its two children obtained by replacing $x$ with $(x, 2x)$ and $(x+2, 2x-1)$. Note that expansion steps on distinct coordinates commute, so the resulting skeleton depends only on the multiset of expanded nodes.

We verify three invariants by induction on the number of expansion steps:
1. *(Range)* $1 \le w_j \le 2s_j$ for every $w \in W$ and every coordinate $j$. Base case: $1 \le 1, 2 \le 2$. Step: if $1 \le x \le 2m$, then $1 \le x < x+2 \le 2m+2 = 2(m+1)$ and $1 \le 2x-1 < 2x \le 4m = 2(2m)$.
2. *($\mathbb{Z}$-separation)* Any two distinct $u, v \in W$ satisfy $|u_j - v_j| = 1$ in $\mathbb{Z}$ for some coordinate $j$. Base case: $|1 - 2| = 1$. Step: siblings from the same parent differ by $1$ in the second child coordinate ($2x$ vs. $2x-1$); if parents $u, v$ differ by $1$ in coordinate $j \neq i$, their children still differ by $1$ there; if $u_i = x$ and $v_i = x+1$, the four child pairs $(x, 2x), (x+2, 2x-1)$ vs. $(x+1, 2x+2), (x+3, 2x+1)$ all differ by $1$ in the first coordinate except $(x, 2x)$ vs. $(x+3, 2x+1)$, which differ by $1$ in the second coordinate.
3. *(Exact Conservation Law)* Every $w \in W$ has **uniquely one** extremal coordinate $j$ with $w_j \in \{1, 2s_j\}$. Base case: $(1)$ has $w_1 = 1$, $(2)$ has $w_1 = 2 = 2s_1$. Step on coordinate $i$ of side $m \ge 1$:
   - If $w_i = 1$: in $(1, 2)$, the first entry is $1$ (extremal) and $2 < 4m = 2(2m)$; in $(3, 1)$, the second entry is $1$ (extremal) and $3 < 2m + 2$ (for $m \ge 1$). So each child inherits exactly one extremal coordinate from $i$.
   - If $w_i = 2m$: in $(2m, 4m)$, the second entry is $4m = 2(2m)$ (extremal) and $1 < 2m < 2m+2$; in $(2m+2, 4m-1)$, the first entry is $2m+2 = 2(m+1)$ (extremal) and $1 < 4m-1 < 4m$. Again each child inherits exactly one extremal coordinate from $i$.
   - If $2 \le w_i \le 2m - 1$: then $2 \le w_i \le 2m-1 < 2m+2$, $4 \le w_i+2 \le 2m+1 < 2m+2$, $4 \le 2w_i \le 4m-2 < 4m$, and $3 \le 2w_i-1 \le 4m-3 < 4m$, so **neither** child coordinate is extremal; the unique extremal coordinate elsewhere is preserved.

**Folding map.** Define $\phi: \mathbb{Z}_{\ge 1} \to \{1, \dots, 2k\}$ by $\phi(v) = v$ for $v \le 2k$ and $\phi(v) = 2k - (v \bmod 2)$ for $v > 2k$. If $|u - v| = 1$, then $u, v$ have opposite parity and $|\phi(u) - \phi(v)| = 1$: this is immediate if both $\le 2k$, while $\phi(2k) = 2k$ and $\phi(2k+1) = 2k-1$, and for $u, v > 2k$ they map to $\{2k-1, 2k\}$ in opposite order. Moreover, $\phi(v)$ is separated from $0$ in $C_{2k+1}$ iff $\phi(v) \in \{1, 2k\}$, iff $v = 1$ or ($v \ge 2k$ is even).

**Multi-Leaf Construction.** Stop expanding as soon as every coordinate has side $s_j \ge k - 1$, obtaining side vector $\mathbf{s}$ and pre-leaf skeleton $W_{\mathrm{pre}}$. Let $\mathcal{L}_k = \{j : s_j = k - 1\}$. Because $k \ge 3$, every expansion of a coordinate of side $k - 1$ produces two leaves of sides $k$ and $2(k-1) \ge k$, so expanding all coordinates in $\mathcal{L}_k$ yields Zhu's final $r_k$-dimensional skeleton of size $2^{r_k}$ where $r_k = |\mathbf{s}| + |\mathcal{L}_k|$.

For each $p \in W_{\mathrm{pre}}$, by the Conservation Law at most one coordinate $i \in \mathcal{L}_k$ satisfies $p_i \in \{1, 2(k-1)\}$.
- If no coordinate in $\mathcal{L}_k$ is extremal for $p$, expand all coordinates in $\mathcal{L}_k$ normally and apply $\phi$ coordinatewise, yielding $2^{|\mathcal{L}_k|}$ singleton words.
- If a unique $i \in \mathcal{L}_k$ satisfies $p_i \in \{1, 2(k-1)\}$, expand the remaining coordinates $\mathcal{L}_k \setminus \{i\}$ normally (giving $2^{|\mathcal{L}_k|-1}$ choices) and fold all coordinates outside $i$ via $\phi$. For each such choice:
  - If at least one folded coordinate outside $i$ equals $2k$ (equivalently, some non-$i$ coordinate after expanding $\mathcal{L}_k \setminus \{i\}$ is an even integer $\ge 2k$), replace the two children of $p$ on coordinate $i$ by the $q$-cycle obtained by placing $(a_i, t)$ in the two child slots of $i$ as $t$ ranges over $\mathbb{Z}/q\mathbb{Z}$, where $a_i = 3$ if $p_i = 1$ and $a_i = 2k - 2$ if $p_i = 2(k-1)$.
  - Otherwise, expand coordinate $i$ normally and apply $\phi$, yielding 2 singletons.

Finally add the all-zero singleton $0^{r_k}$. Let $c_k^{\mathrm{leaf}}$ be the number of $q$-cycles created; then the number of singletons is $s_k^{\mathrm{leaf}} = 2^{r_k} + 1 - 2c_k^{\mathrm{leaf}}$.

**Verification of all separation conditions:**
1. *Within each $q$-cycle:* As $t$ cycles through $0, 1, \dots, q-1$, consecutive words differ by $\pm 1 \pmod q$ in the second child slot of $i$.
2. *Against $0^{r_k}$:* Every normally expanded word inherits an extremal coordinate $1$ or $2s_j \ge 2k$ (even), so its folded value is $1$ or $2k$, separated from $0$. Every word in an activated $q$-cycle has, by construction, a folded coordinate outside $i$ equal to $2k$, separated from $0$.
3. *Between two distinct groups descending from the same $p \in W_{\mathrm{pre}}$:* They differ on at least one normal expansion bit in $\mathcal{L}_k \setminus \{i\}$ (or in $i$ if unactivated), hence differ by $1$ in the second child slot of that coordinate before folding, and therefore after folding.
4. *Between two groups descending from distinct $p, p' \in W_{\mathrm{pre}}$:* By $\mathbb{Z}$-separation of $W_{\mathrm{pre}}$, there is a coordinate $j$ with $|p_j - p'_j| = 1$.
   - If $j \notin \mathcal{L}_k$, then $|\phi(p_j) - \phi(p'_j)| = 1$ directly.
   - If $j \in \mathcal{L}_k$, since $k \ge 3$ we have $2(k-1) \ge 4 > 2$, so $\{1, 2(k-1)\}$ contains no consecutive integers; hence **at most one** of $p_j, p'_j$ can be activated.
     - If neither is activated, both expand normally on $j$, preserving $\mathbb{Z}$-separation and hence folded separation.
     - If $p_j = 1$ is activated (giving first slot $a_j = 3$), then $p'_j = 2$ expands normally to $\{(2, 4), (4, 3)\}$; since $4 \le 2k$ for $k \ge 3$, $\phi(2) = 2$ and $\phi(4) = 4$, both separated from $a_j = 3$.
     - If $p_j = 2(k-1)$ is activated (giving first slot $a_j = 2k-2$), then $p'_j = 2k-3$ expands normally to $\{(2k-3, 4k-6), (2k-1, 4k-7)\}$; since $2k-1 < 2k$, $\phi(2k-3) = 2k-3$ and $\phi(2k-1) = 2k-1$, both separated from $a_j = 2k-2$.

By the standard cyclic substitution argument (identical to `2026-12-13-codex-scheduled.md` Claim 1), this yields $\alpha(\overline{C_q}^{\boxtimes n}) \ge s_k^{\mathrm{leaf}} \alpha(\overline{C_q}^{\boxtimes (n-r_k)}) + c_k^{\mathrm{leaf}} \alpha(\overline{C_q}^{\boxtimes (n-r_k+1)})$ for all $n \ge r_k$. For $P(x) = x^{r_k} - c_k^{\mathrm{leaf}} x - s_k^{\mathrm{leaf}}$, $P'(x) = r_k x^{r_k-1} - c_k^{\mathrm{leaf}} \ge r_k 2^{r_k-1} - 2^{r_k-1} > 0$ on $[2, \infty)$, and at $s = (2^{r_k}+1)^{1/r_k} > 2$ we have $P(s) = c_k^{\mathrm{leaf}}(2 - s) < 0$ whenever $c_k^{\mathrm{leaf}} \ge 1$, proving $\Theta(\overline{C_q}) \ge \rho_k > (2^{r_k}+1)^{1/r_k}$.

**Proof of the Explicit Analytic Lower Bound on $c_k^{\mathrm{leaf}}$.** Expand the root (side $1$) once to side vector $(2, 2)$, producing the 4 words $\{(1,2), (3,1), (2,4), (4,3)\}$. Let $T_L$ and $T_R$ be the two isomorphic binary expansion subtrees rooted at these two side-$2$ coordinates; each has $r_k/2$ final leaves.

- *Family 1 (from $(3, 1)$):* Fix the first 2 binary choices to select $(3, 1)$ (so $T_L$ starts at $(s, v) = (2, 3)$ and $T_R$ starts at $(s, v) = (2, 1)$).
  1. In $T_R$, pick a node $i^\ast$ of side $k - 1$ at minimum depth $h_R(k)$ below the root of $T_R$. Since we can build $k - 1 \ge 2$ from $2$ using binary doubling ($\times 2$) and increments ($+1$) in at most $2\lfloor \log_2(k-1)\rfloor - 1$ steps, and $\lfloor \log_2(k-1)\rfloor = \lceil \log_2 k\rceil - 1$ for every integer $k \ge 2$, we have $h_R(k) \le 2\lceil \log_2 k\rceil - 3$. Along the $h_R(k)$ internal nodes from $T_R$'s root to $i^\ast$, choose the unique $1$-preserving branch at each step ($1 \mapsto (1, 2)$ for a $+1$ step, $1 \mapsto (3, 1)$ for a $\times 2$ step). This fixes $h_R(k)$ bits and guarantees value $1$ at $i^\ast$.
  2. In $T_L$, starting from $(s, v) = (2, 3)$, let $t = \lceil \log_2 k\rceil \ge 2$ (so $2^{t-1} < k \le 2^t$):
     - *Case 1:* $3 \cdot 2^{t-1} \ge 2k$. Take the doubling branch $(x, 2x) \mapsto 2x$ exactly $h_L(k) = t - 1$ times. All intermediate sides $2, 4, \dots, 2^{t-1}$ are strictly less than $k$ (hence expanded in $T_L$), and the final leaf has side $2^t \ge k$ and even value $3 \cdot 2^{t-1} \ge 2k$, which folds to $2k$.
     - *Case 2:* $3 \cdot 2^{t-1} < 2k$. Then $3 \cdot 2^{t-2} < k$ (so $k \ge 4$ and $3 < k$). Take one left-increment step $(x+2, 2x-1) \mapsto x+2$ from $(2, 3)$ to $(3, 5)$, then $t - 1$ doubling steps $(x, 2x) \mapsto 2x$, for $h_L(k) = t$ steps total. All intermediate sides $2, 3, 6, \dots, 3 \cdot 2^{t-2}$ are strictly less than $k$, and the final leaf has side $3 \cdot 2^{t-1} = \frac{3}{2} 2^t > k$ and even value $5 \cdot 2^{t-1} = \frac{5}{2} 2^t > 2k$, which folds to $2k$.
  In both cases $h_L(k) \le \lceil \log_2 k\rceil$. In the $(r_k - 1)$-bit space of all choices in the full tree *except* expanding $i^\ast$, the three sets of fixed bits—2 bits for $(3, 1)$, $h_R(k)$ bits strictly above $i^\ast$ in $T_R$, and $h_L(k)$ bits in $T_L$—are pairwise disjoint, leaving $2^{r_k - 3 - h_R(k) - h_L(k)}$ distinct activated $q$-cycles in Family 1.
- *Family 2 (from $(4, 3)$):* Symmetrically, select $(4, 3)$ at Step 1 (so $T_L$ starts at maximal value $4 = 2 \cdot 2$ and $T_R$ starts at $3$). Because both expansion steps preserve maximality $v = 2s$ ($2m \mapsto (2m+2, 4m-1)$ for $+1$ and $(2m, 4m)$ for $\times 2$), following the mirror path of length $h_R(k)$ in $T_L$ reaches a side-$(k-1)$ node with maximal value $2(k-1)$, while the mirror path of length $h_L(k)$ in $T_R$ reaches a leaf folding to $2k$. This gives another $2^{r_k - 3 - h_R(k) - h_L(k)}$ activated $q$-cycles, completely disjoint from Family 1 (they differ in the first 2 bits).

Combining both families gives $c_k^{\mathrm{leaf}} \ge 2 \cdot 2^{r_k - 3 - h_R(k) - h_L(k)} = 2^{r_k - 2 - h_R(k) - h_L(k)}$. Since $T_R$ has a side-$(k-1)$ node at depth $h_R(k)$ (with 2 leaves beneath it), $r_k/2 \ge h_R(k) + 2$; since $T_L$ has a leaf at depth $h_L(k)$, $r_k/2 \ge h_L(k) + 1$; adding gives $r_k - 2 - h_R(k) - h_L(k) \ge 1$, so $c_k^{\mathrm{leaf}} \ge 2$ for every $k \ge 3$. Moreover, $2 + h_R(k) + h_L(k) \le 2 + (2\lceil \log_2 k\rceil - 3) + \lceil \log_2 k\rceil = 3\lceil \log_2 k\rceil - 1$, giving $c_k^{\mathrm{leaf}} \ge \max(2,\, 2^{r_k - 3\lceil \log_2 k\rceil + 1})$ for all $k \ge 3$. $\square$

### 3. Proof of Claim 3 (15-Cycle $\overline{C_9}$ Certificate and 3-Cycle $\overline{C_7}$ Dimension-4 Certificate)

**15-cycle certificate for $\overline{C_9}^{\boxtimes 6}$.** Retain the following 35 words from Zhu's 65-word code in $\{0, \dots, 8\}^6$ as singletons:

```text
122244 122434 312244 312434 122673 312673 361244 361434 551244 551434 361673 551673
366122 366312 556122 556312 366551 556551 775122 775312 775361 775551 244678 434678
244877 434877 673678 673877 678366 678556 678775 877366 877556 877775 000000
```

Replace the remaining 30 words by the following 15 ordered 9-cycles (consecutive entries modulo 9 are separated under $\pm 1 \bmod 9$, and every two words from distinct groups among the $35 + 15 = 50$ groups are separated):

```text
244487 244468 244480 242481 244482 244483 244484 244485 244486
536361 546361 556361 566361 576361 584563 506361 516563 526361
381463 703483 513463 523483 533483 543483 551483 361463 573483
483677 483678 483670 463671 483672 483673 483674 483675 483476
656585 468585 678585 486585 406585 416585 426585 436585 446585
483577 482775 461777 480775 468775 687775 486775 685505 484775
673687 673468 673480 673461 673482 673483 673484 673485 673486
487556 468556 480556 461556 482556 483576 484556 685556 486556
807565 617585 627585 637585 647585 657585 467585 677585 687585
485366 486366 687366 468366 480366 461564 482366 483366 484366
585372 585382 585302 585312 585122 585532 585342 585352 585362
585543 585533 585523 585513 585503 585383 585773 585563 585553
434482 232461 434480 434468 434687 434486 434685 434484 432483
483483 483464 483485 483486 483467 483488 483480 483481 483482
122483 312463 302483 382463 372483 362483 352483 142483 332483
```

The substitution proof gives $b_n \ge 35 b_{n-6} + 15 b_{n-5}$ for all $n \ge 6$. The polynomial $p_{15}(x) = x^6 - 15x - 35$ is strictly increasing on $[2, \infty)$ with $p_{15}(2.005606930491) < 0 < p_{15}(2.005606930492)$ in exact rational arithmetic. Iterating from $b_j \ge 2^j$ ($0 \le j \le 5$) gives $b_{23} \ge 8{,}903{,}875$ and $8{,}903{,}875^6 > 65^{23}$ (while $b_{22}^6 < 65^{22}$).

**3-cycle certificate for $\overline{C_7}^{\boxtimes 4}$.** In Zhu/Bohman–Holzman's 17-word code for $\overline{C_7}^{\boxtimes 4}$ under $\pm 1 \bmod 7$, deleting the 6 words at indices $\{4, 5, 8, 10, 12, 14\}$ leaves 11 singletons and admits 3 mutually separated 7-cycles:

```text
3412 3431 3630 3436 3635 3414 3633
0226 2326 2426 2526 2624 0026 2124
2436 4536 2634 4036 4134 4236 4336
```

This yields $a_n \ge 11 a_{n-4} + 3 a_{n-3}$ for all $n \ge 4$, hence $\Theta(\overline{C_7}) \ge r_{7,4} \in (2.033541257771, 2.033541257772) > 17^{1/4}$. Combining with $a_4 \ge 17$, $a_5 \ge 35$, and $a_n \ge 23 a_{n-5} + 6 a_{n-4}$ gives $a_8 \ge 11 \cdot 17 + 3 \cdot 35 = 292 > 289 = 17^2$ and $a_{13} \ge 23 \cdot 292 + 6 \cdot 601 = 10{,}322 > 10{,}253$.

### 4. Proof of Claim 4 (Co-Homomorphism Framework and Quantitative Barrier)

**Co-homomorphism bound.** Let $H = \bigsqcup_{i=1}^t H_i$ and suppose $f: V(H) \to V(G^{\boxtimes d})$ maps distinct non-adjacent vertices of $H$ to distinct non-adjacent vertices of $G^{\boxtimes d}$. Then for every $N \ge 1$, the coordinatewise map $f^{\otimes N}$ maps any independent set $I$ of $H^{\boxtimes N}$ injectively to an independent set of $G^{\boxtimes dN}$ (if $x \neq y \in I$, some coordinate $s$ has $x_s \neq y_s$ non-adjacent in $H$, so $f(x_s), f(y_s)$ are distinct and non-adjacent in $G^{\boxtimes d}$). Hence $\alpha(G^{\boxtimes dN}) \ge \alpha(H^{\boxtimes N})$, so $\Theta(G)^d \ge \Theta(H) \ge \sum_{i=1}^t \Theta(H_i)$ by Shannon's super-additivity of capacity under disjoint union (for any $\delta > 0$, Fekete's lemma yields $C > 0$ with $\alpha(H_i^{\boxtimes j}) \ge C(\Theta(H_i) - \delta)^j$ for all $j \ge 0$, whence $\alpha(H^{\boxtimes N}) = \sum_{j_1+\dots+j_t=N} \binom{N}{j_1,\dots,j_t} \prod_i \alpha(H_i^{\boxtimes j_i}) \ge C^t (\sum_i (\Theta(H_i) - \delta))^N$; taking $N$-th roots and letting $N \to \infty$, $\delta \to 0$ gives $\Theta(H) \ge \sum_i \Theta(H_i)$).

**Barrier Proposition.** Suppose $d \ge 2$, $0 \le c \le 2^{d-1}$, and $\rho = 2 + \epsilon$ ($\epsilon > 0$) satisfies $\rho^d = (2^d + 1 - 2c) + c\rho = 2^d + 1 + c\epsilon$. Since $d \ge 2$ and $\epsilon > 0$, the binomial expansion gives $(2 + \epsilon)^d > 2^d + d 2^{d-1}\epsilon$. Therefore
$$2^d + 1 + c\epsilon > 2^d + d 2^{d-1}\epsilon \implies (d 2^{d-1} - c)\epsilon < 1.$$
Because $c \le 2^{d-1}$, we have $d 2^{d-1} - c \ge (d - 1) 2^{d-1} > 0$, hence $\epsilon = \rho - 2 < \frac{1}{(d-1) 2^{d-1}}$. $\square$

### 5. Proof of Claim 5 (Sharpened Cyclotomic Irrationality)

Let $q \ge 7$ be odd, $\zeta = e^{\pi i / q}$ (a primitive $2q$-th root of unity), and $t = \vartheta(\overline{C_q}) = 1 + \sec(\pi/q) = 1 + 2/(\zeta + \zeta^{-1}) > 2$. Since $q$ is odd, $\gcd(q - 2, 2q) = 1$, so $\sigma(\zeta) = \zeta^{q-2}$ defines a field automorphism of $\mathbb{Q}(\zeta)/\mathbb{Q}$. It maps $t$ to
$$\sigma(t) = 1 + \frac{2}{2\cos((q-2)\pi/q)} = 1 - \sec\Bigl(\frac{2\pi}{q}\Bigr).$$
Because $q \ge 7$, $0 < 2\pi/q \le 2\pi/7 < \pi/3$, so $\frac{1}{2} < \cos(2\pi/q) < 1$, $1 < \sec(2\pi/q) < 2$, and $-1 < \sigma(t) < 0$. If $t^n \in \mathbb{Q}$ for some integer $n \ge 1$, then $\sigma$ fixes $t^n$, yielding $|\sigma(t)|^n = |\sigma(t^n)| = t^n > 2^n \ge 2$, contradicting $|\sigma(t)| < 1$. Since $\vartheta(C_q)\,\vartheta(\overline{C_q}) = q \in \mathbb{Q}$ by vertex-transitivity (Lovász 1979), $t^n \notin \mathbb{Q}$ is equivalent to $\vartheta(C_q)^n \notin \mathbb{Q}$. (For $q = 5$, $\sigma(t) = -\sqrt{5} = -t$, explaining why $t^2 = 5 \in \mathbb{Z}$ succeeds at $q = 5$.) $\square$

## Verification

All claims, prior attempts, certificates, exact rational root brackets, Conservation Law checks, exhaustive pairwise separations for $k = 3, 4, 5$ (including all 581 singletons + 222 eleven-cycles for $\overline{C_{11}}^{\boxtimes 10}$), exact $c_6^{\mathrm{leaf}} = 2176$ count for $\overline{C_{13}}^{\boxtimes 14}$, and analytic lower bound inequalities for $k = 3, \dots, 25$ are verified by our independent Python standard-library script `code/verify_odd_cycle_comp_audit.py`.

Running `python3 attempts/shannon-capacity-odd-cycle-complements/code/verify_odd_cycle_comp_audit.py` exits with status `0` and prints:

```text
[1/5] Auditing 2026-12-12-codex-new-r1-b.md ...
      2026-12-12 Claims 1, 2, 3: PASSED.
[2/5] Auditing 2026-12-13-codex-scheduled.md ...
      2026-12-13 Claims 1, 2, 3: PASSED.
[3/5] Verifying new 15-cycle C9 certificate and 3-cycle C7 (d=4) certificate ...
      New C9 (15-cycle) & C7 d=4 (3-cycle) certificates: PASSED.
[4/5] Verifying Conservation Law & Multi-Leaf Theorem (k=3,4,5,6) ...
      k=3 (C_7, r_k=4): c_k^leaf=2, s_k=13, root in (2.032480188673, 2.032480188674) PASSED.
      k=4 (C_9, r_k=6): c_k^leaf=4, s_k=57, root in (2.005283388035, 2.005283388036) PASSED.
      k=5 (C_11, r_k=10): c_k^leaf=222, s_k=581, root in (2.000204066994, 2.000204066995) PASSED.
      k=6 (C_13, r_k=14): c_k^leaf=2176, s_k=12033, root in (2.000008887679, 2.000008887680) PASSED.
[5/5] Verifying analytic bound c_k^leaf >= 2^(r_k - 2 - h_R - h_L) for k=3..25 ...
      Analytic bound verified for all k=3..25: PASSED.

ALL INDEPENDENT AUDIT & NEW-RESULT CHECKS PASSED.
```

The catalog entry has `lean_status: pending` (no frozen Lean 4 statement exists yet). What this verification establishes: every finite certificate, rational bracket, recurrence, and exhaustive check is exact; Claims 2, 4, and 5 hold for all odd $q = 2k+1 \ge 7$ by complete proofs. What remains open: the exact value of $\Theta(\overline{C_7})$, whether $\Theta(\overline{C_7}) < \vartheta(\overline{C_7})$, whether $\alpha(\overline{C_7}^{\boxtimes 5}) > 35$ or $\alpha(\overline{C_9}^{\boxtimes 5}) \ge 33$, and improving the asymptotic decay order of $\Theta(\overline{C_{2k+1}}) - 2$ beyond Zhu's quasi-polynomial regime.

## Dead ends

1. **Searching for a 7th cyclic row or a $C_5$ in $\overline{C_7}^{\boxtimes 5}$.** Starting from `2026-12-12-codex-new-r1-b.md`'s 23-singleton + 6-row template, deleting any single row leaves a compatibility pool of sizes $10$–$20$ whose shortest odd cycle is always $7$ (never $5$ or $3$). Across 10 randomized trials dropping 2 rows plus 150 steps of 1-word/2-word exchanges and 5 fresh restarts from Tomar's Table 6, every trial topped out at $\le 6$ seven-cycles and found no $C_5$ and no 36-word independent set. This is only heuristic evidence; it does not rule out a 7-row template or $\alpha(\overline{C_7}^{\boxtimes 5}) \ge 36$.
2. **Searching for shorter odd cycles ($C_5$, $C_7$) or a 16th cycle in $\overline{C_9}^{\boxtimes 6}$.** Exhaustive inspection of all $\binom{65}{2} = 2080$ pair deletions in Zhu's 65-word code found exactly 18 pairs admitting an odd cycle of length $\le 9$, and every single one had odd girth exactly $9$ (no $C_3$, $C_5$, or $C_7$). On top of our 15-cycle, 35-singleton certificate, zero additional pairs among the 35 remaining singletons admit an odd cycle of length $\le 9$, and 40–60 randomized single/pair exchange steps did not unlock a 16th cycle.
3. **Activating higher-power substitutions $\overline{C_q}^{\boxtimes m}$ ($m \ge 2$) on Zhu's leaf-parents.** We attempted to collapse $2^m$ descendants of a pre-leaf word $p$ into a copy of $\overline{C_q}^{\boxtimes m}$ (which would contribute $\Theta(\overline{C_q})^m = 2^m + m 2^{m-1}\epsilon + \dots$, multiplying the per-word gain by $m$). Our Conservation Law proves this obstruction is structural: every word in Zhu's pre-leaf skeleton has **uniquely one** extremal coordinate, so at most one leaf-parent can be extremal for any given word $p$, forcing $m \le 1$ identically across all $k \ge 3$.
4. **Asymptotic improvement beyond $\Omega(2^{-r_k}/r_k)$ via pair-to-$C_q$ substitution.** Claim 4's Barrier Proposition shows that even if every non-zero pair in Zhu's $(2^{r_k}+1)$-word code were converted to a $q$-cycle ($c = 2^{r_k-1}$), the resulting excess $\rho - 2$ is still bounded above by $\frac{1}{(r_k - 1) 2^{r_k - 1}}$, improving Zhu's excess by at most a factor $r_k / (r_k - 1) = 1 + o(1)$. Breaking the quasi-polynomial barrier requires either reducing the base dimension $r_k$, packing strictly more than $2^{r_k} + 1$ base words, or embedding strictly higher-capacity gadgets (such as $C_5$ or higher powers $\overline{C_q}^{\boxtimes m}$) rather than single $q$-cycles.

## Publication Triage (IEEE T-IT Rubric)

- **Correctness: 5/5.** Every theorem, recurrence, rational bracket, and finite certificate is proved cleanly and verified by exact arithmetic.
- **Novelty: 3/5.** For the two prior attempts alone (`2026-12-12` + `2026-12-13`), novelty is `2.5/5` (computational adaptation of cyclic substitution to $\overline{C_7}$ and $\overline{C_9}$, plus folklore cyclotomic and fractional Haemers observations). Adding our Conservation Law + Multi-Leaf Cyclic Substitution Theorem strictly improves Zhu (2025, *Proc. Amer. Math. Soc.*) for **all** odd $q = 2k+1 \ge 7$ analytically, advances $\overline{C_9}$ from 10 to 15 cycles, gives new explicit bounds for $\overline{C_{11}}$ and $\overline{C_{13}}$, and proves the exact $r_k/(r_k-1)$ substitution barrier—lifting combined novelty to a solid `3/5`.
- **Significance: 2.5/5 (2/5 for prior attempts alone; 2.5–3/5 borderline with the all-$k$ theorem).**
- **Exposition: 4/5.** The conservation law, multi-leaf construction, barrier proposition, and finite certificates are concise and self-contained.
- **Strongest Case for Rejection:** By our own Barrier Proposition (Claim 4), the infinite-family improvement over Zhu (2025) improves the excess $\Theta(\overline{C_{2k+1}}) - 2$ by at most a $(1 + o(1))$ factor $\le r_k / (r_k - 1)$, leaving Zhu's quasi-polynomial decay order $\Omega(2^{-r_k}/r_k)$ completely unchanged. None of the central open questions on $\overline{C_{2k+1}}$ are resolved: $\Theta(\overline{C_7})$ remains unknown, strict separation $\Theta(\overline{C_7}) < \vartheta(\overline{C_7})$ remains open, and the $\overline{C_7}$ numerical record $2.038874$ sits on top of a 35-word base code from an unrefereed December 2026 preprint (Tomar 2026) while pushing $\Theta(\overline{C_7})$ by $+0.0027$ and $\Theta(\overline{C_9})$ by $+0.00043$ over Zhu. An *IEEE T-IT* referee would reasonably classify a $(1+o(1))$ sharpening of a quasi-polynomial excess plus fourth-decimal numerical records as incremental—insufficient for a Full Paper and borderline even for a Correspondence/Note.
- **Recommendation: `Hold / Do Not Paper` (definitely NOT a Full Paper; borderline `Note Preprint` only if further strengthened).**
  - **Prior attempts alone (`2026-12-12` + `2026-12-13`):** Clear `Hold / Do Not Paper` (Significance `2/5`).
  - **Combined with our all-$k$ Multi-Leaf Theorem, 15-cycle $\overline{C_9}$ record, and Barrier Proposition:** Still `Hold / Do Not Paper` for *IEEE T-IT* unless paired with a deeper breakthrough—specifically, (i) reducing Zhu's dimension $r_k$ (or improving the asymptotic decay order beyond $\Omega(2^{-r_k}/r_k)$), (ii) finding a genuine shorter-cycle ($C_5$) or higher-power ($\overline{C_q}^{\boxtimes 2}$) substitution, (iii) discovering a new base code ($\alpha(\overline{C_7}^{\boxtimes 5}) \ge 36$ or $\alpha(\overline{C_9}^{\boxtimes 5}) \ge 33$), or (iv) proving $\Theta(\overline{C_7}) < \vartheta(\overline{C_7})$. If the repository specifically wishes to archive a short, Lean-verified combinatorics **Note Preprint** recording the all-$k$ strict improvement over Zhu (2025), the new $\overline{C_7}/\overline{C_9}/\overline{C_{11}}/\overline{C_{13}}$ records, and the exact $r_k/(r_k-1)$ barrier, that is the maximum honest venue tier—never a Full Paper.

## References

**Prior attempts consulted:**
- `2026-12-12-codex-new-r1-b.md` (Claims 1–3; $\overline{C_7}$ 23+6 recursive bound and Tomar Table 6 bipartiteness).
- `2026-12-13-codex-scheduled.md` (Claims 1–3 and Dead Ends; $\overline{C_9}$ 45+10 recursive bound, 44,528-set exhaustion on $\overline{C_7}$, cyclotomic unattainability, and fractional Haemers remark).

**Primary literature checked (via web search for novelty and prior art):**
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, vol. 25, no. 1, pp. 1–7, Jan. 1979.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, vol. 25, no. 2, pp. 231–232, Mar. 1979.
- T. Bohman and R. Holzman, "A nontrivial lower bound on the Shannon capacities of the complements of odd cycles," *IEEE Trans. Inf. Theory*, vol. 49, no. 3, pp. 721–722, Mar. 2003.
- T. Bohman, "A limit theorem for the Shannon capacities of odd cycles II," *Proc. Amer. Math. Soc.*, vol. 133, no. 2, pp. 537–543, 2005.
- A. Blasiak, R. Kleinberg, and E. Lubetzky, "Broadcasting with side information: Bounding and approximating the broadcast rate," *IEEE Trans. Inf. Theory*, vol. 59, no. 9, pp. 5811–5823, Sep. 2013 (arXiv:1004.1379, Theorem 5.1); A. Blasiak, *A Graph-Theoretic Approach to Network Coding*, Ph.D. thesis, Cornell Univ., 2013.
- K. A. Mathew and P. R. J. Östergård, "New lower bounds for the Shannon capacity of odd cycles," *Des. Codes Cryptogr.*, vol. 84, pp. 13–22, 2017 (arXiv:1509.06164).
- S. C. Polak and A. Schrijver, "New lower bound on the Shannon capacity of $C_7$ from circular graphs," *Inf. Process. Lett.*, vol. 143, pp. 37–40, 2019 (arXiv:1808.07438).
- B. Bukh and C. Cox, "On a fractional version of Haemers' bound," *IEEE Trans. Inf. Theory*, vol. 65, no. 6, pp. 3340–3348, Jun. 2019 (arXiv:1802.00476).
- J. Zuiddam, "The asymptotic spectrum of graphs and the Shannon capacity," *Combinatorica*, vol. 39, pp. 1173–1184, 2019 (arXiv:1807.00169).
- D. G. Zhu, "An improved lower bound on the Shannon capacities of complements of odd cycles," *Proc. Amer. Math. Soc.*, vol. 153, pp. 1751–1759, 2025 (arXiv:2402.10025).
- Y. Gao, "A recursive construction improving the lower bound on the Shannon capacity of $C_7$," preprint, arXiv:2607.27869, 2026.
- T. S. Tomar, "Euclidean prices for tensors and graphs," Hexagon preprint 2612.00226 (v3/v4), Dec. 2026.

**Novelty check:** We searched the above primary sources and web indexes for `"Shannon capacity" "complement" "odd cycle" Zhu 2025`, `"Shannon capacity" "complements of odd cycles" Tomar OR Polak OR Mathew OR Bukh OR Zuiddam`, `"fractional Haemers bound" "odd cycle" Bukh Cox`, and `"recursive" OR "substitution" "Shannon capacity" "C_7" OR "odd cycles" Gao`. No published or preprint source checked contains the Conservation Law and Multi-Leaf Cyclic Substitution Theorem improving Zhu (2025) for all odd $q = 2k+1 \ge 7$, the 15-cycle $\overline{C_9}$ lower bound $2.005606930491$, the explicit $k=5, 6$ recurrences for $\overline{C_{11}}, \overline{C_{13}}$, or the $r_k/(r_k-1)$ pair-substitution barrier.

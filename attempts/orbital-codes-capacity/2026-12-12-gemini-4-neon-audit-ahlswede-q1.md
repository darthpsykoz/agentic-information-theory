---
problem: orbital-codes-capacity
date: 2026-12-12
attempter: gemini-4-neon
model: gemini-4-neon
type: survey
status: unverified
---

## Summary

**Verdict: VERIFIED (analytic proof mathematically sound; Lean 4 formalization incomplete).**

This file records a rigorous, adversarial line-by-line mathematical audit of the December 12 `full-solution-claim` [`2026-12-12-codex-serial-r1.md`](2026-12-12-codex-serial-r1.md), which claims a strong converse strictly below capacity for arbitrary binary 1-orbital codes on every nontrivial $\mathrm{BSC}(p)$ ($0 < p < 1/2$)—settling Ahlswede's Question 1 (1987) negatively and establishing $\mu^*(\mathrm{BSC}(p)) > 0$ for Question 2. Every step of the argument—together with every cited theorem from prior repository attempts (`2026-12-01`, `2026-12-03`, `2026-12-04`, `2026-12-06`) and external literature (Halasi–Liebeck–Maróti 2019, Corollary 1.3)—has been independently re-derived and stress-tested against adversarial group structures (product actions $A_k \wr S_r$, affine groups, iterated wreath products, mixed-width diagonal classes, arbitrary base-to-exterior couplings, and large-stabilizer/small-weight seeds). No mathematical gap or loophole was found. A small list of minor expository compressions (all routinely filled) and an observation that CFSG can be eliminated via Babai (1981/1982) are documented below.

## Approach

We decompose `2026-12-12-codex-serial-r1.md` into seven logical modules plus its auxiliary "Shorter Lean route for one sufficiently small $p$", independently verify each algebraic, combinatorial, and information-theoretic inequality, audit all four prior repository attempts on which it relies, check the exact dependency order of all constants for hidden circularity, and execute finite-group and numerical sanity checks on the key identities and rational interval certificates.

## Claims

1. **[proved]** *(Audit of Claims 1 and 2 of `2026-12-12-codex-serial-r1.md`.)* Modulo Halasi–Liebeck–Maróti (2019, Corollary 1.3) and the audited lemmas from `2026-12-01`, `2026-12-03`, `2026-12-04`, and `2026-12-06`, both Claim 1 (uniform rate gap for length-$n$ binary permutation orbits of minimum distance $> 3(\log_2 n)^2$ and $P_c \ge 1/2$) and Claim 2 (all-$p$ strong converse below $C(p)$ for unrestricted coordinate permutation groups and $\mu^*(\mathrm{BSC}(p)) \ge g(p) > 0$) are mathematically complete and valid.
2. **[proved]** *(Audit of the auxiliary small-$p$ route.)* Both the elementary $p = 1/256$ sphere-packing verification and the "Shorter Lean route for one sufficiently small $p$" (lines 101–107 of `2026-12-12-codex-serial-r1.md`)—including the pure combinatorial upper bound $|vG| \le 2^{n(1 - 4096^{-2})}$ for every solvable permutation group $G \le S_n$—are mathematically valid.
3. **[proved]** *(CFSG-free replacement.)* Halasi–Liebeck–Maróti (2019, Corollary 1.3) may be replaced by Babai's (1981, 1982) elementary CFSG-free primitive-group order bounds $\log_2 |H| = O(\sqrt{m}\log^2 m)$ (for uniprimitive and 2-transitive groups omitting $A_m$) without changing the proof structure, since $\frac{\log^2 u}{\sqrt{u}}$ remains dyadically summable.

## Details

All logarithms are base $2$ unless written $\ln$. Fix $0 < p < 1/2$, $C = 1 - h_2(p)$, $Z = 2\sqrt{p(1-p)}$, $L = \log_2(1/Z)$, and $x_0 = 4p(1-p)L = 2\delta_0 L < C$.

### 1. Audit of Basic Comparisons (Lines 27–31)

- **Subgroup monotonicity & coset size:** For $J \le G$, partitioning $G$ into right cosets $J\sigma_k$ (for the right action $(v\sigma)_i = v_{\sigma(i)}$) yields $P_c(vG) \le P_c(vJ)$ (genie revealing the right coset) and $|vG| = [G : \mathrm{Stab}_G(v)] = [G : J]|vJ|/[\mathrm{Stab}_G(v) : J \cap \mathrm{Stab}_G(v)] \le [G : J]|vJ|$, valid for arbitrary stabilizers.
- **Cartesian product factorization:** For $U = U_1 \times U_2$ on disjoint coordinate sets, $|U|P_c(U) = \sum_{y_1, y_2} \max_{x_1, x_2} W_1(y_1|x_1)W_2(y_2|x_2) = (|U_1|P_c(U_1))(|U_2|P_c(U_2))$.
- **Code enlargement inequality (crucial to Claim 2):** For nonempty $U \subseteq V$,
  $$|U| P_c(U) = \sum_y \max_{x \in U} W(y|x) \le \sum_y \max_{x \in V} W(y|x) = |V| P_c(V),$$
  so for $T \le Q$ (whence $wT \subseteq wQ$ and $|wQ| \le [Q:T]|wT|$), $P_c(wQ) \ge \frac{|wT|}{|wQ|} P_c(wT) \ge \frac{P_c(wT)}{[Q:T]}$. Airtight even with nontrivial stabilizers.
- **Pair distance test:** For $d \ge 1$, the BSC row overlap satisfies $\beta_d(p) = \sum_{y \in \{0,1\}^d} \min\{W^d(y|0^d), W^d(y|1^d)\} \ge 2p^d$ (already from $y \in \{0^d, 1^d\}$), so any distance-$d$ pair in an orbit yields $1 - P_c \ge \beta_d(p)/2 \ge p^d \ge p^d/2$.

**Status:** Airtight.

---

### 2. Audit of Bounded Coordinate Orbits, Eq. (1) (Lines 33–43)

Let $O_1, \dots, O_r$ be the coordinate orbits of $G$ on $\{1, \dots, n\}$, each of size $|O_i| \le s$. Let $U_i = v|_{O_i} G^{O_i} \subseteq \{0,1\}^{O_i}$, let $\pi_i : G \to \mathrm{Sym}(U_i)$ be the induced action on projected codewords, and let $F = \Pi(G) \le \prod_{i=1}^r \mathrm{Sym}(U_i)$ where $\Pi = (\pi_1, \dots, \pi_r)$.

1. **Factor order bound:** Since $\pi_i$ factors through $G \to G^{O_i} \le \mathrm{Sym}(O_i)$, $|\pi_i(F)| = |\pi_i(G)| \le |O_i|! \le s!$ (even though $|U_i|$ can exceed $s$). Moreover, $v\cdot g$ depends solely on $\Pi(g)$, so $vG = vF$, and for any $H_0 \le F$ and any $L_0 \le G$ with $\Pi(L_0) = H_0$, we have exact code equality $vL_0 = vH_0$.
2. **Chief-series marking:** Fix a chief series $1 = F_0 \triangleleft F_1 \triangleleft \dots \triangleleft F_t = F$. For each nonabelian chief factor $M/L$, the map $\bar{\pi}_i : M/L \to \pi_i(M)/\pi_i(L)$ is an $F$-equivariant surjection, so $\ker(\bar{\pi}_i) \trianglelefteq F/L$ is either $1$ or $M/L$ by chief minimality:
   - If $\pi_i(M) \ne \pi_i(L)$ (position $i$ marked), $\bar{\pi}_i$ is an isomorphism, hence $|M/L| \le |\pi_i(F)| \le s!$ and $|\mathrm{Aut}(M/L)| \le (s!)!$. (This holds even if $M/L$ is a direct product $T^k$ of $k \ge 2$ simple groups permuted transitively by $F$, since no proper subproduct is $F$-normal.)
   - If $\pi_i(M) = \pi_i(L)$ (position $i$ unmarked), $M \cap \ker\pi_i$ surjects onto $M/L$.
   - Along the series, each mark at position $i$ multiplies $|\pi_i(F_j)|$ by at least $2$ (in fact $\ge 60$), so each position receives at most $\log_2(s!)$ marks.
3. **Supported element off unmarked positions:** Let $U$ be the unmarked positions for $M/L$. Since $M/L$ is a nonabelian chief factor, $[M/L, M/L]$ is nontrivial and characteristic in $M/L$, hence normal in $F/L$, so $[M/L, M/L] = M/L$ (perfect). If $A, B \trianglelefteq M$ both surject onto $M/L$, then $[A, B] \le A \cap B$ surjects onto $[M/L, M/L] = M/L$. By induction on $|U|$, $K_U := \bigcap_{i \in U}(M \cap \ker\pi_i)$ (or $M$ if $U = \varnothing$) surjects onto $M/L \ne 1$, so $K_U$ contains $f \in F \setminus \{1\}$. Since $F$ acts faithfully on $\prod_i U_i$, $\pi_{i_0}(f) \ne 1$ for some marked $i_0 \notin U$ (so the marked set $S$ is nonempty). Since $U_{i_0}$ is a single $G$-orbit of $v|_{O_{i_0}}$, picking $u = v|_{O_{i_0}} \cdot g_0 \in U_{i_0}$ moved by $\pi_{i_0}(f)$ and lifting $f$ to $\tilde{f} \in G$ gives $h = g_0 \tilde{f} g_0^{-1} \in G$ which moves $v|_{O_{i_0}}$ while satisfying $\pi_i(h) = \mathrm{id}_{U_i}$ for all $i \in U$.
4. **Independence of disjointly marked lifts (critical check):** Let $S_1, \dots, S_k$ be pairwise disjoint marked sets of sizes $\le D$, with lifts $h_1, \dots, h_k \in G$, and put $H = \langle h_1, \dots, h_k \rangle \le G$. *Even though $h_1, \dots, h_k$ need not commute in $G$* (they may still permute coordinates inside unmarked orbits $O_i$ while fixing every word in $U_i$), their images $\Pi(h_1), \dots, \Pi(h_k)$ have pairwise disjoint supports in $\prod_{i=1}^r \mathrm{Sym}(U_i)$ and therefore commute! Hence for any word $w = \prod h_{j_t}^{\epsilon_t} \in H$, $(v\cdot w)|_{O_i}$ depends only on $\pi_i(w)$, which equals $\pi_i(h_r)^{e_r}$ for $i \in S_r$ (where $e_r = \sum_{j_t = r} \epsilon_t$) and $\mathrm{id}$ for $i \notin \bigcup S_r$. Thus $vH = A_1 \times \dots \times A_k \times \{v|_{\text{rest}}\}$ is an *exact* Cartesian product of the cyclic orbits $A_r = v|_{O(S_r)} \langle h_r \rangle$. Since $|O(S_r)| \le sD$ and $h_r$ preserves $O(S_r)$ setwise and moves $v|_{O(S_r)}$, the pair test gives $P_c(A_r) \le 1 - p^{sD}/2$, hence $c \le P_c(vG) \le P_c(vH) \le (1 - p^{sD}/2)^k$, forcing $k = O_{s,D,c,p}(1)$.
5. **Incidence bound, solvable conjugation kernel, and Frattini lift:** A maximal disjoint family of marked sets of size $\le D$ covers at most $D \cdot O_{s,D,c,p}(1)$ orbits, hitting every size-$\le D$ marked set; at most $\log_2(s!)$ marks per orbit leaves $O_{s,D,c,p}(1)$ small factors and at most $n\log_2(s!)/D$ large factors. The kernel $H_0 \trianglelefteq F$ of conjugation on all nonabelian chief factors is solvable because intersecting the chief series with $H_0$ embeds each nonabelian step into $Z(M/L) = 1$ (centerless by chief minimality). Taking $D = \lceil 4\log_2(s!)\log_2((s!)!)/\delta \rceil$ gives $\log_2[F : H_0] \le n\delta/4 + O_{s,c,p}(1)$. Choosing $L_0 \le \Pi^{-1}(H_0)$ minimal surjecting onto $H_0$ yields a solvable $L_0$ by Frattini's argument (also kernel-verified in Lean in `SolvableLift.lean`), with $vL_0 = vH_0$ and $P_c(vL_0) \ge c$.
6. **Application of the December 4 solvable strong converse:** For all $n \ge N_0(c, p)$, `2026-12-04-codex-scheduled.md` Claim 1 (with $D_0 = 4$, $\alpha = 1$, $\eta = \delta/4$) gives $c \le P_c(vL_0) \le c/2 + 2^{n(C - 3\delta/4)}/|vL_0|$, so $\log_2|vL_0| \le n(C - 3\delta/4) + \log_2(2/c)$; for $n < N_0(c,p)$, trivially $\log_2|vL_0| \le n \le N_0(c,p) = O_{c,p}(1)$. Adding $\log_2[F:H_0]$ yields eq. (1) for *all* $n \ge 0$ (including small $n_{\mathrm{fin}}$ at termination in Claim 2).

**Audit of dependency `2026-12-04-codex-scheduled.md` Claim 1:** Re-checked completely: the telescoping primitive-layer index bound (eq. (1)), the fixed-weight Donsker–Varadhan/Pinsker divergence bound $\Delta = t^4/(24\ln 2)$ (including singletons $s=1$), the several-level pair-product multivariate CLT label invariance (crucially, for $r \le h$, pairs whose first common block is at level $r$ lie inside the same level-$h$ block, so the level-$K$ sum is literally the i.i.d. sum over $s_K/s_h \ge 2^{K-h}$ level-$h$ blocks), the $G$-invariance of the summed conditional block divergences, and the Hoeffding + Verdú–Han tail bound are all mathematically sound.

**Status:** Airtight.

---

### 3. Audit of Unrestricted Coordinate Orbit Reduction (Lines 45–51)

Fix $S \ge 1024$ (so $S > 25^2 = 625$ and $m > S \implies m \ge 4(\log_2 m)^2$). After every restriction, recompute coordinate orbits of the current group; on each orbit of size $u \ge 2$, choose a coarsest proper invariant partition into $m \ge 2$ blocks of size $b \ge 1$ ($u = mb$), giving a primitive block action on $m$ blocks. Orbits with $u = 1$ or $\max(m, b) \le S$ are left aside (size $\le S^2$); every remaining orbit has $u = mb > S$.

- **Halving step (i) ($m \le b^2$):** Killing $\pi_O : G \to S_m$ has $\log_2[G : \ker\pi_O] \le \log_2(m!) \le m\log_2 m$. Charged equally to the $u = mb$ coordinates of $O$, the cost per coordinate is $\frac{\log_2 m}{b} \le \frac{\log_2 u}{u^{1/3}}$ (since $u = mb \le b^3 \implies b \ge u^{1/3}$), with explicit constant $1$.
- **Halving step (ii) ($m > b^2$ and $\pi_O(G) \not\supseteq A_m$):** Since $\max(m, b) > S$ and $b < \sqrt{m}$, we have $m > S \ge 625$. By Halasi–Liebeck–Maróti (2019, Corollary 1.3), every primitive permutation group of degree $m$ omitting $A_m$—covering *all* O'Nan–Scott types, including affine groups $\mathrm{AGL}(d,q)$, almost simple actions on $t$-subsets, and product actions $S_k \wr S_r$ on $k^r$ points—has base size $\le \max(\sqrt{m}, 25) = \sqrt{m}$, so $\log_2|\pi_O(G)| \le \sqrt{m}\log_2 m$. Charged to $u = mb$ coordinates, the cost per coordinate is
  $$\frac{\sqrt{m}\log_2 m}{mb} = \frac{\log_2 m}{\sqrt{b}\sqrt{mb}} \le \frac{\log_2 u}{\sqrt{u}},$$
  again with explicit constant $1$. (Replacing HLM by Babai's CFSG-free 1981/1982 bounds $\log_2|\pi_O(G)| = O(\sqrt{m}\log^2 m)$ gives $O(\log^2 u/\sqrt{u})$, equally summable.)
- **Halving amortization:** Each halving step drops every charged coordinate's orbit size to $\le b = u/m \le u/2$. Even if a previously left-aside orbit later splits into a prime-size orbit $u' \in (S, S^2]$ and becomes active, orbits never grow under subgroup restrictions, so at most one halving charge on any fixed coordinate $x$ falls in each dyadic interval $(2^r S, 2^{r+1}S]$ ($r \ge 0$). Since $\frac{\log_2 u}{u^{1/3}}$ is decreasing for $u \ge 21$, total halving charges on $x$ sum to $O(\frac{\log S}{S^{1/3}}) = o_S(1)$.
- **Simultaneous top action and $B \ge (\log_2 m)^2$ step:** When no halving step applies, every remaining orbit has $m > b^2$, $m > S \ge 1024$, and $\pi_O(G) \in \{A_m, S_m\}$. For the maximum degree $m$, the derived group $[G_{\mathrm{top}}, G_{\mathrm{top}}]$ of the joint block action on all degree-$m$ orbits is a subdirect product of copies of $A_m$, hence a direct product of diagonals by `2026-12-01` Claim 4(ii). Since $m > 6$, $\mathrm{Aut}(A_m) = S_m$ and $C_{S_m}(A_m) = 1$, so relabeling blocks within each diagonal class makes the *entire* top action of $G$ simultaneous across the class, even when the constituent orbits have different widths $b_i$. Merging corresponding blocks yields $m$ blocks of width $B = \sum b_i$ with projection $P \le S_B \wr S_m$. If $B \ge (\log_2 m)^2$, killing this single simultaneous $S_m$-action costs $\le \frac{m\log_2 m}{mB} \le \frac{1}{\log_2 m}$ per coordinate, and shrinks every coordinate's orbit to $\le b_i < \sqrt{m}$. Hence successive degrees $m_1 > m_2 > \dots > S$ of such charges on a fixed coordinate satisfy $\log_2 m_{t+1} < \frac{1}{2}\log_2 m_t$, summing to $< \frac{2}{\log_2 S}$.

**Status:** Airtight.

---

### 4. Audit of Isolating a Class with $B < (\log_2 m)^2$, Eq. (2) (Lines 53–61)

Let $C_1$ be a diagonal class of maximum degree $m > S$ with $B < (\log_2 m)^2$, occupying coordinates $\Omega_1$, with exterior $\Omega_{\mathrm{ext}} = \Omega \setminus \Omega_1$, $P = G^{\Omega_1} \le S_B \wr S_m$, $K_{\mathrm{ext}} = \ker(G \to G^{\Omega_{\mathrm{ext}}})$, and $J = (K_{\mathrm{ext}})^{\Omega_1} \trianglelefteq P$.

1. **Top of $J$ contains $A_m$:** Killing the top actions of all *other* degree-$m$ diagonal classes $C_2, \dots, C_q$ yields $G_1 \le G$ whose top action on $C_1$ still contains $A_m$ (because $[G_{\mathrm{top}}, G_{\mathrm{top}}] = \prod_\ell D_\ell$ is a direct product). Every orbit of $G$ in $\Omega_{\mathrm{ext}}$ is either (a) in $C_2, \dots, C_q$, where $G_1$ acts inside $(S_{b})^m$ with $b < \sqrt{m} < m$; (b) a remaining orbit of degree $m' < m$ and width $b' < \sqrt{m'} < m$; or (c) a left-aside orbit with $m', b' \le S < m$ (or size $1$). Every factor $S_k$ has $k < m$, so $|S_k| < |A_m|$. Absence of a simple section $A_m$ is preserved by subgroups, extensions, and direct products; thus $E_1 := G_1^{\Omega_{\mathrm{ext}}}$ has no $A_m$-section. Since $\pi_{C_1}(G_1)/\pi_{C_1}(G_1 \cap K_{\mathrm{ext}})$ is a quotient of $E_1$, $\pi_{C_1}(G_1 \cap K_{\mathrm{ext}}) \supseteq A_m$, hence $\pi(J) \supseteq A_m$.
2. **Exact wreath splitting (eq. (2)):** Since $m > S \ge 1024$ and $B < (\log_2 m)^2$, $m \ge 4B$. For $B = 1$, $N = 1$ gives $T = A_m \le P \le S_m = Q$ with $[P:T], [Q:T] \le 2$. For $B \ge 2$, `2026-12-06-gemini-4-neon-wreath-splitting-converse.md` Claim 1 applies directly to $P \le S_B \wr S_m$ (**no transitivity required**: verified line-by-line across Steps 1–3 of December 6), producing within-block relabelings in $(S_B)^m$ and $N \trianglelefteq H \le S_B$ such that $T = N^{(0)} \rtimes \mathrm{diag}(A_m) \le P$ with $[P:T] \le 2B!$ and $T \le Q = N \wr S_m$ with $[Q:T] = 2|N/[N,N]| \le 2B!$.
3. **Containment $T \le J$ (immune to all base-to-exterior couplings):** Let $K_{\mathrm{base}} = P \cap (S_B)^m$. Then $(K_{\mathrm{base}} J)/J$ is a quotient of $(S_B)^m$ ($B < m$, no $A_m$-section) and $P/(K_{\mathrm{base}} J)$ has order $[\pi(P):\pi(J)] \le 2$ (no $A_m$-section). Thus $P/J$ has no $A_m$-section, forcing $\mathrm{diag}(A_m) \le J$. For any $x \in N$, $u = e_0(x)e_1(x^{-1}) \in T \le P$ and $\sigma = \mathrm{diag}((0\,2\,3)) \in J$ (since $m \ge 4$) satisfy $[u, \sigma] = u^{-1}\sigma^{-1}u\sigma = e_0(x^{-1})e_3(x) \in J$ because $J \trianglelefteq P$ (explicitly verified in Python). Conjugating by $\mathrm{diag}(A_m) \le J$ generates all balanced pairs, hence $[N,N]^m$ and all of $N^{(0)}$, proving $T \le J$.
4. **Exact direct-product subgroup of index $\le 2B!$:** Letting $T_{\mathrm{pure}} = \{(t, \mathrm{id}_{\Omega_{\mathrm{ext}}}) : t \in T\} \le K_{\mathrm{ext}} \le G$ and $K = \ker(G \to P)$, we have $\rho^{-1}(T) = T_{\mathrm{pure}} \times K \le G$ (where $\rho : G \to P$) with $[G : T_{\mathrm{pure}} \times K] = [P : T] \le 2B!$.

**Status:** Airtight.

---

### 5. Audit of Claim 1 (Line 63)

Assume $vG \subseteq \{0,1\}^n$ has $d_{\min}(vG) > 3(\log_2 n)^2$ and $P_c(vG) \ge 1/2$. Run the reduction of Sections 3–4. Every subgroup $G_{\mathrm{cur}} \le G$ preserves $d_{\min}(vG_{\mathrm{cur}}) \ge d_{\min}(vG) > 3(\log_2 n)^2$ and $P_c(vG_{\mathrm{cur}}) \ge 1/2$. At every isolated class with $B < (\log_2 m)^2$, each generating pure 3-cycle $\tau \in \mathrm{diag}(A_m)_{\mathrm{pure}} \le G_{\mathrm{cur}}$ moves at most $2B \le 3B < 3(\log_2 m)^2 \le 3(\log_2 n)^2$ bits, hence fixes $v$. Thus $\mathrm{Stab}_{G_{\mathrm{cur}}}(v)$ projects onto $A_m$ under $\pi_{C_1}$. Setting $K_{\mathrm{top}} = \ker(\pi_{C_1}) \trianglelefteq G_{\mathrm{cur}}$, the exact orbit-ratio identity
$$\frac{|vG_{\mathrm{cur}}|}{|vK_{\mathrm{top}}|} = [G_{\mathrm{cur}} : K_{\mathrm{top}}\,\mathrm{Stab}_{G_{\mathrm{cur}}}(v)] = [\pi_{C_1}(G_{\mathrm{cur}}) : \pi_{C_1}(\mathrm{Stab}_{G_{\mathrm{cur}}}(v))] \le [S_m : A_m] = 2$$
limits the loss to $1$ bit ($\frac{1}{mB} \le \frac{1}{\log_2 m}$ per coordinate), while shrinking every coordinate's orbit in $C_1$ to $\le b_i < \sqrt{m}$ so the square-root degree-drop amortization pools directly with the $B \ge (\log_2 m)^2$ charges. Termination is guaranteed because $\sum_{x=1}^n |x^{G_{\mathrm{cur}}}|$ strictly decreases at every step. At termination all orbits have size $\le S^2$; eq. (1) with $c = 1/2$ and choosing $S = S_1(p)$ so total charges $< \delta/8$ per coordinate gives $\log_2|vG| \le n(C - 3\delta/8) + O_p(1) \le n(C - \delta/4)$ for all sufficiently large $n$.

**Status:** Airtight.

---

### 6. Audit of Rate of an Isolated Class, Eq. (3) (Lines 65–76)

We check the proof by contradiction of eq. (3): along a sequence with $m \to \infty$, $1 \le B < (\log_2 m)^2$, $P_c(wQ) \ge 1/(2mB!)$, and $\liminf (mB)^{-1}\log_2|wQ| \ge C$, pass to a subsequence where $x = \frac{\log_2 m}{B} \to z \in [0, \infty]$ and $B$ either diverges or stays bounded (note $B$ bounded implies $z = \infty$). Observe $\ln(2mB!) = O(\log m + B\log B) = O((\log m)^2\log\log m)$.

- **Bullet 1 ($z > x_0$):** Choose $d \in (2p(1-p), 1/2)$ with $2dL < z$, so $E(d) < C$. Let $X = (X_1, \dots, X_m) \sim \mathrm{Unif}(wQ)$. By subadditivity and $S_m$-symmetry, $\frac{1}{m}\log_2|wQ| \le H(X_1)$, where $X_1$ has the exact law of drawing $I \sim \mathrm{Unif}([m])$ and then $X_1 \sim \mathrm{Unif}(w_I N)$. Conditioning on membership in the exceptional set $B_{\mathrm{bad}} \cup B_{\mathrm{match}}$ (fraction $q$) gives:
  - for $B \to \infty$: $H(X_1) \le 1 + qB + (1-q)B(E(d) + o(1))$ via the Elias–Bassalygo bound on the union of unmatched orbits (minimum distance $> dB$), forcing $q \ge \kappa > 0$ and $\Omega(m)$ disjoint moves in $Q = N \wr S_m$ (either single-slot $e_i(h_i)$ or aligned swaps $s_{i,j}$ of displacement $\le 2dB$). Notice that enlarging to $Q$ avoids both the $A_m$-parity constraint and the $N^{(0)}$-abelianization pigeonhole (no Kovács–Praeger needed!). By `2026-12-01` Claim 2, $P_c(wQ) \le \exp(-\Omega_p(m 2^{-2dLB}/(2B+1)))$. Since $2dLB/(\log_2 m) \to 2dL/z < 1$, the negative exponent grows as a positive power of $m$, contradicting $1/(2mB!)$.
  - for bounded $B$ (including $B = 1$): unrestricted matching with $B_{\mathrm{bad}} = \{i : |w_i N| \ge 2\}$ leaves one single word in $B_{\mathrm{rem}}$, so $H(X_1) \le h_2(q) + qB$, forcing $q \ge \kappa_0(p) > 0$ and $\Omega(m)$ disjoint moves of displacement $\le 2B$, hence $P_c(wQ) \le \exp(-\Omega_{p,B}(m)) \ll 1/(2mB!)$.
- **Bullet 2 ($z \in (0, x_0]$):** Here $B = (\log_2 m)/x \to \infty$. From $|wQ| \le m! \prod_i |w_i N|$, the mean inner rate satisfies $\frac{1}{m}\sum r_i \ge C - x - o(1)$. Differentiating $z \mapsto E_{\mathrm{sp}}(C - z, p) = D_2(q(z)\Vert p)$ (where $q(z) = h_2^{-1}(h_2(p)+z)$) gives $\frac{h_2'(p)}{h_2'(q(z))} - 1$, strictly increasing from $0$ at $z = 0$; combined with `2026-12-06` Claim 3(a) ($E_{\mathrm{sp}}(C - x_0, p) < x_0$ for all $p \in (0, 1/2)$, whose analytic algebra and exact rational interval script `verify_wreath_splitting_and_bounds.py` Part B were independently re-verified and re-executed with exit status 0), convexity yields $E_{\mathrm{sp}}(C - z, p) < z$. Choosing $r \in (0, C-z)$ and $e \in (E_{\mathrm{sp}}(r, p), z)$, Markov's inequality gives $\Omega(m)$ slots with $r_i \ge r$; the self-contained finite sphere-packing bound (`2026-12-06` Details 3(b) eq. (4), re-checked line-by-line) gives $P_e(w_i N) \ge 2^{-Be}$ eventually. Passing to $N^m \le Q$ yields $P_c(wQ) \le \exp(-\Omega(m 2^{-Be})) = \exp(-m^{1 - e/z - o(1)}) \ll 1/(2mB!)$, contradiction.
- **Bullet 3 ($z = 0$ — the recursion-stopping step):** Here $B = (\log_2 m)/x \to \infty$. Passing to $N^m \le Q$ gives $P_c(wQ) \le \prod_i (1 - \epsilon_i) \le \exp(-\sum_i \epsilon_i)$, so $\sum_{i=1}^m \epsilon_i \le \ln(2mB!) = O((\log m)^2\log\log m)$. By Markov's inequality, all but $O(m^{1/2}(\log m)^2\log\log m) = o(m)$ slots have $\epsilon_i \le m^{-1/2}$. On every such slot (if non-singleton), the pair test $p^{d_i}/2 \le \epsilon_i \le m^{-1/2}$ forces
  $$d_{\min}(w_i N) \ge \frac{\frac{1}{2}\log_2 m - 1}{\log_2(1/p)} \gg 12(\log_2\log_2 m)^2 > 3(\log_2 B)^2$$
  using $B < (\log_2 m)^2$! Since $P_c(w_i N) \ge 1 - m^{-1/2} \ge 1/2$ and $B \to \infty$, Claim 1 applies to every good slot (including singletons, which have rate $0 \le C - a(p)$), giving $r_i \le C - a(p)$ on all but $o(m)$ slots and hence $(mB)^{-1}\log_2|wQ| \le x + C - a(p) + o(1) \to C - a(p) < C$, contradiction.

**Status:** Airtight.

---

### 7. Audit of Claim 2, Constant Dependency DAG, and Question 2 (Lines 78–82)

- **Dependency DAG (verified acyclic):** $\delta(p)$ from Dec 4 $\to$ $C_1(s, c, p)$ in eq. (1) $\to$ $(a(p), N_1(p))$ in Claim 1 $\to$ $(\gamma(p), m_0(p))$ in eq. (3) $\to$ $g(p) := \frac{1}{4}\min(\delta(p), \gamma(p))$ (independent of $c$!). Given any $c > 0$, choose $S = S(p, c) \ge \max(1024, m_0(p), \lceil 1/c \rceil)$ so that $(1 + 2\log_2\log_2 m)/m \le \gamma/2$ for $m > S$ and cumulative kernel charges per coordinate are $< \min(\delta, \gamma)/8$.
- **Removal of isolated classes:** At each isolated class $\Omega_1$ ($m > S$, $B < (\log_2 m)^2$), passing to $T_{\mathrm{pure}} \times K \le G_{\mathrm{cur}}$ (index $\le 2B!$) gives $c \le P_c(v_\Omega G_{\mathrm{cur}}) \le P_c(wT) P_c(v_{\Omega'} K)$, hence *both* $P_c(wT) \ge c$ and $P_c(v_{\Omega'} K) \ge c$. Enlarging $wT \subseteq wQ$ yields $P_c(wQ) \ge c/(2B!) \ge 1/(2mB!)$ (since $m > S \ge 1/c$), so eq. (3) gives $\log_2(2B!) + \log_2|wT| \le mB(C - \gamma/2)$. Removing $\Omega_1$ and continuing on $\Omega'$ with $K$ preserves $P_c \ge c$ and never enlarges orbits.
- **Assembly & Question 2:** Summing disjoint removed classes ($n_1, \dots, n_t$) and terminal coordinates ($n_{\mathrm{fin}} = n - \sum n_j$, handled by eq. (1) for all $n_{\mathrm{fin}} \ge 0$) yields $\frac{1}{n}\log_2|vG| \le C - \frac{3}{8}\min(\delta, \gamma) + \frac{C_1(S^2, c, p)}{n} < C - g(p)$ for all $n > \frac{8 C_1(S^2, c, p)}{\min(\delta, \gamma)}$. Hence $\sup_{|vG| \ge 2^{n(C - g(p))}} P_c(vG) \to 0$ uniformly as $n \to \infty$. For any union $U = \bigcup_{i=1}^M U_i$ of $M \le 2^{n(\mu + o(1))}$ arbitrary 1-orbital codes (even with distinct groups) with $\mu < g(p)$ and rate $\to C$, orbits smaller than $2^{n(C-g)}$ carry a vanishing fraction of codewords, so revealing the orbit index forces $P_c(U) \to 0$, proving $\mu^*(\mathrm{BSC}(p)) \ge g(p)$.

**Status:** Airtight.

---

### 8. Audit of the Auxiliary Small-$p$ Route (Lines 101–107)

- **$p = 1/256$ verification (line 101):** Verified numerically and analytically: $u < 1/64 \implies x_0 < 3/64$; $h_2(1/256) < 10/256$; $h_2(p) + x_0 < 22/256 \approx 0.0859 < 0.3227 \approx h_2(1/17)$; and $1/17 \approx 0.05882 < 0.05893 \approx \sqrt{p}/(\sqrt{p}+\sqrt{1-p})$. Valid.
- **Pure combinatorial bound for solvable groups (lines 103–105):**
  1. A solvable primitive group $H \le S_d$ has elementary abelian regular minimal normal subgroup $V$ of order $d = q^k$ ($k \le \log_2 d$), and point stabilizer embedding in $\mathrm{GL}(k, q)$ of order $< q^{k^2} \le d^{\log_2 d}$, giving $\log_2|H| \le (1 + \log_2 d)\log_2 d \le 4(d-1)$ for all $d \ge 2$. Induction down a block chain preserves $4(n-1)$.
  2. With $D = 4096$, every short orbit ($N < D$) saves $\ge 1$ bit by parity ($> N/D^2$). On a long orbit ($N \ge D$), taking the first block size $s \ge D$ in a maximal chain: if $s \le D^2$, the quotient on $M = N/s$ blocks costs $< 4M$ bits while $\binom{s}{\lfloor s/2\rfloor} \le 2^s/\sqrt{s} \le 2^{s-6}$ saves $\ge 6M$ bits (net $\ge 2N/D^2$); if $s > D^2$, its children have size $b < D$ and degree $d = s/b > D$, so quotient plus primitive layer costs $< M(4 + (1+\log_2 d)\log_2 d) \le M(4 + d/2)$ while parity on all $Md$ children saves $Md$ bits (net $\ge Md/4 > N/D^2$). Hence *every* solvable permutation group $G \le S_n$ satisfies $\log_2|vG| \le n(1 - 4096^{-2})$ for every $v \in \{0,1\}^n$!
- **Small-$p$ bypass of Dec 4 & Dec 6 (line 107):** Replacing benchmark $C$ by $1$ gives eq. (1) with $\delta = 4096^{-2}$ and Claim 1 with $a = \delta/4$. In eq. (3), for $x \le a/2$ and $m \to \infty$, $B \ge (2/a)\log_2 m \to \infty$, so Bullet 3 directly gives rate $\le x + (1 - a) + o(1) \le 1 - a/2 + o(1)$; for $x > a/2$, taking $p$ small enough that $h_2(p) < a/4$ and $8pL < a/4$ and setting $d = 4p$, the elementary Hamming sphere-packing bound on disjoint balls of radius $\lfloor dB/2 \rfloor$ bounds the rate by $1 - h_2(2p) < 1 - h_2(p) = C$, while $2dL = 8pL < x/2$ forces $P_c(wQ) \le \exp(-m^{\Omega(1)})$. Completely valid and eliminates Dec 4, sphere packing, and Elias–Bassalygo for disproving the frozen statement!

---

### 9. Minor Expository Notes (Not Mathematical Gaps)

1. In line 47, specifying $S \ge 1024$ (above $25^2 = 625$ and $4(\log_2 m)^2 \le m$) makes the halving-step constants explicitly $1$ (avoiding $O(\cdot)$ notation) and guarantees $m \ge 4B$ whenever $B < (\log_2 m)^2$.
2. In line 63, a coordinate 3-cycle moves at most $2B$ (hence $\le 3B$) bits; also in line 82, requiring $n > 8C_1(S^2, c, p)/\min(\delta, \gamma)$ yields the strict inequality $\frac{1}{n}\log_2|vG| < C - g(p)$ so the contrapositive applies to rate $\ge C - g(p)$.
3. In line 61, the parenthetical clarifies the extension convention for $P/J$; both the normal subgroup $(K_{\mathrm{base}}J)/J$ and the quotient $P/(K_{\mathrm{base}}J)$ have no $A_m$-section.
4. The full proof currently spans five repository attempt files and is not yet formalized in Lean 4 (only `SolvableLift.lean` is kernel-verified).

## Verification

- Re-executed `python3 attempts/orbital-codes-capacity/code/verify_wreath_splitting_and_bounds.py`: all parts A, B, C exited with status 0, re-certifying the exact rational interval proof of $E_{\mathrm{sp}}(C(p) - 2\delta_0 L, p) < 2\delta_0 L$ for all $p \in (0, 1/2)$.
- Ran independent Python sanity checks verifying: (i) the exact orbit-ratio identity $|vG|/|vK| = [G : K\,\mathrm{Stab}_G(v)]$ on $A_5 \trianglelefteq S_5$; (ii) the commutator balanced-pair extraction $[e_0(x)e_1(x^{-1}), \mathrm{diag}((0\,2\,3))] = e_0(x^{-1})e_3(x)$ for all $x \in S_3$; (iii) $(1+\log_2 d)\log_2 d \le 4(d-1)$ ($2 \le d < 10^4$), $(1+\log_2 d)\log_2 d \le d/2$ ($4096 < d < 2\cdot 10^4$), $\binom{s}{\lfloor s/2\rfloor}^2 s \le 4^s$ ($1 \le s \le 5000$), and the $p = 1/256$ bounds.
- Verified Halasi–Liebeck–Maróti (2019), *J. Algebra* 521, Corollary 1.3 via literature lookup: every primitive permutation group of degree $n$ omitting $\mathrm{Alt}(n)$ has base size $\le \max\{\sqrt{n}, 25\}$ (no standard-action exceptions).

## Dead ends

Multiple adversarial attack vectors were tested and failed to break the proof:
- *Product actions $A_k \wr S_r$ on $k^r$ points and affine groups $\mathrm{AGL}(d, q)$:* both are primitive groups omitting $A_m$, so they fall directly into the HLM/Babai halving step.
- *Iterated wreath products $(A_k \wr S_r) \wr S_m$:* depth-$>1$ alternating layers are neutralized in one shot because the inner-slot reliability floor in eq. (3) forces inner minimum distance $\Omega_p(\log m) \gg 3(\log B)^2$, triggering Claim 1.
- *Mixed-width diagonal classes and base-to-exterior couplings:* merging each diagonal class handles mixed widths simultaneously, and commuting balanced pairs with $\mathrm{diag}(A_m) \le J \trianglelefteq P$ kills any exterior coupling to force $T \le J$.
- *Previously left-aside orbits splitting into prime sizes $> S$:* recomputing orbits after each restriction preserves the dyadic halving amortization and the maximum-degree $A_m$-section exclusion.

## References

- Target attempt audited: [`2026-12-12-codex-serial-r1.md`](2026-12-12-codex-serial-r1.md).
- Prior repository attempts audited as dependencies:
  - [`2026-12-01-claude-opus-5-5-giant-groups.md`](2026-12-01-claude-opus-5-5-giant-groups.md)
  - [`2026-12-03-codex-attack-orbital.md`](2026-12-03-codex-attack-orbital.md)
  - [`2026-12-04-codex-scheduled.md`](2026-12-04-codex-scheduled.md)
  - [`2026-12-06-gemini-4-neon-wreath-splitting-converse.md`](2026-12-06-gemini-4-neon-wreath-splitting-converse.md)
  - [`2026-12-08-codex-scheduled.md`](2026-12-08-codex-scheduled.md)
- External literature verified:
  - Z. Halasi, M. W. Liebeck, and A. Maróti, "Base sizes of primitive groups: Bounds with explicit constants," *J. Algebra*, vol. 521, pp. 16–43, 2019 (Corollary 1.3).
  - L. Babai, "On the order of uniprimitive permutation groups," *Ann. of Math.*, vol. 113, pp. 553–568, 1981; and "On the order of doubly transitive permutation groups," *Invent. Math.*, vol. 65, pp. 473–484, 1982 (CFSG-free primitive-group order bounds).
  - R. Ahlswede, "Codes as orbits," in *Open Problems in Communication and Computation*, Springer, 1987, §3.11, p. 59.

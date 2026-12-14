---
problem: hard-square-entropy-constant
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

An independent line-by-line mathematical and computational audit confirms that all six claims of `2026-12-13-codex-scheduled.md` and all four claims of `2026-12-12-codex-new-r1-c.md` are mathematically sound, while identifying six concrete technical, dependency, or slack catches (including a step-ordering slip in Claim 4, an activity-range coverage gap for $0 < t_i < 1$ in `code/check_signed_strip.py`, an avoidable reliance on external floating-point tables for Pisot exclusion, and unnecessary full Möbius inversion). Building on these findings, we prove six self-contained sharpenings and extensions: a completely self-contained exact-rational Pisot exclusion (requiring no external numerical tables), a $d$-dimensional Hall–Weisner orbit congruence that eliminates recursive inversion and yields closed-form maximal-degree theorems for $p \in \{2, 3, 5, 7\}$ across dimensions plus seven new 2D mixed-period families, a direct 2-step coupling tightening the spectral gap parameter $\delta$ by at least $2^{m+1}$ at unit activity (plus retaining the $1/r^2$ factor), an exponential intersecting-family lower bound $\rho r \ge 2^{(m-2)/2}$ (at unit activity, and its weighted generalization for all $t_v > 0$) replacing Claim 6's constant $(1+\sqrt{3})/2$, and sharpened correlation-decay and unconditional degree-separation constants in `2026-12-12-codex-new-r1-c.md`. Algebraicity of $\kappa_2$ remains open; under the *IEEE T-IT* editorial rubric, we recommend **Hold / Do Not Paper** for the current bundle pending Lean 4 formalization and tighter thematic focus.

## Approach

We audited `2026-12-13-codex-scheduled.md`, `2026-12-12-codex-new-r1-c.md`, and `code/check_signed_strip.py` independently from scratch—checking every algebraic identity, boundary case ($m = 1, 2$, $b = 1$, $t_i < 1$), coupling invariant, and external primary source—and built an independent exact-arithmetic verifier (`code/verify_hard_square_audit.py`). Where the audit exposed avoidable dependencies or slack, we replaced indirect arguments by direct structural proofs:

1. **Self-contained Pisot bracket:** Calkin–Wilf Cauchy–Schwarz log-convexity on odd-width paths ($T_{P_3}, T_{P_5}$) paired with even-torus monotonicity ($\gamma_4 = 743^{1/16}$) already places $\kappa_2$ strictly inside the Dufresnoy–Pisot gap $(\theta_5, \theta_6)$ using only exact rational Collatz–Wielandt vectors.
2. **Sublattice Möbius telescoping:** Evaluating the Hall–Weisner Möbius function on the $p$-power sublattice poset of $\mathbb{Z}^d$ via the $q$-binomial Pascal identity cancels all levels $j \le b - 1 - d$ identically, collapsing Claim 2's $d = 2$ recursion to two levels and yielding closed-form $d$-dimensional mod-$p^2$ formulas at $p \in \{2, 3, 5, 7\}$.
3. **Direct 2-step column coupling & intersecting-family Rayleigh quotients:** Coupling column 2 directly inside a 3-column window avoids factoring $B = K^2$ through the $(e, e_v)$ cover, saving $m + 1$ updates and preserving individual $t_w/(1+t_w)$ and $1/(1+t_w)$ factors; on the spectral side, taking intersecting families $\mathcal{F}_L = \{S \subseteq L : i_0 \in S\}$ and $\mathcal{F}_R = \{S \subseteq R : j_0 \in S\}$ gives a rank-2 compression of $T$ with exponentially growing negative eigenvalue.

## Independent Audit of Prior Attempts

Re-running both existing scripts (`code/check_signed_strip.py` and the inline script in `2026-12-13-codex-scheduled.md`) passed with zero errors. Line-by-line inspection confirms that **Claims 1–6 of `2026-12-13-codex-scheduled.md` and Claims 1–4 of `2026-12-12-codex-new-r1-c.md` are true**, with the following six catches:

1. **Unformalized external numerical dependency in Claim 1 (`2026-12-13-codex-scheduled.md`, lines 30–48):** The 19-digit enclosure $[L_0, U_0]$ is taken from Yao-Ban Chan's FPSAC 2015 DMTCS proceedings paper (sole-authored, DOI `10.46298/dmtcs.2486`, which incorporates the lower bound of Chan–Rechnitzer and computes Collatz–Wielandt CTM bounds numerically rather than via locally certified rational arithmetic). The sharp rational-denominator bound $q \ge 2\,629\,272\,851$ genuinely depends on this external enclosure, whereas the Pisot exclusion does not (Claim 1 below removes that dependency completely).
2. **Step-ordering slip in Claim 4's spectral gap proof (`2026-12-13-codex-scheduled.md`, lines 405–410):** From $t_\pm (s - a)(h(x'_\pm) - h(x_\pm)) \ge \delta \operatorname{osc} f_\pm > 0$, line 406 substitutes $h(x'_\pm) - h(x_\pm) \le \operatorname{osc} h$ *before* deducing $t_\pm > 0$ (which is only concluded on line 410). If $t_\pm$ were negative, replacing $h(x'_\pm) - h(x_\pm)$ by the larger number $\operatorname{osc} h$ would reverse the inequality. The fix is simply to reverse the order of the two deductions: since $s - a \ge 0$, $h(x'_\pm) - h(x_\pm) > 0$, and $\delta \operatorname{osc} f_\pm > 0$, the product inequality immediately forces $s - a > 0$ and $t_\pm > 0$, after which $h(x'_\pm) - h(x_\pm) \le \operatorname{osc} h$ applies validly.
3. **Discarded $1/r^2$ factor in Claim 4 (`2026-12-13-codex-scheduled.md`, line 415):** Writing $\mu^2 \le s - \delta \le s(1 - \delta)$ drops a factor of $1/s = 1/r^2 > 1$ (roughly $4$--$5\times$ on square-lattice strips where $r \approx 0.45$). Retaining $r^2 - \mu^2 \ge \delta$ directly yields $|\mu| \le \rho\sqrt{r^2 - \delta} = \rho r \sqrt{1 - \delta/r^2}$.
4. **Activity-range coverage gap in `code/check_signed_strip.py` (line 61):** The script hardcodes `eta = min(Fraction(1, 1 + activity) for activity in activities)` instead of $\min_i \min(1, t_i)/(1 + t_i)$ and only tests integer activities $t_i \ge 1$. On those profiles the two coincide, but for $0 < t_i < 1$ the script's formula overestimates $\eta$. Our independent audit verifies Claim 4 on fractional profiles with $t_i < 1$ using the true $\eta$.
5. **Unnecessary full Möbius inversion in Claim 2 (`2026-12-13-codex-scheduled.md`, lines 54–59):** Claim 2 evaluates $F(L)$ at every level $j = 0, \dots, b - 1$ and runs an $O((\text{\# lattices})^2)$ recursive inversion. Claim 2 below proves that all levels $j \le b - 1 - d$ cancel identically in every dimension $d \ge 1$, leaving only two levels in $d = 2$ with zero inversion.
6. **Substantial quantitative slack in Claim 4 ($\delta$), Claim 6 ($\rho r$), and `2026-12-12-codex-new-r1-c.md` Claims 1 and 4:** Claim 4's $\delta = \eta^{5m+1}$ wastes $m + 1$ updates and uniformizes vacancy/occupation probabilities (sharpened in Claim 4 below); Claim 6's constant $\rho r \ge (1+\sqrt{3})/2$ misses exponential growth in $m$ (sharpened in Claim 5 below); `2026-12-12-codex-new-r1-c.md` uses a root Lipschitz constant $4$ instead of $2$ in Claim 1 and $\gamma_n \le 2$ instead of $\gamma_n \to \kappa_2$ in Claim 4 (sharpened in Claim 6 below).

*(Minor note on `2026-12-12-codex-new-r1-c.md`: all four claims verify cleanly; in Claim 1's recursion-tree argument, depth $n - 2$ agreement holds as an equality of tree vertex sets with possible child discrepancies at depth $n - 1$, giving $n - 3$ non-root contraction steps plus the root step, matching the exponent $n - 3$.)*

## Claims

1. **[proved]** *(Self-contained Pisot exclusion.)* Let $T_{P_k}$ be the unit-activity transfer matrix on independent sets of the path $P_k$, with Perron eigenvalue $\Lambda_k$, and let $A_2(n) = i(C_n \square C_n)$. Then
   $$1.5029 < \left(\frac{\Lambda_5}{\Lambda_3}\right)^{1/2} \le \kappa_2 < A_2(4)^{1/16} = 743^{1/16} < 1.512,$$
   certified solely by exact rational Collatz–Wielandt vectors on the $5\times 5$ matrix $T_{P_3}$, the $13\times 13$ matrix $T_{P_5}$, and the integer count $A_2(4) = 743$. Combined with Dufresnoy and Pisot (1955), $\kappa_2$ is not a Pisot number of any degree—without invoking Chan (2015) or any external floating-point bounds.
2. **[proved]** *(Hall–Weisner $d$-dimensional congruence and two-level 2D simplification.)* Let $d \ge 1$, $p$ be prime, $m, b \ge 1$, and $A_d(n) = i(C_n^{\square d})$ (with $C_2 = K_2$ and $C_1$ a looped vertex). For every sublattice $\Lambda \subseteq \mathbb{Z}^d$, let $F_d(\Lambda)$ count independent sets of the Cayley graph on $\mathbb{Z}^d/\Lambda$ with nearest-neighbor generators $\{\pm e_1, \dots, \pm e_d\}$ (so $F_d(\Lambda) = 1$ if any $e_i \in \Lambda$), and put $S_{d, j}(m, p) = \sum_{[\mathbb{Z}^d : L] = p^j} F_d(mL)$. Then for every $k \ge b - 1$,
   $$A_d(m p^k) \equiv \sum_{r=0}^{\min(d-1,\, b-1)} (-1)^r p^{\binom{r+1}{2}} \binom{d-1}{r}_p S_{d,\, b-1-r}(m, p) \pmod{p^b},$$
   where $\binom{n}{r}_p$ is the $p$-binomial coefficient. All levels $j \le b - 1 - d$ cancel identically. In particular, for $d = 2$ and $b \ge 2$,
   $$A_2(m p^k) \equiv S_{2, b-1}(m, p) - p\, S_{2, b-2}(m, p) \pmod{p^b} \qquad (\forall k \ge b - 1),$$
   eliminating the recursive Möbius inversion of Claim 2 in `2026-12-13-codex-scheduled.md`.
3. **[proved]** *(Closed-form $d$-dimensional prime-power congruences and seven new 2D mixed-period families.)* Write $r^{(d)}_n = [\mathbb{Q}(A_d(n)^{1/n^d}) : \mathbb{Q}]$. For every dimension $d \ge 1$ and every $k \ge 1$:
   - $A_d(2^k) \equiv 3 \pmod 4$, hence $r^{(d)}_{2^k} = 2^{dk}$;
   - $A_d(3^k) \equiv 1 + 3 \cdot 2^{d-1} \pmod 9$, hence $r^{(d)}_{3^k} = 3^{dk}$;
   - $A_d(5^k) \equiv 1 + 5(4^{d-1} + 2^{d-1}) \pmod{25}$, hence $r^{(d)}_{5^k} = 5^{dk}$ whenever $d \not\equiv 3 \pmod 4$ (whereas $A_d(5^k) \equiv 1 \pmod{25}$ for all $d \equiv 3 \pmod 4$);
   - $A_d(7^k) \equiv 1 + 7(6^{d-1} + 2 \cdot 4^{d-1} + 2^{d-1}) \pmod{49}$, hence $r^{(d)}_{7^k} = 7^{dk}$ whenever $d \not\equiv 0 \pmod 6$ (whereas $A_d(7^k) \equiv 1 \pmod{49}$ for all $d \equiv 0 \pmod 6$).

   In dimension $d = 2$, exact evaluation of Claim 2 gives $p^{2k} \mid r^{(2)}_{m p^k}$ for all $k \ge 1$ on seven additional infinite mixed-period families beyond $(3, 2)$ and $(2, 5)$:
   $$(m, p) \in \{(2, 7),\; (2, 13),\; (3, 7),\; (3, 11),\; (3, 13),\; (4, 7),\; (5, 3)\},$$
   with stabilized mod-$p^2$ residues $28, 111, 6, 12, 138, 36, 7$, respectively, none of which is a $p$th power modulo $p^2$.
4. **[proved]** *(Direct 2-step coupling sharpening of Claim 4's spectral gap.)* Let $H$ be a connected, finite, simple bipartite graph on $m \ge 1$ vertices with activities $t_w > 0$, transfer matrix $T_{AB} = \mathbf{1}_{A \cap B = \varnothing}\sqrt{w(A)w(B)}$, Perron eigenvalue $\rho$, and simple subleading eigenvalue $-\rho r$ ($0 < r < 1$). Define
   $$\delta_v := t_v \prod_{w \in V(H)} \frac{t_w}{(1 + t_w)^4}, \qquad \delta^* := \min_{v \in V(H)} \delta_v.$$
   Then $B = P^2$ satisfies $(Bf)(x') - (Bf)(x) \ge \delta_v \operatorname{osc} f$ for every increasing $f$ and every gauge cover $x < x'$ differing at $v$, and every eigenvalue $\lambda \notin \{\rho, -\rho r\}$ of $T$ satisfies
   $$|\lambda| \le \rho \sqrt{r^2 - \delta^*} = \rho r \sqrt{1 - \delta^*/r^2}.$$
   Consequently, in Claim 5 of `2026-12-13-codex-scheduled.md`, $(1 - \delta)^{n/2}$ sharpens to $(1 - \delta^*/r^2)^{n/2}$. At unit activities $\delta^* = 2^{-4m}$ (strictly exceeding $\delta = 2^{-(5m+1)}$ by a factor of $2^{m+1}$), and for every activity profile $t_w > 0$, $\delta^* > \eta^{5m+1}$ holds strictly.
5. **[proved]** *(Exponential intersecting-family sharpening of Claim 6.)* Let $H = (L \sqcup R, E)$ be a connected, finite, simple bipartite graph on $m \ge 2$ vertices with arbitrary activities $t_v > 0$. Then the simple subleading eigenvalue $-\rho r$ of $T$ satisfies
   $$\rho r = -\lambda_{\min}(T) \ge \max_{i_0 \in L,\; j_0 \in R} \sqrt{\frac{t_{i_0}}{1 + t_{i_0}}\,\frac{t_{j_0}}{1 + t_{j_0}} \prod_{v \in V(H)} (1 + t_v)}.$$
   At unit activities, $\rho r \ge 2^{(m-2)/2}$ for every $m \ge 2$. This is exact at $m = 2$ (where $\rho r = t$ for all equal activities $t > 0$), strictly improves Claim 6's constant $(1+\sqrt{3})/2 \approx 1.3660$ already at $m = 3$ ($\sqrt{2} \approx 1.4142$), and grows exponentially in $m$. In particular, for any fixed uniform activity $t > 0$ and any $m > 2 + 2\log(1/t)/\log(1+t)$, we have $\rho r > 1$, so $|Z_{n, \sigma} - \rho^n| \sim (\rho r)^n$ grows exponentially in $n$.
6. **[proved]** *(Sharpened constants for `2026-12-12-codex-new-r1-c.md` Claims 1 and 4.)*
   - In Claim 1 of `2026-12-12-codex-new-r1-c.md`, $E_n = 8(5/6)^{n-3}$ sharpens to $E_n = 4(5/6)^{n-3}$ for all $n \ge 3$.
   - In Claim 4 of `2026-12-12-codex-new-r1-c.md`, the unconditional separation constant threshold $0 < c < \log(6/5)/\log 2 \approx 0.2630$ sharpens to every $0 < c < \log(6/5)/\log \kappa_2 \approx 0.4475$ (and non-asymptotically to $c < \log(6/5)/\log(1.512) \approx 0.4408$ using $\gamma_n < 1.512$ for even $n \ge 4$).

## Details

### 1. Proof of Claim 1 (Self-contained Pisot exclusion)

Let $F(m, n) = i(P_m \square P_n)$. Since $T_{P_k}$ is symmetric and $T_{P_k}^2$ is strictly positive (every pair of independent sets is compatible with $\varnothing$), $F(k, n) = \mathbf{1}^T T_{P_k}^{n-1} \mathbf{1}$ satisfies $\lim_{n \to \infty} F(k, n)^{1/n} = \Lambda_k$.

First, we verify $\lim_{k \to \infty} \Lambda_k^{1/k} = \kappa_2$. Splitting a $(k_1 + k_2) \times n$ grid along a horizontal cut yields $F(k_1 + k_2, n) \le F(k_1, n) F(k_2, n)$; taking $n$-th roots and letting $n \to \infty$ gives $\Lambda_{k_1 + k_2} \le \Lambda_{k_1} \Lambda_{k_2}$, so $L := \lim_{k \to \infty} \Lambda_k^{1/k} = \inf_{k \ge 1} \Lambda_k^{1/k}$ exists. Since $F(k, k) = \mathbf{1}^T T_{P_k}^{k-1} \mathbf{1} \le \|\mathbf{1}\|_2^2 \Lambda_k^{k-1} \le 2^k \Lambda_k^{k-1}$, taking $k^2$-th roots gives $\kappa_2 \le L$. Conversely, for fixed $k \ge 1$ and any $m \ge 1$, leaving every $(k+1)$-st row empty embeds $m$ independent $k \times m(k+1)$ strips inside an $m(k+1) \times m(k+1)$ grid, so $F(m(k+1), m(k+1)) \ge F(k, m(k+1))^m$. Taking $(m(k+1))^{-2}$ powers and letting $m \to \infty$ yields $\kappa_2 \ge \Lambda_k^{1/(k+1)}$; letting $k \to \infty$ gives $\kappa_2 \ge L$, so $L = \kappa_2$.

Next, for every $n \ge 1$ and $r \ge 1$, grid symmetry and symmetry of $T_{P_n}$ give $F(2r+1, n) = F(n, 2r+1) = \mathbf{1}^T T_{P_n}^{2r} \mathbf{1} = \|T_{P_n}^r \mathbf{1}\|_2^2$. By Cauchy–Schwarz,
$$F(2r+1, n)^2 = \langle T_{P_n}^{r-1}\mathbf{1},\, T_{P_n}^{r+1}\mathbf{1}\rangle^2 \le \|T_{P_n}^{r-1}\mathbf{1}\|_2^2 \|T_{P_n}^{r+1}\mathbf{1}\|_2^2 = F(2r-1, n) F(2r+3, n).$$
Taking $n$-th roots and $n \to \infty$ gives $\Lambda_{2r+1}^2 \le \Lambda_{2r-1}\Lambda_{2r+3}$, so $\Lambda_{2j+1}/\Lambda_{2j-1}$ is nondecreasing in $j \ge 1$. Telescoping from $j = r$ to $R > r$ gives $\Lambda_{2R+1} \ge \Lambda_{2r-1}(\Lambda_{2r+1}/\Lambda_{2r-1})^{R-r+1}$; taking $(2R+1)$-th roots and letting $R \to \infty$ yields
$$\kappa_2 = \lim_{R \to \infty} \Lambda_{2R+1}^{1/(2R+1)} \ge \left(\frac{\Lambda_{2r+1}}{\Lambda_{2r-1}}\right)^{1/2} \qquad (\forall r \ge 1).$$
Setting $r = 2$ gives $\kappa_2^2 \ge \Lambda_5 / \Lambda_3$. By Collatz–Wielandt, for any positive vector $v$, $\min_i (Tv)_i/v_i \le \Lambda(T) \le \max_i (Tv)_i/v_i$. Exact integer iteration $v = T_{P_k}^{30}\mathbf{1}$ (verified in `code/verify_hard_square_audit.py`) certifies rational enclosures $\Lambda_3 \le \Lambda_3^+$ and $\Lambda_5 \ge \Lambda_5^-$ with $\Lambda_5^- / \Lambda_3^+ > (15029/10000)^2$, proving $\kappa_2 > 1.5029$.

For the upper bound, Claim 2 of `2026-12-12-codex-new-r1-c.md` proves that $\gamma_n = A_2(n)^{1/n^2}$ strictly decreases along even $n \ge 2$ to $\kappa_2$. Direct exact trace computation gives $A_2(4) = 743 < (1512/1000)^{16}$, hence $\kappa_2 < 743^{1/16} < 1.512$.

Finally, consider the fifth and sixth smallest Pisot polynomials of Dufresnoy and Pisot (1955, pp. 91–92):
$$P_5(x) = x^6 - x^5 - x^4 + x^2 - 1, \qquad P_6(x) = x^5 - x^3 - x^2 - x - 1.$$
Expanding at $x = 1 + y$ gives
$$P_5(1+y) = y^6 + 5y^5 + 9y^4 + 6y^3 - y - 1, \qquad P_6(1+y) = y^5 + 5y^4 + 9y^3 + 6y^2 - y - 3.$$
Each has exactly one sign change, so by Descartes' rule of signs each has a unique root $\theta_5, \theta_6$ in $(1, \infty)$. Since $P_5(1) = -1 < 0 < P_5(1.5029)$ and $P_6(1.512) < 0 < \lim_{x\to\infty} P_6(x)$, we have $\theta_5 < 1.5029 < \kappa_2 < 1.512 < \theta_6$. By Dufresnoy–Pisot (1955), no Pisot number lies strictly between $\theta_5$ and $\theta_6$, so $\kappa_2$ is not a Pisot number of any degree.

### 2. Proof of Claim 2 (Hall–Weisner $d$-dimensional congruence)

Fix $d \ge 1$, prime $p$, $m, b \ge 1$, and $k \ge b - 1$. Let $H = m\mathbb{Z}^d / (mp^k\mathbb{Z}^d) \cong (\mathbb{Z}/p^k\mathbb{Z})^d$ act by translations on the independent sets of $C_{mp^k}^{\square d}$. Every subgroup of $H$ has the form $mL/(mp^k\mathbb{Z}^d)$ for a unique sublattice $L$ with $p^k\mathbb{Z}^d \subseteq L \subseteq \mathbb{Z}^d$, and the orbit size of any configuration with exact stabilizer $mL/(mp^k\mathbb{Z}^d)$ is $[H : mL/(mp^k\mathbb{Z}^d)] = [\mathbb{Z}^d : L]$, a power of $p$. Orbits of size $\ge p^b$ contribute $0 \pmod{p^b}$. Any sublattice $L \subseteq \mathbb{Z}^d$ of index $p^j$ with $0 \le j \le b - 1$ satisfies $p^j\mathbb{Z}^d \subseteq L$ (since $\mathbb{Z}^d/L$ has order $p^j$), and hence $p^k\mathbb{Z}^d \subseteq L$ because $k \ge b - 1 \ge j$.

For each such $L$, pullback along $\mathbb{Z}^d/(mp^k\mathbb{Z}^d) \to \mathbb{Z}^d/mL$ is a bijection between independent sets on the Cayley quotient $\mathbb{Z}^d/mL$ (with generators $\{\pm e_1, \dots, \pm e_d\}$; if any $e_i \in mL$, every vertex has a loop and only $\varnothing$ survives, matching the fact that no nonempty $mL$-periodic subset of $C_{mp^k}^{\square d}$ can be independent) and configurations of $C_{mp^k}^{\square d}$ fixed by $mL/(mp^k\mathbb{Z}^d)$. Writing $E_d(L)$ for the number of configurations with exact stabilizer $mL/(mp^k\mathbb{Z}^d)$, we have $F_d(mL) = \sum_{K \supseteq L} E_d(K)$ and hence by Möbius inversion on the poset of sublattices of $\mathbb{Z}^d$ of $p$-power index,
$$A_d(mp^k) \equiv \sum_{[\mathbb{Z}^d : L] \le p^{b-1}} E_d(L) = \sum_{[\mathbb{Z}^d : K] \le p^{b-1}} c_d(K)\, F_d(mK) \pmod{p^b},$$
where
$$c_d(K) := \sum_{\substack{L \subseteq K \\ [\mathbb{Z}^d : L] \le p^{b-1}}} \mu(L, K).$$
Let $[\mathbb{Z}^d : K] = p^i$ ($0 \le i \le b - 1$) and put $r = b - 1 - i \ge 0$. Since $K \cong \mathbb{Z}^d$, the quotient $K/L$ is a finite abelian $p$-group of rank at most $d$. By Hall–Weisner's theorem on the subgroup lattice of finite $p$-groups (Weisner 1935; Hall 1936), $\mu(L, K) = 0$ unless $K/L \cong (\mathbb{Z}/p\mathbb{Z})^t$ for some $0 \le t \le d$, in which case $[K : L] = p^t$ and $\mu(L, K) = (-1)^t p^{\binom{t}{2}}$. The number of such sublattices $L \subseteq K$ is the number of $(d-t)$-dimensional subspaces of $\mathbb{F}_p^d$, namely $\binom{d}{t}_p$. Since $[\mathbb{Z}^d : L] = p^{i+t} \le p^{b-1} \iff t \le r$, we obtain
$$c_d(K) = \sum_{t=0}^{\min(r, d)} (-1)^t p^{\binom{t}{2}} \binom{d}{t}_p.$$
Using the $q$-Pascal identity $\binom{d}{t}_p = p^t \binom{d-1}{t}_p + \binom{d-1}{t-1}_p$ (valid for all $t \ge 0$ with $\binom{d-1}{-1}_p = 0$), the $t$-th summand telescopes:
$$(-1)^t p^{\binom{t}{2}} \binom{d}{t}_p = (-1)^t p^{\binom{t+1}{2}} \binom{d-1}{t}_p - (-1)^{t-1} p^{\binom{t}{2}} \binom{d-1}{t-1}_p.$$
Summing from $t = 0$ to $r$ (noting $\binom{d-1}{t}_p = 0$ for $t \ge d$) yields
$$c_d(K) = (-1)^r p^{\binom{r+1}{2}} \binom{d-1}{r}_p.$$
In particular, $c_d(K) = 0$ for every $r \ge d$ (i.e., every level $i \le b - 1 - d$). Substituting $i = b - 1 - r$ proves the $d$-dimensional congruence; setting $d = 2$ gives $c_2(b-1) = 1$, $c_2(b-2) = -p$, and $c_2(i) = 0$ for $i \le b - 3$.

### 3. Proof of Claim 3 ($d$-dimensional closed forms and 2D mixed families)

For $m = 1, b = 2$, Claim 2 gives for every $d \ge 1$, every prime $p$, and every $k \ge 1$:
$$A_d(p^k) \equiv S_{d, 1}(1, p) - p \binom{d-1}{1}_p S_{d, 0}(1, p) \pmod{p^2}.$$
Here $S_{d, 0}(1, p) = F_d(\mathbb{Z}^d) = 1$, $\binom{d-1}{1}_p = \frac{p^{d-1}-1}{p-1}$, and there are $\frac{p^d - 1}{p - 1}$ sublattices $L \subset \mathbb{Z}^d$ of index $p$, parametrized by hyperplanes $\ker(v)$ for $v \in (\mathbb{F}_p^d \setminus \{0\})/\mathbb{F}_p^\times$. Observe that
$$\frac{p^d - 1}{p - 1} - p\,\frac{p^{d-1} - 1}{p - 1} = 1.$$
Any hyperplane with some coordinate $v_j = 0$ contains $e_j$, giving $F_d(L) = 1$. The remaining $(p-1)^{d-1}$ hyperplanes have all coordinates nonzero; scaling $v_1 = 1$ gives $v = (1, v_2, \dots, v_d) \in \{1\} \times (\mathbb{F}_p^\times)^{d-1}$. For each such $L = \ker(v)$, $\mathbb{Z}^d/L \cong \mathbb{Z}/p\mathbb{Z}$ with generators $\{\pm 1, \pm v_2, \dots, \pm v_d\}$, i.e., a circulant graph $G_v$ on $\mathbb{Z}/p\mathbb{Z}$. Translation by $\mathbb{Z}/p\mathbb{Z}$ fixes only $\varnothing$, so $i(G_v) = 1 + p\,\tau(G_v)$ for an integer $\tau(G_v) \ge 0$, and therefore
$$A_d(p^k) \equiv 1 + p \sum_{v_2, \dots, v_d \in \mathbb{F}_p^\times} \tau(G_v) \pmod{p^2} \qquad (\forall k \ge 1).$$

Evaluating the four small primes explicitly:
- **$p = 2$:** There is $(2-1)^{d-1} = 1$ loop-free hyperplane ($v = (1,\dots,1)$), with $G_v = K_2$, $i(K_2) = 3 = 1 + 2\cdot 1$, $\tau = 1$. Thus $A_d(2^k) \equiv 3 \pmod 4$. Since no square is $3 \pmod 4$, $A_d(2^k)$ is not a perfect square, so $r^{(d)}_{2^k} = 2^{dk}$ (by the same Kummer/norm argument as Claim 3 of `2026-12-13-codex-scheduled.md`: $r^{(d)}_n \mid n^d$, and $A_d(n)$ not a $p$th power forces $v_p(r^{(d)}_n) = v_p(n^d)$).
- **$p = 3$:** Every $v \in \{1\} \times \{1, 2\}^{d-1}$ ($2^{d-1}$ choices) yields $G_v = K_3$, $i(K_3) = 4 = 1 + 3\cdot 1$, $\tau = 1$. Thus $A_d(3^k) \equiv 1 + 3\cdot 2^{d-1} \pmod 9$. Since $3 \nmid 2^{d-1}$, $A_d(3^k) \not\equiv 1 \pmod 9$, whereas any cube $\equiv 1 \pmod 3$ satisfies $(1+3u)^3 \equiv 1 \pmod 9$. Hence $r^{(d)}_{3^k} = 3^{dk}$ for all $d \ge 1$.
- **$p = 5$:** Among $4^{d-1}$ tuples $(v_2, \dots, v_d) \in \{1, 2, 3, 4\}^{d-1}$, the $2^{d-1}$ tuples in $\{1, 4\}^{d-1}$ yield $G_v = C_5$ ($i(C_5) = 11 = 1 + 5\cdot 2$, $\tau = 2$); the remaining $4^{d-1} - 2^{d-1}$ tuples contain both $\{\pm 1\}$ and $\{\pm 2\}$ and yield $G_v = K_5$ ($i(K_5) = 6 = 1 + 5\cdot 1$, $\tau = 1$). Summing gives $\sum \tau = 2\cdot 2^{d-1} + (4^{d-1} - 2^{d-1}) = 4^{d-1} + 2^{d-1} = 2^{d-1}(2^{d-1} + 1)$. This vanishes mod $5$ iff $2^{d-1} \equiv 4 \pmod 5 \iff d \equiv 3 \pmod 4$. For all $d \not\equiv 3 \pmod 4$, $A_d(5^k) \not\equiv 1 \pmod{25}$, so $A_d(5^k)$ is not a $5$th power and $r^{(d)}_{5^k} = 5^{dk}$.
- **$p = 7$:** Writing $S(v) = \{\pm 1, \pm v_2, \dots, \pm v_d\} \subseteq \{\{\pm 1\}, \{\pm 2\}, \{\pm 3\}\}$:
  - $|S(v)| = 1$ ($2^{d-1}$ tuples, all $v_i \in \{1, 6\}$): $G_v = C_7$, $i(C_7) = L_7 = 29 = 1 + 7\cdot 4$, $\tau = 4$;
  - $|S(v)| = 2$ ($2(4^{d-1} - 2^{d-1})$ tuples, all $v_i$ in $\{1, 6, 2, 5\}$ or $\{1, 6, 3, 4\}$ but not all in $\{1, 6\}$): $G_v \cong \overline{C_7}$ (whose independent sets are the cliques of $C_7$: $\varnothing$, $7$ vertices, $7$ edges), so $i(G_v) = 15 = 1 + 7\cdot 2$, $\tau = 2$;
  - $|S(v)| = 3$ ($6^{d-1} - 2\cdot 4^{d-1} + 2^{d-1}$ tuples): $G_v = K_7$, $i(K_7) = 8 = 1 + 7\cdot 1$, $\tau = 1$.

  Hence $\sum \tau = 4\cdot 2^{d-1} + 4(4^{d-1} - 2^{d-1}) + (6^{d-1} - 2\cdot 4^{d-1} + 2^{d-1}) = 6^{d-1} + 2\cdot 4^{d-1} + 2^{d-1}$. Evaluating modulo $7$ over $d - 1 \bmod 6$ gives residues $4, 2, 2, 2, 4, 0$, vanishing iff $d \equiv 0 \pmod 6$. For all $d \not\equiv 0 \pmod 6$, $A_d(7^k) \not\equiv 1 \pmod{49}$, so $r^{(d)}_{7^k} = 7^{dk}$.

For the seven new 2D mixed-period families, exact integer execution of the two-level formula (Claim 2) in `code/verify_hard_square_audit.py` establishes for all $k \ge 1$:
$A_2(2\cdot 7^k) \equiv 28 \pmod{49}$,
$A_2(2\cdot 13^k) \equiv 111 \pmod{169}$,
$A_2(3\cdot 7^k) \equiv 6 \pmod{49}$,
$A_2(3\cdot 11^k) \equiv 12 \pmod{121}$,
$A_2(3\cdot 13^k) \equiv 138 \pmod{169}$,
$A_2(4\cdot 7^k) \equiv 36 \pmod{49}$, and
$A_2(5\cdot 3^k) \equiv 7 \pmod{9}$.
Exhaustive exact checks over $z \in \mathbb{Z}/p^2\mathbb{Z}$ verify that none of these residues is a $p$th power modulo $p^2$ (note $(2, 7)$ already has $v_7(28) = 1$), so $p^{2k} \mid r^{(2)}_{m p^k}$ for every $k \ge 1$.

### 4. Proof of Claim 4 (Direct 2-step coupling sharpening)

Adopt the bipartite gauge and alternating-gauge strip setup of Claim 4 of `2026-12-13-codex-scheduled.md`: $V(H) = L \sqcup R$, column $0$ and column $1$ carry the standard gauge (occupation on $L$, vacancy on $R$), column $2$ carries the reversed gauge (vacancy on $L$, occupation on $R$), column $3$ carries the standard gauge, and so on. Fix any strip length $N \ge 3$ and any cover $x < x'$ in standard gauge differing at a single vertex $v \in V(H)$.

Let $(\sigma^-, \sigma^+)$ be a stationary monotone Glauber coupling of the $N$-column strip conditioned on column $0$ equal to $x'$ (lower strip $\sigma^-$) and $x$ (upper strip $\sigma^+$), so $\sigma^- \le \sigma^+$ coordinatewise in the alternating gauge. In column $1$, every site $w \ne v$ has identical (vacancy or absent) pin status in $\sigma^-$ and $\sigma^+$, while $(1, v)$ is pinned physically vacant in one strip and unpinned in the other. Put $q_w := 1/(1 + t_w)$ and $p_w := t_w/(1 + t_w)$. Recall that under a coupled single-site update at any site $z = (c, w)$:
- requesting physical vacancy in both strips succeeds with probability $\ge q_w$ whenever $z$ has no physical-occupation pin (here all pins are physical vacancy pins);
- when $z$ is blocked (or pinned vacant) in one strip and unblocked and unpinned in the other, requesting physical occupation in the free strip succeeds with probability $p_w$.

Apply the following deterministic sequence of $4m$ coupled single-site updates (preserving marginals and the alternating-gauge order $\sigma^- \le \sigma^+$):
1. Reset $(1, w)$ for all $w \in V(H) \setminus \{v\}$ to physical vacancy in both strips (probability $\ge \prod_{w \ne v} q_w$).
2. Reset $(2, w)$ for all $w \in V(H)$ to physical vacancy in both strips (probability $\ge \prod_w q_w$).
3. Update $(1, v)$: all neighbors of $(1, v)$ in columns $1$ and $2$ are physically vacant, so the free strip becomes physically occupied at $(1, v)$ while the pinned strip stays vacant (probability $p_v$).
4. Reset $(3, w)$ for all $w \in V(H)$ to physical vacancy in both strips (probability $\ge \prod_w q_w$).
5. Update $(2, v)$: in the strip where $(1, v)$ is occupied, $(2, v)$ is forced physically vacant; in the other strip, $(1, v)$, all of column $2$, and $(3, v)$ are physically vacant, so $(2, v)$ becomes physically occupied (probability $p_v$). Thus $\sigma^-(2, v) = 0$ and $\sigma^+(2, v) = 1$ in the reversed gauge of column $2$ (matching $\sigma^- \le \sigma^+$).
6. Choose a spanning tree of the connected bipartite graph $H$ rooted at $v$ and traverse the $m - 1$ vertices $w \in V(H) \setminus \{v\}$ in parent-before-child order, updating $(2, w)$ at each step. Maintain the invariant that all $L$ sites of column $2$ are physically empty in $\sigma^+$ and all $R$ sites of column $2$ are physically empty in $\sigma^-$ (since columns $1$ and $3$ are physically empty outside $(1, v)$, and after Step 5 the invariant holds at $v$ because in reversed gauge $\sigma^-(2, v) = 0$ means $v$ is occupied in $\sigma^-$ if $v \in L$ and vacant in $\sigma^-$ if $v \in R$, while $\sigma^+(2, v) = 1$ is opposite). When updating a child $w$ of an already-disagreeing parent $u$:
   - if $w \in L$ ($u \in R$), then $u$ is physically occupied in $\sigma^+$, forcing $(2, w)$ physically vacant in $\sigma^+$ (reversed gauge $1$), while all neighbors of $(2, w)$ in $\sigma^-$ (namely $(1, w)$, $(3, w)$, and all $R$ sites of column $2$) are physically vacant, so $(2, w)$ becomes physically occupied in $\sigma^-$ (reversed gauge $0$) with probability $p_w$;
   - if $w \in R$ ($u \in L$), then $u$ is physically occupied in $\sigma^-$, forcing $(2, w)$ physically vacant in $\sigma^-$ (reversed gauge $0$), while all neighbors of $(2, w)$ in $\sigma^+$ are physically vacant, so $(2, w)$ becomes physically occupied in $\sigma^+$ (reversed gauge $1$) with probability $p_w$.

After Step 6, column $2$ satisfies $\sigma^-_2 = \mathrm{bottom}_{\mathrm{rev}}$ and $\sigma^+_2 = \mathrm{top}_{\mathrm{rev}}$ in reversed gauge, which in the **standard gauge** is $\sigma^-_2 = \mathrm{top}$ and $\sigma^+_2 = \mathrm{bottom}$! Since the alternating-gauge order $\sigma^-_2 \le_{\mathrm{rev}} \sigma^+_2$ reverses to $\sigma^+_2 \le_{\mathrm{std}} \sigma^-_2$ in standard gauge, for every standard-gauge increasing function $f$ we have $f(\sigma^-_2) - f(\sigma^+_2) \ge 0$ everywhere and $f(\sigma^-_2) - f(\sigma^+_2) = \operatorname{osc} f$ on this event. The event probability is at least
$$\left(\prod_{w \ne v} q_w\right)\left(\prod_w q_w\right) p_v \left(\prod_w q_w\right) p_v \left(\prod_{w \ne v} p_w\right) = \frac{p_v}{q_v} \prod_{w \in V(H)} q_w^3 p_w = t_v \prod_{w \in V(H)} \frac{t_w}{(1 + t_w)^4} = \delta_v.$$
Let $P_N^{(2)}(x, \cdot)$ denote the column-$2$ marginal of the $N$-column strip conditioned on column $0 = x$. Taking expectations yields $(P_N^{(2)} f)(x') - (P_N^{(2)} f)(x) \ge \delta_v \operatorname{osc} f$. Because $P_N^{(2)}(x, z) = (T^2)_{xz}(T^{N-2}b)_z / (T^N b)_x \to (T^2)_{xz} u_z / (\rho^2 u_x) = B_{xz}$ as $N \to \infty$ (by primitivity of $T$), passing to the limit gives $(Bf)(x') - (Bf)(x) \ge \delta_v \operatorname{osc} f \ge \delta^* \operatorname{osc} f$.

To deduce the spectral gap cleanly (fixing the step-ordering slip of Catch 2 and retaining $1/r^2$ of Catch 3): let $h \in C$ be the top centered eigenfunction of $B$ with eigenvalue $s = r^2 > 0$, strictly increasing on every cover. For any centered eigenfunction $g$ of $B$ with eigenvalue $a \in [0, s]$ linearly independent of $h$, define $t_\pm = \max_{x < x'} \mp (g(x') - g(x))/(h(x') - h(x))$ and $f_\pm = t_\pm h \pm g \in C \setminus \{0\}$. At a cover $x_\pm < x'_\pm$ realizing the maximum, $f_\pm(x'_\pm) - f_\pm(x_\pm) = 0$, so
$$t_\pm (s - a)\bigl(h(x'_\pm) - h(x_\pm)\bigr) = (Bf_\pm)(x'_\pm) - (Bf_\pm)(x_\pm) \ge \delta^* \operatorname{osc} f_\pm > 0.$$
Since $s - a \ge 0$ and $h(x'_\pm) - h(x_\pm) > 0$, this forces $s - a > 0$ and $t_\pm > 0$ first. Now $h(x'_\pm) - h(x_\pm) \le \operatorname{osc} h$ may be substituted without reversing signs, giving $t_\pm (s - a)\operatorname{osc} h \ge \delta^* \operatorname{osc} f_\pm$. Adding the two signs and using $\operatorname{osc} f_+ + \operatorname{osc} f_- = (t_+ + t_-)\operatorname{osc} h$ yields $s - a \ge \delta^*$, i.e., every remaining eigenvalue $\mu$ of $P$ satisfies $\mu^2 \le r^2 - \delta^* = r^2(1 - \delta^*/r^2)$.

Finally, to see $\delta^* > \eta^{5m+1}$ for all $t_w > 0$: since $q_w, p_w \ge \eta$ and $\eta \le 1/2$, we have $\delta_v = q_v^{-1} p_v \prod_w q_w^3 p_w = (\prod_{w \ne v} q_w)(\prod_w q_w)^2 p_v (\prod_w p_w) \ge \eta^{4m} > \eta^{5m+1}$ (as $q_w, p_w \in (0, 1)$ and $\eta \le 1/2 < 1$).

### 5. Proof of Claim 5 (Exponential intersecting-family lower bound)

Since $H = (L \sqcup R, E)$ is connected and $m = |L| + |R| \ge 2$, both color classes $L$ and $R$ are nonempty. Fix any $i_0 \in L$ and $j_0 \in R$, and define the two families of independent sets of $H$:
$$\mathcal{F}_L := \{S \subseteq L : i_0 \in S\}, \qquad \mathcal{F}_R := \{S \subseteq R : j_0 \in S\}.$$
Because $L$ and $R$ are independent sets with $L \cap R = \varnothing$:
1. $\mathcal{F}_L$ and $\mathcal{F}_R$ are disjoint collections of valid independent sets of $H$;
2. $\mathcal{F}_L$ is intersecting (every member contains $i_0$), so $T_{S_1, S_2} = 0$ for all $S_1, S_2 \in \mathcal{F}_L$;
3. $\mathcal{F}_R$ is intersecting (every member contains $j_0$), so $T_{S_1, S_2} = 0$ for all $S_1, S_2 \in \mathcal{F}_R$;
4. every $S_1 \in \mathcal{F}_L$ and $S_2 \in \mathcal{F}_R$ are disjoint, so $T_{S_1, S_2} = \sqrt{w(S_1)w(S_2)}$.

Define the nonzero orthogonal vectors $v_L = \sum_{S \in \mathcal{F}_L} \sqrt{w(S)}\,\mathbf{e}_S$ and $v_R = \sum_{S \in \mathcal{F}_R} \sqrt{w(S)}\,\mathbf{e}_S$. Then
$$\|v_L\|^2 = \sum_{S \in \mathcal{F}_L} w(S) = t_{i_0} \prod_{i \in L \setminus \{i_0\}} (1 + t_i) = \frac{t_{i_0}}{1 + t_{i_0}} \prod_{i \in L} (1 + t_i),$$
$$\|v_R\|^2 = \sum_{S \in \mathcal{F}_R} w(S) = \frac{t_{j_0}}{1 + t_{j_0}} \prod_{j \in R} (1 + t_j),$$
$v_L^T T v_L = v_R^T T v_R = 0$, and $v_L^T T v_R = \left(\sum_{S_1 \in \mathcal{F}_L} w(S_1)\right)\left(\sum_{S_2 \in \mathcal{F}_R} w(S_2)\right) = \|v_L\|^2 \|v_R\|^2$. Taking $w = v_L/\|v_L\| - v_R/\|v_R\|$ gives $\|w\|^2 = 2$ and $w^T T w = -2\|v_L\|\|v_R\|$. By the Rayleigh principle and Claim 4 ($\lambda_{\min}(T) = -\rho r$),
$$\rho r = -\lambda_{\min}(T) \ge -\frac{w^T T w}{\|w\|^2} = \|v_L\|\|v_R\| = \sqrt{\frac{t_{i_0}}{1 + t_{i_0}}\,\frac{t_{j_0}}{1 + t_{j_0}} \prod_{v \in V(H)} (1 + t_v)}.$$
Maximizing over $i_0 \in L, j_0 \in R$ gives the stated bound. At unit activities, $\frac{1}{2}\cdot \frac{1}{2}\cdot 2^m = 2^{m-2}$, so $\rho r \ge 2^{(m-2)/2}$. At $m = 2$ ($H = K_2$) with equal activities $t_1 = t_2 = t$, the eigenvalues of $T$ are $\frac{1+t \pm \sqrt{(1+t)^2 + 4t}}{2}$ and $-t$, so $\rho r = t = \sqrt{\frac{t}{1+t}\frac{t}{1+t}(1+t)^2}$ is exact. At $m = 3$ and unit activity, $\sqrt{2} > (1 + \sqrt{3})/2$ (since $36 > 32 \implies 6 > 4\sqrt{2} \implies 9 - 4\sqrt{2} > 3 \implies 2\sqrt{2} - 1 > \sqrt{3}$).

### 6. Proof of Claim 6 (Sharpened constants for `2026-12-12-codex-new-r1-c.md`)

- **Root Lipschitz constant:** In Section 1 of `2026-12-12-codex-new-r1-c.md`, for every $0 < t \le 1$, all occupancy odds satisfy $R, R_i \in [0, t]$. Since $u \mapsto u/(1+u)$ is increasing on $[0, \infty)$, each root partial derivative satisfies
  $$\left|\frac{\partial y}{\partial y_i}\right| = \sqrt{\frac{R}{1+R}}\sqrt{\frac{R_i}{1+R_i}} \le \frac{t}{1+t} \le \frac{1}{2}.$$
  Summing over the at most $4$ children of the root yields a root Lipschitz constant of at most $2$ (instead of $4$), halving the error bound from $8(5/6)^{n-3}$ to $4(5/6)^{n-3}$.
- **Unconditional degree-separation constant:** In Section 4 of `2026-12-12-codex-new-r1-c.md`, let $0 < c < \log(6/5)/\log \kappa_2$. Then $\kappa_2^c \cdot (5/6) < 1$, so we may pick $\varepsilon > 0$ such that $(\kappa_2 + \varepsilon)^c \cdot (5/6) < 1$. By Claim 2 of `2026-12-12-codex-new-r1-c.md`, $\gamma_n$ strictly decreases to $\kappa_2$ along even $n$, so $\kappa_2 < \gamma_n \le \kappa_2 + \varepsilon$ for all even $n \ge N_0(\varepsilon)$. For distinct even $m, n \ge N_0(\varepsilon)$ with $s = \min(m, n)$ and $\ell = \operatorname{lcm}(r_m, r_n)$, the mean value theorem for $x \mapsto e^{\ell x}$ on $[\log \kappa_2, \log(\kappa_2 + \varepsilon)]$ and the pairwise comparison $|\log \gamma_m - \log \gamma_n| \le 4(5/6)^{s-3}$ give
  $$1 \le |\gamma_m^\ell - \gamma_n^\ell| \le \ell (\kappa_2 + \varepsilon)^\ell \cdot 4 (5/6)^{s-3}.$$
  If $\ell \le c s$, the right-hand side is at most $4 c s (5/6)^{-3} \bigl((\kappa_2 + \varepsilon)^c \cdot \frac{5}{6}\bigr)^s \to 0$ as $s \to \infty$, impossible for $s \ge N_c$. Using $\gamma_4 = 743^{1/16} < 1.512$ gives the explicit non-asymptotic threshold $c < \log(6/5)/\log(1.512) \approx 0.4408$ valid starting from $N_0 = 4$.

## Verification

All prior scripts and our independent exact-arithmetic verification suite were executed from the repository root with Python 3:

1. `python3 attempts/hard-square-entropy-constant/code/check_signed_strip.py`: passed (`25704 rational coupling inequalities passed`, `210 exact twisted or ordinary trace signs passed`).
2. Inline script extracted from `attempts/hard-square-entropy-constant/2026-12-13-codex-scheduled.md`: passed (`All exact checks passed.`, 47s).
3. Independent audit and sharpening script `python3 attempts/hard-square-entropy-constant/code/verify_hard_square_audit.py`: passed (`ALL INDEPENDENT AUDIT & SHARPENING CHECKS PASSED.`, 56s):
   - Claim 1 audit + self-contained exact-rational Pisot exclusion ($1.5029 < \kappa_2 < 1.512$, Descartes sign-change verification of $P_5(1+y)$ and $P_6(1+y)$, and Chan-table Farey mediant check);
   - Hall–Weisner $d$-dimensional telescoping identity for all $d \in \{1, 2, 3, 4\}$, $p \in \{2, 3, 5, 7\}$, $b \in \{1, \dots, 5\}$;
   - Claims 2 & 3 audit: two-level formula cross-checked against full Möbius inversion and exact torus traces, all 35 primes $p \le 149$, all 9 infinite 2D mixed-period families, $A_2(2\cdot 3^k) \equiv 1 \pmod{81}$ for $k \ge 3$, and exact 3D checks $A_3(2) = 35 \equiv 3 \pmod 4$ and $A_3(3) = 11776 \equiv 4 \pmod 9$;
   - Claim 4 audit including fractional profiles with $0 < t_i < 1$: `64260` original coupling inequalities + `27000` sharpened direct 2-step rational checks;
   - Claim 5/6 intersecting-family exponential bound: `654` connected bipartite graph/activity instances ($2 \le m \le 5$);
   - `2026-12-12-codex-new-r1-c.md` rational and constant checks.

Every numerical certification in `code/verify_hard_square_audit.py` uses exact `int` and `fractions.Fraction` arithmetic with zero floating point. No paired Lean 4 problem module exists at this revision (`lean_status: pending`).

## Dead ends

1. **False lead on a $2$-adic limit $\lim_{k \to \infty} A_2(2^k) = 7$:** Direct computation revealed $A_2(2) = 7$, $A_2(4) - 7 = 2^5 \cdot 23$, $A_2(8) - 7 = 2^7 \cdot 1666065957$, $A_2(16) - 7 \equiv 2^9 \pmod{2^{12}}$, and stabilized $2$-adic residues $A_2(2^k) \equiv 7 \pmod{2^b}$ for all $b \in \{3, 4, 5, 6, 7\}$ (and $\lim_{e\to\infty} i(C_m \square C_{2^e}) = 7$ in $\mathbb{Z}_2$ for $m = 4, 8, 12$). However, testing $C_{16}$ refuted the naive conjecture for fixed-$m$ cylinders: $\operatorname{tr}(T_{C_{16}}^{2^e}) \equiv 327 \equiv 71 \pmod{128}$ for $e \ge 5$ (even though $A_2(16) \equiv 7 \pmod{512}$). Thus the $2$-adic limit of $A_2(2^k)$ modulo higher powers of $2$ remains open (and even if it equalled $7$, that would not resolve algebraicity of $\kappa_2$).
2. **Vanishing mod-$p^2$ obstructions in higher dimensions and mixed families:** Claim 3 proves that the mod-$p^2$ non-$p$th-power obstruction fails identically at $(p, d) = (5, 4j+3)$ (including $3$D hard cubes!) and $(p, d) = (7, 6j)$. Likewise, in $2$D along $n = 2\cdot 3^k$, exact modular transfer-matrix traces give $A_2(6) \equiv 1 + 16\cdot 27 \pmod{3^6}$ ($v_3 = 3$) and $A_2(18) \equiv 1 + 2\cdot 3^6 \pmod{3^7}$ ($v_3 = 6$), while $A_2(2\cdot 3^k) \equiv 1 \pmod{81}$ for all $k \ge 3$. No finite mod-$3^b$ check can *prove* a perfect cube, nor did we find a $3$-adic obstruction along $2\cdot 3^k$.
3. **Thermodynamic-limit / odd-square obstruction remains open:** Although Claims 4–5 exponentially tighten the fixed-width spectral gap $\delta^*$ and subleading growth $\rho r$, $\delta^*$ still decays exponentially ($2^{-4m}$) with the transverse width $m$. Thus fixed-width spectral separation cannot rule out Svoray's exceptional set at odd square tori $C_n \square C_n$ (where both dimensions grow simultaneously) and does not settle whether $\kappa_2$ is algebraic.

## Publication Triage (*IEEE T-IT* Rubric)

Evaluating `2026-12-13-codex-scheduled.md` (and the combined `2026-12-12` + `2026-12-13` + current sharpenings package) against the four-axis *IEEE T-IT* editorial bar in `paper/MANUSCRIPT_STANDARDS.md`:

| Axis | Score (`1--5`) | Honest Assessment |
|---|---|---|
| **Mathematical Correctness & Rigor** | **4 / 5** *(currently blocked from 5/5 by Lean gate)* | All theorems are mathematically sound and certified by independent exact rational arithmetic; our audit repaired the minor step-ordering slip in Claim 4, eliminated the external Chan-table reliance for Pisot exclusion, and covered $t_i < 1$. **Blocking gate:** zero Lean 4 formalization exists yet, and Claim 1's rational-denominator bound remains conditional on Chan's unformalized FPSAC 2015 numerical CTM tables. |
| **Originality & Technical Novelty** | **3 / 5** | Mixed across components. Pisot-gap exclusion + Farey mediant is thin (`2/5`); the $p$-adic Hall–Weisner congruence and prime-power/mixed-period degree bounds cleanly extend Svoray (2026) (`3/5`); the bipartite transfer-matrix signed subleading spectral gap + twisted-seam asymptotics + exponential $\rho r$ bound is the strongest, most original contribution (`3.5--4/5`), going beyond Levin–Peres Lemma 22.17, van den Berg–Steif, and Guo–Blöte (2002). Overall solidly Note-level, below the `4/5` Full-Paper bar. |
| **Significance & Scope** | **3 / 5** *(borderline `2.5--3/5` for IEEE T-IT)* | Does not materially advance the headline algebraicity problem (indeed, the arithmetic bounds obstruct Svoray's low-degree transcendence route rather than opening one). The fixed-width spectral gap decays as $2^{-4m}$ and does not control the 2D thermodynamic limit or odd-square tori. Moreover, the Pisot/$p$-adic arithmetic material sits closer to algebraic combinatorics/number theory than core information theory. |
| **Clarity, Conciseness & Exposition** | **3 / 5** | Individual proofs are crisp and readable, but `2026-12-13-codex-scheduled.md` stitches together two essentially disjoint topics (Pisot/$p$-adic torus arithmetic and monotone-coupling transfer-matrix spectral theory) that lack a single unifying theorem. |

**Strongest Case for Rejection:**
The combined work leaves the stated open problem (algebraicity of $\kappa_2$) completely untouched, bundles three loosely connected partial results (an elementary Pisot/Farey interval lookup, $p$-adic subgroup-lattice orbit counting extending Svoray 2026, and fixed-width bipartite transfer-matrix spectral theory), lacks any Lean 4 verification, and offers a fixed-width spectral gap ($2^{-4m}$) too weak to say anything about growing-width 2D constrained codes or odd-square tori. Even if every result were Lean-formalized, a referee at *IEEE Transactions on Information Theory* could reasonably reject the combined manuscript as a fragmented collection of incremental combinatorial/number-theoretic observations with marginal impact on 2D constrained-coding capacity.

**Recommendation: `Hold / Do Not Paper`** for the combined bundle as currently constituted.

**Conditional path to a Note Preprint (if pursued later):** Do **not** draft a Full Paper. If a standalone **Note Preprint** is desired after clearing the Lean 4 gate (`lean/InfoTheory/PaperProofs/`), decouple the two halves and focus **exclusively** on the strongest cohesive piece:
- *Candidate Note:* **Signed Subleading Spectrum and Twisted-Seam Partition-Function Asymptotics for Hard-Core Transfer Matrices on Bipartite Strips** (Claims 4–5 of `2026-12-13-codex-scheduled.md` + our Claims 4–5 direct 2-step coupling $\delta^*$ and exponential intersecting-family bound $\rho r \ge \|v_L\|\|v_R\|$, optionally paired with the uniform even-torus $-1/5$ bound of `2026-12-12-codex-new-r1-c.md` Claim 2). Even that focused Note sits near the `3/5` Significance boundary unless either (a) the Lean 4 formalization of the finite-strip coupling + cone contraction is carried through cleanly, or (b) the spectral gap can be strengthened to width-uniform regimes.

## References

- Prior attempts audited: `attempts/hard-square-entropy-constant/2026-12-12-codex-new-r1-c.md` and `attempts/hard-square-entropy-constant/2026-12-13-codex-scheduled.md` (with `attempts/hard-square-entropy-constant/code/check_signed_strip.py`).
- N. J. Calkin and H. S. Wilf, *The number of independent sets in a grid graph*, SIAM J. Discrete Math. 11 (1998), 54–60. (Log-convexity / Cauchy–Schwarz transfer-matrix lower bound framework used in Claim 1.)
- J. Dufresnoy and C. Pisot, *Étude de certaines fonctions méromorphes bornées sur le cercle unité. Application à un ensemble fermé d'entiers algébriques*, Ann. Sci. École Norm. Sup. (3) 72 (1955), 69–92, pp. 91–92. (Fifth and sixth smallest Pisot numbers $\theta_5, \theta_6$.)
- Y.-B. Chan, *Upper bounds on the growth rates of hard squares and related models via corner transfer matrices*, DMTCS Proc. FPSAC 2015, pp. 793–804 (DOI `10.46298/dmtcs.2486`); and Y.-B. Chan and A. Rechnitzer, arXiv:1411.7442. (External numerical enclosure used in Claim 1 of `2026-12-13-codex-scheduled.md`; bypassed by our Claim 1 for Pisot exclusion.)
- Y. Svoray, *The Algebraicity Problem for Hard-Core Entropy Constants on the Discrete Hypertori*, arXiv:2608.28332v2 (2026). (Prior $p$-adic stabilization and mod-$p^2$ prime tests in 2D for $p = 2, 3, 5$; our Claims 2–3 give the general $d$-dimensional Hall–Weisner telescoping formula, exact closed forms for $p \in \{2, 3, 5, 7\}$ across all $d \ge 1$, and seven new 2D mixed-period families.)
- K. Liang, *Independent Set Enumeration and Estimation of Related Constants of Grid Graphs and Their Variants*, arXiv:2507.04007v2 (2025). (Periodic surface conjecture resolved in `2026-12-12-codex-new-r1-c.md` Claim 1.)
- L. Weisner, *Abstract theory of inversion of finite series*, Trans. Amer. Math. Soc. 38 (1935), 474–484; P. Hall, *The Eulerian functions of a group*, Quart. J. Math. 7 (1936), 134–151. (Möbius function of the subgroup lattice of a finite $p$-group used in Claim 2.)
- L. Li, P. Lu, and Y. Yin, *Correlation decay up to uniqueness in spin systems*, SODA 2013 (arXiv:1111.7064). (Potential method underlying `2026-12-12-codex-new-r1-c.md` Claim 1 and our Claim 6.)
- J. van den Berg and J. E. Steif, *Percolation and the hard-core lattice gas model*, Stoch. Process. Appl. 49 (1994), 179–197; R. Pavlov, *Approximating the hard square entropy constant with probabilistic methods*, Ann. Probab. 40 (2012), 2362–2399; D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., Lemma 22.17; W. Guo and H. W. J. Blöte, *Finite-size analysis of the hard-square lattice gas*, Phys. Rev. E 66 (2002), 046140. (Primary literature checked via web search for novelty of Claims 4–5.)
- **Novelty check:** Web searches covered Dufresnoy–Pisot exclusions for $\kappa_2$, Svoray (2026), Chan (2015) / Chan–Rechnitzer (2014), Liang (2025), hard-core transfer-matrix subleading eigenvalues on bipartite strips, and torus independent-set congruences modulo prime powers. The Hall–Weisner Möbius function and Calkin–Wilf Cauchy–Schwarz method are classical; their specific applications here—eliminating the Chan-table dependency for Pisot exclusion, the closed-form $d$-dimensional mod-$p^2$ formulas for $p = 2, 3, 5, 7$ (including the mod-$25$ vanishing at $d \equiv 3 \pmod 4$ and mod-$49$ vanishing at $d \equiv 0 \pmod 6$), the direct 2-step coupling bound $\delta^*$, and the exponential intersecting-family bound $\rho r \ge \|v_L\|\|v_R\|$—were not found in the searched literature.

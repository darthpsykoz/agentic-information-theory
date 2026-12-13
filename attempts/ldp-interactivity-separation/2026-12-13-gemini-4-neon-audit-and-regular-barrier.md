---
problem: ldp-interactivity-separation
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We perform an independent line-by-line audit of the first attempt `2026-12-12-codex-new-r1-e.md` (which proves $n_{\mathrm{SI}}(k,\alpha,\varepsilon) \asymp n_{\mathrm{NI}}(k,\alpha,\varepsilon) \asymp 1/(\varepsilon^2 R(k,\alpha))$ throughout the entire feasible range $F := k(1-\alpha) \ge h(k)$ and determines $1/R(k,\alpha)$ up to constants everywhere outside the narrow transition window $c k^{1/4} < g < C k^{1/4}\sqrt{\log k}$), confirming all three of its claims without error. We then establish two self-contained exact/quantitative results on the variational functional $R(k,\alpha)$ and its near-one transition window:

1. **Exact global $k = 2$ variational curve:** For every feasible $\alpha \in (0, \sqrt{2}-1]$,
   $$R(2,\alpha) = \alpha^2\Big(1 + \frac{\alpha}{2}\Big)^2,$$
   uniquely attained (up to row/column permutation) by the uniform-marginal symmetric law $P_*(\alpha) = \begin{pmatrix} 1/4+\delta & 1/4-\delta \\ 1/4-\delta & 1/4+\delta \end{pmatrix}$ with $\delta = \frac{\alpha}{2} + \frac{\alpha^2}{4}$. This gives the exact non-asymptotic constant and positive cubic correction $+\alpha^3 + \alpha^4/4$ above the general Cauchy–Schwarz lower bound $4\alpha^2/k^2 = \alpha^2$.
2. **Universal deterministic $d$-regular bipartite graph barrier:** For **every** simple $d$-regular bipartite graph $G = ([k],[k],E)$ ($2 \le d \le k$) and its uniform edge distribution $P_G = \frac{1}{kd} A_G$, we prove explicit non-asymptotic overlap lower bounds in every degree regime ($k \ge 6$ for Bound A, $k \ge 121$ for Bound C), yielding the universal minimax barrier
   $$L(P_G) \ge s + \frac{\sqrt{s}}{4} - 2 = k^{1/2} + \frac{1}{4}k^{1/4} - 2 \qquad (k \ge 121,\; 2 \le d \le k),$$
   with explicit trade-off $L(P_G) \ge s + \max\!\big(\frac{s}{4d} - 2,\; \frac{d-1}{4} - \frac{3}{2}\big)$ for $2 \le d \le \frac{4}{5}s$. Thus the $\Theta(\sqrt{s}) = \Theta(k^{1/4})$ phase-transition scale of $1/R(g)$ in `2026-12-12-codex-new-r1-e.md` is not an artifact of non-uniform marginals or random-graph fluctuations: no simple $d$-regular bipartite uniform edge law—including algebraic $C_4$-free projective planes or Ramanujan expanders—can push $L(P_G)$ below $s + \frac{1}{4}\sqrt{s} - 2$.

All audit checks and new bounds are verified computationally by `attempts/ldp-interactivity-separation/code/verify_ldp_audit_and_bounds.py`.

## Approach

We keep the exact notation of `2026-12-12-codex-new-r1-e.md`: $s = \sqrt{k}$, $F = k(1-\alpha)$, $g = 1 + (F - s)_+$, $m = \lfloor s \rfloor$, $h(k) = m + (s - m)^2$, and for $P \in \Delta_{k \times k}$ with marginals $p, q$,
$$D = P - p q^\top, \qquad L(P) = k \max_{a, b \in \Delta_k} \sum_{i,j=1}^k \min(P_{ij}, a_i b_j) = k\big(1 - \mathrm{TV}(P, \mathrm{Prod})\big), \qquad R(k,\alpha) = \min_{L(P) \le F} \|D\|_F^2.$$

For Claim 2 ($k=2$), we exploit the rank-one structure of $P - pq^\top = \delta \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$, so $\|D\|_F^2 = 4\delta^2$ depends only on $|\delta| = |p_{11} - pq|$. After symmetry reduction to $\delta > 0$, $p + q \ge 1$, $p \ge q$, two explicit product witnesses—$(x, y) = (\sqrt{p_{11}}, \sqrt{p_{11}})$ when $\sqrt{p_{11}} \ge p$, and $(x, y) = (p, p_{11}/p)$ when $\sqrt{p_{11}} < p$—bound $\mathrm{TV}(P, \mathrm{Prod}) \le 2\sqrt{1/4+\delta} - 1$ uniformly over $\Delta_{2\times 2}$, while Cauchy–Schwarz certifies equality for $P_*(\alpha)$.

For Claim 3 (universal $d$-regular barrier), every nonempty row subset $A \subseteq [k]$ defines a valid product test $a = u_A$, $b = u_{N(A)}$ giving the exact simple-graph overlap certificate
$$L(P_G) \ge \min\!\Big(|A|,\; \frac{kd}{|N(A)|}\Big).$$
For small $d$, greedily extracting vertex-disjoint pairs of rows that share a column yields at least $\lceil k(d-1)/(2d) \rceil$ pairs each contributing at most $2d-1$ neighbors, giving $L(P_G) \ge s + \frac{s}{4d} - 2$. For moderate $d \le \frac{4}{5}s$, averaging $|N(A)|$ over uniformly random $r$-subsets $A \subseteq [k]$ yields $\mathbb{E}[|N(A)|] = k\big(1 - \binom{k-r}{d}/\binom{k}{d}\big)$, which we bound cleanly via a telescoping identity and fourth-order Taylor remainder without any graph-structure assumption, giving $L(P_G) \ge s + \frac{d-1}{4} - \frac{3}{2}$. Balancing the two regimes at $d = \sqrt{s}$ yields the universal $\frac{1}{4}k^{1/4} - 2$ excess.

## Claims

1. **[proved]** (**Independent audit of `2026-12-12-codex-new-r1-e.md`**) All three claims and proof steps in `2026-12-12-codex-new-r1-e.md`—specifically: (a) the exact feasibility boundary $F \ge h(k)$ via diagonal majorization and linear-interpolation gradient monotonicity; (b) the public-coin NI Frobenius tester ($\mathbb{E}[(x^\top D y)^4] \le 9\|D\|_F^4$, Paley–Zygmund constant $1/36$) and reverse-KL chain-rule bound $\mathrm{KL}(\Pi(N) \| \Pi(P)) \le (e^\varepsilon-1)^2 \sum_t \mathbb{E}_{Z_{<t} \sim \Pi(N)} \sum_z b_z \langle P - N, f_z \rangle^2$; (c) the 4-swap multivariate Leibniz martingale bound $\mathbb{E}[M_A(t)^2] \lesssim H^{|A|} \prod_{b \in A} \Delta_b^2$ (noting that same-side mixed derivatives $\partial_{t_1}\partial_{t_2} N(t)$ vanish identically, so one-step increments only involve $|B| \in \{1, 2\}$ while cumulative $M_A(t)$ reaches $|A| \le 4$); (d) the large-$F$ empirical-law Chernoff bound ($\frac{MF}{2k} \ge 156.25 k > 6k\ln 2$ with $\binom{3k}{k}^2 \le 2^{6k}$ rounded-up factor pairs); (e) the small-$g$ layer-cake collision argument and greedy-pairing lower bound $R \gtrsim 1/k$ for $g \le c\sqrt{s}$; and (f) the uniform-margin $d$-matching upper bound $L(P) \le s + O(d + s\log k/d)$ overlapping the swap converse on $[C k^{1/4}\sqrt{\log k}, k^{1/3}]$—are mathematically sound.
2. **[proved]** (**Exact global $k = 2$ variational constant**) For every feasible $\alpha \in (0, \sqrt{2}-1]$,
   $$R(2,\alpha) = \alpha^2\Big(1 + \frac{\alpha}{2}\Big)^2,$$
   uniquely attained (up to row/column permutation) by $P_*(\alpha) = \begin{pmatrix} 1/4+\delta & 1/4-\delta \\ 1/4-\delta & 1/4+\delta \end{pmatrix}$ with $\delta = \frac{\alpha}{2} + \frac{\alpha^2}{4}$.
3. **[proved]** (**Universal deterministic $d$-regular bipartite graph barrier**) Let $G = ([k], [k], E)$ be any simple $d$-regular bipartite graph ($2 \le d \le k$) and let $P_G = \frac{1}{kd} A_G$. Then:
   - **(Bound A, greedy shared-neighbor pairing)** For every $k \ge 6$ and $2 \le d \le k$,
     $$L(P_G) \ge s + \frac{s}{4d} - 2.$$
   - **(Bound B, uniform $r$-subset neighborhood averaging)** For every $k \ge 6$ and $2 \le d \le \frac{4}{5}s$,
     $$L(P_G) \ge s + \frac{d-1}{4} - \frac{3}{2}.$$
   - **(Bound C, high-degree regime)** For every $k \ge 121$ and $d > \frac{4}{5}s$, $L(P_G) \ge \max\big(\frac{11}{10}s - 1,\; d\big)$.
   - **(Universal minimax corollary)** Consequently, for every $k \ge 121$ and every $2 \le d \le k$,
     $$L(P_G) \ge s + \frac{\sqrt{s}}{4} - 2 = k^{1/2} + \frac{1}{4}k^{1/4} - 2.$$

## Details

### 1. Audit Notes on `2026-12-12-codex-new-r1-e.md`

We explicitly verified each delicate step of `2026-12-12-codex-new-r1-e.md`:

- **Reverse-KL direction & adaptivity (lines 38–43):** For any $\varepsilon$-LDP channel $Q(z|x)$ with $b_z = \min_x Q(z|x)$ and $f_z(x) = (Q(z|x)/b_z - 1)/(e^\varepsilon - 1) \in [0, 1]$, we have $P_Z(z) \ge b_z$ and $N_Z(z) - P_Z(z) = b_z(e^\varepsilon - 1)\langle N - P, f_z\rangle$, so
  $$\mathrm{KL}(N_Z \| P_Z) \le \chi^2(N_Z \| P_Z) = \sum_z \frac{(N_Z(z) - P_Z(z))^2}{P_Z(z)} \le (e^\varepsilon - 1)^2 \sum_z b_z \langle P - N, f_z \rangle^2.$$
  By the KL chain rule, $\mathrm{KL}(\Pi(N) \| \Pi(P)) = \sum_{t=1}^n \mathbb{E}_{Z_{<t} \sim \Pi(N)} [\mathrm{KL}(N_{Z_t|Z_{<t}} \| P_{Z_t|Z_{<t}})]$, so the history expectation is strictly under the product null $\Pi(N)$—which is what makes the 4-swap product-null interpolation valid for sequentially interactive protocols.
- **4-swap martingale structure (lines 75–83):** Interpolating two disjoint row swaps $(t_1, t_2)$ in $p$ and two disjoint column swaps $(t_3, t_4)$ in $q$ yields $N(t) = p(t_1, t_2) \otimes q(t_3, t_4)$. Because $p(t_1, t_2)$ is affine in $t_1, t_2$ on disjoint coordinates, $\partial_{t_1}\partial_{t_2} N(t) = 0$ and $\partial_{t_3}\partial_{t_4} N(t) = 0$ identically; only subsets $B \subseteq \{1,2,3,4\}$ with $|B \cap \{1,2\}| \le 1$ and $|B \cap \{3,4\}| \le 1$ produce nonzero one-step derivatives $\partial_B N(t)$, each with zero total sum and $\|\partial_B N(t)\|_1 = 2^{|B|}\prod_{b\in B}\Delta_b$. Hence the one-step ratio $|\partial_B N_{Z_t|Z_{<t}}(z)| / N_{Z_t|Z_{<t}}(z) \le (e^\varepsilon - 1) 2^{|B|} \prod_{b\in B} \Delta_b$ holds pointwise with conditional mean zero, and the inductive bound $\mathbb{E}[M_A(t)^2] \lesssim H^{|A|}\prod_{b\in A} \Delta_b^2$ follows for all $A \subseteq \{1,2,3,4\}$ (including $|A|=3,4$ arising from cross-time products).
- **Large-$F$ Chernoff union bound (line 49):** Rounding each coordinate of $a, b \in \Delta_k$ up to a multiple of $1/k$ produces nonnegative integers summing to at most $2k$, giving at most $\binom{3k}{k}^2 \le 2^{6k}$ pairs with $\sum a_i' \le 2$, $\sum b_j' \le 2$. For $Y_m = \min(1, M a'_{I_m} b'_{J_m}) \in [0, 1]$ with $\mathbb{E}[Y_m] \le 4M/k^2 \le F/(8k)$, convexity of $e^y$ on $[0, 1]$ gives $\mathbb{E}[e^{Y_m}] \le \exp((e-1)F/(8k))$, so $\mathbb{P}(\sum_{m=1}^M Y_m \ge MF/k) \le \exp(-MF(1 - (e-1)/8)/k) \le \exp(-MF/(2k))$. For $F \ge 100s$ and $M = \lfloor kF/32 \rfloor$, $MF/(2k) \ge (100^2/64)k - O(s) = 156.25k - O(\sqrt{k}) \gg 6k\ln 2 \approx 4.16k$.
- **Regime coverage:** The five sub-regimes—(i) $\alpha \le 1/6$ (even-$l$ balanced perturbation), (ii) bounded $k \le K_0$ with $\alpha > 1/6$ ($R \ge 4\alpha^2/k^2 = \Omega_{K_0}(1)$ and $T = \Omega(1)$), (iii) $F \ge 100s$ (empirical uniform-cell law), (iv) $F \le 100s$ with $g \ge C\sqrt{s\log k}$ (uniform-margin $d$-matching law), and (v) $F \le 100s$ with $g \le k^{1/3}$ (4-swap SI converse on a minimizer of $R$)—genuinely cover every feasible pair $(k, \alpha)$ with overlap $[C k^{1/4}\sqrt{\log k}, k^{1/3}]$.

### 2. Proof of Claim 2 (Exact Global $k = 2$ Variational Constant)

Let $P = \begin{pmatrix} p_{11} & p_{12} \\ p_{21} & p_{22} \end{pmatrix} \in \Delta_{2\times 2}$ have row marginals $(p, 1-p)$, column marginals $(q, 1-q)$, and correlation $\delta := p_{11} - pq$. Then $P - pq^\top = \begin{pmatrix} \delta & -\delta \\ -\delta & \delta \end{pmatrix}$, so $\|P - pq^\top\|_F^2 = 4\delta^2$.

**Step 1 (Lower bound on $R(2,\alpha)$).** Suppose $\mathrm{TV}(P, \mathrm{Prod}) \ge \alpha > 0$, so $\delta \ne 0$. By permuting columns if needed, assume $\delta > 0$; by simultaneously swapping both rows and both columns (which preserves $\delta$ and maps $(p,q) \mapsto (1-p, 1-q)$), assume $p + q \ge 1$; by transposing $P$ if needed, assume $p \ge q$ (hence $p \ge 1/2$). Note $p_{11} = pq + \delta > pq$ and $p_{11} \le \min(p, q) \le p$.

- *Case 1: $\sqrt{p_{11}} \ge p$.* Then $\sqrt{p_{11}} \ge \max(p, q)$. Take the product law $a \otimes b$ with $a = b = (\sqrt{p_{11}}, 1 - \sqrt{p_{11}}) \in \Delta_2$. Then $a_1 b_1 = p_{11}$, $a_1 b_2 = \sqrt{p_{11}} - p_{11} \ge p - p_{11} = p_{12}$, $a_2 b_1 = \sqrt{p_{11}} - p_{11} \ge q - p_{11} = p_{21}$, and $a_2 b_2 = 1 - 2\sqrt{p_{11}} + p_{11} \le 1 - p - q + p_{11} = p_{22}$. Hence
  $$\mathrm{TV}(P, \mathrm{Prod}) \le \mathrm{TV}(P, a \otimes b) = p_{22} - a_2 b_2 = 2\sqrt{pq + \delta} - (p + q).$$
  Setting $s_0 := (p+q)/2 \ge 1/2$, AM–GM gives $pq \le s_0^2$, so
  $$2\sqrt{pq + \delta} - (p+q) \le 2\sqrt{s_0^2 + \delta} - 2s_0 = \frac{2\delta}{\sqrt{s_0^2 + \delta} + s_0} \le \frac{2\delta}{\sqrt{1/4 + \delta} + 1/2} = 2\sqrt{\tfrac{1}{4} + \delta} - 1,$$
  with equality if and only if $s_0 = 1/2$ and $pq = s_0^2$, i.e., $p = q = 1/2$.

- *Case 2: $\sqrt{p_{11}} < p$.* Since $q \ge 1 - p$, we have $p^2 > p_{11} = pq + \delta \ge p(1-p) + \delta > p(1-p)$, which forces $p > 1/2$ and
  $$\delta < p(2p - 1) < 2p(2p - 1) = \Big(2p - \frac{1}{2}\Big)^2 - \frac{1}{4},$$
  hence $\sqrt{1/4 + \delta} < 2p - 1/2$, i.e., $2p > \sqrt{1/4 + \delta} + 1/2$. Take $a = (p, 1-p)$ and $b = (y, 1-y)$ with $y = p_{11}/p = q + \delta/p \in (0, 1]$. Then $a_1 b_1 = p_{11}$, $a_1 b_2 = p - p_{11} = p_{12}$, $a_2 b_1 - p_{21} = (1-p)(q + \delta/p) - ((1-p)q - \delta) = \delta/p > 0$, and $p_{22} - a_2 b_2 = \delta/p > 0$. Therefore
  $$\mathrm{TV}(P, \mathrm{Prod}) \le \mathrm{TV}(P, a \otimes b) = \frac{\delta}{p} < \frac{2\delta}{\sqrt{1/4 + \delta} + 1/2} = 2\sqrt{\tfrac{1}{4} + \delta} - 1.$$

In both cases $\alpha \le 2\sqrt{1/4 + \delta} - 1$, which is equivalent to $\delta \ge \frac{\alpha}{2} + \frac{\alpha^2}{4}$, giving
$$\|P - pq^\top\|_F^2 = 4\delta^2 \ge \alpha^2\Big(1 + \frac{\alpha}{2}\Big)^2,$$
with equality forcing Case 1 and $p = q = 1/2$, i.e., $P = P_*(\alpha)$ up to row/column permutation.

**Step 2 (Exact TV of $P_*(\alpha)$).** Let $P_* = \begin{pmatrix} a & b \\ b & a \end{pmatrix}$ with $a = \frac{1}{4} + \delta \in (\frac{1}{4}, \frac{1}{2}]$ and $b = \frac{1}{4} - \delta \in [0, \frac{1}{4})$ (so $a + b = 1/2$). For any $(x, y) \in [0, 1]^2$, let $u = \sqrt{xy}$ and $v = \sqrt{(1-x)(1-y)}$. By Cauchy–Schwarz,
$$u + v = \sqrt{xy} + \sqrt{(1-x)(1-y)} \le \sqrt{(x + 1 - x)(y + 1 - y)} = 1.$$
Because $2\sqrt{a} > 1$, we cannot have both $u > \sqrt{a}$ and $v > \sqrt{a}$.
- If $u \le \sqrt{a}$ and $v \le \sqrt{a}$, maximizing the convex function $u^2 + v^2$ over $u, v \in [0, \sqrt{a}]$ with $u + v \le 1$ gives $u^2 + v^2 \le a + (1 - \sqrt{a})^2$, so
  $$\mathrm{ov}(P_*, (x,1-x)\otimes(y,1-y)) \le u^2 + v^2 + 2b \le a + (1 - \sqrt{a})^2 + 2b = 2(a+b) + 1 - 2\sqrt{a} = 2 - 2\sqrt{a}.$$
- If (say) $u > \sqrt{a}$, then $v \le 1 - u < 1 - \sqrt{a} < \sqrt{a}$, so $\min(a, u^2) + \min(a, v^2) = a + v^2 < a + (1-\sqrt{a})^2$, giving $\mathrm{ov} < 2 - 2\sqrt{a}$ again.

Since $(x, y) = (\sqrt{a}, \sqrt{a})$ attains $\mathrm{ov} = 2 - 2\sqrt{a}$, we conclude $\mathrm{TV}(P_*, \mathrm{Prod}) = 2\sqrt{1/4+\delta} - 1 = \alpha$, completing the proof of Claim 2. $\square$

### 3. Proof of Claim 3 (Universal Deterministic $d$-Regular Bipartite Graph Barrier)

Let $G = ([k], [k], E)$ be a simple $d$-regular bipartite graph ($2 \le d \le k$) and $P_G = \frac{1}{kd} A_G$. For any nonempty subset of rows $A \subseteq [k]$ and $B := N(A) \subseteq [k]$, taking $a = u_A$ and $b = u_B$ gives exactly $|A| d$ edges in $A \times B$ (each of mass $\frac{1}{kd}$ since $G$ is simple), so
$$L(P_G) \ge k \cdot |A| d \cdot \min\!\Big(\frac{1}{kd},\; \frac{1}{|A| |B|}\Big) = \min\!\Big(|A|,\; \frac{kd}{|N(A)|}\Big). \tag{$\star$}$$
Moreover, taking $A = B = [k]$ directly gives $L(P_G) \ge \min(k, d) = d$.

**Proof of Bound A ($2 \le d \le k$, $k \ge 6$).** Greedily extract vertex-disjoint pairs $\{r_1, r_2\} \subseteq [k]$ of rows sharing at least one common neighbor column. When the process terminates with $m$ pairs, the remaining $k - 2m$ rows have pairwise disjoint $d$-element neighborhoods in $[k]$, so $(k - 2m)d \le k$, hence $2m \ge k(1 - 1/d)$. Each extracted pair satisfies $|N(\{r_1, r_2\})| \le 2d - 1$. Set
$$t_0 := \sqrt{\frac{kd}{2(2d-1)}} = \frac{s}{2\sqrt{1 - \frac{1}{2d}}}.$$
For $d \ge 2$ and $k \ge 6$, we have $2t_0 \le \sqrt{4k/3} \le k/2 \le k(1 - 1/d) \le 2m$ (and $t_0 \ge \sqrt{6}/2 > 1$), so $t := \lfloor t_0 \rfloor \in \{1, \dots, m\}$ is valid. Taking $A$ to be the union of $t$ disjoint pairs gives $|A| = 2t$ and $|N(A)| \le (2d - 1)t$, whence $\frac{kd}{|N(A)|} \ge \frac{kd}{(2d-1)t} = \frac{2t_0^2}{t} \ge 2t$. By ($\star$) and the elementary inequality $(1 - x)^{-1/2} \ge 1 + x/2$ for $x \in [0, 1)$ (since $(1+x/2)^2(1-x) = 1 - \frac{3}{4}x^2 - \frac{1}{4}x^3 \le 1$),
$$L(P_G) \ge 2\lfloor t_0 \rfloor > 2t_0 - 2 = \frac{s}{\sqrt{1 - \frac{1}{2d}}} - 2 \ge s + \frac{s}{4d} - 2.$$

**Proof of Bound B ($2 \le d \le \frac{4}{5}s$, $k \ge 6$).** Let $r := \lfloor s + \frac{d-1}{4} \rfloor$ (so $1 \le r \le \frac{6}{5}s$ and $r + d \le k$ for $k \ge 6$). Choose $A \subseteq [k]$ uniformly among all $\binom{k}{r}$ subsets of size $r$. Every column $j \in [k]$ has degree $d$, so
$$\mathbb{P}(j \in N(A)) = 1 - \frac{\binom{k-d}{r}}{\binom{k}{r}} = 1 - \frac{\binom{k-r}{d}}{\binom{k}{d}} = 1 - \prod_{i=0}^{d-1}\Big(1 - \frac{r}{k-i}\Big).$$
Using the exact telescoping identity $1 - \prod_{i=0}^{d-1}(1 - x_i) = \sum_{i=0}^{d-1} x_i \prod_{\ell=0}^{i-1}(1 - x_\ell)$ with $\frac{r}{k} \le x_i = \frac{r}{k-i} \le \frac{r}{k-d+1}$, we obtain
$$\mathbb{P}(j \in N(A)) \le \frac{r}{k-d+1} \sum_{i=0}^{d-1}\Big(1 - \frac{r}{k}\Big)^i = \frac{k}{k-d+1}\left(1 - \Big(1 - \frac{r}{k}\Big)^d\right). \tag{$\dagger$}$$
Since $f_d(y) := (1-y)^d - \big(1 - dy + \binom{d}{2}y^2 - \binom{d}{3}y^3\big)$ satisfies $f_d(0) = f_d'(0) = f_d''(0) = f_d'''(0) = 0$ and $f_d^{(4)}(y) = d(d-1)(d-2)(d-3)(1-y)^{d-4} \ge 0$ on $[0, 1]$, Taylor's theorem gives $1 - (1-y)^d \le dy - \binom{d}{2}y^2 + \binom{d}{3}y^3$ for all $y \in [0, 1]$ and all integers $d \ge 1$. Applying this at $y = r/k$ and averaging over $A$, there exists $A$ of size $|A| = r$ with
$$|N(A)| \le \mathbb{E}[|N(A)|] \le \frac{k}{k-d+1} \cdot dr \cdot \Big(1 - x + \frac{2}{3}x^2\Big), \qquad x := \frac{(d-1)r}{2k}.$$
For $d \le \frac{4}{5}s$ and $r \le s + \frac{d-1}{4} < \frac{6}{5}s$, we have $x < \frac{1}{2}\cdot\frac{4}{5}\cdot\frac{6}{5} = \frac{12}{25} < \frac{1}{2}$, so $(1 - x + \frac{2}{3}x^2)(1 + x) = 1 - \frac{1}{3}x^2(1 - 2x) \le 1$, hence $(1 - x + \frac{2}{3}x^2)^{-1} \ge 1 + x$. Substituting into ($\star$) yields
$$\frac{kd}{|N(A)|} \ge \frac{k-d+1}{r}\Big(1 + \frac{(d-1)r}{2k}\Big) = \frac{k}{r} + \frac{d-1}{2} - \frac{d-1}{r} - \frac{(d-1)^2}{2k}.$$
Using $r \le s + \frac{d-1}{4}$ together with $\frac{k}{s+\Delta} > s - \Delta$ (for $\Delta = \frac{d-1}{4} > 0$), $r \ge s$, and $d - 1 < s$, we obtain
$$\frac{kd}{|N(A)|} > s + \frac{d-1}{4} - \frac{d-1}{s} - \frac{(d-1)^2}{2k} > s + \frac{d-1}{4} - \frac{3}{2}.$$
Since $|A| = r > s + \frac{d-1}{4} - 1 > s + \frac{d-1}{4} - \frac{3}{2}$, ($\star$) gives $L(P_G) \ge s + \frac{d-1}{4} - \frac{3}{2}$.

**Proof of Bound C ($d > \frac{4}{5}s$, $k \ge 121$) and Universal Minimax Corollary.** If $d \ge \frac{5}{4}s$, then $L(P_G) \ge d > \frac{11}{10}s - 1$ trivially. If $\frac{4}{5}s < d < \frac{5}{4}s$ and $k \ge 121$ ($s \ge 11$), set $r := \lfloor \frac{11}{10}s \rfloor$. By ($\dagger$), there exists $|A| = r$ with
$$\frac{kd}{|N(A)|} \ge \frac{k-d+1}{k} \cdot \frac{d}{1 - (1 - r/k)^d}.$$
Since $u \mapsto \frac{u}{1 - e^{-u}}$ is increasing on $(0, \infty)$, $d \mapsto \frac{d}{1 - (1-r/k)^d}$ is increasing in $d$, so at $d > \frac{4}{5}s$ with $y = r/k \le \frac{11}{10s} \le \frac{1}{10}$ (where $1 - y \ge e^{-1.06 y}$ since $e^{-0.106} < 0.90$), we have $(1 - r/k)^{\frac{4}{5}s} \ge e^{-1.06 \cdot 1.1 \cdot 0.8} = e^{-0.9328} > 0.393$, hence
$$\frac{kd}{|N(A)|} \ge \Big(1 - \frac{5}{4s}\Big) \frac{0.8 s}{1 - 0.393} > \Big(1 - \frac{5}{44}\Big) \cdot 1.317 s > 1.167 s > \frac{11}{10} s \ge r,$$
so ($\star$) gives $L(P_G) \ge r > \frac{11}{10}s - 1$.

Finally, for every $k \ge 121$ and $2 \le d \le k$:
- if $2 \le d \le \sqrt{s}$, Bound A gives $L(P_G) \ge s + \frac{s}{4\sqrt{s}} - 2 = s + \frac{\sqrt{s}}{4} - 2$;
- if $\sqrt{s} < d \le \frac{4}{5}s$, Bound B gives $L(P_G) \ge s + \frac{\sqrt{s}-1}{4} - \frac{3}{2} = s + \frac{\sqrt{s}}{4} - \frac{7}{4}$;
- if $d > \frac{4}{5}s$, Bound C gives $L(P_G) \ge \frac{11}{10}s - 1 \ge s + \frac{\sqrt{s}}{4} - 2$ (as $0.1 s + 1 \ge \frac{1}{4}\sqrt{s}$ for all $s \ge 1$). $\square$

## Verification

All claims were verified computationally via `attempts/ldp-interactivity-separation/code/verify_ldp_audit_and_bounds.py` (passes in `< 1 s`, exit code 0):
1. **Claim 1 feasibility audit:** Verified $k \cdot \mathrm{ov}(\mathrm{diag}(u_k), \mathrm{Prod}) = h(k)$ to $<10^{-12}$ and confirmed 200 random Dirichlet non-uniform marginals strictly exceed uniform overlap for each $k \in \{2, 3, 4, 5, 6, 9, 10, 16\}$.
2. **Claim 2 exact $k=2$ formula:** Matched $R(2,\alpha) = \alpha^2(1+\alpha/2)^2$ to `< 1e-6` against numerical bisection across $\alpha \in \{0.05, 0.10, 0.20, 0.30, 0.38, 0.41\}$, and verified our analytic lower-bound witness across 2,000 random non-uniform $2\times 2$ distributions ($\min(\|D\|_F^2 - \mathrm{TV}_{\mathrm{ub}}^2(1+\mathrm{TV}_{\mathrm{ub}}/2)^2) = +1.648 \times 10^{-8} \ge 0$).
3. **Claim 3 regular-graph barrier:** Verified Bounds A, B, and the universal $\frac{1}{4}\sqrt{s} - 2$ bound on projective-plane incidence graphs $\mathrm{PG}(2, q)$ ($q \in \{3, 5, 7, 11\}$, certified $C_4$-free) and random simple $d$-regular bipartite graphs ($k \in \{144, 225\}$, $d \in \{2, 3, 4, 6, 9\}$).
4. **4-swap martingale identity:** Verified the exact 16-term $L^1$ alternating sum on a 2-step adaptive $\varepsilon=0.3$ LDP protocol is bounded by $0.0163 \cdot H^2 \prod_{b=1}^4 \Delta_b$.

## Dead ends

- **Closing the $\sqrt{\log k}$ transition window $c\sqrt{s} < g < C\sqrt{s\log k}$:** Our Claim 3 shows that simple $d$-regular bipartite uniform edge laws cannot beat $L(P_G) - s \ge \frac{1}{4}\sqrt{s} - 2$ (matching the $\Theta(\sqrt{s})$ lower threshold of `2026-12-12-codex-new-r1-e.md` up to a constant), whereas removing the $\sqrt{\log k}$ factor from the upper bound $L(P_G) \le s + O(\sqrt{s\log k})$ at $d \asymp \sqrt{s}$ remains open. In `2026-12-12-codex-new-r1-e.md` §3c, the $\log k$ enters through the union bound over $k^{|A|+|B|}$ subsets in the random $d$-matching graph; deterministic algebraic bipartite expanders (such as Ramanujan graphs or $\mathrm{PG}(2, q)$ subgraphs) avoid the union bound on large sets via expander mixing, but expander mixing only controls $e(A, B) \le \frac{d}{k}|A||B| + 2\sqrt{d|A||B|}$, which at $|A| \approx |B| \approx s$ gives $2\sqrt{d}\, s$ rather than $d s + O(\sqrt{s}\, d)$ and therefore does not immediately control vertex expansion $|N(A)|$ for small sets $|A| \approx s$ in the sparse regime $d \approx \sqrt{s} = k^{1/4}$.
- **Multigraph extension of ($\star$):** For a $d$-regular multigraph with edge multiplicities $m_{ij} \ge 2$, the exact overlap $\sum_{i \in A, j \in N(A)} \min\big(\frac{m_{ij}}{kd}, \frac{1}{|A||N(A)|}\big)$ can clip high-multiplicity edges when $\frac{1}{|A||N(A)|} < \frac{m_{ij}}{kd}$; thus Claim 3 applies cleanly to simple $d$-regular graphs (and to multigraphs after subtracting total excess multiplicity).
- **Remaining open problems in the catalog entry:** Public-coin vs. private-coin LDP independence testing (where private-coin NI vs. SI can separate), fully interactive (multi-round) protocols, and the related closeness-testing / sparse-regression questions listed in `problems/ldp-interactivity-separation.md` remain outside the scope of this attempt.

## References

- Prior attempt: `attempts/ldp-interactivity-separation/2026-12-12-codex-new-r1-e.md` (audited in full).
- J. Acharya, C. L. Canonne, C. Freitag, Z. Sun, and H. Tyagi, "Inference under information constraints III: Local privacy constraints," *IEEE J. Sel. Areas Inf. Theory*, vol. 2, no. 1, pp. 253–267, Mar. 2021 (`arXiv:2101.07981`).
- J. Acharya, C. L. Canonne, Y. Liu, Z. Sun, and H. Tyagi, "Interactive inference under information constraints," *IEEE Trans. Inf. Theory*, vol. 68, no. 1, pp. 502–516, Jan. 2022 (`arXiv:2007.10976`).
- M. Joseph, J. Mao, S. Neel, and A. Roth, "The role of interactivity in local differential privacy," in *Proc. IEEE 60th Annu. Symp. Found. Comput. Sci. (FOCS)*, 2019, pp. 94–105.

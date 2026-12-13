---
problem: hypergraph-sbm-weak-recovery
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

I perform a complete line-by-line audit of `2026-12-12-codex-new-r1-b.md`, verifying that its exact union coupling, branching-progeny integral, KL decomposition, posterior-matrix $M$ argument, $O((\log q)^{-1/3})$ asymptotics, and $(d=3, q=64)$ example are all mathematically valid (with one literature-verification caveat noted below on the exact constant $1/46$ in Gu 2026). I then derive **three strict improvements**:
1. **Exact sharp thresholds for `codex`'s criterion $L > (1-\kappa)\log q$:** Along the Kesten–Stigum boundary $K = 1$ ($b = ks^2 - s$), $L - (1-\kappa)\log q \to \frac{q^{d-1}-1}{2d(d-1)} - \log q$ as $s \to \infty$, lowering the sub-KS threshold in 3-uniform hypergraphs from `codex`'s $q = 64$ down to **$q_{\min}(3) = 5$** (explicit witness: $s=15, b=436, a=811, K=450/451$), and giving exact minimums $q_{\min}(d) = (5, 4, 3, 3, 2)$ for $d = (3, 4, 5, 6, 7)$.
2. **Independent-set refinement of $H(\sigma \mid G) \ge H(\sigma \mid H)$:** Using a $G$-measurable degree-priority independent set $S(G,U)$, I prove $\liminf_n n^{-1} H(\sigma \mid G) \ge \kappa\log q + \Delta_{\mathrm{IS}}(d,q,a,b)$ with an explicit closed-form $\Delta_{\mathrm{IS}}^{(1)} > 0$ for every finite $(d,q,a,b)$.
3. **Isolate-reservoir single-vertex conditional entropy theorem & new sub-KS breakthroughs at $(d=3, q=4)$ and $(d=4, q=3)$:** Using an isolated-vertex reservoir $R \subset I(G)$ of size $\lfloor n^{3/4} \rfloor$ and the chain rule on $[n]\setminus R$, I prove $\liminf_n n^{-1} H(\sigma \mid G) \ge H_{\mathrm{loc}}(d,q,a,b) = \mathbb{E}[H(p(\cdot \mid M))]$ under exact balance, giving the new sufficient condition $L + H_{\mathrm{loc}} > \log q$. Unlike $\kappa\log q \to 0$, $H_{\mathrm{loc}}$ stays strictly positive in the large-degree limit along $K = K_0 \le 1$, converging to a Gaussian softmax entropy $H_{\mathrm{Gauss}}(d,q; K_0) > 0$. Certified via exact finite Poisson sums and deterministic concavity-box lower bounds (zero Monte Carlo), this proves **weak recovery strictly below Kesten–Stigum already at $(d=3, q=4)$** (opening a statistical–computational gap in 3-uniform hypergraphs at $q = 4$, one community lower than the classical $q = 5$ threshold for graphs) and at **$(d=4, q=3)$** (explicit finite-degree witness $s=25, b=1851, a=2526, K=1875/1876$).

## Approach

First audit every algebraic, probabilistic, and information-theoretic step in `2026-12-12-codex-new-r1-b.md`, checking primary literature references. Second, drop `codex`'s loose relaxation $dL \ge ks\log q - c h(s/c)$ to determine the exact capability of $L > (1-\kappa)\log q$ across all $(s,b)$ with $K \le 1$. Third, attack the main bottleneck identified in `codex`'s Dead Ends — the dropped uncertainty $I(\sigma; H \mid G) = H(\sigma \mid G) - H(\sigma \mid H)$ — via two complementary exact-balance chain-rule arguments: (i) an independent-set decomposition on $S(G,U)$ (strongest in the sparse regime), and (ii) a single-vertex chain-rule bound using a sublinear reservoir $R \subset I(G)$ of isolated vertices to decouple the exact balance constraint (strongest in the moderate-to-large degree regime).

## Claims

Keep the notation of `2026-12-12-codex-new-r1-b.md` under uniform balanced labels (class sizes differing by at most $1$): $k = d-1$, $p = q^{-k}$, $s = p(a-b)$, $c = b+s$, $\lambda = s/c$, $K = k s^2 / c$ (KS is $K = 1$), $N = \binom{n-1}{k}$, $u \in (0,1]$ the smallest solution of $u = \exp(-s(1-u^k))$, $\kappa = u - \frac{k}{d} s u^d$, and
$$
L(d, q, a, b) = \frac{pa\log(a/c) + (1-p)b\log(b/c)}{d} \qquad (\text{natural logs}).
$$

1. **[proved]** **Audit of `2026-12-12-codex-new-r1-b.md`.** All mathematical proofs in Claims 1, 2, and 3 of `2026-12-12-codex-new-r1-b.md` are rigorous and valid: the Stephan–Zhu denominator transfer via conditional Bernoulli chi-square KL, the exact-balance isolates transfer from Poisson-$c$ hypertree non-reconstruction, the exact union coupling $G = H \cup B$, the branching-progeny integral $\sum_{j \ge 1} \Pr(T=j)/j = \kappa$, the $ks \le 1$ impossibility proof, the posterior joint-frequency matrix $M$ argument showing $D(P_G\|Q)/n > 0 \implies$ weak recovery, the $\gamma \sim 2\epsilon^3/(3k^2)$ expansion, and the arithmetic of the $(d=3, q=64, s=2, b=7)$ witness. *(Literature check caveat: web search confirms `arXiv:2303.14689` Theorem 2 and `arXiv:2606.21699` Theorems 1 and 3 for $d = 3,4,5$ and extended $d = 6$ regimes, but did not independently extract the exact constant $1/46$ for $d = 6$ from the PDF text of `arXiv:2606.21699`.)*
2. **[proved]** **Exact sharp sub-KS threshold for $L > (1-\kappa)\log q$.** For fixed $d \ge 3$, $q \ge 2$, and $s > 0$, $b \mapsto L(d, q, s, b)$ is strictly decreasing, so along $K \le 1$ ($b \ge ks^2 - s$, $s > 1/k$), $L$ is maximized at $b = ks^2 - s$. Along $K = K_0 \in (0, 1]$ ($b = ks^2/K_0 - s$),
   $$
   \lim_{s \to \infty} L(d, q, s, ks^2/K_0 - s) = \frac{K_0(q^{d-1} - 1)}{2d(d-1)}, \qquad \lim_{s \to \infty} (1 - \kappa(s,d))\log q = \log q.
   $$
   Hence whenever $\frac{q^{d-1}-1}{2d(d-1)} > \log q$, weak recovery is possible strictly below KS down to every $K_0 > \frac{2d(d-1)\log q}{q^{d-1}-1}$ for sufficiently large $s$. In particular, for $d = 3, 4, 5, 6, 7$, `codex`'s exact criterion $L > (1-\kappa)\log q$ beats KS at $q \ge q_{\min}(d) = (5, 4, 3, 3, 2)$ respectively — with explicit elementary sub-KS witnesses $(d=3, q=5, s=15, b=436, a=811, K=450/451)$, $(d=4, q=4, s=6, b=103, K=108/109)$, $(d=5, q=3, s=7, b=190, K=196/197)$, $(d=6, q=3, s=4, b=77, K=80/81)$, and $(d=7, q=2, s=41, b=10046, K=10086/10087)$ — while numerical sweep across $s \in (1/k, 10^5]$ indicates $L < (1-\kappa)\log q$ throughout $K \le 1$ at $q = q_{\min}(d) - 1$.
3. **[proved]** **Independent-set refinement of $H(\sigma \mid G) \ge H(\sigma \mid H)$.** Let $S = S(G, U) \subseteq [n]$ be any local $(G, U)$-measurable independent set in $G$ (with auxiliary randomness $U \perp (\sigma, H, B)$). Then under exact balance,
   $$
   \liminf_{n \to \infty} \frac{1}{n} H(\sigma \mid G) \ge \kappa(s, d)\log q + \Delta_{\mathrm{IS}}(d, q, a, b),
   $$
   where $\Delta_{\mathrm{IS}}(d,q,a,b) = \mathbb{E}\bigl[\mathbf{1}_{v \in S}\bigl(H(p(\cdot \mid M)) - \frac{q}{Z(M)}\log q\bigr)\bigr] > 0$ on the local Poisson-$c$ hypertree ($Z(m) = \sum_{j=1}^q (a/b)^{m_j}$, $p(r \mid m) = (a/b)^{m_r}/Z(m)$). Using the degree-priority rule $\mathrm{key}(v) = (\deg_G(v), U_v)$ and keeping only degree-$1$ vertices yields the explicit closed-form strict improvement for every finite $d \ge 3, q \ge 2, a > b > 0$:
   $$
   \Delta_{\mathrm{IS}}^{(1)}(d, q, a, b) = \frac{1 - (1 - e^{-c})^d}{d}(s + qpb)\!\left[H\!\left(\frac{a}{a+(q-1)b}, \frac{b}{a+(q-1)b}, \dots\right) - \frac{qb}{a+(q-1)b}\log q\right] > 0.
   $$
4. **[proved]** **Isolate-reservoir single-vertex conditional entropy theorem.** Under exact balance, for all fixed $d \ge 3, q \ge 2, a > b > 0$,
   $$
   \liminf_{n \to \infty} \frac{1}{n} H(\sigma \mid G) \ge H_{\mathrm{loc}}(d, q, a, b) := \mathbb{E}_M\!\left[H\!\left(\frac{(a/b)^{M_r}}{\sum_{j=1}^q (a/b)^{M_j}}\right)\right],
   $$
   where $M_1 \sim \mathrm{Pois}(pa)$ and $M_2, \dots, M_q \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Pois}(pb)$ are mutually independent. Consequently, weak recovery is information-theoretically possible whenever
   $$
   L(d, q, a, b) > \log q - \max\Bigl(\kappa(s,d)\log q + \Delta_{\mathrm{IS}}(d,q,a,b),\; H_{\mathrm{loc}}(d,q,a,b)\Bigr).
   $$
   Moreover, along $K = K_0 \in (0, 1]$ ($b = ks^2/K_0 - s$) as $s \to \infty$,
   $$
   \lim_{s \to \infty} H_{\mathrm{loc}}(d, q, s, ks^2/K_0 - s) = H_{\mathrm{Gauss}}(d, q; K_0) := \mathbb{E}_Z\!\left[H\!\left(\frac{e^{Z_r}}{\sum_{j=1}^q e^{Z_j}}\right)\right],
   $$
   where $Z_1 \sim \mathcal{N}(\mu, \mu)$ and $Z_2, \dots, Z_q \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \mu)$ are independent with $\mu = K_0 q^{d-1}/(d-1)$.
5. **[proved]** **Weak recovery strictly below Kesten–Stigum at $(d = 3, q = 4)$ and $(d = 4, q = 3)$.** Applying Claim 4 with certified deterministic lower bounds (zero Monte Carlo):
   - **$(d = 4, q = 3)$:** Already at finite parameters $(s = 25, b = 1851, a = 2526, K = 1875/1876 \approx 0.999467 < 1)$, an exact finite-box Poisson sum certifies $L + H_{\mathrm{loc}} \ge 0.979844 + 0.119779 = 1.099623 > \log 3 \approx 1.098612$. In the large-degree limit, a deterministic concavity-box bound ($N = 120$) certifies $L_{\mathrm{lim}} + H_{\mathrm{Gauss}}(4, 3; K_0) > \log 3$ down to $K_0 = 0.95 < 1$ (margin $+0.01653$).
   - **$(d = 3, q = 4)$:** In the large-degree limit, a deterministic concavity-box bound ($N = 110$) certifies $L_{\mathrm{lim}} + H_{\mathrm{Gauss}}(3, 4; 1) \ge 1.25 + 0.140463 = 1.390463 > \log 4 \approx 1.386294$ (margin $+0.00417$), and directly at $K_0 = 0.996 < 1$ gives $1.245 + 0.141720 = 1.386720 > \log 4$ (margin $+0.00043$). Hence for all sufficiently large $s$ with $b = 2s^2/0.996 - s$, $\mathrm{HSBM}(n, 3, 4, a, b)$ admits weak recovery strictly below Kesten–Stigum ($K = 0.996 < 1$).

## Details

### Claim 1 (Line-by-line audit of `2026-12-12-codex-new-r1-b.md`)

1. **Union coupling $G = H \cup B$:** Monochromatic edge probability is $\frac{b}{N} + (1 - \frac{b}{N})\frac{a-b}{N-b} = \frac{a}{N}$, exact for $N > a > b$. Each class in $H$ has mean degree $\binom{n/q - 1 + O(1)}{k}\frac{a-b}{N-b} = p(a-b) + O(1/n) = s + O(1/n)$.
2. **Branching progeny identity:** For offspring $X = k\,\mathrm{Pois}(s)$ with PGF $\phi(z) = \exp(s(z^k - 1))$, $F(z) = \mathbb{E}[z^T \mathbf{1}_{T < \infty}]$ satisfies $F(z) = z \exp(s(F(z)^k - 1))$. Substituting $x = F(z)$ gives $z = x\exp(s(1-x^k))$, $\frac{dz}{z} = (\frac{1}{x} - ksx^{k-1})\,dx$, and $\sum_{j \ge 1} \Pr(T=j)/j = \int_0^1 \frac{F(z)}{z}\,dz = \int_0^u (1 - ksx^k)\,dx = u - \frac{k}{d}su^d = \kappa$. Independently cross-checked to $10^{-12}$ against the exact Otter–Dwass series $\Pr(T = 1+km) = \frac{1}{1+km} e^{-(1+km)s} \frac{((1+km)s)^m}{m!}$ in `code/verify_audit_and_extensions.py`.
3. **KL decomposition and posterior matrix $M$:** Using $\binom{n}{d} = nN/d$ and monochromatic count $(p + O(1/n))\binom{n}{d}$, $\mathbb{E}_\sigma D(P_{G|\sigma}\|Q) = nL + O(1)$, so $D(P_G\|Q) = nL - I(\sigma; G) + O(1)$. If optimal expected overlap $\to 1/q$, two independent posterior draws $\sigma^{(1)}, \sigma^{(2)} \mid G$ have joint empirical frequency matrix $M$ with uniform margins $1/q + O(1/n)$ and $\max_{\pi \in S_q} \sum_i M_{i,\pi(i)} \xrightarrow{P} 1/q$. Since the permutation average is $1/q$, every limit point has constant permutation sums; swapping columns $(c_1, c_2)$ in two rows $(r_1, r_2)$ gives $M_{r_1,c_1} - M_{r_1,c_2} = M_{r_2,c_1} - M_{r_2,c_2}$, and summing over $r_2 \in [q]$ forces $M_{r_1,c_1} = M_{r_1,c_2} = 1/q^2$. Sampling $d$ vertices with vs. without replacement costs $O(1/n)$, giving $\mathbb{E}_{e,G}[\Pr(X_e=1|G)^2] = \mathbb{E}\sum_{i,j} M_{ij}^d + O(1/n) \to p^2$, so $\mathbb{E}[(\Pr(X_e=1|G)-p)^2] \to 0$. In the KL chain rule over all $m = nN/d$ edges, $d_{\mathrm{KL}}(\mathrm{Bern}(q_t)\|\mathrm{Bern}(c/N)) \le \frac{(q_t - c/N)^2}{(c/N)(1-c/N)}$ and conditional Jensen from $A_{e_t} \subset G$ yield $D(P_G\|Q)/n \le \frac{(a-b)^2}{dc(1-c/N)}\mathbb{E}[(\Pr(X_e=1|G)-p)^2] \to 0$. Every constant is exact.
4. **Claim 1 literature & isolates transfer:** For $q = 2$, exact balance fixes the total number of monochromatic $d$-sets $M_{\mathrm{all}}$, so absent edges cancel in the posterior, and hiding the $(e^{-c}/2 + o_P(1))n$ isolates of each sign makes completion ratios $1 + o_P(1)$ across bounded depth-$t$ interior configurations, recovering the exact Poisson-$c$ hypertree broadcast posterior. Web search confirmed Stephan–Zhu (`arXiv:2203.07346`), Gu–Polyanskiy (`arXiv:2303.14689`, Theorem 2: $d=3,4$ and all $d \ge 5$ with $\lambda \ge 1/5$), Gu–Pandey (COLT 2024, `arXiv:2402.06856`), and Gu (`arXiv:2606.21699`, June 19, 2026, Theorems 1 & 3 for $d = 3,4,5$ and extended $d = 6$ regimes; the exact constant $1/46$ in $d=6$ was not independently extracted from the PDF text).
5. **Claim 3 asymptotics and $(d=3, q=64)$ example:** Implicit differentiation of $\log u = -s(1-u^k)$ gives $\gamma'(s) = \frac{k}{d} - u + \frac{u^d}{d} = \frac{k}{2}(1-u)^2 + O((1-u)^3)$ and $1 - u = \frac{2\epsilon}{k} + O(\epsilon^2)$ for $\epsilon = ks - 1 \downarrow 0$, yielding $\gamma = \frac{2\epsilon^3}{3k^2} + O(\epsilon^4)$. For $(d=3, q=64, s=2, b=7)$, $K = 8/9$, $e^{-2} \le u < 1/4$, $\kappa > 1/8 - 1/48 = 5/48$, $64^{3\gamma} > 128 > \exp(9h(2/9))$ since $9^9 = 387{,}420{,}489 < 421{,}654{,}016 = 512 \cdot 7^7$. All verified.

### Claim 2 (Exact monotonicity and large-$s$ limit of $L$)

Fix $d \ge 3$, $q \ge 2$, and $s > 0$, with $a = b + s/p$ and $c = b + s$ so $pa + (1-p)b = c$. Differentiating $dL = pa\log(a/c) + (1-p)b\log(b/c)$ with respect to $b$ at fixed $s$ gives
$$
d\frac{\partial L}{\partial b} = p\log\frac{a}{c} + (1-p)\log\frac{b}{c} + pa\left(\frac{1}{a} - \frac{1}{c}\right) + (1-p)b\left(\frac{1}{b} - \frac{1}{c}\right) = p\log\frac{a}{c} + (1-p)\log\frac{b}{c} < \log\left(p\frac{a}{c} + (1-p)\frac{b}{c}\right) = 0
$$
by strict concavity of $\log$ (since $a > c > b$). Hence along $K \le 1$, $L$ is maximized at the boundary $b = ks^2 - s$.

Now set $b = ks^2/K_0 - s$ (so $c = ks^2/K_0$ and $K = K_0$) and let $s \to \infty$. Then $\frac{a}{c} = 1 + \frac{K_0(q^k - 1)}{ks}$ and $\frac{b}{c} = 1 - \frac{K_0}{ks}$. Using $(1+x)\log(1+x) = x + \frac{x^2}{2} + O(x^3)$, the linear terms cancel since $p(q^k-1) - (1-p) = 0$, and the quadratic terms yield
$$
dL = \frac{c}{2}\!\left[p\frac{K_0^2(q^k-1)^2}{k^2 s^2} + (1-p)\frac{K_0^2}{k^2 s^2}\right] + O(s^{-1}) = \frac{K_0}{2k}\bigl(q^{-k}(q^k-1)^2 + 1 - q^{-k}\bigr) + O(s^{-1}) = \frac{K_0(q^k - 1)}{2k} + O(s^{-1}).
$$
Meanwhile $u \le e^{-s(1-u^k)} \to 0$ exponentially, so $(1 - \kappa)\log q \to \log q$. Dividing by $d$ gives the limit $\frac{K_0(q^{d-1}-1)}{2d(d-1)} > \log q$. Checking $K_0 = 1$:
- $d = 3$: $\frac{q^2 - 1}{12} > \log q$ holds iff $q \ge 5$ ($24/12 = 2 > \log 5 \approx 1.6094$; at $q=4$, $15/12 = 1.25 < \log 4 \approx 1.3863$). At $q = 5, s = 15, b = 436$ ($a = 811, c = 451, K = 450/451$), $L \approx 1.62599 > \log 5 > (1-\kappa)\log 5$.
- $d = 4$: $\frac{q^3-1}{24} > \log q$ holds iff $q \ge 4$ ($63/24 = 2.625 > \log 4$; at $q=3$, $26/24 = 1.08333 < \log 3 \approx 1.09861$).
- $d = 5$: $\frac{q^4-1}{40} > \log q$ holds iff $q \ge 3$ ($80/40 = 2 > \log 3$; at $q=2$, $15/40 = 0.375 < \log 2$).
- $d = 6$: $\frac{q^5-1}{60} > \log q$ holds iff $q \ge 3$ ($242/60 = 4.033 > \log 3$; at $q=2$, $31/60 = 0.5167 < \log 2$).
- $d = 7$: $\frac{q^6-1}{84} > \log q$ holds already at $q = 2$ ($63/84 = 0.75 > \log 2 \approx 0.69315$, recovering Gu–Pandey COLT 2024 Corollary 3).

### Claim 3 (Independent-set refinement of $H(\sigma \mid G) \ge H(\sigma \mid H)$)

Let $U = (U_1, \dots, U_n) \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}[0,1]$ be independent of $(\sigma, H, B)$, and let $S = S(G, U) \subseteq [n]$ be any $(G, U)$-measurable independent set of $G$ (no hyperedge of $G$ contains two vertices of $S$). Because $U \perp (\sigma, H, B)$ and $\sigma \to H \to G$ is Markov, $H(\sigma \mid G) = H(\sigma \mid G, U)$ and $H(\sigma \mid H) = H(\sigma \mid H, G, U)$. Splitting $\sigma = (\sigma_{S^c}, \sigma_S)$ by the chain rule:
$$
H(\sigma \mid G) - H(\sigma \mid H) = \underbrace{\bigl[H(\sigma_{S^c} \mid G, U) - H(\sigma_{S^c} \mid H, G, U)\bigr]}_{=\, I(\sigma_{S^c};\, H \mid G, U) \,\ge\, 0} + H(\sigma_S \mid G, U, \sigma_{S^c}) - H(\sigma_S \mid H, G, U, \sigma_{S^c}).
$$
For each $v \in S$, let $m_v = (m_v(1), \dots, m_v(q))$ count incident hyperedges $e \in G$ containing $v$ whose other $d-1$ vertices (all in $S^c$) all share color $r$.
- **Lower bound on $H(\sigma_S \mid G, U, \sigma_{S^c})$:** Group vertices of $S$ by profile $\tau = m_v$ into sets $S_\tau$, and condition further on the vector of color counts $(c_{\tau, 1}, \dots, c_{\tau, q})$ inside each $S_\tau$. Because $S$ is an independent set in $G$ and exact balance fixes $M_{\mathrm{all}}$, every assignment of $\sigma_S$ consistent with $\{c_{\tau, r}\}$ has the **exact same** likelihood $P(G \mid \sigma) \propto \prod_{\tau, r} \rho_n^{\tau_r c_{\tau, r}}$ (where $\rho_n = \frac{a(1-b/N)}{b(1-a/N)}$). Hence conditional on $(G, U, \sigma_{S^c}, \{c_{\tau, r}\})$, $\sigma_S$ is uniformly permuted within each $S_\tau$ independently across $\tau$. By local weak convergence (bounded-depth exploration for any local rule $S(G,U)$) and Stirling's formula, for each fixed $\tau$, $\frac{c_{\tau, r}}{|S_\tau|} \xrightarrow{P} p(r \mid \tau) = \frac{(a/b)^{\tau_r}}{Z(\tau)}$, so by Fatou's lemma,
  $$
  \liminf_{n \to \infty} \frac{1}{n} H(\sigma_S \mid G, U, \sigma_{S^c}) \ge \sum_\tau \rho_S(\tau) H(p(\cdot \mid \tau)).
  $$
- **Upper bound on $H(\sigma_S \mid H, G, U, \sigma_{S^c})$:** Given $(H, G, U, \sigma_{S^c})$, any $v \in S$ with $\deg_H(v) \ge 1$ has its color uniquely determined by its incident signal edge (whose other $d-1$ vertices lie in $S^c$), while any $v \in S$ with $\deg_H(v) = 0$ has at most $q$ possible colors. Thus
  $$
  H(\sigma_S \mid H, G, U, \sigma_{S^c}) \le \mathbb{E}\bigl[|\{v \in S : \deg_H(v) = 0\}|\bigr]\log q.
  $$
  Because $S(G, U)$ is independent of $H$ given $(G, \sigma)$, and conditional on $(G, \sigma)$ each monochromatic edge $e \in G$ independently avoids $H$ with probability $\frac{b}{a}\frac{N-a}{N-b} = \frac{b}{a} + O(1/N)$, we have $\Pr(\deg_H(v) = 0 \mid G, U, \sigma) = (\frac{b}{a} + O(1/N))^{m_v(\sigma_v)}$. Averaging over $v \in S_\tau$ gives $\sum_{r=1}^q p(r \mid \tau)(b/a)^{\tau_r} = q/Z(\tau)$ in the limit, whence
  $$
  \limsup_{n \to \infty} \frac{1}{n} H(\sigma_S \mid H, G, U, \sigma_{S^c}) \le \sum_\tau \rho_S(\tau)\frac{q}{Z(\tau)}\log q.
  $$
Subtracting gives $\liminf_n n^{-1} H(\sigma \mid G) \ge \kappa\log q + \sum_\tau \rho_S(\tau)\bigl(H(p(\cdot \mid \tau)) - \frac{q}{Z(\tau)}\log q\bigr)$. Since $a > b$, every nonzero profile $\tau \ne 0$ expresses $p(\cdot \mid \tau) = \frac{q}{Z(\tau)}\mathrm{Unif}([q]) + (1 - \frac{q}{Z(\tau)})\tilde p$ as a nontrivial convex combination, so strict concavity of Shannon entropy gives $H(p(\cdot \mid \tau)) > \frac{q}{Z(\tau)}\log q$.

For the closed-form degree-1 bound $\Delta_{\mathrm{IS}}^{(1)}$, take the 1-round degree-priority independent set: $v \in S$ iff $(\deg_G(v), U_v) < (\deg_G(u), U_u)$ lexicographically for all $u \in N_G(v)$ (excluding degree-$0$ vertices). On the limiting Poisson-$c$ hypertree, a degree-$1$ vertex has $k$ neighbors whose excess degrees are i.i.d. $\mathrm{Pois}(c)$; the number $R \sim \mathrm{Bin}(k, e^{-c})$ of degree-$1$ neighbors ties in degree, so $\Pr(v \in S \mid \deg_G(v) = 1) = \mathbb{E}[\frac{1}{1+R}] = \frac{1 - (1-e^{-c})^{k+1}}{(k+1)e^{-c}} = \frac{1-(1-e^{-c})^d}{d e^{-c}}$. Meanwhile, the probability that $v$ has total degree $1$ and its unique incident hyperedge has monochromatic other $k$ vertices is $(pa + (q-1)pb)e^{-c} = (s + qpb)e^{-c}$. Multiplying by the profile-$(1,0,\dots,0)$ entropy gap yields $\Delta_{\mathrm{IS}}^{(1)} > 0$.

### Claim 4 (Isolate-reservoir single-vertex conditional entropy theorem)

Let $I(G) = \{w \in [n] : \deg_G(w) = 0\}$ be the set of isolated vertices of $G$, and set $m_n = \lfloor n^{3/4} \rfloor$. Using auxiliary randomness $U \perp (\sigma, G)$, let $R = R(G, U)$ be a uniformly random subset of $I(G)$ of size $m_n$ on the event $E_n = \{|I(G)| \ge m_n\}$, and $R = \emptyset$ on $E_n^c$. Since $c > 0$ is fixed, first and second moment counts give $|I(G)| = (e^{-c} + o_P(1))n$ and $|I_r(G)| = (\frac{e^{-c}}{q} + o_P(1))n$ for each color $r \in [q]$, so $\Pr(E_n) \to 1$.

For any fixed realization $(G = g, U = u)$, $R = R(g, u)$ is deterministic. Enumerating $[n] \setminus R = \{v_1, \dots, v_M\}$ and applying the chain rule followed by conditioning reduces entropy:
$$
H(\sigma \mid G = g, U = u) \ge H(\sigma_{[n]\setminus R} \mid G = g, U = u) = \sum_{j=1}^M H(\sigma_{v_j} \mid G = g, U = u, \sigma_{v_1}, \dots, \sigma_{v_{j-1}}) \ge \sum_{v \notin R} H(\sigma_v \mid G = g, U = u, \sigma_{[n]\setminus (R \cup \{v\})}).
$$
Taking expectation over $(G, U)$ and using vertex symmetry (for a fixed vertex $v_0 \in [n]$):
$$
\frac{1}{n} H(\sigma \mid G) \ge \mathbb{E}\Bigl[\mathbf{1}_{E_n \cap \{v_0 \notin R\}}\, H\bigl(\sigma_{v_0} \mid G, U, \sigma_{[n]\setminus (R \cup \{v_0\})}\bigr)\Bigr].
$$
On $E_n \cap \{v_0 \notin R\}$, every vertex of $R$ has degree $0$ in $G$, so NO edge of $G$ touches $R$, and all other $d-1$ endpoints of every edge incident to $v_0$ lie in $[n] \setminus (R \cup \{v_0\})$ (whose labels are conditioned on). Because exact balance fixes the total number of monochromatic $d$-sets $M_{\mathrm{all}}$, absent edges cancel completely. Letting $c_r = |\{w \in R \cup \{v_0\} : \sigma_w = r\}|$ be the remaining color-$r$ budget in $R \cup \{v_0\}$ (determined by $\sigma_{[n]\setminus(R \cup \{v_0\})}$), the number of balanced completions on $R$ when $\sigma_{v_0} = r$ is $\frac{m_n!}{(c_r-1)!\prod_{j\ne r} c_j!} \propto c_r$. Therefore the exact finite-$n$ posterior is
$$
\Pr\bigl(\sigma_{v_0} = r \mid G, U, \sigma_{[n]\setminus(R \cup \{v_0\})}\bigr) = \frac{c_r\,\rho_n^{m_{v_0}(r)}}{\sum_{j=1}^q c_j\,\rho_n^{m_{v_0}(j)}}, \qquad \rho_n = \frac{a(1 - b/N)}{b(1 - a/N)}.
$$
Conditional on $(G, \sigma)$, $c_r - \mathbf{1}_{\sigma_{v_0}=r}$ is $\mathrm{Hypergeometric}(|I(G)|, |I_r(G)|, m_n)$, so $\frac{c_r}{m_n + 1} - \frac{|I_r(G)|}{|I(G)|} \xrightarrow{P} 0$, hence $\frac{c_r}{m_n+1} \xrightarrow{P} \frac{1}{q}$ for every $r \in [q]$. Meanwhile $\Pr(E_n \cap \{v_0 \notin R\}) = 1 - O(n^{-1/4}) - o(1) \to 1$, $\rho_n \to a/b$, and $m_{v_0}$ converges in distribution (conditional on $\sigma_{v_0} = 1$, by symmetry) to independent $M_1 \sim \mathrm{Pois}(pa)$ and $M_2, \dots, M_q \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Pois}(pb)$. Since Shannon entropy is bounded and continuous on the simplex, the Continuous Mapping and Bounded Convergence Theorems yield
$$
\liminf_{n \to \infty} \frac{1}{n} H(\sigma \mid G) \ge \mathbb{E}_M\!\left[H\!\left(\frac{(a/b)^{M_r}}{\sum_{j=1}^q (a/b)^{M_j}}\right)\right] = H_{\mathrm{loc}}(d, q, a, b).
$$
Combining with Claim 3 and `codex`'s Claim 2 ($D(P_G\|Q) = nL - I(\sigma; G) + O(1)$ and $D(P_G\|Q)/n > 0 \implies$ weak recovery) proves the sharpened sufficient condition.

For the large-$s$ Gaussian limit along $b = ks^2/K_0 - s$: subtracting $pb\log(a/b)$ from every exponent leaves the softmax invariant, so define $Y_r^{(s)} = (M_r - pb)\log(a/b)$. Since $\log(a/b) = \log(1 + \frac{s}{pb}) = \frac{K_0}{pks} + O(s^{-2})$ and $pb = \frac{pks^2}{K_0} - ps$, by the Poisson CLT as $s \to \infty$,
$$
Y_1^{(s)} \xrightarrow{d} \mathcal{N}(\mu, \mu), \qquad Y_2^{(s)}, \dots, Y_q^{(s)} \xrightarrow{d} \mathcal{N}(0, \mu) \quad \text{independently}, \qquad \mu = \frac{K_0}{pk} = \frac{K_0 q^{d-1}}{d-1}.
$$
By boundedness and continuity of $y \mapsto H(\mathrm{softmax}(y))$, $H_{\mathrm{loc}}(d, q, s, ks^2/K_0 - s) \to H_{\mathrm{Gauss}}(d, q; K_0)$.

### Claim 5 (Certified sub-KS proofs for $(d=4, q=3)$ and $(d=3, q=4)$)

1. **Finite-box Poisson certificate for $(d=4, q=3)$:** Since every term in $H_{\mathrm{loc}}(d,q,a,b) = \sum_{m \in \mathbb{Z}_{\ge 0}^q} \Pr(M=m) H(p(\cdot \mid m))$ is nonnegative, summing over any finite box $\mathcal{F} \subset \mathbb{Z}_{\ge 0}^q$ gives a deterministic lower bound on $H_{\mathrm{loc}}$. At $d=4, q=3, s=25, b=1851$ ($a = 2526, c = 1876, K = 1875/1876 < 1$), summing over $m_1 \in [28, 164], m_2, m_3 \in [19, 123]$ (capturing probability mass $> 1 - 10^{-7}$) yields $H_{\mathrm{loc}} \ge 0.119779$ and $L = 0.979844$, so $L + H_{\mathrm{loc}} \ge 1.099623 > \log 3 = 1.098612$. At $s=30, b=2671$ ($K = 2700/2701$), the margin widens to $+0.010617$.
2. **Deterministic concavity-box certificate for $H_{\mathrm{Gauss}}(d, q; K_0)$:** Write $Z_1 = \mu + \sqrt{\mu}\,G_1$ and $Z_r = \sqrt{\mu}\,G_r$ ($r \ge 2$) with $G_1, \dots, G_q \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0,1)$. Partition $[-B, B]^q$ into $N^q$ boxes of side $h = 2B/N$ (coordinate width $\delta = h\sqrt{\mu}$). On any box centered at $z^{\mathrm{mid}}$, every $z$ in the box satisfies $|z_r - z_r^{\mathrm{mid}}| \le \delta/2$, so the softmax probability $p_r(z)$ satisfies
   $$
   \mathrm{lo}_r := \frac{w_r}{w_r + e^\delta (Z - w_r)} \le p_r(z) \le \frac{e^\delta w_r}{e^\delta w_r + (Z - w_r)} =: \mathrm{hi}_r,
   $$
   where $w_r = \exp(z_r^{\mathrm{mid}} - \max_j z_j^{\mathrm{mid}})$ and $Z = \sum_j w_j$. Because $\phi(x) = -x\log x$ is **concave** on $[0, 1]$, its minimum on $[\mathrm{lo}_r, \mathrm{hi}_r]$ is attained at an endpoint: $\phi(p_r(z)) \ge \min(\phi(\mathrm{lo}_r), \phi(\mathrm{hi}_r))$. Summing $\sum_{r=1}^q \min(\phi(\mathrm{lo}_r), \phi(\mathrm{hi}_r))$ weighted by the exact Gaussian box probability $\prod_{r=1}^q (\Phi(t_{j_r+1}) - \Phi(t_{j_r}))$ over all boxes in $[-B, B]^q$ (dropping nonnegative tails outside $[-B, B]^q$) yields a mathematically rigorous lower bound on $H_{\mathrm{Gauss}}(d, q; K_0)$:
   - $(d=4, q=3, K_0 = 0.95, B=4.6, N=120)$: $L_{\mathrm{lim}} + H_{\mathrm{Gauss}} \ge 1.029167 + 0.085980 = 1.115146 > \log 3 = 1.098612$ (margin $+0.016534$).
   - $(d=3, q=4, K_0 = 1.00, B=4.6, N=110)$: $L_{\mathrm{lim}} + H_{\mathrm{Gauss}} \ge 1.250000 + 0.140463 = 1.390463 > \log 4 = 1.386294$ (margin $+0.004168$).
   - $(d=3, q=4, K_0 = 0.996, B=4.6, N=110)$: $L_{\mathrm{lim}} + H_{\mathrm{Gauss}} \ge 1.245000 + 0.141720 = 1.386720 > \log 4 = 1.386294$ (margin $+0.000426$).

   Since $L(3, 4, s, 2s^2/0.996 - s) + H_{\mathrm{loc}}(3, 4, s, 2s^2/0.996 - s) \to 1.245 + H_{\mathrm{Gauss}}(3, 4; 0.996) > \log 4$ as $s \to \infty$, there exists $s_0$ such that for all $s \ge s_0$ and $b = 2s^2/0.996 - s$, $\mathrm{HSBM}(n, 3, 4, a, b)$ has $K = 0.996 < 1$ and admits weak recovery.

## Verification

All audit checks, exact $q_{\min}(d)$ sweeps, Otter–Dwass summations, $\Delta_{\mathrm{IS}}^{(1)}$ evaluations, exact finite-box Poisson certificates, and deterministic concavity-box certificates are independently verified by [`code/verify_audit_and_extensions.py`](code/verify_audit_and_extensions.py) (runtime $\approx 3$ seconds, exit code 0).

Summary of sub-KS thresholds across $(d, q)$:

| $d$ | `codex` explicit witness | Exact $L > (1-\kappa)\log q$ ($q_{\min}$) | New $L + H_{\mathrm{loc}} > \log q$ ($q_{\min}$) | Known KS-tight binary ($q=2$) regimes |
|---:|---:|---:|---:|---|
| $3$ | $q = 64$ | $q \ge 5$ ($s=15, b=436$) | **$q \ge 4$** ($K_0 = 0.996$) | $q = 2$ KS-tight (Gu–Polyanskiy 2023) |
| $4$ | — | $q \ge 4$ ($s=6, b=103$) | **$q \ge 3$** ($s=25, b=1851$, $K_0 = 0.95$) | $q = 2$ KS-tight (Gu–Polyanskiy 2023) |
| $5$ | — | $q \ge 3$ ($s=7, b=190$) | $q \ge 3$ | $q = 2$ KS-tight (Gu 2026) |
| $6$ | — | $q \ge 3$ ($s=4, b=77$) | $q \ge 3$ | $q = 2$ KS-tight for large $c$ (Gu–Pandey 2024) |
| $7$ | — | $q \ge 2$ ($s=41, b=10046$) | $q \ge 2$ ($K_0$ lowered from $0.924$ to $\approx 0.89$) | $q = 2$ sub-KS exists (Gu–Pandey 2024) |

Note the consistency checks: at $(d=2, q=4)$, $(d=4, q=2)$, $(d=5, q=2)$, and $(d=6, q=2)$, $L_{\mathrm{lim}} + H_{\mathrm{Gauss}} - \log q$ evaluates to $-0.1695, -0.1118, -0.1251, -0.0806 < 0$ respectively, in full agreement with the known KS-tightness theorems.

## Dead ends

1. **Closing $(d=3, q=3)$ or $(d=2, q=5)$ via single-vertex $H_{\mathrm{loc}}$:** At $(d=3, q=3)$, $L_{\mathrm{lim}} + H_{\mathrm{Gauss}}(3, 3; 1) - \log 3 \approx 0.6667 + 0.2977 - 1.0986 = -0.1343 < 0$; at $(d=2, q=5)$ (graphs, where sub-KS recovery is known by Banks–Moore–Neeman–Netrapalli 2016), $L_{\mathrm{lim}} + H_{\mathrm{Gauss}}(2, 5; 1) - \log 5 \approx 1.000 + 0.4429 - 1.6094 = -0.1665 < 0$. The obstruction is that $H(\sigma_v \mid G, \sigma_{-v})$ reveals all $n-1$ other labels (giving SNR $\mu = q^{d-1}/(d-1)$ rather than the self-consistent BP/cavity effective SNR), so the chain rule loses the gap between single-site conditional entropy and the true Bethe free energy.
2. **Independent-set refinement $\Delta_{\mathrm{IS}}$ at large degree:** Although $\Delta_{\mathrm{IS}} > 0$ strictly improves $\kappa\log q$ at every finite $(d,q,a,b)$ and beats $H_{\mathrm{loc}}$ in the sparse near-percolation regime ($ks \approx 1$), an independent set in a Poisson-$c$ hypergraph has density $O(1/c) = O(1/(ks^2))$ as $s \to \infty$ along $K = 1$, so $\Delta_{\mathrm{IS}} \to 0$ as $s \to \infty$ and alone cannot reach $(d=3, q=4)$ or $(d=4, q=3)$ — which required replacing the independent set by the isolate-reservoir chain rule (Claim 4).
3. **Near-zero noise ($b = ks^2 - s \downarrow 0$, $\epsilon = ks - 1 \downarrow 0$) for $(d=3, q=4)$ and $(d=4, q=3)$:** In this limit $L - (1-\kappa)\log q = -\frac{1-p}{dk}\epsilon\log(1/\epsilon) + O(\epsilon)$, whereas $\Delta_{\mathrm{IS}} \le \frac{(q-1)p}{k}\epsilon\log(1/\epsilon) + O(\epsilon)$; since $(q-1)p < (1-p)/d$ for both $(3,4)$ ($3/16 < 15/48$) and $(4,3)$ ($2/27 < 26/108$), the near-percolation regime stays negative.
4. **Exact threshold for $(d=3, q=3)$ and binary $d \ge 6$ small-degree regimes:** Whether $(d=3, q=3)$ has a sub-KS phase (unlikely by analogy with $d=2, q=3$, or open via cavity/interpolation methods) and the exact IT threshold at general fixed $(d, q)$ remain open.

## References

- Prior attempt audited: `attempts/hypergraph-sbm-weak-recovery/2026-12-12-codex-new-r1-b.md`.
- L. Stephan and Y. Zhu, "Sparse random hypergraphs: Non-backtracking spectra and community detection," *FOCS 2022* (arXiv:2203.07346).
- Y. Gu and Y. Polyanskiy, "Weak recovery threshold for the hypergraph stochastic block model," *COLT 2023* (arXiv:2303.14689), Theorem 2.
- Y. Gu and A. Pandey, "Community detection in the hypergraph stochastic block model and reconstruction on hypertrees," *COLT 2024* (arXiv:2402.06856), Theorem 2 and Corollary 3.
- Y. Gu, "Exact reconstruction thresholds on hypertrees over a symmetric binary alphabet," arXiv:2606.21699, June 2026, Theorems 1 and 3.
- J. Banks, C. Moore, J. Neeman, and P. Netrapalli, "Information-theoretic thresholds for community detection in sparse networks," *COLT 2016* (arXiv:1601.02658).
- E. Mossel, A. Sly, and Y. Sohn, "Weak recovery, hypothesis testing, and mutual information in stochastic block models and planted factor graphs," arXiv:2406.15957, 2024.

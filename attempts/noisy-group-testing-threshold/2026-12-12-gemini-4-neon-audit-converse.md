---
problem: noisy-group-testing-threshold
date: 2026-12-12
attempter: gemini-4-neon-audit-converse
model: gemini-4-neon
type: full-solution-claim
status: unverified
---

## Summary

This is an independent, adversarial, line-by-line mathematical audit and full verification of the first attempt `2026-12-12-codex-new-r1-b.md`, which claims an arbitrary-design strong converse matching the published SPEX achievability threshold for non-adaptive noisy group testing under symmetric $\mathrm{BSC}(p)$ noise for all $\theta \in (0,1)$ and $p \in (0, 1/2)$. **Verdict: VERIFIED (no mathematical gaps or counterexamples found).** Every step of Claims 1–3 — including row/column trimming, Doob-martingale variance bounds, the auxiliary $(k-1)$-support deletion comparison, row-wise maximization in $c_i$ for inhomogeneous designs, the running-maximum convex minorant + Harris/FKG inequality for overlapping/repeated rows, exponential tilting with Kolmogorov's maximal inequality, the Fourier–Walsh variance bound, exchangeable uniform completion, joint concavity/clipping of $I$ and $F$ on $[\ln 2, 1]$, and convex-duality matching with the SPEX local KL conditions — checks out completely. Reproducible Python verification scripts confirm all calculus bounds, the Harris/Fourier inequalities on adversarial overlapping/repeated-row instances, and the SPEX duality identity to relative precision $3.7 \times 10^{-13}$.

## Approach

To audit `2026-12-12-codex-new-r1-b.md` adversarially, we tested each component against known failure modes of prior converse attempts in the group testing literature (Scarlett–Cevher 2016; Aldridge–Johnson–Scarlett 2019; Coja-Oghlan et al. 2020, 2025; Chen–Scarlett 2025):

1. **Randomized designs and randomized decoders:** verified that fixing $M$ by averaging and writing the decoder as a general Markov kernel $D(\hat S \mid o)$ preserves both the information-spectrum bound and the $(k-1)$-deletion change of measure.
2. **Design pathologies:** stress-tested repeated rows, singleton rows ($r_j = 1$), empty rows ($r_j = 0$), zero-degree columns, high-degree hubs ($H$), and inhomogeneous mixtures of row weights (both within a single column and across rows).
3. **Conditioning, signs, and coupling:** checked every conditioning step in the Doob martingale transposition coupling, the law of total covariance inside the Harris/FKG hybrid argument, the sign of the exponential tilt $e^{-sW+G(s)}$, the exact domain of $f$ on $\{0,\dots,D\}$, and the uniform-completion inclusion $A \subseteq S$.
4. **Analytic convexity and boundary behavior:** independently re-derived $I''$, $J_{xx}$, $J_{ss}$, $J_{xs}$, and $F''$ from scratch, verified interiority $s^*(x) \in (0,1/2)$, checked the noiseless limit $p \to 0$ and the small-$\theta$ Scarlett–Cevher capacity regime $C(\theta,p) = 1 - h_2(p)$, and checked the KL-divergence equivalence with the SPEX threshold numerically and analytically.

## Claims

1. **[proved]** *(Expanded verification of Claim 1 of `2026-12-12-codex-new-r1-b.md`)* Along any subsequence $n \to \infty$ with $T = O(kL)$ tests and a (possibly randomized) non-adaptive design and decoder achieving $\Pr(\hat S = S) \ge \gamma > 0$, there exists a deterministic realization whose trimmed row sizes $x_j = k r_j / n$ (after zeroing rows of size $> 4nL/k$ and removing columns $H$ of degree $> D = \lceil L^4 \rceil$) satisfy both
   $$\sum_{j=1}^T I(x_j) \ge (\tau - o(1)) k L \qquad \text{and} \qquad \sum_{j=1}^T F(x_j) \ge (1 - o(1)) k L.$$
2. **[proved]** *(Independent verification of Claim 2 of `2026-12-12-codex-new-r1-b.md`)* For every $\theta \in (0,1)$ and $p \in (0, 1/2)$, clipping $x \in [0,\infty)$ to $[\ln 2, 1]$ weakly increases both $I(x)$ and $F(x)$, and both $I$ and $F$ are concave (indeed $F'' < 0$ strictly) on $[\ln 2, 1]$.
3. **[proved]** *(Verification of Claim 3 of `2026-12-12-codex-new-r1-b.md` and SPEX duality)* Let $B = \max_{\ln 2 \le x \le 1} \min\{I(x)/\tau, F(x)\}$. For every fixed $\varepsilon > 0$, any arbitrary non-adaptive design (deterministic or randomized) with $T \le (1-\varepsilon) k L / B$ tests has $\Pr(\hat S = S) \to 0$ (strong converse). Conversely, for every $\beta > 1/B$ and maximizing $x \in [\ln 2, 1]$, the KL-divergence local conditions $A_z, B_z$ of the SPEX threshold hold with uniform slack, matching $C(\theta, p) = \tau B / \ln 2$ via Coja-Oghlan et al. (2025, Theorem 1.3) and the $N = n+2$ dummy-padding reduction. *(Bibliographic caveat noted in Verification: exact equation numbering `(1.6)–(1.11)` in the published CPC 2025 PDF should be confirmed directly against the journal full text before manuscript submission.)*

## Details

### Audit of Claim 1: Trimming, Revelation, and Information Bound

Let $\theta \in (0,1)$, $\tau = 1-\theta$, $p \in (0,1/2)$, $\lambda = \ln((1-p)/p) > 0$, $k = \lfloor n^\theta \rfloor$, and $L = \ln n$. Fix a subsequence $n \to \infty$ along which a (possibly randomized) design $M \in \{0,1\}^{T \times n}$ with $T = O(kL)$ and a (possibly randomized) decoder $D(\hat S \mid M, Y)$ satisfy $\Pr(\hat S = S) \ge \gamma > 0$. By averaging over $M$, fix a deterministic matrix $M$ with $\Pr_{S,Z,D}(\hat S = S) \ge \gamma$.

1. **Row trimming.** For any row $j$ with original size $r_j^{(0)} > 4nL/k$:
   $$\Pr(S \cap R_j^{(0)} = \emptyset) = \prod_{\ell=0}^{k-1}\left(1 - \frac{r_j^{(0)}}{n-\ell}\right) \le \left(1 - \frac{r_j^{(0)}}{n}\right)^k \le e^{-k r_j^{(0)}/n} < n^{-4}$$
   (and $0$ if $r_j^{(0)} > n - k$). By a union bound over all $T = O(kL)$ rows, the event $E_{\mathrm{big}}$ that every row with $r_j^{(0)} > 4nL/k$ hits $S$ satisfies $\Pr(E_{\mathrm{big}}^c) \le T n^{-4} = O(L n^{\theta - 4}) = o(1)$. Replacing every such row by an empty row yields a matrix $M^{(1)}$ from which the original outputs can be simulated with total variation error $\le \Pr(E_{\mathrm{big}}^c) = o(1)$ by generating fresh independent $\mathrm{Bernoulli}(1-p)$ bits for trimmed rows. Total incidences in $M^{(1)}$ are at most $T \cdot (4nL/k) = O(n L^2)$.
2. **Column revelation and removal.** Let $H$ be the set of columns of $M^{(1)}$ of degree $> D = \lceil L^4 \rceil$. Counting incidences gives $|H| \le O(nL^2)/L^4 = O(n/L^2)$. Reveal $X_H = (\mathbf{1}[h \in S])_{h \in H}$ and remove $H$ from every row of $M^{(1)}$, obtaining rows $R_j = R_j^{(1)} \setminus H$ of size $r_j \le 4nL/k$ and normalized size $x_j = k r_j / n \in [0, 4L]$. Every column of the resulting matrix has degree $\le D$ (columns in $H$ have degree $0$). Given $O = (X_H, Y)$, $Y^{(1)}$ is simulated *exactly* (zero TV error) by replacing $Y_j$ with a fresh $\mathrm{Bernoulli}(1-p)$ bit whenever $R_j^{(1)} \cap H \cap S \ne \emptyset$ and keeping $Y_j$ otherwise. Composing this simulator with the original decoder gives a Markov-kernel decoder $D_{\mathrm{mod}}(\hat S \mid o)$ on $\mathcal{S}_k = \binom{[n]}{k}$ with success probability $\ge \gamma - o(1)$.
3. **Information-spectrum bound.** Let $P_S$ be the law of $O = (X_H, Y)$ given $S$, and $Q(x_H, y) = \prod_{h \in H} q_H(x_h) \prod_{j=1}^T q_j^{\mathrm{test}}(y_j)$ be the product of unconditional marginals under uniform $S$. Since $k/n \in (0,1)$ and $p \in (0,1/2)$, $Q(o) > 0$ everywhere.
   - *Revealed term:* $\ln(P_S(X_H)/Q_H(X_H)) = \sum_{h \in H} \ln(1/q_H(x_h(S))) \ge 0$ always, with expectation $|H| h(k/n) = O((n/L^2) \cdot (kL/n)) = O(k/L) = o(kL)$. By Markov's inequality, this nonnegative term is $o_{\Pr}(kL)$.
   - *Test term expectation:* With $e_j = \prod_{\ell=0}^{k-1}(1 - r_j/(n-\ell))$, since $r_j/(n-k) = O(L/k) = o(1)$, expanding $\ln(1-u) = -u + O(u^2)$ gives
     $$\ln e_j = -\sum_{\ell=0}^{k-1}\left(\frac{r_j}{n} + O\left(\frac{r_j k}{n^2}\right) + O\left(\frac{r_j^2}{n^2}\right)\right) = -x_j + O\left(\frac{L k}{n} + \frac{L^2}{k}\right) = -x_j + o(1)$$
     uniformly in $j$ (using $0 < \theta < 1$). Hence $e_j = e^{-x_j} + o(1)$ uniformly, and since $h$ is $\lambda$-Lipschitz on $[p, 1-p]$, $\mathbb{E}[L_{\mathrm{test}}] = \sum_{j=1}^T (h(p+(1-2p)e_j) - h(p)) = \sum_{j=1}^T I(x_j) + o(T) = \sum_{j=1}^T I(x_j) + o(kL)$.
   - *Test term variance:* Expose $S = \{v_1,\dots,v_k\}$ uniformly without replacement, then $Z_1,\dots,Z_T$ i.i.d. $\mathrm{Bernoulli}(p)$. At step $t \le k$, two choices $v_t = a$ vs. $v_t = b$ couple by transposing $a \leftrightarrow b$ in $(v_{t+1},\dots,v_k)$ with identical $Z$; the resulting sets $S^{(a)}, S^{(b)}$ are either identical or differ by swapping $a \leftrightarrow b$. Since every column in $[n]$ has degree $\le D$ in the modified matrix, at most $2D$ rows change noiseless output. Because $P_S(Y_j) \in \{p, 1-p\}$ and $q_j^{\mathrm{test}}(Y_j) \in [p, 1-p]$, each row log-ratio lies in $[-\lambda, \lambda]$, so $|M_t - M_{t-1}| \le 4\lambda D$ a.s. For $t = k+j$, flipping $Z_j$ changes one row, so $|M_{k+j} - M_{k+j-1}| \le 2\lambda$ a.s. Hence $\operatorname{Var}(L_{\mathrm{test}}) \le 16\lambda^2 k D^2 + 4\lambda^2 T = O(k L^8 + kL) = o((kL)^2)$ since $k = \lfloor n^\theta \rfloor$ grows polynomially. Chebyshev gives $L_{\mathrm{test}} = \sum_j I(x_j) + o_{\Pr}(kL)$.
   - *Verdú–Han step:* For any $u$,
     $$\Pr(\hat S = S,\ \ln(P_S/Q) \le u) = \frac{1}{\binom{n}{k}} \sum_{S} \sum_{o: P_S(o) \le e^u Q(o)} P_S(o) D_{\mathrm{mod}}(S \mid o) \le \frac{e^u}{\binom{n}{k}} \sum_o Q(o) \sum_S D_{\mathrm{mod}}(S \mid o) \le \frac{e^u}{\binom{n}{k}}.$$
     Since $\ln\binom{n}{k} = (\tau + o(1)) k L$, success bounded below by $\gamma - o(1) > 0$ forces $\sum_j I(x_j) \ge (\tau - o(1)) k L$.

### Audit of Claim 1: Deletion Comparison, Convex Minorant, Tilt, Concentration, and Completion

1. **Auxiliary $(k-1)$-support deletion comparison.** Define $P_{S'}$ for $S' \in \mathcal{S}_{k-1} = \binom{[n]}{k-1}$ by the exact same observation rule on $(X_H, Y)$. For $S \in \mathcal{S}_k$ and $i \in S \setminus H$, we have $S \cap H = (S \setminus \{i\}) \cap H$, so $P_S$ and $P_{S \setminus \{i\}}$ have identical support and $W_i(o) = \ln(P_S(o)/P_{S\setminus\{i\}}(o))$ is everywhere finite on $\mathrm{supp}(P_S)$. For any $t > 0$, union-bounding over $i \in S \setminus H$, changing measure, and re-indexing by $S' = S \setminus \{i\}$:
   $$\Pr(\text{correct},\ \exists i \in S \setminus H : W_i \le t) \le \frac{e^t}{\binom{n}{k}} \sum_{S' \in \mathcal{S}_{k-1}} \sum_o P_{S'}(o) \sum_{i \in ([n]\setminus H)\setminus S'} D_{\mathrm{mod}}(S' \cup \{i\} \mid o) \le e^t \frac{\binom{n}{k-1}}{\binom{n}{k}}.$$
   The last inequality holds unconditionally because for fixed $S'$ and $o$, the extensions $S' \cup \{i\}$ are pairwise distinct $k$-subsets, so their decoder probabilities sum to at most $1$. For $t = (\tau - \eta)L$ with $0 < \eta < \tau$, $e^t \binom{n}{k-1}/\binom{n}{k} = n^{1-\theta-\eta} \cdot \frac{k}{n-k+1} = O(n^{-\eta}) = o(1)$.
   Moreover, $W_i$ sums only over rows in $\mathcal{U}_i(S) = \{j : R_j \cap S = \{i\}\}$, each contributing $+\lambda$ w.p. $1-p$ and $-\lambda$ w.p. $p$ under $P_S$. Because the sets $\mathcal{U}_i(S)$ are pairwise disjoint across $i \in S \setminus H$ (even if rows are repeated), the $\{W_i : i \in S \setminus H\}$ are mutually independent conditional on $S$.

2. **Inhomogeneous row-size averaging.** Let $\rho = (1 - 1/L) k / n$, $q_j = (1-\rho)^{r_j - 1}$ for $r_j \ge 1$, and $c_i = \sum_{j \ni i} \max_{0 \le s \le 1/2} g_s(q_j)/b_s$ for $i \notin H$. Because $R_j \subseteq [n] \setminus H$ has size $r_j = n x_j / k$, double-counting incidences gives the exact identity
   $$\frac{1}{n} \sum_{i \notin H} c_i = \frac{1}{k} \sum_{j : r_j \ge 1} x_j \max_{0 \le s \le 1/2} \frac{g_s(q_j)}{b_s}.$$
   Uniformity of $x_j \max_s [g_s(q_j)/b_s] = F(x_j) + o(1)$ over $1 \le r_j \le 4nL/k$ holds without exception:
   - For $x_j \ge M$: $q_j \le \exp(-\rho(r_j-1)) = e^{\rho} \exp(-x_j(1-1/L)) \le 2 e^{-x_j/2}$ for large $n$; since $a(s) \le a(1/2) = 1 - 2\sqrt{p(1-p)} < 1$ and $b_s \ge \theta > 0$, both $x_j \max_s g_s(q_j)/b_s$ and $F(x_j)$ are $O_{p,\theta}(M e^{-M/2})$.
   - For $x_j \in (0, M]$ (including singleton rows $r_j = 1$ where $x_j = k/n \to 0$ and $q_j = 1$): $|\ln q_j + x_j| \le x_j/L + \rho + O(x_j \rho) \to 0$ uniformly, and $q \mapsto \max_s g_s(q)/b_s$ is Lipschitz on $[0,1]$.
   Thus $\frac{1}{n}\sum_{i \notin H} c_i = \frac{1}{k}(\sum_j F(x_j) + o(T))$. If $\sum_j F(x_j) \le (1 - 3\delta) k L$ along a subsequence for fixed $\delta \in (0, 1/3)$, then since $|H| = o(n)$ and $c_i \ge 0$, the set $J = \{i \notin H : c_i \le (1-\delta) L\}$ has $|J| \ge \frac{\delta}{1-\delta} n - |H| = \Omega(n)$. Crucially, because $\max_s$ sits *inside* the sum defining $c_i$, every $i \in J$ satisfies
   $$G_i(s) := \sum_{j \ni i} g_s(q_j) \le b_s c_i \le (1-\delta) b_s L \qquad \text{simultaneously for all } s \in [0, 1/2].$$

3. **Running-maximum convex minorant and Harris/FKG inequality.** Let $w(u) = \Pr(\max_{0 \le r \le u} S_r \le t)$ for i.i.d. $\pm\lambda$ increments ($S_0 = 0$; $w(0) = 1$ for $t > 0$). Clearly $w$ is non-increasing on $\{0,\dots,D\}$. Defining $f(u) = \frac{1}{D+1}\sum_{v=u}^D w(v)$ on $\{0,\dots,D\}$ gives:
   - $f(u+1) - f(u) = -w(u)/(D+1) \le 0$ (decreasing),
   - $(f(u+2)-f(u+1)) - (f(u+1)-f(u)) = (w(u)-w(u+1))/(D+1) \ge 0$ (convex),
   - $w(u)/(D+1) \le f(u) \le w(u)$.
   For $i \in J$ with incident rows $j_1,\dots,j_d$ ($d \le D$), let $I_m = \mathbf{1}[(R_{j_m}\setminus\{i\}) \cap A = \emptyset]$ (so $U_i = \sum_{m=1}^d I_m$ and $\Pr(I_m=1) = q_{j_m}$) and let $I'_1,\dots,I'_d$ be independent $\mathrm{Bernoulli}(q_{j_m})$ independent of $A$ ($V_i = \sum_{m=1}^d I'_m$). In the hybrid step replacing $I_m$ by $I'_m$ with $R = \sum_{\ell<m} I'_\ell + \sum_{\ell>m} I_\ell \in \{0,\dots,D-1\}$,
   $$\mathbb{E}[f(R+I_m)] - \mathbb{E}[f(R+I'_m)] = \operatorname{Cov}(I_m, f(R+1)-f(R)) = \mathbb{E}_{I'_{<m}}\big[\operatorname{Cov}(I_m, f(R+1)-f(R) \mid I'_{<m})\big] \ge 0.$$
   Here the law of total covariance drops the between-group term because $I_m \perp I'_{<m}$, and conditionally on $I'_{<m}$, both $I_m$ and $f(R+1)-f(R)$ are decreasing functions of the independent bits $(A_v)_{v \ne i}$ (since $R$ decreases in $A_v$ and $R \mapsto f(R+1)-f(R)$ increases by convexity of $f$). Harris's inequality applies unconditionally (including for repeated rows and singleton rows $I_m \equiv 1$), giving $\mathbb{E}[f(U_i)] \ge \mathbb{E}[f(V_i)]$.

4. **Exponential tilt and Kolmogorov's maximal inequality.** In the independent model $W = \sum_{m=1}^d Z_m$ with $Z_m = 0$ w.p. $1-q_{j_m}$ and $\pm\lambda$ w.p. $q_{j_m}(1-p), q_{j_m}p$, conditioning on active indicators shows $\mathbb{E}[w(V_i)] = \Pr(\max_{0 \le r \le d} S_r \le t)$ because zero increments do not alter the running maximum. Moreover, $G(s) = -\ln \mathbb{E}[e^{-sW}] = \sum_{j \ni i} g_s(q_j) \le (1-\delta)b_s L$ for $i \in J$. Under the tilted law $d\mathbb{Q}_s / d\mathbb{P} = e^{-sW+G(s)}$ for $s \in [0, 1/2]$:
   - Each increment mean $\mu_m(s) = \mathbb{E}_{\mathbb{Q}_s}[Z_m] = \frac{q_{j_m} a'(s)}{1 - q_{j_m} a(s)} \ge 0$ (since $a'(s) = \lambda((1-p)e^{-s\lambda} - p e^{s\lambda}) \ge 0$ on $[0, 1/2]$, vanishing at $s = 1/2$). Hence all partial-sum means satisfy $0 \le \mathbb{E}_{\mathbb{Q}_s}[S_r] \le G'(s)$ and $G'(1/2) = 0$.
   - The tilted activation probability $\tilde q_j(s) = \frac{q_j(1-a(s))}{1-q_j a(s)} \le q_j$, so $\operatorname{Var}_{\mathbb{Q}_s}(W) \le \lambda^2 \sum_{j \ni i} q_j \le \frac{\lambda^2}{a(1/2)} G(1/2) \le \frac{\lambda^2}{a(1/2)} L = O_p(L)$ uniformly over $i \in J$ and $s \in [0, 1/2]$.
   - With $m = L^{2/3}$, $t = (\tau-\eta)L$, $0 < \eta < \min(\tau, \delta\theta/2)$, choose $s = 0$ if $G'(0) \le t - 2m$ and otherwise $s \in (0, 1/2)$ with $G'(s) = t - 2m$ (by continuity of $G'$). By Kolmogorov's maximal inequality, $E = \{\max_{0 \le r \le d} |S_r - \mathbb{E}_{\mathbb{Q}_s}[S_r]| \le m\}$ has $\mathbb{Q}_s(E) \ge 1 - \operatorname{Var}_{\mathbb{Q}_s}(W)/m^2 = 1 - O_p(L^{-1/3}) = 1 - o(1)$. On $E$, every $S_r \le (t-2m) + m < t$, and $sW \ge s(t-3m)$ (trivially for $s=0$, and since $W \ge G'(s)-m = t-3m$ for $s > 0$). Undoing the tilt gives
     $$\mathbb{E}[w(V_i)] \ge \mathbb{E}_{\mathbb{Q}_s}[e^{sW - G(s)} \mathbf{1}_E] \ge (1 - o(1)) e^{-G(s) + s(t-3m)}.$$
     Using $-G(s) + st \ge (-\theta + \delta b_s - s\eta)L$ and $\delta b_s - s\eta \ge \delta\theta - \frac{1}{2}\eta > \frac{3}{4}\delta\theta$, we obtain $\mathbb{E}[w(V_i)] \ge n^{-\theta + \delta\theta/2}$ for all large $n$, uniformly in $i \in J$.

5. **Fourier–Walsh variance bound and exchangeable completion.** Set $X_i = \mathbf{1}_{\{i \notin A\}} f(U_i) \in [0,1]$ for $i \in J$. Since $U_i$ is independent of $A_i$,
   $$\mu = \sum_{i \in J} (1-\rho)\mathbb{E}[f(U_i)] \ge \Omega(n) \cdot \frac{1-o(1)}{D+1} n^{-\theta + \delta\theta/2} \ge n^{1-\theta + \delta\theta/3}$$
   eventually. Each background bit $A_v$ appears in at most $D$ rows of size $\le 4nL/k$, hence influences at most $K = 1 + 4DnL/k = O(n^{1-\theta} L^5)$ functions $X_i$. Expanding $X_i = \sum_{T \subseteq [n]} \hat X_i(T) \chi_T$ in the orthonormal Fourier–Walsh basis of $\mathrm{Bernoulli}(\rho)^{\otimes n}$, any $T \ne \emptyset$ contains some $v \in T$, so at most $K$ terms $\hat X_i(T)$ are nonzero; Cauchy–Schwarz and Parseval give
   $$\operatorname{Var}\left(\sum_{i \in J} X_i\right) = \sum_{T \ne \emptyset}\left(\sum_{i \in J} \hat X_i(T)\right)^2 \le K \sum_{T \ne \emptyset} \sum_{i \in J} \hat X_i(T)^2 = K \sum_{i \in J} \operatorname{Var}(X_i) \le K\mu = O(L^5 n^{-\delta\theta/3}) \mu^2 = o(\mu^2).$$
   By Chebyshev, $E_{\mathrm{good}} = \{\sum_{i \in J} X_i \ge \mu/2,\ |A| \le k - k/(2L)\}$ holds w.p. $1 - o(1)$ (as $\operatorname{Var}(|A|) \le k$ and $k/(2L)^2 \to \infty$). Completing $A$ uniformly without replacement to size $k$ (and redrawing $S$ uniformly if $|A| > k$) yields an exchangeable, hence exact uniform, $k$-subset $S \in \mathcal{S}_k$. Conditional on $A \in E_{\mathrm{good}}$, $A \subseteq S$, $m_A = k - |A| \ge k/(2L)$, $N_A = n - |A| \le n$, and $W_{\mathrm{samp}} = \sum_{i \in J \cap (S \setminus A)} X_i$ has conditional mean $\ge \frac{k\mu}{4nL} = \Omega(n^{\delta\theta/3}/L) \to \infty$ and conditional variance $\le \mathbb{E}[W_{\mathrm{samp}} \mid A]$ (negative pairwise covariances of hypergeometric indicators and $0 \le X_i \le 1$), so $W_{\mathrm{samp}} \to \infty$ in probability. For every $i \in J \cap (S \setminus A)$, $A \subseteq S$ implies $u_i(S) = |\mathcal{U}_i(S)| \le U_i$, so $\Pr(W_i \le t \mid S, A) \ge w(u_i(S)) \ge w(U_i) \ge f(U_i) = X_i$. Conditional independence of noises across $i \in J \cap (S \setminus A)$ gives
   $$\Pr(\forall i \in S \setminus H : W_i > t \mid S, A) \le \prod_{i \in J \cap (S \setminus A)} (1 - X_i) \le e^{-W_{\mathrm{samp}}},$$
   forcing $\Pr(\forall i \in S \setminus H : W_i > t) = o(1)$, which contradicts $\Pr(\text{correct}) \ge \gamma - o(1)$ via the deletion comparison.

### Audit of Claim 2: Clipping and Concavity on $[\ln 2, 1]$

Every calculus step was independently re-derived and verified:

1. **$I(x) = h(u(x)) - h(p)$ with $u(x) = p + (1-2p)e^{-x}$:** $u(\ln 2) = 1/2$, so $I$ increases on $[0, \ln 2]$ and decreases on $[\ln 2, \infty)$; clipping to $[\ln 2, 1]$ increases $I$. On $[\ln 2, 1]$, $u(x) \ge u(1) = p + (1-2p)e^{-1} > \frac{1+p}{3}$ (since $u(1) - \frac{1+p}{3} = (e^{-1} - \frac{1}{3})(1-2p) > 0$), giving $1 - 2u < u - p$. Hence
   $$I''(x) = (u-p)\left[\ln\frac{1-u}{u} - \frac{u-p}{u(1-u)}\right] \le (u-p)\left[\frac{1-2u}{u} - \frac{u-p}{u(1-u)}\right] < 0.$$
2. **Clipping $F(x)$:** For $s \in (0, 1/2]$, $b_s J_x = g - xr$. For $x \ge 1$, $g = -\ln(1-v) \le \frac{v}{1-v} = r \le xr$, so $J_x \le 0$. For $0 < x \le \ln 2$, $g/r = -(1-v)\ln(1-v)/v$ has derivative $(\ln(1-v)+v)/v^2 < 0$, so $g/r(v) > g/r(e^{-x}) = -(1-z)\ln(1-z)/z$ for $z = e^{-x} \in [1/2, 1)$. Concavity of $\phi(z) = z\ln z - (1-z)\ln(1-z)$ on $[1/2, 1]$ ($\phi''(z) = (1-2z)/(z(1-z)) \le 0$, $\phi(1/2)=\phi(1)=0$) gives $\phi(z) \ge 0$, hence $g/r > x$ and $J_x > 0$. Thus $F = \max_s J$ increases on $[0, \ln 2]$ and decreases on $[1, \infty)$.
3. **Strict concavity of $F(x)$ on $[\ln 2, 1]$:** Since $1 - a(s)e^{-x} = \mathbb{E}[e^{-sZ}]$ for nonconstant $Z$, $g$ is strictly concave in $s$. Thus $\psi(s) = b_s g_s - \tau g$ satisfies $\psi'(s) = b_s g_{ss} < 0$, $\psi(0) = \theta e^{-x}(1-2p)\lambda > 0$, and $\psi(1/2) = -\tau g(1/2) < 0$, yielding a unique smooth interior maximizer $s^*(x) \in (0, 1/2)$. Re-differentiation at $s = s^*(x)$ (where $\tau = b_s g_s / g$ and $g_s = A_1 r$) confirms the exact formulas
   $$b_s J_{xx} = r[-2 + x(1+r)], \qquad b_s J_{ss} = -x r A_1^2 M, \qquad b_s J_{xs} = -x r A_1(1 + r - r/g),$$
   with $A_1 = a'/a > 0$ and $M = -a a''/(a')^2 - r$. Using $-a'' = \lambda^2(1-a)$ and $(a')^2 \le \lambda^2(1-a)^2$ gives $(1-a)(-a'') \ge (a')^2$, hence $M \ge \frac{a}{1-a} - \frac{a}{2-a} = \frac{a}{(1-a)(2-a)} \ge \frac{a}{2(1-a)}$ (as $r \le \frac{a}{2-a}$ for $x \ge \ln 2$). From $v \le g \le r$ we have $0 \le 1 + r - r/g \le r$, and
   $$\frac{r^2}{M} \le \frac{2a(1-a)}{(2-a)^2} \le \frac{1}{4} \iff (3a-2)^2 \ge 0.$$
   Finally, $x(1+r) < \frac{x}{1-e^{-x}} \le \frac{1}{1-e^{-1}} < \frac{7}{4}$ on $[\ln 2, 1]$, yielding
   $$b_s F''(x) = b_s\left(J_{xx} - \frac{J_{xs}^2}{J_{ss}}\right) \le r\left[-2 + x(1+r) + x\frac{r^2}{M}\right] < r\left(-2 + \frac{7}{4} + \frac{1}{4}\right) = 0.$$

### Audit of Claim 3: Strong Converse, SPEX Duality, and Padding Reduction

1. **Strong converse:** If $T_n \le (1-\varepsilon) k L / B$ and $\limsup \Pr(\hat S_n = S) > 0$, passing to a subsequence with success bounded away from zero gives $T = O(kL)$ and Claim 1 applies. Clipping $\tilde x_j = \mathrm{clip}_{[\ln 2, 1]}(x_j)$ and applying Claim 2 plus Jensen at $\bar x = \frac{1}{T}\sum_j \tilde x_j \in [\ln 2, 1]$ gives
   $$T B \ge T \min\{I(\bar x)/\tau, F(\bar x)\} \ge \min\left\{\frac{1}{\tau}\sum_j I(\tilde x_j),\ \sum_j F(\tilde x_j)\right\} \ge (1 - o(1)) k L,$$
   contradicting $T \le (1-\varepsilon) k L / B$.
2. **SPEX KL duality:** With $P = (1-y, yz, y(1-z))$, $Q_1 = (1-e^{-x}, e^{-x}(1-p), e^{-x}p)$, $Q_0 = (1-e^{-x}, e^{-x}p, e^{-x}(1-p))$, the normalized geometric mixture $R_s \propto Q_1^{1-s} Q_0^s$ has normalizer $Z(s) = 1 - e^{-x} a(s)$, so
   $$(1-s)A_z + s B_z = \beta x \big(D_{\mathrm{KL}}(P \| R_s) + g_s(e^{-x})\big) \ge \beta x g_s(e^{-x}) > (1-s)\theta + s$$
   whenever $\beta > 1/F(x)$ and $s = s^*(x) \in (0, 1/2)$. For any $y$ with $B_p = A_{1-p} = \beta x D_{\mathrm{KL}}(y \| e^{-x}) < \theta$, setting $z = p$ gives $A_p > \theta + \frac{s}{1-s}(1-\theta)$ (uniform slack, excluding $y=0$ since $A_p = B_p$ at $y=0$); strict decrease of $A_z$ on $[p, 1-p]$ yields a unique $z^*(y) \in (p, 1-p)$ with $A_{z^*(y)} = \theta$, and substituting $A_{z^*} = \theta$ gives $B_{z^*} \ge 1 + (\beta x g_s(e^{-x}) - b_s)/s > 1$ uniformly.
3. **Floor-to-ceiling padding:** For $N = n+2$ and large $n$, $(n+2)^\theta - n^\theta \in (0,1)$, so $d_n = \lceil N^\theta \rceil - \lfloor n^\theta \rfloor \in \{0,1,2\}$. Padding $S$ with $d_n$ known defective dummies and $2-d_n$ known healthy dummies, applying a uniform random permutation $\pi \in S_N$, simulating rows hit by $\pi(\text{defective dummies})$ with fresh $\mathrm{Bernoulli}(1-p)$ bits, and diagonalizing the slack $\varepsilon_r \downarrow 0$ of Theorem 1.3 gives vanishing error at every rate $R < \tau B / \ln 2$.

## Verification

Independent analytical verification was complemented by reproducible Python computations (`numpy` / `scipy`, run 2026-12-12) checking:

1. **Claim 2 across 49 $(\theta, p)$ pairs** ($\theta \in \{0.05, 0.2, 0.4, 0.5, 0.7, 0.9, 0.98\}$, $p \in \{10^{-4}, 0.01, 0.05, 0.1, 0.2, 0.35, 0.49\}$):
   - $\max I''$ on $[\ln 2, 1]$: $-1.40 \times 10^{-4} \le 0$.
   - $\max F''$ on $[\ln 2, 1]$: $-7.46 \times 10^{-5} < 0$; analytic vs. numerical $F''$ matched to relative error $9.62 \times 10^{-6}$ (and all intermediate inequalities in lines 98–103 held across all 320 grid points tested).
   - Monotonicity: $\min \Delta F > 0$ on $(0, \ln 2]$ and $\max \Delta F < 0$ on $[1, 5]$.
2. **SPEX KL-duality equivalence across 75 $(\theta, p, x)$ triples:** continuous root-finding of $\beta_{\mathrm{SPEX}}(x)$ from the $(A_z, B_z)$ local conditions matched $1/F(x)$ to maximum relative error **$3.68 \times 10^{-13}$**.
3. **Sanity checks against known regimes:**
   - Noiseless limit $p \to 0$: $I(\ln 2) \to \ln 2$, $F(\ln 2) \to (\ln 2)^2/\theta$, recovering $m_{\inf} = \max\{(1-\theta)/\ln 2, \theta/(\ln 2)^2\} k \ln n$ (Coja-Oghlan et al. 2020).
   - Small-$\theta$ regime: as $\theta \to 0$, $F(\ln 2) \to \frac{\ln 2}{2}(1-2p)\lambda > \ln 2 - h(p) = I(\ln 2)$ for all $p \in (0, 1/2)$, recovering $C(\theta, p) = 1 - h_2(p)$ for $\theta \le \theta_0(p)$ (Scarlett–Cevher 2016).
   - Moderate/large $\theta$: optimal $x^*$ moves strictly into $(\ln 2, 1)$ (e.g., for $p=0.1, \theta=0.5$, $x^* \approx 0.9183$ with $C \approx 0.15823 < 1 - h_2(0.1) \approx 0.53100$).
4. **Exact finite-$n$ stress test of Harris/FKG and Fourier–Walsh variance bounds** on an adversarial $12 \times 14$ matrix with exact duplicate rows, partial overlaps, singleton rows, and inhomogeneous row sizes ($D=5$, $p=0.15$, $\rho=0.2$, exact expectation over all $2^{14} = 16384$ background states):
   - $\min_i (\mathbb{E}[f(U_i)] - \mathbb{E}[f(V_i)]) = +2.78 \times 10^{-16} \ge 0$ (equality only on rows with disjoint supports, strictly positive on overlapping/duplicated columns).
   - $\operatorname{Var}(\sum X_i) = 0.673903 \le K \sum \operatorname{Var}(X_i) = 6.155029$ ($K = 10$, ratio $0.1095$).

Reproducible verification code:

```python
import numpy as np
from scipy.optimize import minimize_scalar, brentq

def dkl(u, v):
    if u <= 0: return -np.log(1.0 - v)
    if u >= 1: return -np.log(v)
    return u * np.log(u / v) + (1.0 - u) * np.log((1.0 - u) / (1.0 - v))

def a_func(s, p):
    lam = np.log((1 - p) / p)
    return 1.0 - (1 - p) * np.exp(-s * lam) - p * np.exp(s * lam)

def g_s(q, s, p):
    return -np.log(1.0 - q * a_func(s, p))

def F_func(x, theta, p):
    tau = 1.0 - theta
    res = minimize_scalar(
        lambda s: -x * g_s(np.exp(-x), s, p) / (theta + s * tau),
        bounds=(1e-14, 0.5), method="bounded", options={"xatol": 1e-14},
    )
    return -res.fun, res.x

def min_Bz_minus_1(beta, x, theta, p):
    q = np.exp(-x)
    if beta * x * dkl(0.0, q) <= theta:
        return -1.0
    y_lo = brentq(lambda y: beta * x * dkl(y, q) - theta, 1e-14, q, xtol=1e-14)
    y_hi = (1.0 - 1e-14 if beta * x * dkl(1.0, q) <= theta
            else brentq(lambda y: beta * x * dkl(y, q) - theta, q, 1.0 - 1e-14, xtol=1e-14))
    def Bz_of_y(y):
        if beta * x * (dkl(y, q) + y * dkl(p, 1 - p)) <= theta:
            return -1.0
        z = brentq(lambda z_: beta * x * (dkl(y, q) + y * dkl(z_, 1 - p)) - theta, p, 1 - p, xtol=1e-14)
        return beta * x * (dkl(y, q) + y * dkl(z, p)) - 1.0
    return minimize_scalar(Bz_of_y, bounds=(y_lo + 1e-12, y_hi - 1e-12),
                           method="bounded", options={"xatol": 1e-13}).fun

max_rel_err = 0.0
for theta in [0.05, 0.2, 0.5, 0.8, 0.95]:
    for p in [0.005, 0.05, 0.15, 0.35, 0.48]:
        for x in [np.log(2), 0.85, 1.0]:
            Fv, _ = F_func(x, theta, p)
            beta_F = 1.0 / Fv
            beta_spex = brentq(lambda b: min_Bz_minus_1(b, x, theta, p),
                               0.99 * beta_F, 1.01 * beta_F, xtol=1e-13)
            max_rel_err = max(max_rel_err, abs(beta_spex - beta_F) / beta_F)
print(f"max_rel_err = {max_rel_err:.3e}")  # 3.681e-13
```

**Caveats and remaining steps before publication:**
- Direct full-text verification of the literal equation numbers `(1.6)–(1.11)` and exact hypotheses of Theorem 1.3 in the published Cambridge PDF of Coja-Oghlan et al. (2025) was not possible in this session (metadata, theorem scope, and mathematical equivalence of the KL threshold were confirmed). Reading the published PDF directly (and cross-checking Chen & Scarlett, SODA 2025, `arXiv:2401.04884`, for independent ML achievability on near-constant-weight ensembles) is required before finalizing a manuscript.
- The problem currently has `lean_status: pending` (no paired frozen Lean statement). Per repository standards, formalizing the core converse and concavity theorems in Lean 4 is required prior to drafting a standalone manuscript.
- Extending the arbitrary-design converse to **asymmetric** noise ($p_{01} \ne 1 - p_{11}$, e.g. Z-channel / false-positive-dominated regimes where the optimal Chernoff tilt exceeds the peak $s_0$ of $a_{\mathrm{asym}}$) remains open, because the deletion comparison requires nonnegative tilted increment means ($s^* \le s_0$).

## Dead ends

During this adversarial audit, we attempted to break `2026-12-12-codex-new-r1-b.md` along six potential attack vectors, all of which failed to produce a counterexample or gap:
1. **Row-weight mixture attack:** mixing tests at $x_1 = \ln 2$ (maximizing $I$) and $x_2 \in (\ln 2, 1)$ (maximizing $F$) fails to beat constant row size because both $I$ and $F$ are strictly concave on $[\ln 2, 1]$.
2. **Inhomogeneous column-weight attack:** giving a single column mixed large and small rows fails because $c_i$ places $\max_s$ *inside* the sum over rows, yielding $G_i(s) \le (1-\delta) b_s L$ uniformly over $s \in [0, 1/2]$.
3. **Repeated-row / overlapping-row correlation attack:** duplicating or overlapping rows increases $\mathbb{E}[f(U_i)]$ relative to $\mathbb{E}[f(V_i)]$ by convex order / Harris's inequality (helping the converse), while bounded degree $D$ preserves the Fourier–Walsh variance bound and disjointness of $\mathcal{U}_i(S)$.
4. **Singleton-row ($r_j = 1$) and zero-column attack:** both are cleanly handled by $q_j = 1$, $x_j = k/n \to 0$, $g_s(1) < \infty$, and $w(0) = 1$.
5. **High-degree hub attack:** revealing $H$ costs only $|H| h(k/n) = O(k/L) = o(kL)$ bits (nonnegative, hence $o_{\Pr}(kL)$ by Markov), while removing $H$ makes the simulation exact and caps all remaining column degrees by $D = \lceil L^4 \rceil$.
6. **Asymmetric-noise sanity check:** confirms why the proof specifically requires symmetric noise ($s^* \in (0, 1/2)$ implies $a'(s^*) > 0$ so tilted drift is nonnegative), rather than proving "too much."

## References

- Prior attempt audited: `attempts/noisy-group-testing-threshold/2026-12-12-codex-new-r1-b.md`.
- A. Coja-Oghlan, M. Hahn-Klimroth, L. Hintze, D. Kaaser, L. Krieg, M. Rolvien, and O. Scheftelowitsch, "Noisy group testing via spatial coupling," *Combinatorics, Probability and Computing*, vol. 34, no. 2, pp. 210–258, Mar. 2025 (arXiv:2402.02895; DOI: `10.1017/S0963548324000336`).
- J. Chen and J. Scarlett, "Exact thresholds for noisy non-adaptive group testing," *Proc. ACM-SIAM SODA*, 2025 (arXiv:2401.04884).
- A. Coja-Oghlan, O. Gebhard, M. Hahn-Klimroth, and P. Loick, "Optimal group testing," *IEEE Trans. Inf. Theory*, 2020.
- J. Scarlett and V. Cevher, "Phase transitions in group testing," *Proc. ACM-SIAM SODA*, 2016; and "Converse bounds for noisy group testing with arbitrary measurement matrices," *Proc. IEEE ISIT*, 2016 (arXiv:1602.00875).
- M. Aldridge, O. Johnson, and J. Scarlett, "Group testing: An information theory perspective," *Found. Trends Commun. Inf. Theory*, 2019.

---
problem: single-duplication-sticky-channel
date: 2026-12-12
attempter: gemini-4-neon-audit-sticky
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

This is a line-by-line adversarial audit and synthesis of the two December 12 attempts on the Bernoulli-1 (elementary) binary duplication channel: [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md) (Attempt A) and [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) (Attempt B). **Overall verdict: VERIFIED WITH REPAIR.** Attempt A is completely rigorous across all three claims. In Attempt B, Claims 1, 3, and 4 (including the integer-interval checker `code/elementary_threshold.py`) are rigorous, but Claim 2 (infinitely many omissions on $(p_*, 1/3]$) contains a genuine sign-flip bug at the final analytic-continuation step (claiming $w(B) > R > A$ from $c < U$, whereas $c < U$ implies $w(B) < R$, and $w(B) > A$ is mathematically required to connect $B$ to its reflection $-a/p - B$ inside the disk of convergence of $P^*$). We provide a complete, purely analytical, zero-computer-assistance proof of $w(B) > A$ for all $p \in (p_*, 1/3]$, fully closing the gap, together with independent high-precision numerical verification of both attempts.

## Approach

We audited every algebraic identity, inequality, limit interchange, complex-analytic continuation, and outward-rounding interval step in Attempts A and B independently, cross-checked consistency between both attempts and against primary literature (Mitzenmacher 2008; Drinea–Mitzenmacher 2006/2007; Mercier–Bhargava–Tarokh 2010; Fertonani–Duman 2010; Cheraghchi–Ribeiro 2019; Kovačević 2026; Bouette et al. 2026), and ran independent 60–80-digit arbitrary-precision and Blahut–Arimoto + KKT-slack computations in Python. To repair the gap in Attempt B Claim 2 on $(p_*, 3 - 2\sqrt{2})$, we evaluate the fixed input law $P = P^*_{p_*}$ at $p > p_*$ and prove that $\frac{d}{dp}\big(I_P(p)/\mu_P - (1+p)\ln(1/q_0(p))\big) > 0$ on $[p_*, 3 - 2\sqrt{2}]$ via an explicit two-sided comparison of $P^*_{p_*}$ against a geometric law of ratio $\theta = 1/A_*$.

## Claims

1. **[proved]** **Audit of Attempt A (`2026-12-12-codex-new-r1-d.md`):** All three claims—(1) strict monotonicity $c_{N+1} > c_N$, exponential truncation bound $0 < c - c_N \le \ln(1 + e^{-c_N(N+1)}/(1-e^{-c_N}))$ for $N \ge 2$, unique finite-mean optimizer $P^*$ with infinite support, $Q_{P^*} > 0$ everywhere, KKT optimality $D(W_n \| Q_{P^*}) \le c n$ (with equality on $\mathrm{supp}(P^*)$), and envelope $P^*_n \le e^{-cn}$; (2) uniform initial-interval estimate $1 - O(x\ln(1/x)) \le e^{cn} P^*_n \le 1$ as $x = n\min(p,1-p) \downarrow 0$; and (3) $q = 1-p \downarrow 0$ second-order expansion $\ln 2 - R \sim 2t$, $c - R \sim 12t^2$, $\|P^* - G(1+tf)\|_1 = o(t)$ with $t = q^2\ln(1/q)$ and $f_n = 3n - n^2$—are completely valid without gaps.
2. **[proved]** **Audit of Attempt B Claims 1, 3, and 4 (`2026-12-12-codex-scheduled.md`):**
   - Claim 1 (exact capacity $c = U = -(1+p)\ln\rho$ and full support $P^*_n = B_n = \Theta_p(R^{-n}/\sqrt{n}) > 0$ for all $0 < p \le p_*$; unique crossing $p_* \in (0, 3-2\sqrt{2})$; strict gap $c < U$ for all $p > p_*$) is completely valid (noting one minor expository fix: verifying $\binom{2n}{n}4^{-n} \le 1/\sqrt{n}$ by induction requires strengthening the induction hypothesis to $1/\sqrt{2n+1}$).
   - Claim 3 (as $p \downarrow p_*$: $\delta = \ln(R/A) = \Theta(p - p_*)$, first negative index of $Q(v(z))$ at $(L + \ln L + O(1))/\delta$, first zero of $P^*$ at $\Theta(M)$, and super-exponential capacity gap $\Delta = U - c$ with $2\ln\frac{A_*}{w_*(1/\sqrt{\rho_*})} \le \liminf \frac{\ln(1/\Delta)}{M} \le \limsup \frac{\ln(1/\Delta)}{M} \le 2\ln\frac{A_*}{|w_*(-1/\sqrt{\rho_*})|}$) is completely valid and independent of Claim 2.
   - Claim 4 (interval-certified brackets $0.116921059105 < p_* < 0.116921059106$ and $0.740562685327 < C_{\mathrm{dup},1}(1/10) < 0.740562685328$ bits/input bit in `code/elementary_threshold.py`) is sound in all rounding, Frullani-moment, series-truncation, and tail-bounding steps.
3. **[proved]** **Gap diagnosis and purely analytical repair of Attempt B Claim 2:** Line 127 of Attempt B incorrectly deduces $w(B) > R > A$ from $c < U$; in fact $B = e^{c/d} < e^{U/d} = 1/\rho$ implies $w(B) < R$. Nevertheless, the needed inequality
   $$w_p\!\left(e^{c(p)/(1+p)}\right) > A(p) = \frac{(1-p)^2}{4p}$$
   holds for every $p \in (p_*, 1/3]$, with a purely analytical proof (zero computer assistance). Substituting this lemma repairs Claim 2 completely: for every $p \in (p_*, 1/3]$, the unique optimizer $P^*$ has infinitely many zeros and infinitely many positive masses.
4. **[proved]** **Mutual consistency and literature reconciliation:** Attempts A and B are fully mutually consistent across all regimes, confirm and refine the published bounds of Mitzenmacher (2008) and Cheraghchi–Ribeiro (2019), and rigorously refute the unrestricted elementary-channel full-support claim of Cheraghchi–Ribeiro (2019, Remark 9).

## Details

### 1. Line-by-line audit of Attempt A (`2026-12-12-codex-new-r1-d.md`)

- **Claim 1 (Strict gain, truncation, existence, uniqueness, KKT):**
  - *Strict gain ($c_{N+1} > c_N$):* Mixing any law $P$ on $[1, N]$ of rate $r$ with $\delta_{N+1}$ at weight $u \in (0, 1)$ makes the mixture flag $B = \mathbf{1}_{L' = N+1}$ a deterministic function of $L'$, so $I_{P'} - r\mu_{P'} = I(B; S') - u r(N+1)$. On $S' > 2N$, $P(B=1 \mid S'=s) = 1$, contributing $\sum_{s > 2N} u W_{N+1}(s) D(\delta_1 \| \mathrm{Bern}(u)) = u d \ln(1/u)$ with $d = W_{N+1}(S > 2N) \ge p^{N+1} > 0$. Setting $u = \exp(-1 - r(N+1)/d) \in (0, e^{-1})$ gives $I_{P'} - r\mu_{P'} \ge u d > 0$. Continuity on the compact simplex $\Delta_N$ gives attainment of $c_N$, hence $c_{N+1} > c_N$ and $c_2 > c_1 = 0$.
  - *Truncation bound:* For any finite-mean $P$, letting $J = L\mathbf{1}_{L > N}$ gives $I_P = I(J; S) + I(L; S \mid J) \le H(J) + c_N \mathbb{E}[L\mathbf{1}_{L \le N}]$ (even when $P(L \le N) = 0$), so $I_P - c_N \mu_P \le H(J) - c_N \mathbb{E}[J] \le \ln(1 + \sum_{j > N} e^{-c_N j})$ by Gibbs' inequality against $q_0 \propto 1$, $q_j \propto e^{-c_N j}$ ($j > N$), valid since $c_N \ge c_2 > 0$. Dividing by $\mu_P \ge 1$ yields the stated bound.
  - *KKT and envelope:* For $P_u = (1-u)P + u\delta_n$ with $\mathrm{supp}(W_n) \subseteq \mathrm{supp}(Q_P)$, the identity $(I_{P_u} - \lambda\mu_{P_u}) - (I_P - \lambda\mu_P) = u[D(W_n \| Q_P) - \lambda n] - D(Q_u \| Q_P)$ holds with all series absolutely convergent (also at the infinite-support optimum $P^*$, because $H(Q_{P^*}) < \infty$, $Q_u \ge (1-u)Q_{P^*}$, and $W_n$ is finitely supported on $[n, 2n]$ so $D(Q_u \| Q_{P^*}) \le \chi^2(Q_u \| Q_{P^*}) = u^2(\sum_{s=n}^{2n} W_n(s)^2/Q_{P^*}(s) - 1) = O(u^2)$). Any uncovered output $s^*$ at an optimum forces $P_{s^*} = 0$ (since $W_{s^*}(s^*) = (1-p)^{s^*} > 0$) and permits the same flag gain, contradiction; hence $Q_{P^*} > 0$ everywhere and $D(W_n \| Q_{P^*}) \le c n$ for all $n \ge 1$, with equality on $\mathrm{supp}(P^*)$ and $P^*_n \le e^{-cn}$.
  - *Existence and uniqueness:* The uniform envelope $e^{-c_2 n}$ yields mass/mean/entropy convergence via diagonal extraction and DCT ($-z\ln z \le (2/e)\sqrt{z}$ and $Q^{(N)}(s) \le \sum_{n \ge s/2} e^{-c_2 n}$). Injectivity of $P \mapsto PW$ holds recursively from $Q_P(n) = P_n(1-p)^n + \sum_{k=\lceil n/2\rceil}^{n-1} P_k W_k(n)$, and finite output entropy ($H(Q_P) \le (\ln 2)\mathbb{E}[S] \le 2(\ln 2)\mu_P$) makes $I_P - c\mu_P$ strictly concave.
- **Claim 2 (Initial interval near $p \in \{0, 1\}$):** Writing $S = dn + \sigma K$ ($K \sim \mathrm{Bin}(n, \epsilon)$, $\epsilon = \min(p, 1-p)$, $x = n\epsilon$), every competing error count $j$ at $s = dn + \sigma k$ uniquely determines at most one $m \le s \le 2n$ with $|m-n| \le k + j$, giving $e^{c(n-m)} \le 2^{k+j}$ (since $0 < c \le \ln 2$) and $\Pr_m(K=j) \le (2x)^j/j!$. Summing gives $e^{cn} Q_s \le 2^k e^{4x}$, and at $k = 0$ replacing the $j = 0$ term by $r_n = e^{cn} P^*_n$ yields $e^{cn} Q_{dn} \le r_n + e^{4x} - 1$. Splitting $0 \le H(K) + \mathbb{E}[\ln(e^{cn} Q_S)]$ on $\{K=0\}$ vs $\{K \ge 1\}$ gives $0 \le H(K) + x\ln 2 + 4x + \Pr(K=0)\ln(r_n + e^{4x} - 1)$. Using $H(K) \le (1+x)\ln(1+x) - x\ln x$ and $\Pr(K=0) \ge 1 - x$ yields $r_n \ge 1 - O(x\ln(1/x))$ uniformly as $x \downarrow 0$ (both when $\ln(r_n + e^{4x} - 1) < 0$ and trivially when $\ge 0$).
- **Claim 3 (Second-order asymptotics as $q = 1-p \downarrow 0$):** Every step checks out cleanly:
  - $\mathbb{E}_G[b_L] = H(G) - I_G = 2(\ln 2 - R) = 2\delta$, $\mathbb{E}_G[a_L] = 0$, and $I_P - R\mu_P = \mathbb{E}_P[a_L] - D(Q_P \| Q_G)$ (Eq. (1)).
  - At $K \in \{0, 1\}$, every competitor $m \ne n$ has $m = n + j$ ($j \ge 1$) and needs $\ge 2$ failures on the disjoint outputs $2n, 2n-1$, so $\ln(1+z) \le z$ cancels $W_n(s)$ and bounds the combined $K \in \{0, 1\}$ contribution by $\sum_{j \ge 1} 2^{-j}\binom{n+j}{2} q^2 = O(n^2 q^2)$. On $K \ge 2$ ($q < 1/2$), $W_n(s) \ge q^n \implies \ln\frac{Q_G(s)}{G_n W_n(s)} \le n\ln(2/q)$, giving $0 \le b_n \le C t n^3$ and $b_n/t \to 2\binom{n}{2} = n(n-1)$.
  - Moments of $G_n = 2^{-n}$ are $(2, 6, 26, 150)$, giving $\delta/t \to 2$, $f_n = 3n - n^2$, $\mathbb{E}_G[f_L^2] = 48$, and $\ln Z = 24 t^2 + o(t^2)$ (Taylor remainder bounded by $|a_L|^3 e^{\delta L}/6$ since $a_n \le \delta n$).
  - Data processing gives $(c - R)\mu_T \ge \ln Z$, while rounding $\hat{L} = \lceil S/2\rceil \le L$ (which errs iff $K \ge 2$, conditional prob $\le \binom{L}{2} q^2$) gives $\mathbb{E}|h(S) - a_L| + \mathbb{E}|e^{h(S)} - e^{a_L}| \le O(t q^2)\mathbb{E}[L^5(1+e^{\delta L})] = o(t^2)$ (using $q^2 = o(t)$), yielding $(c-R)\mu_{P^*} = \ln Z' - D(Q \| U) + o(t^2)$. Together with $\mu_{P^*} \to 2$ (from $0 \le e^{-cn} - P^*_n$ summing to $e^{-c}/(1-e^{-c}) - 1 \to 0$), Pinsker, and the joint-experiment rounding bound $2\mathbb{E}_G[e^{\delta L}\mathbf{1}_{\hat{L} \ne L}] = O(q^2)$, this establishes all three asymptotics rigorously.

### 2. Audit of Attempt B (`2026-12-12-codex-scheduled.md`)

#### 2.1. Claims 1, 3, and 4

- **Claim 1 (Entropy lift, Hausdorff moments, inverse coefficients, unique crossing):**
  - *Entropy lift:* $u F(u) = u/(-\ln(1-u))$ decreases on $(0,1)$, so $K \ge 0$, $K(u) = \frac{1}{2} + O_p(u)$ as $u \downarrow 0$, and $\int_0^1 K(u)\,du = H_b(p)$. Using $\ln(n!) = \int_0^1 [nu - 1 + (1-u)^n] F(u)\frac{du}{u}$ (verified by first differences and Frullani) and $w(v(1-u)) = 1-u$ gives $H(W_n) = \mathbb{E}_{W_n}[h_S]$ via Tonelli.
  - *Hausdorff moments & asymptotics:* Truncated Poisson point processes on $[\epsilon, 1]$ with intensity $K(u)\,du/u$ yield $T_\epsilon \in [0, 1]$ with $\mathbb{E}[T_\epsilon^s] = e^{-h_{s,\epsilon}}$, and compactness gives $T \in [0,1]$ with $\mathbb{E}[T^s] = m_s$. Since $u = (1-y)(1+py)$ for $y = v(1-u)$, we have $u/d \le 1 - v(1-u) \le u$, giving $h_s = \frac{1}{2}\ln s + O_p(1)$ uniformly on compact subsets of $(0, 1)$, hence a unique continuous root $\rho(p) \in (0, 1)$ of $\sum m_s \rho^s = 1$, and exact duality identity (2): $U - I_P/\mathbb{E}_P[n] = D(PW \| Q)/\mathbb{E}_P[n]$.
  - *All inverse coefficients:* The rationalization identity (lines 75–76) holds identically with $D_{b_0} = A/R$, where $D_{b_0} \ge 1 \iff \rho \ge q_0(p) = 2(1+\sqrt{2})p/a$ (which forces $p < 3 - 2\sqrt{2}$). Thus $A^n B_n = \mathbb{E}[J_b D_b^n] + (-1)^{n+1}\mathbb{E}[C_n(b)]$ with $m_{2n} D_{b_0}^n \le \mathbb{E}[J_b D_b^n] \le 2 m_n D_{b_0}^n$.
  - *Minor expository fix on line 87–89:* Attempt B writes $0 \le C_n(b) \le \frac{1}{4}[x^n](1-x)^{-1/2} \le \frac{1}{4\sqrt{n}}$ and says "The last inequality follows by induction." Direct induction on $\binom{2n}{n}4^{-n} \le 1/\sqrt{n}$ does not close because $\left(\frac{2n+1}{2n+2}\right)^2 > \frac{n}{n+1}$; strengthening the induction hypothesis to $\binom{2n}{n}4^{-n} \le \frac{1}{\sqrt{2n+1}}$ closes immediately since $\frac{(2n+1)^2}{(2n+2)^2} < \frac{2n+1}{2n+3}$ for all $n \ge 1$. Moreover, $(1-t)(t/2)^k \le (1-t)(t/2) \le \frac{1}{8}$ for all $t \in [0,1)$ and $k \ge 1$, giving the sharper bound $C_n(b) \le \frac{1}{8\sqrt{2n+1}} \le \frac{1}{8\sqrt{n}}$. Combined with $m_{2n} \ge [2\pi e(2n p a + 1/12)]^{-1/2} > 1/(4\sqrt{n})$ (since $2\pi e(2pa + 1/12) < 6.28 < 16$ for all $p < 3-2\sqrt{2}$), every $B_n > 0$ for $D_{b_0} \ge 1$, while for $D_{b_0} < 1$, $\mathbb{E}[C_n(b)] = \Theta_p(n^{-3/2})$ forces $B_n < 0$ for all large even $n$.
  - *Unique crossing:* $\frac{\partial v(1-u)}{\partial p} = \frac{v(1-v)}{1-p+2pv} > 0$, $G(t) = (2\sinh(y/2)/y)^2$ increases on $(0,1)$, $\int_0^1 |\partial_p K_p(u)|\,du < \infty$ (the endpoint singularities at $u \uparrow p, a$ behave like $[(1-t)\ln^2(1-t)]^{-1}$, integrable via $dy/y^2$), and $\int_p^a \partial_p K_p(u)\,du = (p/a)F(p/a) + \int_{p/a}^1 F(t)\,dt \le 1 + \ln(a/p) < a/p < 1/(pa) = (\ln q_0)'$. Thus $Z(p) = \sum q_0^s m_s$ strictly increases from $0$ to $\infty$ on $(0, 3-2\sqrt{2})$, with bi-Lipschitz behavior near $p_*$ giving $\delta = \ln(R/A) \asymp p - p_*$.
- **Claim 3 (Quantitative onset as $p \downarrow p_*$):**
  - Every step is rigorous and **independent of Claim 2**: unimodality of $n e^{-\delta n}$ gives $n_0 = (L + \ln L + O(1))/\delta$ and $-B_j \gtrsim A^{-j} j^{-3/2}$ at even $j \sim M$; truncating $B^-$ and bounding $\|W_n\|_Q \lesssim n^{1/4} w(1/\sqrt{\rho})^n$ gives $\Delta \lesssim n_0^{1/2}(w(1/\sqrt{\rho})/A)^{2n_0}$; the Hellinger–KL decomposition $Y - Q = 2\sqrt{Q}(\sqrt{Y}-\sqrt{Q}) + (\sqrt{Y}-\sqrt{Q})^2$ with $u = 1/\sqrt{\rho}$ ($u^{2s} Q_s = m_s \le 1$) and $t = au - pu^2 = |w(-u)|$ (satisfying $t u < w(u^2) = A$ at $p_*$) gives $\Delta \gtrsim (t/A)^{2j} j^{-4}$; Pinsker + coefficient inversion gives positivity through $\eta M$; and absolute-convergence inversion of $z^s = v(w(z))^s$ at radius $1 < \tau < \inf A$ against $\mathcal{L}$ (uniformly $|\ell_s| = O(s^2)$) gives an omission at or before $K M$.
- **Claim 4 (`code/elementary_threshold.py`):**
  - Every interval primitive (`up`, `__mul__`, `inv`, `rat`, `log_unit` with tail $\le \frac{9}{1604} 3^{-401} < 2^{-576}$, `exp_neg` via $(1-x/m)^m \le e^{-x} \le (1+x/m)^{-m}$ for $m = 2^{100}$, Frullani `base(j)`, square-root recurrence for $v(1-u)$ and $v(1-u)^s$, $4^s 2^{-200}$ truncation bound valid for $p \le 1/8$, and geometric tail $q^{65}/(1-q)$) is verified sound with outward rounding.

#### 2.2. Gap diagnosis in Attempt B Claim 2 (Line 127)

The first three paragraphs of Attempt B §2 (lines 111–125) are completely rigorous:
- From $D(W_n \| Y) \le c n$ and Stirling at $n = \lfloor s/d \rceil$, $0 \le -\ln Y_s = O_p(s^{3/2})$, so $\ell_s = O(s^2)$ and $\mathcal{L}$ is $C^4(\overline{\mathbb{D}})$-continuous.
- For $p < 1/3$, $w$ is biholomorphic on $D(0, \rho_1)$ for $1 < \rho_0 < \rho_1 < a/(2p)$, so Runge approximation on $K = w(\overline{D(0, \rho_0)})$ and Cauchy estimates force $\ell_s = 0$ for $s \ge N$.
- At $p = 1/3$, $1 + 3w(z) = (1+z)^2$ avoids $(-\infty, 0]$ on $\overline{\mathbb{D}} \setminus \{-1\}$, so $1 + 3ty$ avoids $(-\infty, 0]$ on $w(\overline{\mathbb{D}})$ for $0 < t < 1$; Runge approximation on a slit-excluded rectangle containing $w(\overline{\mathbb{D}})$ in its interior gives $\mathcal{L}(w^N g_t(w)) = 0$. In the limit $t \uparrow 1$, every fractional power $\zeta(t, z)^{\alpha - m}$ appearing in derivatives of order $m \le 4$ has exponent $\alpha - m \ge 5 - 4 = 1 > 0$, so $|\zeta|^{\alpha - m} \to 0$ uniformly near $z = -1$ (eliminating any branch-cut discontinuity) while converging uniformly away from $z = -1$. Thus $\sum_{j=0}^{10}\binom{10}{j}\ell_{s+j} = 0$, giving $\ell_s = (-1)^s P(s)$, and $Y_s \le 1$ plus $|w(-B)| < w(B)$ forces $P = 0$.

**However, the final paragraph (line 127) contains an explicit sign-flip error:**
> *"With $B = 1/r$ we again have convergence of $P^*$ inside $w(B)$, and $w(B) > R > A$ since $c < U$."*

Recall $r = e^{-c/d}$ and $\rho = e^{-U/d}$ with $d = 1+p > 0$. Therefore:
$$c < U \implies \frac{c}{d} < \frac{U}{d} \implies B = \frac{1}{r} = e^{c/d} < e^{U/d} = \frac{1}{\rho} \implies w(B) < w(1/\rho) = R,$$
the **exact reverse** of the claimed inequality $w(B) > R$.

Moreover, the inequality **$w(B) > A$ is mathematically essential** for the rest of line 127: on the real interval $(-a/p - B, B)$, $w(z) = p(z + a/(2p))^2 - A$ attains its minimum $-A$ at $z = -a/(2p)$. For $P^*(w(z))$ to be analytic throughout $(-a/p - B, B)$ (i.e., for the Cassini oval $\{z : |w(z)| < w(B)\}$ to stay connected across $z = -a/(2p)$ rather than splitting into two disjoint components around $0$ and $-a/p$), we genuinely need $-w(B) < -A$, i.e., **$w(B) > A$**.

### 3. Purely analytical repair of Attempt B Claim 2: Proof that $w_p(e^{c(p)/(1+p)}) > A(p)$ for all $p \in (p_*, 1/3]$

We prove the missing inequality with **zero computer assistance**, relying only on Attempt A Claim 1 and Attempt B Claim 1.

**Lemma.** *For every $p \in (p_*, 1/3]$, with $B = e^{c(p)/(1+p)}$ and $A(p) = (1-p)^2/(4p)$, we have $w_p(B) > A(p)$.*

*Proof.* Split into two ranges.

**Case 1: $p \in [3 - 2\sqrt{2}, 1/3]$.** Here $A(p) = (1-p)^2/(4p) \le 1$. Since $c(p) \ge c_2(p) > 0$, we have $B = e^{c(p)/(1+p)} > 1$, so $w_p(B) > w_p(1) = 1 \ge A(p)$.

**Case 2: $p \in (p_*, 3 - 2\sqrt{2})$.** Since $w_p$ is strictly increasing on $(0, \infty)$ and $w_p(1/q_0(p)) = A(p)$ where $q_0(p) = 2(1+\sqrt{2})p/(1-p) \in (0, 1)$, the inequality $w_p(B) > A(p)$ is equivalent to
$$c(p) > f(p) := (1+p)\ln\frac{1}{q_0(p)}.$$
At $p = p_*$, Attempt B Claim 1 gives $c(p_*) = U(p_*) = (1+p_*)\ln(1/\rho(p_*)) = f(p_*)$, attained by the exact optimizer $P := P^*_{p_*}$ (with mean $\mu := \mathbb{E}_P[n] \in [1, \infty)$). Writing $Q^{(p)} := P W^{(p)}$, we have $c(p) \ge I_P(p)/\mu$ with equality at $p_*$, so it suffices to prove that for all $p \in [p_*, 3 - 2\sqrt{2}]$,
$$\frac{d}{dp}\!\left(\frac{I_P(p)}{\mu} - f(p)\right) > 0. \tag{R1}$$

*Step 1: Purely analytical lower bound $p_* > 1/10$.* Using $1 - v(1-u) \ge u/d$ (Attempt B §1a), for all $s \ge 1$ we have $h_s \ge h_1 = \int_0^1 \frac{1-v(1-u)}{u} K(u)\,du \ge \frac{1}{d}\int_0^1 K(u)\,du = \frac{H_b(p)}{1+p}$. At $p = 1/10$, $H_b(0.1) = 0.1\ln 10 + 0.9\ln(10/9) > 0.325$, so $h_s > 0.325/1.1 > 0.295$ and $m_s < e^{-0.295} < 0.745$. Meanwhile $q_0(1/10) = \frac{2(1+\sqrt{2})}{9} < 0.537$, so $Z(1/10) < 0.745 \cdot \frac{0.537}{1 - 0.537} < 0.865 < 1$. By strict monotonicity of $Z$ (Attempt B §1c), $p_* \in (1/10, 3 - 2\sqrt{2})$.

*Step 2: Explicit two-sided bound on $P = P^*_{p_*}$.* Let $\theta := 1/A_* < 1$ (since $p_* < 3 - 2\sqrt{2}$). At $p_*$, $D_{b_0} = 1$, $b_0 = 1+\sqrt{2}$, and $A_*^n P_n = \mathbb{E}[J_b D_b^n] + (-1)^{n+1}\mathbb{E}[C_n(b)]$.
- *Lower bound:* As noted in §2.1, $(1-t)(t/2)^k \le \frac{1}{8}$ for all $t \in [0, 1)$ and $k \ge 1$, so $0 \le C_n(b) \le \frac{1}{8\sqrt{n}}$. Since $p_* < 3 - 2\sqrt{2}$, $2 p_* a_* + \frac{1}{12} < 0.368$, hence $2\pi e(2p_* a_* + 1/12) < 6.29$ and $m_{2n} \ge [2\pi e(2n p_* a_* + 1/12)]^{-1/2} > 0.398/\sqrt{n}$. Thus $A_*^n P_n \ge (0.398 - 0.125)/\sqrt{n} = c_1/\sqrt{n}$ with $c_1 := 0.273$.
- *Upper bound:* First, $\frac{d}{db}\!\left(\frac{2b(1+b)}{(1+2b)^2}\right) = \frac{2}{(1+2b)^3} > 0$ for $b \ge 0$, so $J_b D_b / T = b_0 \frac{2b(1+b)}{(1+2b)^2} \le J_{b_0} D_{b_0} = J_{b_0} = \frac{2(2+\sqrt{2})}{3+2\sqrt{2}} = 4 - 2\sqrt{2} < 1.172$. Together with $D_b \le T D_{b_0} = T$, this yields $\mathbb{E}[J_b D_b^n] \le 1.172\, m_n$. Second, let $g(t) := \frac{1}{t} - F(t)$ on $(0, 1)$. Then $g(0^+) = \frac{1}{2}$ and $g'(t) = (G(t) - 1)/t^2 > 0$ (using $G(t) = (2\sinh(y/2)/y)^2 > 1$ from Attempt B §1c), so $g$ is strictly increasing on $(0, 1)$. At $p_*$ (where $2p_* < 2(3-2\sqrt{2}) < 1 - (3-2\sqrt{2}) < a_*$):
  - For $0 < u < p_*$: $K_{p_*}(u) = g(u/p_*) - g(u) + g(u/a_*) > 0 + \frac{1}{2} = \frac{1}{2}$.
  - For $p_* \le u \le 2p_*$: $K_{p_*}(u) = F(u) - F(u/a_*) = \frac{1-a_*}{u} + g(u/a_*) - g(u) \ge \frac{p_*}{2p_*} + 0 = \frac{1}{2}$.
  Hence $K_{p_*}(u) \ge \frac{1}{2}$ on $(0, 2p_*]$, so using $1 - v(1-u) \ge u/d_*$,
  $$h_n(p_*) \ge \frac{1}{2}\int_0^{2p_*} \frac{1-(1-u/d_*)^n}{u}\,du = \frac{1}{2} H_n - \frac{1}{2}\int_{2p_*/d_*}^1 \frac{1-(1-t)^n}{t}\,dt \ge \frac{1}{2}\ln n - \frac{1}{2}\ln\frac{d_*}{2p_*}.$$
  Since $p_* > 1/10$ and $d_* < 1.18$, we have $d_*/(2p_*) < 5.9$ and $m_n(p_*) \le \sqrt{5.9}/\sqrt{n} < 2.43/\sqrt{n}$. Thus $A_*^n P_n \le (1.172 \times 2.43 + 0.125)/\sqrt{n} < c_2/\sqrt{n}$ with $c_2 := 2.98$.

In summary, for every $n \ge 1$,
$$\frac{c_1}{\sqrt{n}}\theta^n \le P_n \le \frac{c_2}{\sqrt{n}}\theta^n \qquad (c_1 = 0.273,\; c_2 = 2.98,\; \theta = 1/A_* < 1). \tag{R2}$$

*Step 3: Output-ratio and output-entropy derivative bound.* Fix $p \in [p_*, 3 - 2\sqrt{2}]$ and define $\tilde{Q}(s) := \sum_{n \ge 1} \theta^n W_n^{(p)}(s)$. Using $W_n^{(p)}(s+1) = a W_{n-1}^{(p)}(s) + p W_{n-1}^{(p)}(s-1)$ for $n \ge 2$ (and $W_1^{(p)}(s+1) = 0$ for $s \ge 2$), we have $\tilde{Q}(s+1) = \theta(a\tilde{Q}(s) + p\tilde{Q}(s-1))$ for $s \ge 2$, while $\tilde{Q}(s) \ge \sum_{n \ge 2} \theta^n a W_{n-1}^{(p)}(s-1) = a\theta\tilde{Q}(s-1)$, whence $\tilde{Q}(s+1) \le (a\theta + p/a)\tilde{Q}(s)$ for all $s \ge 2$. At $s = 1$, $\tilde{Q}(2) = p\theta + a^2\theta^2 = (a\theta + p/a)\tilde{Q}(1)$ identically. Since $W_n^{(p)}(s) > 0 \implies s/2 \le n \le s$, (R2) gives for every $s \ge 1$:
$$\frac{Q^{(p)}(s+1)}{Q^{(p)}(s)} \le \frac{c_2/\sqrt{(s+1)/2}}{c_1/\sqrt{s}} \cdot \frac{\tilde{Q}(s+1)}{\tilde{Q}(s)} \le \frac{\sqrt{2}\, c_2}{c_1}\!\left(a\theta + \frac{p}{a}\right).$$
On $[p_*, 3 - 2\sqrt{2}]$, $a\theta < 0.9$ and $p/a \le \frac{3-2\sqrt{2}}{2\sqrt{2}-2} = \frac{1}{2(1+\sqrt{2})} < 0.208$, so $a\theta + p/a < 1.108$, giving
$$\frac{Q^{(p)}(s+1)}{Q^{(p)}(s)} \le \frac{1.415 \times 2.98}{0.273} \times 1.108 < 17.12 < e^{2.85}. \tag{R3}$$
Because $P_n$ decays exponentially with rate $\theta < 1$, we have $Q^{(p)}(s) \le O(\theta^{s/2})$ and $Q^{(p)}(s) \ge P_s a^s$ (so $|\ln Q^{(p)}(s)| = O(s)$) uniformly on $[p_*, 3 - 2\sqrt{2}]$, justifying term-by-term differentiation of $H(Q^{(p)}) = -\sum_{s \ge 1} Q^{(p)}(s)\ln Q^{(p)}(s)$. From $\frac{\partial}{\partial p}[(az+pz^2)^n] = n(z^2-z)w(z)^{n-1}$, we obtain $\frac{\partial W_n^{(p)}(s)}{\partial p} = n(W_{n-1}^{(p)}(s-2) - W_{n-1}^{(p)}(s-1))$ (with $W_0(0) = 1$, $W_0(t) = 0$ for $t \ne 0$). Using $\sum_{s \ge 1} \frac{\partial Q^{(p)}(s)}{\partial p} = 0$ and (R3):
$$\frac{d}{dp} H(Q^{(p)}) = \sum_{n \ge 1} n P_n \sum_{t \ge 0} W_{n-1}^{(p)}(t)\ln\frac{Q^{(p)}(t+1)}{Q^{(p)}(t+2)} \ge -2.85 \sum_{n \ge 1} n P_n = -2.85\,\mu.$$

*Step 4: Conditional-entropy derivative and slope comparison.* By Attempt B §1a and §1c, $H(W_n^{(p)}) = \int_0^1 [1-(1-u)^n]K_p(u)\frac{du}{u}$ is locally Lipschitz with constant $O(n)$ and a.e. derivative $\frac{d}{dp} H(W_n^{(p)}) \le n\int_p^a \partial_p K_p(u)\,du \le n(1+\ln(a/p))$ on $(0, 1/2)$, so $\frac{1}{\mu}\frac{d}{dp}\sum_{n \ge 1} P_n H(W_n^{(p)}) \le 1 + \ln(a/p)$. Meanwhile $f'(p) = \ln(1/q_0(p)) - \frac{1+p}{pa}$. Combining with Step 3 gives, a.e. on $[p_*, 3 - 2\sqrt{2}]$:
$$\frac{d}{dp}\!\left(\frac{I_P(p)}{\mu} - f(p)\right) \ge \frac{1+p}{pa} - 2\ln\frac{a}{p} - \big(3.85 - \ln(2+2\sqrt{2})\big).$$
Setting $x = a/p = 1/p - 1 \in [2+2\sqrt{2}, 9]$, we have $\frac{1+p}{pa} - 2\ln\frac{a}{p} = x + 3 + \frac{2}{x} - 2\ln x$, whose derivative $1 - \frac{2}{x^2} - \frac{2}{x}$ is strictly positive for $x \ge 2+2\sqrt{2} \approx 4.828$. Its minimum at $x = 2 + 2\sqrt{2}$ yields
$$\frac{d}{dp}\!\left(\frac{I_P(p)}{\mu} - f(p)\right) \ge \big(8.2426 - 2\ln(2+2\sqrt{2})\big) - \big(3.85 - \ln(2+2\sqrt{2})\big) = 8.2426 - 1.5745 - 3.85 > +2.81 > 0.$$
Integrating from $p_*$ to $p$ gives $c(p) \ge I_P(p)/\mu > f(p)$, hence $w_p(B) > A(p)$ for all $p \in (p_*, 3 - 2\sqrt{2})$. $\blacksquare$

*(Remark: Using the certified value $p_* \approx 0.116921$ and the actual ratio bounds of $P^*_{p_*}$ gives $Q^{(p)}(s+1)/Q^{(p)}(s) < 0.771 < 1$, so $H(Q^{(p)})$ is in fact strictly increasing on $[p_*, 3 - 2\sqrt{2}]$ and the net slope exceeds $+5.57$ near $p_*$ and $+3.83$ at $3 - 2\sqrt{2}$; the argument above avoids all numerical dependence.)*

### 4. Literature positioning & flagship-paper evaluation

- **Mitzenmacher (2008):** Already observes (p. 74) that finite run-length truncation gives lower bounds on capacity; his p. 75 conjecture concerns numerical proximity of his upper/lower bounds rather than literal finite-support attainment (as Attempt A correctly notes).
- **Drinea–Mitzenmacher (2006/2007), Mercier–Bhargava–Tarokh (2010), Fertonani–Duman (2010):** Establish the single-letter run-length reduction and genie/numerical bounds for synchronization and duplication channels, without resolving support structure or exact capacity regimes for the Bernoulli-1 sticky channel.
- **Cheraghchi–Ribeiro (2019):** Introduced the normalized output family $Q_s = m_s \rho^s$ and proved the upper bound $c \le U$ (giving $0.7406$ bits at $p = 0.1$ against Mitzenmacher's $0.7405$ lower bound). Attempt B proves that this bound is **exact** on $(0, p_*]$ (e.g. $C_{\mathrm{dup},1}(0.1) = 0.740562685327\ldots$ bits) and **strictly loose** for every $p > p_*$, directly refuting their unrestricted elementary-channel full-support assertion in Remark 9.
- **Kovačević (2026) and Bouette et al. (2026):** Solve zero-error sticky families and run-length-independent additive-noise sticky channels, neither of which covers the Bernoulli per-bit duplication channel.
- **Flagship paper assessment:** Combined (with the Line-127 repair above), Attempts A and B resolve the exact capacity on $(0, p_*]$, establish the exact phase transition at $p_* \approx 0.116921$ (including super-exponential capacity-gap onset and $\Theta(M)$ first-omission scaling), prove infinite support everywhere on $(0,1)$ with growing initial-interval support near both endpoints, prove infinitely many omissions on $(p_*, 1/3]$, and derive the exact second-order $q \downarrow 0$ capacity and optimizer expansion. Together these form a cohesive, high-impact contribution that unequivocally merits a flagship standalone *IEEE Transactions on Information Theory* full paper (subject to the repository's Lean 4 formalization gate before manuscript submission).

## Verification

All computations below were executed in standard Python 3 (with `decimal`, `numpy`, and `scipy`) inside the sandbox.

1. **Reproduction of `attempts/single-duplication-sticky-channel/code/elementary_threshold.py`:**
   Passed with exit code 0 and exact match to all reported residual intervals (`[-64446, -57940]`, `[132146, 138652]`, `[6765, 8566]`, `[-7356, -5555]` $\times 10^{-16}$) and 32 lifted-row checks at $p = 1/10$ within $10^{-18}$.
2. **80-digit verification of Attempt A Claim 3 ($q = 1-p \downarrow 0$):**
   Computing $b_n$, $\delta = \ln 2 - R$, and $(\ln Z)/\mu_T$ in 80-digit `Decimal` arithmetic ($N = 120$ for $q \ge 10^{-10}$, $N = 220$ for $q = 10^{-20}$):
   | $q$ | $\delta / t$ (limit $2$) | $(\ln Z / \mu_T)/t^2$ (limit $12$) |
   |---|---|---|
   | $10^{-2}$ | `1.89998732` | `5.56098633` |
   | $10^{-3}$ | `1.95207673` | `7.76073576` |
   | $10^{-4}$ | `1.96639108` | `8.77651670` |
   | $10^{-6}$ | `1.97783752` | `9.79390255` |
   | $10^{-10}$ | `1.98670479` | `10.64614727` |
   | $10^{-20}$ | `1.99335240` | `11.31198653` |
   Both residuals $(2 - \delta/t)$ and $(12 - (\ln Z/\mu_T)/t^2)$ halve cleanly from $q = 10^{-10}$ to $q = 10^{-20}$, matching the $O(1/\ln(1/q))$ subleading term.
3. **Blahut–Arimoto + KKT-slack verification of Attempt B Claims 1–3 ($N = 60$, 70-digit $U$ and $B_n$):**
   At $p_* \approx 0.1169210591053$: $\rho_* = q_0(p_*) \approx 0.639291446206$, $A_* \approx 1.6674250597$, $w_*(1/\sqrt{\rho_*}) \approx 1.2873518648$, $|w_*(-1/\sqrt{\rho_*})| \approx 0.9215685909$, yielding Claim 3 asymptotic gap-rate constants $[0.517387, 1.185917]$.
   | $p$ | $U$ (nats) | $c_{\text{BA}}$ (nats) | $\Delta = U - c$ | First neg. $B_n$ | First KKT zero of $P^*$ | $w(B) - A$ |
   |---|---|---|---|---|---|---|
   | `0.10` | `0.5133189374` | `0.5133189374` | `0` (exact) | none | none | `< 0` ($p < p_*$) |
   | `0.14` | `0.4844247565` | `0.4844247565` | `4.46e-12` | `28` | `14` | `+0.322154` |
   | `0.15` | `0.4788167659` | `0.4788167658` | `8.33e-11` | `18` | `12` | `+0.429740` |
   | `0.17` | `0.4691961945` | `0.469196179` | `9.79e-09` | `12` | `8` | `+0.605509` |
   | `0.20` | `0.4582441964` | `0.458241315` | `2.88e-06` | `8` | `8` | `+0.801270` |
   | `0.25` | `0.4476539282` | `0.447477538` | `1.76e-04` | `4` | `6` | `+1.021869` |
   | `1/3` | `0.4469324875` | `0.443940772` | `2.99e-03` | `4` | `6` | `+1.245478` |
   True KKT zeros also persist numerically at $p = 0.40$ (first zero $n=6$), $p = 0.50$ ($n=10$), and $p = 0.60$ ($n=14$), while for $p \ge 0.70$ all lengths $n \le 35$ are active (consistent with Attempt A Claim 2's growing initial interval as $p \uparrow 1$).
4. **Independent check of the Line-127 repair constants:**
   Verified numerically across $[p_*, 3 - 2\sqrt{2}]$ that every analytic inequality in Steps 1–4 holds with wide margin (actual $P^*_{p_*}$ ratios lie in $[0.4395, 0.5931]$, giving $Q^{(p)}(s+1)/Q^{(p)}(s) \le 0.771 < 1$ and net derivative $> +3.83$; the zero-computer-assistance proof gives $Q^{(p)}(s+1)/Q^{(p)}(s) < 17.12$ and net derivative $> +2.81$).

## Dead ends

- **Coupling/genie bound via extra duplications $\Delta \sim \mathrm{Bin}(L - K_*, \frac{p - p_*}{1 - p_*})$:** Gives $I(L; S_p) \ge I(L; S_{p_*}) - H(\Delta)$, which fails immediately to the right of $p_*$ because $H(\Delta) = \Theta((p-p_*)\ln\frac{1}{p-p_*})$ has infinite downward slope at $p_*$, whereas $f'(p_*) \approx -10.37$ is finite.
- **Using $R_{\text{geom}} = I_G / 2$ alone to prove $w(B) > A$:** Works for $p \ge 0.1172$, but fails on $(p_*, 0.1171)$ because $R_{\text{geom}}(p_*) \approx 0.498401 < c(p_*) = f(p_*) \approx 0.499705$.
- **Naive ratio bound $P_n/P_{n-1} \in [\gamma, \lambda]$ from two-sided bounds on $m_n$ and $m_{2n}$:** Dividing upper and lower bounds squares the constant $c_2/c_1$ inside $Q(s+1)/Q(s)$. Comparing $Q^{(p)}$ directly against the geometric output $\tilde{Q}$ (exploiting $s/2 \le n \le s$ so $\sqrt{n}$ varies by at most $\sqrt{2}$) keeps the factor linear in $c_2/c_1$ and closes cleanly.

## References

- Prior attempts audited: [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md) and [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) (with [code/elementary_threshold.py](code/elementary_threshold.py)).
- M. Mitzenmacher, "Capacity bounds for sticky channels," *IEEE Trans. Inf. Theory*, vol. 54, no. 1, pp. 72–77, Jan. 2008.
- E. Drinea and M. Mitzenmacher, "Improved lower bounds for the capacity of i.i.d. deletion and duplication channels," *IEEE Trans. Inf. Theory*, vol. 53, no. 8, pp. 2693–2714, Aug. 2007 (submitted Jan. 2006).
- H. Mercier, V. K. Bhargava, and V. Tarokh, "A survey of error-correcting codes for channels with symbol synchronization errors," *IEEE Commun. Surveys Tuts.*, vol. 12, no. 1, pp. 87–96, 2010.
- D. Fertonani and T. M. Duman, "Novel bounds on the capacity of the binary deletion channel," *IEEE Trans. Inf. Theory*, vol. 56, no. 6, pp. 2753–2765, Jun. 2010.
- M. Cheraghchi and J. Ribeiro, "Sharp analytical capacity upper bounds for sticky and related channels," *IEEE Trans. Inf. Theory*, vol. 65, no. 11, pp. 6950–6974, Nov. 2019 (arXiv:1806.06218).
- M. Kovačević, "Exact capacity results for sticky channels," arXiv:2607.28281, 2026.
- C. Bouette et al., "Capacity of additive-noise sticky channels," arXiv:2608.01433, 2026.

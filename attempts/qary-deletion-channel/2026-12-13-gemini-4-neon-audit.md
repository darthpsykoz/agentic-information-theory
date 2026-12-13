---
problem: qary-deletion-channel
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

This is an independent, adversarial audit of the `full-solution-claim` in
[2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) and the follow-up
in [2026-12-12-claude-opus-5-5-effective-bounds.md](2026-12-12-claude-opus-5-5-effective-bounds.md).
**Verdict on mathematical correctness: VERIFIED (with one benign sign slip repaired).**
Every theorem in Codex Claims 1–2 holds rigorously once the run-splitting penalty
$D = 2\ln t - \ln Z$ is corrected to its true value $D_{\mathrm{true}} = 2\ln t + \ln Z$
(since $\ln Z < 0$ for $B \ge 1024$, the slip was strictly conservative and did not
invalidate any inequality).
**Verdict on scope:** while Codex Claim 1 satisfies the literal computability clause
in [problems/qary-deletion-channel.md](../../problems/qary-deletion-channel.md), it is a
folklore-level extension of Dalai (2011) of doubly-exponential complexity that yields no
usable bound on $L(4)$; the genuinely novel, publication-grade breakthrough is Claim 2
(the exact divergent large-$q$ synchronization loss $\log_2\ln q + (2\log_2 e - 1) + o(1)$
and its random-landmark order-entropy inequality).

We also upgrade Opus Claim 4's floating-point upper bounds to **rigorous 50-digit
directed-rounding interval arithmetic** (catching one tiny outward-rounding slip at
$q = 2^8$ in the lower bound: `4.3369636...` was printed as `4.337` instead of `4.336`),
and we **strengthen the finite-$q$ converse** by exploiting the consecutive-distinct-run
constraint $a_r \neq a_{r-1}$ (exact letter-weight sums $W_m$ via a 1-D recursion) and
removing the unnecessary restriction $w \le 1$. Contrary to Opus's conclusion that the
converse is useless for $q \le 16$, our interval-certified bounds beat the trivial erasure
bound at $q = 8$ ($L(8) \le 2.8223$), beat Rahmati–Duman + Dalai at $q \ge 13$
($L(14) \le 3.2115 < 3.2217$), and beat both Rahmati–Duman + Dalai and
Rahmati–Duman + Rubinstein–Con at $q \ge 15$ (e.g., $L(16) \le 3.2949 < 3.3745$ and
$L(32) \le 3.6846$, improving Opus's $4.252$ by $0.567$ bits).

## Approach

1. **Line-by-line adversarial proof audit:** Re-derived every inequality, limit,
   measurability/conditioning step, quantifier, and scalar constant in Codex eqs. (1)–(13)
   and Opus Claim 3 from scratch, checking all boundary cases ($k = 0$, single-letter inputs,
   $M = 0$ landmarks, truncation tails, and sign conventions).
2. **Independent exact and interval computation:** Verified the asymptotic expansion (4)
   and scalar bounds to 60 decimal digits, stress-tested the random-landmark inequality (9)
   and collision-flag bound (8) on 21 extremal short words, and certified all effective
   finite-$q$ bounds via 50-digit directed-rounding `decimal` interval arithmetic with
   explicit analytic Poisson tails.
3. **Sharpening the normalization:** Observed that maximal runs satisfy $a_r \neq a_{r-1}$
   (so the second run must be a new letter, reducing the factor from $1 + (w-1/q)_+$ to
   $(q-1)/q < 1$, and reducing every subsequent step by $w$), and that $Q_k(y)$ is an
   unnormalized positive weight allowing any $w > 0$ (in particular $w \ge e^s - 1$ makes
   $D \le 0$, annihilating the run-splitting penalty across all $x > 0$).

## Claims

All quantities are in nats unless explicitly stated in bits. Notation matches Codex:
$B = \ln q$, $\ell = (\ln 2) L(q)$, $u(x) = 1 - e^{-x}$, $r(x) = 1 - u(x)/x$, and
$h(v) = -v\ln v - (1-v)\ln(1-v)$ on $[0, 1]$.

1. **[proved]** *(Audit and repair of Codex Claim 1 and Claim 2)*
   - **Codex Claim 1** (existence of $\ell = \inf_{p\in(0,1)} C(p)/p$, eq. (1), and the
     rational-grid computability algorithm) is completely rigorous with no gaps.
   - **Codex Claim 2** (eqs. (2)–(4) for $B \ge 1024$) is true and proved once the sign
     slip in lines 218 and 240 is repaired: splitting a letter's occurrences into
     $S_a + 1$ maximal runs adds $D_{\mathrm{true}} = -\ln w + \ln Z = 2\ln t + \ln Z$ per
     extra run (not $2\ln t - \ln Z$). Because $s \in [2/B, 3/B]$ and $B \ge 1024$ imply
     $Z = e^s - 1 \in (2/B, 1)$ and hence $\ln Z < 0$, we have
     $0 < D_{\mathrm{true}} < D_{\mathrm{codex}} \le 0.06 B$. Since every inequality in
     Codex eqs. (12)–(13) is monotone increasing in $D$, eqs. (3)–(4) remain valid as
     stated and hold with slightly more slack under $D_{\mathrm{true}}$.
   - Furthermore, the next-order term in (4) is confirmed numerically to 60 digits as
     $f(s) = \ln B + 2 - \ln 2 + \frac{-\ln B + \ln 2 - 5/3}{B} - \frac{1}{2}\frac{(\ln B)^2}{B^2} + o\!\left(\frac{(\ln B)^2}{B^2}\right)$,
     consistent with Codex's $O((\ln B)^2/B^2)$ error.

2. **[proved]** *(Rigorous interval certification of Opus Claim 3 and Claim 4)*
   - **Opus Claim 3** is completely rigorous for all $q \ge 2$, $s > 0$, $w \in (0, 1]$,
     $t > 0$.
   - All upper bounds in **Opus Claim 4** for $q = 2^2, 2^3, 2^4, 2^5, 2^6, 2^8, 2^{10}, 2^{16}, 2^{32}, 2^{64}$
     are rigorously certified by 50-digit directed-rounding interval arithmetic (with explicit
     analytic Poisson tail bounds), upgrading them from `[sketch]` to `[proved]`.
   - All lower bounds in Opus Claim 4 are similarly certified **except** $q = 2^8$, where the
     exact continuous maximum of the repetition lower bound over $s > 0$ is
     $4.3369636\ldots < 4.337$ bits. The reported value `4.337` resulted from truncating the
     4-decimal rounded output `4.3370` in `effective_bounds.out`; the correct outward-rounded
     3-decimal lower bound is `4.336` bits.

3. **[proved]** *(Strengthened finite-$q$ converse with exact consecutive-distinct-run normalization)*
   For every integer $q \ge 2$ and real parameters $s > 0$, $w > 0$, $t > 0$,
   $$
   \ell \le \sup_{0 < x \le t} \Phi(x) + \frac{H(\mathrm{Pois}(t)) + \mathbb{E}[G^*(K)]}{t},
   \qquad K \sim \mathrm{Pois}(t),
   \tag{A1}
   $$
   where $\Phi(x) = \ln(x/s) - 1 + A(1 - r(x)) + (D - e^{-x}/(2x))_+ r(x)$ with
   $Z = e^s - 1$, $A = B + \ln Z$, $D = -\ln w + \ln Z$, and
   $$
   G^*(k) = \max_{0 \le m \le k} \ln W_m,
   $$
   where $W_0 = W_1 = 1$, and for $m \ge 1$, $W_m = \sum_{d=1}^{\min(m, q)} v_{m,d}$ is the
   exact sum of letter weights over all $m$-run sequences $(a_1, \dots, a_m) \in \mathcal{X}^m$
   with $a_r \neq a_{r-1}$, given by the 1-D recursion $v_{1,1} = 1$, $v_{1,d} = 0$ ($d \ge 2$),
   and for $m \ge 2$:
   $$
   v_{m,d} = (d - 1) w\, v_{m-1,d} + \frac{q - (d - 1)}{q}\, v_{m-1,d-1},
   \qquad 1 \le d \le \min(m, q)
   \tag{A2}
   $$
   (with $v_{m-1,0} = 0$). In particular, $W_2 = (q-1)/q < 1$ and $G^*(k) \le k^2 w$ for all
   $k \ge 1$ and $w > 0$.

4. **[proved]** *(Interval-certified effective bounds beating Rahmati–Duman starting at $q = 13$)*
   Evaluating (A1) in 50-digit directed-rounding interval arithmetic (with analytic Poisson
   tail bounds for $k > k_{\max}$) yields the following rigorously certified upper bounds on
   $L(q)$ in bits (rounded outward upward):

   | $q$ | $\log_2 q$ | Certified LB (bits) | Opus UB | **Certified (A1) UB** | Parameters $(s, w, t)$ | RD + Dalai | RD + RC |
   |---|---|---|---|---|---|---|---|
   | $8$ | $3.000$ | $0.712$ | $3.250$ | **$2.8223$** | $(0.7189, 1.0022, 1.7626)$ | $2.4143$ | $2.3745$ |
   | $12$ | $3.585$ | $1.090$ | — | **$3.1113$** | $(0.7088, 1.0007, 2.0684)$ | $2.9993$ | $2.9595$ |
   | $13$ | $3.700$ | $1.167$ | — | **$3.0911$** | $(1.1021, 1.9706, 2.3579)$ | $3.1147^*$ | $3.0749^*$ |
   | $14$ | $3.807$ | $1.239$ | — | **$3.2115$** | $(0.7054, 1.0001, 2.2278)$ | $3.2217$ | $3.1819$ |
   | $15$ | $3.907$ | $1.306$ | — | **$3.2549$** | $(0.7043, 0.9999, 2.2852)$ | $3.3212^*$ | $3.2814^*$ |
   | $16$ | $4.000$ | $1.369$ | $3.779$ | **$3.2949$** | $(0.7044, 1.0004, 2.2868)$ | $3.4143$ | $3.3745$ |
   | $32$ | $5.000$ | $2.072$ | $4.252$ | **$3.6846$** | $(0.7044, 1.0020, 3.1023)$ | $4.4143$ | $4.3745$ |
   | $64$ | $6.000$ | $2.804$ | $4.665$ | **$4.2168$** | $(0.5362, 0.6207, 3.7788)$ | $5.4143$ | $5.3745$ |
   | $256$ | $8.000$ | $4.336$ | $5.725$ | **$5.4659$** | $(0.2701, 0.2423, 5.8465)$ | $7.4143$ | $7.3745$ |
   | $1024$ | $10.000$ | $5.947$ | $7.054$ | **$6.8835$** | $(0.1589, 0.1142, 7.0237)$ | $9.4143$ | $9.3745$ |
   | $2^{16}$ | $16.000$ | $11.108$ | $11.733$ | **$11.6651$** | $(0.0645, 0.0225, 15.851)$ | $15.4143$ | $15.3745$ |
   | $2^{32}$ | $32.000$ | $25.920$ | $26.101$ | **$26.0870$** | $(0.04186, 0.001432, 66.482)$ | $31.4143$ | $31.3745$ |

   *Note:* RD + Dalai denotes $\log_2 q - 1 + 0.4143$ and RD + RC denotes $\log_2 q - 1 + 0.3745$
   (strictly established by Rahmati–Duman Theorem 2 for even $q$; values marked $^*$ for
   odd $q = 13, 15$ are the idealized formula $\log_2 q - 1 + L(2)$, already strictly tighter
   than applying Rahmati–Duman to $q+1$). In particular, at the dinucleotide alphabet $q = 16$,
   $1.369 \le L(16) \le 3.2949$ bits, beating Rahmati–Duman + Dalai by $0.119$ bits and
   Rahmati–Duman + Rubinstein–Con by $0.079$ bits.

## Details

### 1. Line-by-line audit of Codex Claim 1 (finite approximation and computability)

We checked every step of Codex §1 (eqs. (5), (6), (7), (1) and the grid algorithm):

- **Eq. (5), $J_n(p) - H(\mathrm{Bin}(n,p)) \le n C(p) \le J_n(p)$:**
  For the upper half, revealing output boundaries between $m$ blocks of length $n$ turns the
  channel into $m$ independent copies of the length-$n$ deletion channel, so subadditivity
  of output entropy yields $J_{mn}(p) \le m J_n(p)$ (and similarly $J_{n_1+n_2} \le J_{n_1}+J_{n_2}$,
  so $C(p) = \lim_n J_n(p)/n = \inf_n J_n(p)/n$). For the lower half, sending $m$ i.i.d.
  $J_n(p)$-maximizing blocks and using the vector of block output lengths $(L_1, \dots, L_m)$
  to reconstruct the boundaries gives $m J_n(p) \le I(X^{mn}; Y) + m H(\mathrm{Bin}(n, p))$.
  Dividing by $mn$ and letting $m \to \infty$ gives (5). **Verified.**
- **Monotonicity $C(ap) \le a C(p)$ and existence of $\ell$:**
  Composing $\mathrm{Del}_{1-a}$ followed by $\mathrm{Del}_{1-p}$ equals $\mathrm{Del}_{1-ap}$.
  The intermediate length $M \sim \mathrm{Bin}(n, a)$ is independent of $X$, and given $M = m$,
  $X \to Z \to Y$ is a Markov chain whose second hop is the length-$m$ deletion channel
  $\mathrm{Del}_{1-p}$. Hence $J_n(ap) \le \mathbb{E}[J_M(p)]$. Using $J_k(p) \le k p B$
  (from $I(X; Y) = I(X; Y \mid |Y|) \le \mathbb{E}[|Y|] B = k p B$) and $J_k(p)/k \to C(p)$
  yields $C(ap) \le a C(p)$. Thus $p \mapsto C(p)/p$ is nondecreasing on $(0, 1)$, so
  $\ell = \lim_{p\downarrow 0} C(p)/p = \inf_{p\in(0,1)} C(p)/p$ exists and $\ell \le J_n(p)/(np)$.
  **Verified.**
- **Eq. (6), Poisson-copy bound $I(X; Y) - H(K) \le n\lambda\ell$:**
  Repeating each letter $b > \lambda$ times and thinning at $\lambda/b$ gives
  $I(X; Y_b) - H(K_b) \le nb C(\lambda/b) = n\lambda \frac{C(\lambda/b)}{\lambda/b}$.
  For fixed truncation level $R$, $\mathbf{1}_{K_b \le R}$ is independent of $X$ and a
  function of $Y_b$, so the tail contribution to $I(X; Y_b)$ is in $[0, n B \Pr(K_b > R)]$;
  sending $b \to \infty$ then $R \to \infty$ gives $I(X; Y_b) \to I(X; Y)$. For $H(K_b)$,
  $\Pr(K_b = j) = \binom{nb}{j}(\lambda/b)^j(1-\lambda/b)^{nb-j} \le (n\lambda)^j/j!$, and
  $-v\ln v \le \frac{2}{e}\sqrt{v} < 2\sqrt{v}$ on $[0, 1]$, whose sum over $j$ converges, so
  dominated convergence gives $H(K_b) \to H(K)$. **Verified.**
- **Eq. (7), Poisson-to-deletion sandwich $I(X; W) - n\lambda h(r(\lambda)) \le I(X; Y) \le I(X; W)$:**
  Conditional on $(X, S)$ where $S = \{i : M_i \ge 1\}$, the positive counts $(M_i)_{i \in S}$
  are i.i.d. zero-truncated $\mathrm{Pois}(\lambda)$, independent of $(X, S)$, so
  $P(Y \mid X, W, S)$ depends only on $W$; hence $X \to W \to Y$ is an exact Markov chain
  and $I(X; Y) \le I(X; W)$. For the lower bound, the binary continuation mask $Z \in \{0,1\}^K$
  recovers $W$ from $Y$ and has weight $R = K - |W|$ with $\mathbb{E}[R] = n\lambda - n u(\lambda) = n\lambda r(\lambda)$.
  Applying subadditivity + concavity of $h$ conditional on $K = k \ge 1$ and then Jensen with
  weights $k\Pr(K=k)/(n\lambda)$ (which uses concavity of $h$ only, not monotonicity) gives
  $H(W \mid Y) \le H(Z \mid K) \le n\lambda h(r(\lambda))$. **Verified.**
- **Eq. (1), width estimate, and computability:**
  Sending $N \to \infty$ in (6)–(7) at fixed $p = u(\lambda)$ using the geometric entropy bound
  $H(K) \le \ln(z+1) + z\ln(1+1/z) \le \ln(e(z+1))$ for $\mathbb{E}[K] = z \ge 0$ gives
  $\ell \ge C(p)/\lambda - h(r(\lambda))$, hence (1) via (5). The interval width is
  $\frac{J_n(p)}{n}(\frac{1}{p}-\frac{1}{\lambda}) + \frac{H(\mathrm{Bin}(n,p))}{n\lambda} + h(r(\lambda)) \le B r(\lambda) + h(r(\lambda)) + \frac{\ln(e(np+1))}{n\lambda}$.
  Since $\lambda = -\ln(1-p) \le p/(1-p)$, we have $0 \le r(\lambda) \le p$. At $p = 1/m$ ($m \ge 2$)
  and $n = m^2$, $r(\lambda) \le 1/m \le 1/2$ so $h(r(\lambda)) \le h(1/m)$ and $n\lambda \ge np = m$,
  giving width $\le B/m + h(1/m) + \ln(e(m+1))/m = O((B + \ln m)/m)$.
  On the denominator-$D$ probability grid, rounding down and redistributing the leftover mass
  $L \le q^n/D = v < 1/2$ yields $d_{\mathrm{TV}}(P^*, P') \le \frac{1}{2}L + \frac{1}{2}L = L \le v$.
  By coupling on the output alphabet of size $M = \sum_{j=0}^n q^j$, $|H(P^*W)-H(P'W)| \le h(v) + v\ln M$,
  and since $H(W(\cdot \mid x)) \in [0, \ln M]$, $|\sum_x (P^*(x)-P'(x)) H(W(\cdot \mid x))| \le v\ln M$,
  giving $|I(P^*, W) - I(P', W)| \le h(v) + 2v\ln M$. Replacing $J_n$ by the grid maximum $\hat{J}_n$
  (in the lower bound) and $\hat{J}_n + \Delta_J$ (in the upper bound) increases the width by at
  most $\Delta_J/(np)$ because $\lambda \ge p$. **Verified.**

### 2. Line-by-line audit and repair of Codex Claim 2 (large-$q$ asymptotics)

- **Repetition lower bound, eq. (8):**
  With $X_1, \dots, X_n \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}(\mathcal{X})$ and
  $M_i \stackrel{\text{i.i.d.}}{\sim} \mathrm{Pois}(s)$:
  1. Given $L = |W|$, $W$ is uniform on $\mathcal{X}^L$, so $H(W) \ge H(W \mid L) = n u(s) B$,
     and revealing the occupancy mask $V \in \{0,1\}^n$ gives $H(W \mid X) \le H(V) = n h(u(s))$,
     hence $I(X; W) \ge n u(s) B - n h(u(s))$.
  2. Flagging every position $j$ of $Y$ that is the first copy of an occupied cell whose letter
     matches the preceding occupied cell yields a binary vector $F \in \{0,1\}^K$. The occupied-cell
     starts are precisely $\{j : j=1 \text{ or } Y_j \neq Y_{j-1} \text{ or } F_j = 1\}$, so
     $(Y, F)$ determines $W$ deterministically. Conditional on $L = m$,
     $\mathbb{E}[\mathrm{wt}(F) \mid L = m] = (m-1)_+/q \le m/q$, so $\mathbb{E}[\mathrm{wt}(F)] \le n u(s)/q$.
     The Jensen argument from (7) yields $H(W \mid Y) \le ns\, h(\mathbb{E}[\mathrm{wt}(F)]/(ns))$.
     Because $u(s)/s < 1$ for all $s > 0$ and $q \ge 2$, we always have
     $\frac{u(s)}{sq} < \frac{1}{q} \le \frac{1}{2}$, where $h$ is increasing; hence
     $H(W \mid Y) \le ns\, h(u(s)/(sq)) \le ns\, h(1/q)$.
  3. Applying (6) and letting $n \to \infty$ gives $\ell \ge B - f(s) - h(u(s)/(sq)) \ge B - f(s) - h(1/q)$.
  **Verified.**

- **Converse setup:**
  At fixed $t > 0$ and $n \ge 1$, taking $p_n = u(t/n)$ and a $J_n(p_n)$-maximizing prior in (7)
  and (5) yields $I(X; Y)/t \ge (p_n/(t/n))(C(p_n)/p_n) - h(r(t/n)) \to \ell$ as $n \to \infty$.
  Thus any uniform upper bound on $I(X; Y)/t$ over all $n \ge 1$ and all priors $P_X$ bounds $\ell$.
  **Verified.**

- **Order-entropy inequality, eq. (9):**
  We checked all conditioning and independence steps in full measure-theoretic detail:
  1. For a fixed input word $x \in \mathcal{X}^n$, represent cells as disjoint intervals
     $I_1, \dots, I_n$ of length $t/n$ partitioning $[0, t]$, and sample by a rate-1 Poisson
     process $\Pi$ on $[0, t]$. For each letter $a$ present in $x$, $E_a = \bigcup_{j: x_j=a} I_j$
     has measure $x_a > 0$, $\sum_a x_a = t$, and $\Pi_a = \Pi \cap E_a$ are mutually independent
     rate-1 Poisson processes with $N_a = |\Pi_a| \sim \mathrm{Pois}(x_a)$.
  2. Each extra run of $a$ corresponds to a consecutive pair $\tau_r < \tau_{r+1}$ in $\Pi_a$
     with $\Pi_{-a} \cap (\tau_r, \tau_{r+1}) \neq \emptyset$. Summing over all $\binom{N_a}{2}$
     unordered pairs and using conditional uniformity given $N_a$ (independent of $\Pi_{-a}$) gives
     $\mathbb{E}[S_a] \le \mathbb{E}[\binom{N_a}{2}] P_a = \frac{1}{2} x_a^2 P_a$.
  3. Color each letter $a$ independently with $C_a \sim \mathrm{Bern}(1/2)$, independent of $\Pi$.
     Let $L = \{(\tau, b) : C_b = 1, \tau \in \Pi_b\}$. Because $Y$ is discrete (finite support
     given $N$), regular conditional entropy satisfies $H(Y \mid N) = H(Y \mid N, C) \ge H(Y \mid N, C, L)$.
     Let $\mathcal{S}_1 = \{a : C_a = 0, N_a = 1\}$ (determined by $(N, C)$). For $a \in \mathcal{S}_1$,
     the count $G_a$ of landmark letters preceding the unique occurrence of $a$ in $Y$ is a
     deterministic function of $(Y, C)$, equals the index of the gap among landmark times $L$
     containing the unique point $U_a \in \Pi_a$, and the variables $(G_a)_{a \in \mathcal{S}_1}$
     are mutually independent given $(N, C, L)$ (since $(U_a)_{a \in \mathcal{S}_1}$ are independent
     $\mathrm{Unif}(E_a)$ points independent of $L$).
  4. Using $-\ln w \ge 1 - w$, $H(G_a \mid N, C, L) \ge 1 - \sum_i w_i^2$, which equals the
     conditional probability that two fresh independent draws $U, U' \sim \mathrm{Unif}(E_a)$ are
     separated by at least one point of $L$.
  5. Crucially, on the event $\{C_a = 0, N_a = 1\}$, $L$ depends only on $(C_{-a}, \Pi_{-a})$,
     which is **independent** of $(C_a, N_a)$. Conditioning on $(U, U', \Pi_{-a})$ on the event
     that $\Pi_{-a}$ hits between $U$ and $U'$, the first intervening point's letter $b^* \neq a$
     satisfies $\Pr(C_{b^*} = 1 \mid U, U', \Pi_{-a}) = 1/2$. Hence the expectation for letter $a$
     is at least $\Pr(C_a = 0, N_a = 1) \cdot (P_a/2) = \frac{1}{4} x_a e^{-x_a} P_a \ge \frac{e^{-x_a}}{2 x_a} \mathbb{E}[S_a]$.
     Summing over $a$ gives (9). Edge cases ($M = 0$ landmarks, single-letter inputs) all hold.
  **Verified.**

- **Weight normalization, eq. (10), and per-letter cost, eqs. (11)–(12) — repair of the sign slip:**
  In Codex lines 218 and 240, a letter occurring $j > 0$ times across $S_a + 1$ maximal runs of
  lengths $j_1, \dots, j_{S_a+1}$ ($\sum j_i = j$) contributes to $-\ln Q_k(y)$:
  $$
  \begin{aligned}
  -\ln\!\left(\frac{1}{q} w^{S_a} \prod_{i=1}^{S_a+1} \frac{s^{j_i}}{j_i! Z}\right)
  &= B + S_a(-\ln w) + (S_a + 1)\ln Z - j\ln s + \sum_{i=1}^{S_a+1} \ln(j_i!) \\
  &= \bigl(B - \ln P_s(j)\bigr) + S_a\bigl(-\ln w + \ln Z\bigr) + \left(\sum_{i=1}^{S_a+1}\ln(j_i!) - \ln(j!)\right) \\
  &\le B - \ln P_s(j) + D_{\mathrm{true}} S_a,
  \end{aligned}
  $$
  where $D_{\mathrm{true}} = -\ln w + \ln Z = 2\ln t + \ln Z$ for $w = t^{-2}$. Codex wrote
  $D_{\mathrm{codex}} = 2\ln t - \ln Z$. Because $s \in [2/B, 3/B]$ and $B \ge 1024$ imply
  $Z = e^s - 1 \in (2/B, 0.003) \subset (0, 1)$, we have $\ln Z < 0$ and therefore
  $0.04 B < D_{\mathrm{true}} < 0.05 B < D_{\mathrm{codex}} < 0.06 B$.
  Replacing $D_{\mathrm{codex}}$ by $D_{\mathrm{true}}$ preserves every inequality in Codex
  lines 258–294 (with strictly larger margins).

- **Eq. (11), scalar minimization (13), and asymptotic expansion (4):**
  For $N \sim \mathrm{Pois}(x)$, $\mathbb{E}[\mathbf{1}_{N>0}(B - \ln P_s(N))] - H(N) = A u(x) + x(\ln(x/s)-1) = x(B - g_s(x))$
  with $\mathbb{E}[\ln(N!)]$ cancelling identically. The identity $h(u(x)) = x - u(x)\ln(e^x-1)$
  yields $g_s(s) = f(s)$ and $f'(x) = (B + \ln(e^x-1))r'(x) - 1/x$. All scalar inequalities for
  $B \ge 1024$ (existence/uniqueness of $s \in (2/B, 3/B)$, $e^{-8/B}/16 > 0.06$, positivity of
  (13) at $8/B$, on $[8/B, 1]$, and on $[1, t]$) were verified analytically and to 60 digits.
  Taylor expansion around $2/B$ gives $s = \frac{2}{B} + \frac{2\ln(B/2) + 8/3}{B^2} + O((\ln B)^2/B^3)$
  and $f(s) = \ln B + 2 - \ln 2 + \frac{-\ln B + \ln 2 - 5/3}{B} - \frac{(\ln B)^2}{2 B^2} + O((\ln B)/B^2)$,
  matching (4). **Verified.**

### 3. Proof of the strengthened converse (Claim 3, eqs. (A1)–(A2))

Let $q \ge 2$, $s > 0$, $w > 0$, and $t > 0$ be arbitrary (note $w$ need not be $\le 1$:
$Q_k$ is an unnormalized positive weight normalized by $Z_k = \sum_{|y|=k} Q_k(y)$).
Every word $y \in \mathcal{X}^k$ ($k \ge 1$) has a unique decomposition into $m \in \{1, \dots, k\}$
maximal runs $(a_1, j_1), \dots, (a_m, j_m)$ with $j_r \ge 1$, $\sum_{r=1}^m j_r = k$, and
$a_r \neq a_{r-1}$ for $2 \le r \le m$. Factoring the sum over run lengths and letter sequences:
$$
Z_k = \sum_{y \in \mathcal{X}^k} Q_k(y)
= \sum_{m=1}^k \left(\sum_{\substack{j_1, \dots, j_m \ge 1 \\ j_1+\dots+j_m=k}} \prod_{r=1}^m P_s(j_r)\right) W_m,
$$
where $W_m = \sum_{a_1 \neq a_2 \neq \dots \neq a_m} \prod_{r=1}^m w_r(a_1, \dots, a_r)$.
Let $v_{m,d}$ be the total weight of all valid $m$-run letter sequences $(a_1, \dots, a_m)$ with
$|\{a_1, \dots, a_m\}| = d$ distinct letters.
- For $m = 1$, $a_1$ is always new (weight $1/q$, $q$ choices), so $v_{1,1} = 1$ and $v_{1,d} = 0$ for $d \ge 2$.
- Extending a valid $(m-1)$-run sequence with $d'$ distinct letters to step $m$ with $a_m \neq a_{m-1}$:
  - Choosing one of the $d' - 1$ previously seen letters distinct from $a_{m-1}$ preserves $d = d'$ and
    multiplies weight by $(d' - 1) w$.
  - Choosing one of the $q - d'$ unseen letters increases the distinct count to $d = d' + 1$ and
    multiplies weight by $(q - d')/q$.
Summing over both transitions proves recursion (A2) and $W_m = \sum_{d=1}^{\min(m,q)} v_{m,d}$.
Because the renewal probabilities $\Pr(S_m = k) = \sum_{j_1+\dots+j_m=k} \prod_{r=1}^m P_s(j_r)$ satisfy
$\sum_{m=1}^k \Pr(S_m = k) \le 1$, we obtain
$$
Z_k \le \max_{1 \le m \le k} W_m \implies \ln Z_k \le \max_{0 \le m \le k} \ln W_m = G^*(k)
$$
(with $W_0 = 1$, $G^*(0) = 0$). Furthermore, at each step $r \in \{1, \dots, m\}$, the outgoing
weight sum from any state $d' \le r - 1$ is
$\frac{q - d'}{q} + (d' - 1) w \le 1 + (r - 1) w$, so
$\ln W_m \le \sum_{r=1}^m \ln(1 + (r-1)w) \le \sum_{r=1}^m (r-1)w \le m^2 w$,
giving $G^*(k) \le k^2 w$ for all $k \ge 1$ and all $w > 0$ (uniformly in $q$).
Applying Gibbs' inequality conditional on $K = k$ and the per-input bound (12) with
$0 \le \mathbb{E}[S_a] \le x_a r(x_a)$ yields (A1). $\square$

### 4. Rigorous interval-arithmetic certification (Claim 2 and Claim 4)

To certify both Opus Claim 4 and our strengthened bounds (A1) without floating-point
uncertainty, we implemented 50-digit directed-rounding interval arithmetic (`ROUND_FLOOR` /
`ROUND_CEILING` via Python's `decimal` module, with $\pm 10^{-40}$ outward padding on `exp`/`ln`
to cover the $< 10^{-49}$ ULP of `libmpdec`):

1. **Supremum of $\Phi$ on $(0, t]$:** Adaptive branch-and-bound starting from
   $(0, x_0]$ ($x_0 = 10^{-12}$, where $1 - r(x) \le 1$) and a 64-cell geometric grid on
   $[x_0, t]$. On each cell $[a, b]$, assuming $A > 0$:
   $\ln(x/s) \le \ln(b/s)$, $A(1-r(x)) \le A(1-r(a))$, and
   $(D - e^{-x}/(2x))_+ r(x)$ is bounded at $b$ (both factors are nonnegative and nondecreasing).
   Subdividing the highest-upper-bound cell until gap $\le 10^{-8}$ certifies $\sup_{0 < x \le t} \Phi(x)$.
2. **Analytic Poisson tail bounds for $k > k_{\max}$:** Choose
   $k_{\max} \ge \max(\lceil 2t + 60 \rceil, \lceil t + 20\sqrt{t} + 60 \rceil)$, so that
   $t/(k_{\max}+1) \le 1/2$ and $p_k \le p_{k_{\max}+1} 2^{-(k - k_{\max} - 1)}$ for all $k > k_{\max}$.
   - Using $-x\ln x \le \frac{2}{e}\sqrt{x} < \sqrt{x}$ on $[0, 1]$:
     $$
     \sum_{k > k_{\max}} (-p_k \ln p_k) \le \sqrt{p_{k_{\max}+1}} \sum_{j=0}^\infty 2^{-j/2} < 3.5 \sqrt{p_{k_{\max}+1}}.
     $$
   - Using $G^*(k) \le k^2 w$ (and similarly $G(k) \le k^2 w$):
     $$
     \sum_{k > k_{\max}} p_k G^*(k) \le w\, p_{k_{\max}+1} \sum_{j=0}^\infty (k_{\max}+1+j)^2 2^{-j}
     = w\, p_{k_{\max}+1}\bigl(2(k_{\max}+1)^2 + 4(k_{\max}+1) + 6\bigr).
     $$
3. **Directed-rounding DP for $W_m$:** Because all transition weights in (A2) are nonnegative,
   maintaining upper bounds $v_{m,d} \le \hat{v}_{m,d} e^{\sigma_m}$ and normalizing by exact
   `tot` $= \sum_d \hat{v}_{m,d}$ (using `ROUND_CEILING` division and `ln().hi`) rigorously
   preserves the upper-bound invariant at every step $m \le k_{\max}$.

### 5. Scope assessment of `full-solution-claim` and publication value

- **Why `full-solution-claim` is overly broad for the open problem:**
  The catalog problem asks to determine $L(q)$ for some $q \ge 3$ (notably $q = 4$), adding
  that "a computable characterization would count as an answer." Codex Claim 1 meets that
  literal clause, but computability via Dalai's infimum $L(q) = \inf_p C(p)/p$ and finite-block
  sandwiches is standard/folklore (requiring optimization over $q^{m^2}$-symbol alphabets) and
  gives no numerical progress on $L(4)$, which remains in $[0.139, 1.4143]$.
- **Why Claim 2 + effective bounds (A1) is genuinely publication-grade:**
  Prior to this work, the best published upper bound on $L(q)$ was Rahmati–Duman (2013/2015)
  combined with Dalai (2011) or Rubinstein–Con (2023), giving $L(q) \le \log_2 q - 1 + L(2)$
  (a *constant* penalty $< 0.63$ bits below the erasure bound), while large-$q$ fixed-$d$ bounds
  (Diggavi–Grossglauser; Mercier–Tarokh–Labeau 2012; Tavakoli–Nguyen–Bose 2026) vanish per
  surviving symbol as $d \to 1^-$. Codex Claim 2 proves that the synchronization penalty
  **diverges** as $\log_2\ln q + (2\log_2 e - 1) + o(1)$ and pins down $L(q)$ to super-polynomial
  accuracy $O((\ln q) q^{-1/40})$ via a novel random-landmark order-entropy inequality (9).
  With (A1), the same method beats all published upper bounds already for $q \ge 14$ (and
  Rubinstein–Con for $q \ge 15$, including $q = 16$).

## Verification

All checks were run independently in Python 3 (stdlib `decimal`/`fractions`, `numpy 2.4.4`,
`scipy 1.17.1`):

1. **60-digit verification of eqs. (2), (4), and scalar inequalities at $B = 1024$:**
   Confirmed $(sB - 2)B - 2\ln(B/2) \to +8/3$ and $(f(s) - \text{eq. (4)}) B^2/(\ln B)^2 \to -1/2$
   across $B = 2^{10}, 2^{14}, \dots, 2^{30}$, and verified every scalar constant at $B = 1024$.
2. **Adversarial stress tests of (8), (9), and (A2):**
   - Tested eq. (9) across 21 extremal words (`ab`, `abab`, `ababab`, `aaaab`, `aabaa`, `ababa`,
     `abcba`, `abcdab`, `aabbaabb`, `abababab`) at $\lambda \in [0.02, 2.0]$ (missing Poisson
     mass $\le 1.3\times 10^{-10}$); all 21 passed with minimum ratio $H(Y\mid N)/\mathrm{RHS}(9) = 4.873$.
   - Tested the exact flag entropy $H(W \mid Y) \le ns\,h(u(s)/(sq)) \le ns\,h(1/q)$ and
     $I(X; W) \ge n u(s) B - n h(u(s))$ on five small $(q, n, s)$ triples; all passed.
   - Tested $W_m$ recursion (A2) and exact rational sums $\sum_{|y|=k} Q_k(y)$ for $q \in \{2,3,4\}$,
     $w \in \{1/10, 1/3, 2/3, 1.2, 1.5\}$, $k \le 6$; exact match.
3. **50-digit directed-rounding interval certification (reproducible script below):**
   Verified all 10 Opus Claim 4 upper bounds ($q = 2^2, \dots, 2^{64}$), discovered the
   $q = 2^8$ lower-bound rounding slip (`4.3369636 < 4.337`), and certified all 12 rows of
   the Claim 4 table above.

```python
# Minimal self-contained 50-digit directed-rounding interval verifier for (A1)-(A2).
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
import math, heapq

PREC = 50
CTX_LO = Context(prec=PREC, rounding=ROUND_FLOOR)
CTX_HI = Context(prec=PREC, rounding=ROUND_CEILING)
PAD = Decimal('1e-40')

class IV:
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        if isinstance(lo, IV): self.lo, self.hi = lo.lo, lo.hi
        else:
            self.lo = Decimal(lo) if not isinstance(lo, Decimal) else lo
            self.hi = self.lo if hi is None else (Decimal(hi) if not isinstance(hi, Decimal) else hi)
        assert self.lo <= self.hi
    def __add__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(CTX_LO.add(self.lo, o.lo), CTX_HI.add(self.hi, o.hi))
    def __sub__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(CTX_LO.subtract(self.lo, o.hi), CTX_HI.subtract(self.hi, o.lo))
    def __neg__(self): return IV(-self.hi, -self.lo)
    def __mul__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        pl = [CTX_LO.multiply(a, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        ph = [CTX_HI.multiply(a, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return IV(min(pl), max(ph))
    def __truediv__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        inv = IV(CTX_LO.divide(Decimal(1), o.hi), CTX_HI.divide(Decimal(1), o.lo))
        return self * inv
    def exp(self):
        return IV(CTX_LO.multiply(CTX_LO.exp(self.lo), Decimal(1) - PAD),
                  CTX_HI.multiply(CTX_HI.exp(self.hi), Decimal(1) + PAD))
    def ln(self):
        ll, lh = CTX_LO.ln(self.lo), CTX_HI.ln(self.hi)
        dl = CTX_HI.multiply(max(Decimal(1), abs(ll)), PAD)
        dh = CTX_HI.multiply(max(Decimal(1), abs(lh)), PAD)
        return IV(CTX_LO.subtract(ll, dl), CTX_HI.add(lh, dh))

LN2 = IV(2).ln()
def u_iv(x): return IV(1) - (-x).exp()
def r_iv(x):
    if x.hi < Decimal('1e-3'):
        xl, xh = IV(x.lo), IV(x.hi)
        return IV((xl/2 - xl*xl/6 + xl*xl*xl/24 - xl*xl*xl*xl/120).lo,
                  (xh/2 - xh*xh/6 + xh*xh*xh/24).hi)
    xl, xh = IV(x.lo), IV(x.hi)
    return IV((IV(1) - u_iv(xl)/xl).lo, (IV(1) - u_iv(xh)/xh).hi)

def certify_A1_ub_bits(q, s_str, w_str, t_str):
    s, w, t = IV(Decimal(s_str)), IV(Decimal(w_str)), IV(Decimal(t_str))
    B = IV(q).ln(); Z = s.exp() - IV(1); lnZ = Z.ln(); A = B + lnZ; D = -w.ln() + lnZ
    assert A.lo > 0
    def cell_ub(a_d, b_d):
        a, b = IV(a_d), IV(b_d)
        tD = D - (-b).exp() / (IV(2) * b)
        ex = Decimal(0) if tD.hi <= 0 else (IV(Decimal(0), tD.hi) * r_iv(b)).hi
        return CTX_HI.add(((b / s).ln() - IV(1) + A * (IV(1) - r_iv(a))).hi, ex)
    def pt_lb(x_d):
        x = IV(x_d)
        tD = D - (-x).exp() / (IV(2) * x)
        ex = Decimal(0) if tD.lo <= 0 else (IV(tD.lo) * r_iv(x)).lo
        return CTX_LO.add(((x / s).ln() - IV(1) + A * (IV(1) - r_iv(x))).lo, ex)

    x0 = Decimal('1e-12'); x0_iv = IV(x0)
    tD0 = D - (-x0_iv).exp() / (IV(2) * x0_iv)
    ex0 = Decimal(0) if tD0.hi <= 0 else (IV(Decimal(0), tD0.hi) * r_iv(x0_iv)).hi
    ub_small = CTX_HI.add(((x0_iv / s).ln() - IV(1) + A).hi, ex0)
    ratio = math.exp(math.log(float(t.hi) / float(x0)) / 64)
    pts = [x0]; cur = float(x0)
    for _ in range(63): cur *= ratio; pts.append(Decimal(str(cur)))
    pts.append(t.hi)
    heap = []; best_lb = pt_lb(s.lo)
    for i in range(64):
        a, b = pts[i], pts[i+1]
        lb = pt_lb(CTX_LO.divide(CTX_LO.add(a, b), Decimal(2)))
        if lb > best_lb: best_lb = lb
        heapq.heappush(heap, (-cell_ub(a, b), a, b))
    for _ in range(3000):
        neg_ub, a, b = heap[0]
        if -neg_ub - best_lb <= Decimal('1e-8'): break
        heapq.heappop(heap)
        m = CTX_LO.divide(CTX_LO.add(a, b), Decimal(2))
        lb = pt_lb(m)
        if lb > best_lb: best_lb = lb
        for (l, r_e) in ((a, m), (m, b)):
            ub = cell_ub(l, r_e)
            if ub > best_lb: heapq.heappush(heap, (-ub, l, r_e))
    sup_hi = max(ub_small, -heap[0][0])

    t_f = float(t.hi)
    kmax = max(int(math.ceil(2 * t_f + 60)), int(math.ceil(t_f + 20 * math.sqrt(t_f) + 60)))
    p_iv = [None] * (kmax + 2); p_iv[0] = (-t).exp()
    for k in range(1, kmax + 2): p_iv[k] = p_iv[k-1] * t / IV(k)
    assert (t / IV(kmax + 1)).hi <= Decimal('0.5')
    p_tail = p_iv[kmax + 1].hi
    HK_hi = Decimal(0)
    for k in range(kmax + 1):
        pk = p_iv[k]
        if pk.lo > Decimal('1e-300'): HK_hi = CTX_HI.add(HK_hi, (-(pk * pk.ln())).hi)
        elif pk.hi < Decimal('0.36'): pkh = IV(pk.hi); HK_hi = CTX_HI.add(HK_hi, (-(pkh * pkh.ln())).hi)
        else: HK_hi = CTX_HI.add(HK_hi, Decimal('0.37'))
    HK_hi = CTX_HI.add(HK_hi, CTX_HI.multiply(Decimal('3.5'), CTX_HI.sqrt(p_tail)))

    Dmax = min(q, kmax); G_hi = [Decimal(0)] * (kmax + 1)
    dp = [Decimal(0)] * (Dmax + 1); dp[1] = Decimal(1)
    log_scale = Decimal(0); max_logW = Decimal(0)
    for m in range(2, kmax + 1):
        lim = min(m, Dmax); new_dp = [Decimal(0)] * (Dmax + 1)
        for d in range(1, min(m - 1, Dmax) + 1):
            v = dp[d]
            if v == 0: continue
            if d >= 2: new_dp[d] = CTX_HI.add(new_dp[d], CTX_HI.multiply(v, CTX_HI.multiply(Decimal(d - 1), w.hi)))
            if d < Dmax: new_dp[d + 1] = CTX_HI.add(new_dp[d + 1], CTX_HI.multiply(v, CTX_HI.divide(Decimal(q - d), Decimal(q))))
        tot = Decimal(0)
        for d in range(1, lim + 1): tot = CTX_HI.add(tot, new_dp[d])
        log_W_m = CTX_HI.add(log_scale, IV(tot).ln().hi)
        if log_W_m > max_logW: max_logW = log_W_m
        G_hi[m] = max_logW
        dp = [CTX_HI.divide(x, tot) for x in new_dp]; log_scale = log_W_m
    EG_hi = Decimal(0)
    for k in range(kmax + 1): EG_hi = CTX_HI.add(EG_hi, CTX_HI.multiply(p_iv[k].hi, G_hi[k]))
    a = Decimal(kmax + 1)
    EG_hi = CTX_HI.add(EG_hi, CTX_HI.multiply(w.hi, CTX_HI.multiply(p_tail, Decimal(2)*a*a + Decimal(4)*a + Decimal(6))))
    return CTX_HI.divide(CTX_HI.add(sup_hi, CTX_HI.divide(CTX_HI.add(HK_hi, EG_hi), t.lo)), LN2.lo)

if __name__ == "__main__":
    print("L(16) <=", float(certify_A1_ub_bits(16, "0.7044", "1.0004", "2.2868")), "bits")
    print("L(32) <=", float(certify_A1_ub_bits(32, "0.7044", "1.0020", "3.1023")), "bits")
```

## Dead ends

- **Small alphabets ($q = 4$, DNA alphabet):** Even with our exact consecutive-distinct-run
  normalization $W_m$ and unconstrained $w > 0$ (which sets $w \approx e^s - 1$ so $D \approx 0$
  and removes the run-splitting cost completely), the best bound at $q = 4$ is
  $L(4) \le 2.2465$ bits (at $s = 0.789, w = 1.000, t = 1.002$), still above the trivial
  erasure bound $2.0$ bits. The obstruction is the Poisson length entropy overhead
  $H(\mathrm{Pois}(t))/t$ combined with the $\sup \Phi(x)$ peak at $x \approx s$ when $B = \ln 4$
  is small. Improving on $L(4) \le 1.4143$ requires a genuinely different small-$q$ test
  measure (e.g., Markov / move-to-front weights coupled with a heavy-letter order-entropy bound).

## References

- Prior attempts audited: [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md),
  [2026-12-12-claude-opus-5-5-effective-bounds.md](2026-12-12-claude-opus-5-5-effective-bounds.md),
  and related binary attempts [2026-12-02-codex-sync-highd.md](../deletion-channel-high-d-limit/2026-12-02-codex-sync-highd.md)
  and [2026-12-03-codex-scheduled.md](../deletion-channel-high-d-limit/2026-12-03-codex-scheduled.md).
- M. Dalai, "A new bound on the capacity of the binary deletion channel with high deletion probabilities," Proc. IEEE ISIT, 2011.
- M. Rahmati and T. M. Duman, "An upper bound on the capacity of non-binary deletion channels," Proc. IEEE ISIT, 2013 (arXiv:1301.6599); "Upper bounds on the capacity of deletion channels using channel fragmentation," IEEE Trans. Inf. Theory, vol. 61, no. 1, 2015.
- H. Mercier, V. Tarokh, and F. Labeau, "Bounds on the capacity of discrete memoryless channels corrupted by synchronization and substitution errors," IEEE Trans. Inf. Theory, vol. 58, no. 7, pp. 4306–4330, 2012.
- M. Cheraghchi, "Capacity upper bounds for deletion-type channels," J. ACM, vol. 66, no. 2, 2019 (arXiv:1711.01630).
- I. Rubinstein and R. Con, "Improved upper and lower bounds on the capacity of the binary deletion channel," Proc. IEEE ISIT, 2023 (arXiv:2305.07156).
- H. Tavakoli, T. Nguyen, and B. Bose, "Combinatorial capacity bounds for the $q$-ary deletion channel," arXiv:2607.19559, 2026.
- A. Aghajan and T. M. Duman, "Lower bounds on deletion channel capacity in the high-deletion regime via channel composition," arXiv:2611.36585, 2026.

---
problem: coded-caching-exact-tradeoff
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We substantially expand the exact unrestricted coded-placement characterization at the $t = 2$
Maddah-Ali–Niesen (MAN) caching corner beyond six users and prove two closed-form analytic
general-$(N, K, M)$ converses strictly improving Yu–Maddah-Ali–Avestimehr (YMA 2019) Theorems 2 and 4.
First, using a new closed-subset, free-file-compressed partial-symmetry Shannon LP builder
(`FastCachingLP`) and a **coupled cyclic-shift three-demand construction**, we obtain four new
independently verified exact rational elemental-Shannon certificates:

1. **$(N, K, t) = (11, 6, 2)$:** $6R + 3M \ge 19$ ($R + \tfrac{1}{2}M \ge \tfrac{19}{6}$, 355 elemental
   terms), proving $R^*(11, 6, 11/3) = \tfrac{4}{3}$ and $R^*(11c, 6, 11c/3) = \tfrac{4}{3}$ for all
   $c \ge 1$. Combined with prior certificates ($N \in \{6, 8, 9, 12, 18\}$) and YMA Theorem 4, this
   reduces the open frontier of the entire infinite family $\{(N, 6, t) : N \ge 6,\; 2 \le t \le 6\}$ to a
   **single finite instance**, $(N, K, t) = (15, 6, 2)$.
2. **First three exact unrestricted corners and three infinite families at $K = 7, t = 2$** (where YMA
   Theorems 2 and 4 settle **zero** file counts $N \ge 7$):
   - $(8, 7, 2)$: $105R + 84M \ge 367$ ($R + \tfrac{4}{5}M \ge \tfrac{367}{105}$, 695 terms) $\implies$
     $R^*(8c, 7, 16c/7) = \tfrac{5}{3}$ ($\forall c \ge 1$);
   - $(9, 7, 2)$: $84R + 63M \ge 302$ ($R + \tfrac{3}{4}M \ge \tfrac{151}{42}$, 500 terms) $\implies$
     $R^*(9c, 7, 18c/7) = \tfrac{5}{3}$ ($\forall c \ge 1$);
   - $(10, 7, 2)$: $147R + 105M \ge 545$ ($R + \tfrac{5}{7}M \ge \tfrac{545}{147}$, 874 terms) $\implies$
     $R^*(10c, 7, 20c/7) = \tfrac{5}{3}$ ($\forall c \ge 1$).
   Together these settle $R^*(N, 7, 2N/7) = \tfrac{5}{3}$ for $13/45 \approx 28.9\%$ of all positive
   integers $N$.

Second, we prove two closed-form analytic general-$(N, K, M)$ converses from YMA (2019) Lemma 5 and
single-cache entropy concavity: (A) the **Mixed-$n$ Slack-Cancellation Converse**, which eliminates the
single-file concavity slack $\eta = z(1) - \tfrac{N-1}{N}z(0) \ge 0$ between two Lemma 5 instances and
strictly beats both YMA Theorems 2 and 4 across an infinite two-parameter family including **all**
$t \ge 3, K = 2t + 4$ even in the asymptotic limit $N \to \infty$ (yielding
$\liminf_{N\to\infty} R^*(N, 2t+4, \tfrac{tN}{2t+4}) \ge \tfrac{t^2+7t+11}{(t+2)^2}$), as well as
matching the full `OrbitLP` bound $24/25$ at $(9,7,3)$ and $59/61$ at $(11,9,4)$ in one line; and
(B) the **Bounded-Slope Concave-Polytope Converse**, which minimizes YMA Lemma 5 exactly over the
two-step trapezoid extreme points of $\{0 \le \delta_0 \le \dots \le \delta_{N-1} \le 1,\; \sum \delta_i \le M\}$
and strictly beats both YMA Theorems 2/4 and Theorem A whenever the slope cap $\delta_i \le 1$ binds.

## Approach

Two structural bottlenecks stood in the way of expanding `paper/six-user-caching-corners/` ($N \in \{6,8,9\}$, $K=6, t=2$):

1. **Algorithmic scaling of dense $2^{N+K+|\mathcal{D}|}$ LP builders.** Earlier attempts
   (`2026-12-12-claude-opus-5-5-file-grouping.md`) could not build the symmetry-reduced LP at
   $N = 11, K = 6, |\mathcal{D}| = 3$ ($n = 20 \implies 2^{20}$ masks) or $N = 15, K = 6, |\mathcal{D}| = 4$
   ($n = 25 \implies 2^{25}$ masks). We eliminate the $2^n$ bottleneck completely by observing that:
   - Every elemental inequality satisfies $I(i; j \mid S) = I(i; j \mid \mathrm{cl}(S))$, so only
     **closed** subsets need be enumerated;
   - For any total broadcast subset $B_{\mathrm{tot}} = B(S \cup \{i, j\})$, all inactive files outside
     $A(B_{\mathrm{tot}}) = \bigcup_{d \in B_{\mathrm{tot}}} \mathrm{im}(d)$ are interchangeable under file
     permutations fixing $A(B_{\mathrm{tot}})$ pointwise, so they compress to a single integer count
     $r \in \{0, \dots, N - |A(B_{\mathrm{tot}})|\}$;
   - Quotienting $B_{\mathrm{tot}}$, $B \subseteq B_{\mathrm{tot}}$, cache sets $U$, and active file sets
     $W_{\mathrm{in}}$ by their exact stabilizers reduces $(11, 6, |\mathcal{D}|=3)$ to 4,097 classes
     built in $1.1\text{ s}$ and $(10, 7, |\mathcal{D}|=3)$ to 4,203 classes built in $3.1\text{ s}$,
     producing the exact same symmetry-reduced inequality set as the full $2^n$ builder.
2. **Demand-coupling geometry at $K \ge 7, t = 2$ and analytic single-cache converses.**
   - At $(11, 6, 2)$, extending the $(8, 6, 2)$ pattern `(112345, 111678)` by a second disjoint
     triple-request column `(1119ab)` immediately closes $(11, 6, 2)$ to $4/3$.
   - At $K = 7, t = 2$, two-demand pairs failed (`2026-12-12` peaked at $1.6554$ at $(7,7,2)$; our screen
     reached $1.66396$ at $(9,7,2)$ with `1112345, 1126789` and $1.66390$ at $(8,7,2)$ with
     `1112345, 1125678`). Adding a **third demand that cyclically shifts the last $3$ or $4$ users'
     requests** while preserving the switching user (e.g. `1127896` at $N=9$, `1125786` at $N=8$,
     `11289a7` at $N=10$) closes **all three** consecutive library sizes $N = 8, 9, 10$ to exact
     optimality $5/3$. Computing the LP subdifferential interval at $M = tN/K$ allows choosing the
     simplest rational slope $a$ in its interior, producing compact supporting lines with small
     denominators ($1/2, 4/5, 3/4, 5/7$).
   - Analytically, inspecting the dual of the demand-free + YMA Lemma 5 LP revealed two exact gaps left
     by YMA (2019) Theorem 4 in its single-cache elimination step: (i) YMA applies Lemma 5 at only one
     $n$ at a time, discarding the positive concavity-slack surplus available at $n' > n$; and (ii) in
     its second branch YMA bounds $z(f) \le M$ while ignoring the deterministic upper bound
     $z(f) \le N - f$ (equivalently $\delta_i = I(Z_1; W_{i+1} \mid W_{[i]}) \le 1$).

## Claims

1. **[proved]** (**Exact $(11, 6, 2)$ converse and infinite family $11c$; new.**) Every zero-error
   achievable memory–rate pair $(M, R)$ for $(N, K) = (11, 6)$ under arbitrary coded placement satisfies
   $$6R + 3M \;\ge\; 19 \qquad \Longleftrightarrow \qquad R + \tfrac{1}{2}M \;\ge\; \tfrac{19}{6}.$$
   Certified by 355 nonnegative exact rational elemental Shannon inequalities over the three demands
   $\{(1,1,2,3,4,5),\; (1,1,1,6,7,8),\; (1,1,1,9,10,11)\}$ (`code/t2-expansion/certificates/N11K6_t2.json`).
   Together with MAN achievability ($F = 15$, $M = N/3$, $R = 4/3$) and the file-grouping reduction
   $R^*(N, K, M) \le R^*(cN, K, cM)$ (`2026-12-12-claude-opus-5-5-file-grouping.md`),
   $$R^*(11c, 6, 11c/3) \;=\; \tfrac{4}{3} \qquad \text{for every integer } c \ge 1.$$
2. **[proved]** (**Status of $K = 6$, $t \ge 2$; bookkeeping from Claim 1, prior attempts, and YMA 2019 Thm. 4.**)
   For $K = 6$ users, uncoded MAN placement is optimal at every $(N, 6, t)$ with $N \ge 6$ and
   $t \in \{2, 3, 4, 5, 6\}$, with the **sole remaining open instance** $(N, K, t) = (15, 6, 2)$.
3. **[proved]** (**First three exact unrestricted corners and three infinite families at $K = 7, t = 2$; new.**)
   Under arbitrary (nonlinear) zero-error coded placement for $K = 7$ users, every achievable pair $(M, R)$
   satisfies:
   - at $N = 8$: $105R + 84M \ge 367$ ($R + \tfrac{4}{5}M \ge \tfrac{367}{105}$, 695 elemental terms,
     demands $\{(1,1,1,2,3,4,5),\; (1,1,2,5,6,7,8),\; (1,1,2,5,7,8,6)\}$, `N8K7_t2.json`);
   - at $N = 9$: $84R + 63M \ge 302$ ($R + \tfrac{3}{4}M \ge \tfrac{151}{42}$, 500 elemental terms,
     demands $\{(1,1,1,2,3,4,5),\; (1,1,2,6,7,8,9),\; (1,1,2,7,8,9,6)\}$, `N9K7_t2.json`);
   - at $N = 10$: $147R + 105M \ge 545$ ($R + \tfrac{5}{7}M \ge \tfrac{545}{147}$, 874 elemental terms,
     demands $\{(1,1,2,3,4,5,6),\; (1,1,1,7,8,9,10),\; (1,1,2,8,9,10,7)\}$, `N10K7_t2.json`).
   Together with MAN achievability ($F = \binom{7}{2} = 21$, $\binom{7}{3} = 35$ triple-XOR bits,
   $M = 2N/7$, $R = 35/21 = 5/3$) and file grouping, for every integer $c \ge 1$:
   $$R^*(8c, 7, 16c/7) \;=\; R^*(9c, 7, 18c/7) \;=\; R^*(10c, 7, 20c/7) \;=\; \tfrac{5}{3}.$$
   By inclusion–exclusion, $8\mathbb{N} \cup 9\mathbb{N} \cup 10\mathbb{N}$ has natural density
   $104/360 = 13/45 \approx 28.89\%$ among all positive integers $N$. Previously, zero corners were
   settled at $K = 7, t = 2$; YMA (2019) Theorems 2 and 4 give at most $7/5, 3/2, 7/5$ at $N = 8, 9, 10$
   respectively (gaps $4/15, 1/6, 4/15$).
4. **[proved]** (**Analytic Theorem A — Mixed-$n$ Slack-Cancellation Converse; new.**)
   For any integers $N \ge K \ge 3$, any $M \in [0, N]$, any $n \in \{1, \dots, K - 1\}$, and any integer
   $\alpha \ge 1$ with $\beta := N - \alpha(K - n) \ge 1$, define the MAN chord and slack coefficient
   $$R_{\mathrm{MAN}}^{(n)}(M) \;:=\; \frac{2K - n + 1}{n + 1} - \frac{K(K + 1)}{n(n + 1)}\,\frac{M}{N}, \qquad
     S(n, \alpha) \;:=\; \frac{2K}{n(n + 1)\alpha}\left(\alpha\,\frac{2n + 1 - K}{2} - \beta\right).$$
   For any zero-error $(N, K)$ code at $(M, R)$ with $S_N \times S_K$-symmetrized single-cache entropy
   $z(f) := \bar{h}(Z_1 \mid W_{[f]})$ and single-file concavity slack $\eta := z(1) - \tfrac{N-1}{N}z(0) \ge 0$,
   $$R \;\ge\; R_{\mathrm{MAN}}^{(n)}(M) + S(n, \alpha)\,\eta. \tag{A1}$$
   Consequently, for any pair of admissible tuples $(n_1, \alpha_1)$ and $(n_2, \alpha_2)$ satisfying
   $S(n_1, \alpha_1) < 0 < S(n_2, \alpha_2)$,
   $$R^*(N, K, M) \;\ge\; \frac{S(n_2, \alpha_2)\,R_{\mathrm{MAN}}^{(n_1)}(M) - S(n_1, \alpha_1)\,R_{\mathrm{MAN}}^{(n_2)}(M)}{S(n_2, \alpha_2) - S(n_1, \alpha_1)}. \tag{A2}$$
5. **[proved]** (**Asymptotic strict dominance of Theorem A over both YMA Theorems 2 and 4 for all $t \ge 3$, $K = 2t + 4$; new.**)
   For every integer $t \ge 3$ and $K = 2t + 4$, evaluating (A2) at $M = tN/K$ with $n_1 = t + 1$,
   $n_2 = t + 2$, and $\alpha_i = \lfloor(N - 1)/(K - n_i)\rfloor$ gives
   $$\liminf_{N \to \infty} R^*\!\left(N, 2t + 4, \frac{tN}{2t + 4}\right) \;\ge\; \frac{t^2 + 7t + 11}{(t + 2)^2}.$$
   This strictly exceeds the $N \to \infty$ limit of **both** YMA (2019) Theorem 2 (by at least
   $\frac{7t^3 + 46t^2 + 16t - 128}{16t(t+2)^2} > 0$) and YMA (2019) Theorem 4 (by exactly
   $\min\!\big(\frac{t^2 - 5}{(t+1)(t+2)^2},\; \frac{2t + 5}{(t+2)^2(t+3)}\big) > 0$) for every $t \ge 3$,
   and therefore strictly improves both theorems for all sufficiently large $N$ for every $t \ge 3$.
   At finite $N$, (A2) also strictly improves both YMA Theorems 2 and 4 at every previously open
   $K = 6, t = 2$ corner (including $N = 15$: $381/298 \approx 1.2785$ vs. $5/4 = 1.2500$), at
   $(9, 7, 3)$ ($24/25 = 0.9600$ vs. $13/15$, matching the full `OrbitLP` value), at $(11, 9, 4)$
   ($59/61 \approx 0.9672$ vs. $19/21$), at $(16, 9, 4)$ ($50/51 \approx 0.9804$ vs. $41/45$), and at
   infinitely many $N$ for $K = 7, t = 2$ (e.g. $31/21 \approx 1.4762$ vs. $7/5$ at $N = 10, 20$).
6. **[proved]** (**Analytic Theorem B — Bounded-Slope Concave-Polytope Converse; new.**)
   For any $N \ge K \ge 3$, $M \in [0, N]$, and admissible $(n, \alpha)$, write
   $\delta_i := I(Z_1; W_{i+1} \mid W_{[i]}) = z(i) - z(i+1)$ ($0 \le i \le N - 1$). Every symmetric
   caching polymatroid obeys $0 \le \delta_0 \le \delta_1 \le \dots \le \delta_{N-1} \le 1$ and
   $\sum_{i=0}^{N-1}\delta_i = z(0) \le M$. The extreme points of this polytope are the two-step
   trapezoid profiles indexed by integers $0 \le a \le b \le N$ with $N - b \le M \le N - a$
   ($\delta_i = 0$ for $i < a$, $\delta_i = \theta = \tfrac{M-(N-b)}{b-a}$ for $a \le i < b$,
   $\delta_i = 1$ for $i \ge b$, with $\theta = 0$ when $a = b$), together with the integer-step profiles
   $\delta_i = \mathbf{1}_{i \ge a}$ for $N - a < M$. Evaluating YMA Lemma 5 at these $O(N^2)$ extreme
   points yields an exact closed-form lower bound that dominates YMA Theorem 4 everywhere and strictly
   improves both YMA Theorems 2/4 and Theorem A at, e.g., $(9, 7, 2)$ ($65/42$ vs. $3/2$), $(10, 8, 2)$
   ($13/8$ vs. $8/5$), $(11, 8, 2)$ ($83/48$ vs. $5/3$), $(12, 8, 2)$ ($19/12$ vs. $3/2$), $(40, 7, 2)$
   ($145/93$ vs. $41/27$), and $(14, 8, 3)$ ($27/22$ vs. $6/5$).
7. **[heuristic]** (**Floating-point LP bounds on remaining open corners.**) Using `FastCachingLP` (and
   hybrid YMA Lemma 5 rows) with SciPy HiGHS IPM (no rational certificates extracted for these):
   - $(15, 6, 2)$: 3-demand `D11` + YMA Lemma 5 gives $1.323443 < 4/3$ (gap $9.89 \times 10^{-3}$, beating
     YMA's $1.2500$ by $+0.0734$); 4-demand `D15_72` (`123456` + three `111xxx` demands) has 17,658
     classes and 1,116,472 inequalities (IPM was still closing at iteration 51 after 540s).
   - $(7, 7, 2)$: 3-demand cyclic-shift sets reach $1.660087$ and 4-demand symmetric cyclic sets reach
     $1.660433 < 5/3$ (gap $6.23 \times 10^{-3}$, up from $1.655353$ in `2026-12-12`).
   - $(11, 8, 2)$ and $(10, 8, 2)$: the $K = 8$ cyclic-shift 3-demand analogues reach $1.992595$
     (gap $7.40 \times 10^{-3}$ from MAN $2$, beating YMA's $5/3$ by $+0.3259$) and $1.987090$
     (gap $1.29 \times 10^{-2}$).
   - $(9, 7, 3)$: 3-demand cyclic-shift sets reach $0.941420$; 2-demand + YMA Lemma 5 reaches
     $0.961843 < 1$ (vs. Theorem A's exact analytic $24/25 = 0.9600$).

## Details

### 1. Exact Rational Certificates (Claims 1 and 3)

Given any zero-error $(N, K)$ code at $(M + \varepsilon, R + \varepsilon)$, let $\bar{h}$ denote the
$S_N \times S_K$-averaged normalized joint entropy function over all variables
$W_1, \dots, W_N$, $Z_1, \dots, Z_K$, and $X_d$ ($d \in [N]^K$), as formalized in Tian (2018, Prop. 3.1)
and in Lean as `CachingRank.average` (`CodedCachingAnalyticT1Support/Symmetry.lean`). Restricting to
$V_{\mathcal{D}} = \{W_1, \dots, W_N, Z_1, \dots, Z_K\} \cup \{X_d : d \in \mathcal{D}\}$ preserves:
(i) every elemental Shannon inequality $I(i; j \mid S) \ge 0$ and $H(i \mid V \setminus \{i\}) \ge 0$;
(ii) closure invariance $\bar{h}(S) = \bar{h}(\mathrm{cl}(S))$ (zero-error decoding and full-library
determinism); (iii) partial-orbit symmetry $\bar{h}(S) = \bar{h}(gS)$ for all $g \in S_N \times S_K$
such that $S, gS \subseteq V_{\mathcal{D}}$; (iv) $\bar{h}(W_A) = |A|$; and (v) $\bar{h}(Z_k) \le M + \varepsilon$,
$\bar{h}(X_d) \le R + \varepsilon$.

Each certificate in `code/t2-expansion/certificates/` specifies nonnegative exact rational weights on
elemental Shannon inequalities, cache slack $M - \bar{h}(Z_1)$, and broadcast slacks $R - \bar{h}(X_d)$
(summing to $1$), plus signed rational weights on $\bar{h}(W_{[s]}) - s = 0$, such that after reducing
modulo closure and partial-orbit symmetry, all entropy terms cancel identically to zero, leaving
$R + aM - b \ge 0$ (hence $R + aM \ge b$ upon letting $\varepsilon \downarrow 0$):

| $(N, K, t)$ | Demand set $\mathcal{D}$ | Classes | Elem. terms $L$ | Certified line | Rate at $M = tN/K$ | Best YMA Thm 2/4 |
|---|---|---:|---:|---|---|---|
| $(11, 6, 2)$ | `112345`, `111678`, `1119ab` | 4,097 | 355 | $6R + 3M \ge 19$ ($R + \tfrac{1}{2}M \ge \tfrac{19}{6}$) | $4/3$ | $23/18$ |
| $(8, 7, 2)$ | `1112345`, `1125678`, `1125786` | 3,001 | 695 | $105R + 84M \ge 367$ ($R + \tfrac{4}{5}M \ge \tfrac{367}{105}$) | $5/3$ | $7/5$ |
| $(9, 7, 2)$ | `1112345`, `1126789`, `1127896` | 3,683 | 500 | $84R + 63M \ge 302$ ($R + \tfrac{3}{4}M \ge \tfrac{151}{42}$) | $5/3$ | $3/2$ |
| $(10, 7, 2)$ | `1123456`, `111789a`, `11289a7` | 4,203 | 874 | $147R + 105M \ge 545$ ($R + \tfrac{5}{7}M \ge \tfrac{545}{147}$) | $5/3$ | $7/5$ |

Here `a = 10`, `b = 11` in compact notation (JSON files store explicit integer lists). In all four
certificates, `nonneg = 0`, all weights are nonnegative exact fractions, and `leftover = 0`.

**Achievability and file grouping.** For any $N \ge K$ and $t = 2$, the MAN scheme with file size
$F = \binom{K}{2}$ indexes file bits by 2-subsets of $[K]$, caches the $K - 1$ bits per file containing
user $k$ ($M = \tfrac{K-1}{\binom{K}{2}}N = \tfrac{2N}{K}$), and broadcasts $\binom{K}{3}$ triple-XOR
bits $\bigoplus_{k \in T} W_{d_k, T \setminus \{k\}}$ ($|T| = 3$), achieving $R = \tfrac{\binom{K}{3}}{\binom{K}{2}} = \tfrac{K-2}{3}$
with zero error for all demands (including repeated demands). Applying Claim 1 of
`2026-12-12-claude-opus-5-5-file-grouping.md` ($R^*(N, K, M) \le R^*(cN, K, cM)$, Lean-checked as
`optimalRate_group_le`) transfers each supporting line $R + aM \ge b$ to $R + \tfrac{a}{c}M \ge b$ at
$(cN, K)$, yielding exact optimality $R^*(cN, K, 2cN/K) = \tfrac{K-2}{3}$ for every integer $c \ge 1$.
For $K = 7$, the multiples of $\{8, 9, 10\}$ have asymptotic density
$\tfrac{1}{8} + \tfrac{1}{9} + \tfrac{1}{10} - \tfrac{1}{72} - \tfrac{1}{90} - \tfrac{1}{40} + \tfrac{1}{360} = \tfrac{104}{360} = \tfrac{13}{45}$.

### 2. Bookkeeping for $K = 6$, $t \ge 2$ (Claim 2)

Check YMA (2019) Theorem 4 for $K = 6$, $N \ge 6$:
- $t = 2$ ($n = 3, K - n = 3, K - 2n - 1 = -1$): writing $N = 3\alpha + \beta$ with $\beta \in \{1, 2, 3\}$,
  YMA Theorem 4 gives exact $4/3$ iff $\beta \le \alpha/2$, which holds for every $N \ge 6$ except
  $N \in \{6, 8, 9, 11, 12, 15, 18\}$. Prior work settled $\{6, 8, 9\}$ (`six-user-caching-corners`) and
  $\{12, 18\}$ (`file-grouping`); Claim 1 settles $N = 11$. Only $N = 15$ remains open.
- $t = 3$ ($n = 4, K - n = 2, K - 2n - 1 = -3$): $N = 2\alpha + \beta$ ($\beta \in \{1, 2\}$). For all
  $N \ge 6$, $\alpha = \lfloor(N - 1)/2\rfloor \ge 2$, so $\beta - \tfrac{3}{2}\alpha \le 2 - 3 < 0$; YMA
  Theorem 4 settles all $N \ge 6$.
- $t = 4$ ($n = 5, K - n = 1, K - 2n - 1 = -5$): $\beta = 1$, $\alpha = N - 1 \ge 5$, so
  $\beta - \tfrac{5}{2}\alpha < 0$; YMA Theorem 4 settles all $N \ge 6$.
- $t = 5$ (cut-set bound $R \ge 1 - M/N$) and $t = 6$ ($R^* = 0$) hold for all $N \ge 6$.

### 3. Proof of Analytic Theorem A (Claims 4 and 5)

**Proof of (A1)–(A2).** Let $\bar{h}$ be the $S_N \times S_K$-symmetrized entropy function of any
zero-error code at $(M + \varepsilon, R + \varepsilon)$ (we drop $\varepsilon$ and pass to
$\varepsilon \downarrow 0$ at the end). Set $z(f) := \bar{h}(Z_1 \mid W_{[f]}) = \bar{h}(Z_1, W_{[f]}) - f$
for $0 \le f \le N$, with $m := z(0) \le M$ and $z(N) = 0$. By submodularity and symmetry, the increments
$\delta_f := z(f) - z(f + 1) = 1 - \bar{h}(W_{f+1} \mid Z_1, W_{[f]}) = I(Z_1; W_{f+1} \mid W_{[f]})$
satisfy $0 \le \delta_0 \le \delta_1 \le \dots \le \delta_{N-1} \le 1$, so $z(f)$ is concave in $f$.
Hence for every $f \in \{1, \dots, N\}$:
$$z(f) \;=\; z(0) - \sum_{i=0}^{f-1} \delta_i \;\le\; z(0) - f\,\delta_0 \;=\; f\,z(1) - (f - 1)\,z(0), \tag{1}$$
and setting $f = N$ (using $z(N) = 0$) gives $\eta := z(1) - \tfrac{N-1}{N}z(0) = \tfrac{m}{N} - \delta_0 \ge 0$.

Now fix $n \in \{1, \dots, K - 1\}$, $L := K - n$, $T := \tfrac{n(n+1)}{2}$, and any integer
$1 \le \alpha \le \lfloor(N - 1)/L\rfloor$, with $\beta := N - \alpha L \ge 1$. YMA (2019) Lemma 5
(Appendix F; see also `2026-12-11-codex-three-next.md` eq. (3) at $g = q = 1$) gives:
$$R \;\ge\; 1 - (z(0) - z(1)) + \frac{1}{T\alpha}\left[n\alpha L - n\,z(\beta) - \sum_{j=0}^{L-1} z(\beta + j\alpha)\right]. \tag{2}$$
Writing $f_j := \beta + j\alpha$ ($0 \le j \le L - 1$), $w_0 := \tfrac{n+1}{T\alpha}$, and
$w_j := \tfrac{1}{T\alpha}$ ($1 \le j \le L - 1$), note that:
- Constant term: $1 + \tfrac{nL}{T} = 1 + \tfrac{2(K - n)}{n + 1} = \tfrac{2K - n + 1}{n + 1}$.
- Sum of weights: $\sum_{j=0}^{L-1} w_j = \tfrac{n + L}{T\alpha} = \tfrac{K}{T\alpha}$.
- Weighted file sum:
  $$\sum_{j=0}^{L-1} w_j f_j \;=\; \frac{1}{T\alpha}\!\left(n\beta + L\beta + \frac{L(L-1)}{2}\alpha\right)
    \;=\; \frac{K\beta + \tfrac{L(L-1)}{2}\alpha}{T\alpha}.$$
Since $T - \tfrac{L(L-1)}{2} = \tfrac{n(n+1) - (K-n)(K-n-1)}{2} = \tfrac{K(2n + 1 - K)}{2}$, we have
$$1 - \sum_{j=0}^{L-1} w_j f_j \;=\; \frac{K}{T\alpha}\!\left(\alpha\,\frac{2n + 1 - K}{2} - \beta\right) \;=\; S(n, \alpha).$$
Substituting (1) into every $-w_j z(f_j)$ term in (2) gives
$$R \;\ge\; \frac{2K - n + 1}{n + 1} - \frac{K}{T\alpha}\,z(0) + S(n, \alpha)\,\bigl(z(1) - z(0)\bigr).$$
Rewriting $z(1) - z(0) = -\tfrac{z(0)}{N} + \eta$ collects the coefficient of $z(0)$ as
$$-\frac{K}{T\alpha} - \frac{S(n, \alpha)}{N}
  \;=\; -\frac{K}{T\alpha N}\!\left(N - \beta + \alpha\,\frac{2n + 1 - K}{2}\right)
  \;=\; -\frac{K}{T\alpha N}\!\left(\alpha(K - n) + \alpha\,\frac{2n + 1 - K}{2}\right)
  \;=\; -\frac{K(K + 1)}{2 T N} \;=\; -\frac{K(K + 1)}{n(n + 1)N}.$$
Since $z(0) \le M$ and this coefficient is negative, we obtain (A1):
$R \ge R_{\mathrm{MAN}}^{(n)}(M) + S(n, \alpha)\,\eta$.
Given $S_1 := S(n_1, \alpha_1) < 0 < S_2 := S(n_2, \alpha_2)$, taking the convex combination with
weights $\theta = \tfrac{S_2}{S_2 - S_1} \in (0, 1)$ and $1 - \theta = \tfrac{-S_1}{S_2 - S_1} \in (0, 1)$
cancels $\eta$ identically and yields (A2). $\square$

**Proof of Claim 5 ($K = 2t + 4$, $t \ge 3$, $N \to \infty$).**
Fix an integer $t \ge 3$, set $K = 2t + 4$ and $M = tN/K$. Choose $n_1 = t + 1$ ($L_1 = t + 3$) and
$n_2 = t + 2$ ($L_2 = t + 2$) with $\alpha_i = \lfloor(N - 1)/L_i\rfloor$ (so $\beta_i \le L_i$ and
$\beta_i/\alpha_i = O(N^{-1})$). Then:
- $R_{\mathrm{MAN}}^{(t+1)}(tN/K) = \frac{t + 4}{t + 1}$ and
  $R_{\mathrm{MAN}}^{(t+2)}(tN/K) = \frac{3t + 7}{t + 3} - \frac{t(2t + 5)}{(t+2)(t+3)} = \frac{t^2 + 8t + 14}{(t+2)(t+3)}$.
- As $N \to \infty$,
  $S(t+1, \alpha_1) \to -\frac{K}{(t+1)(t+2)} < 0$ and
  $S(t+2, \alpha_2) \to +\frac{K}{(t+2)(t+3)} > 0$,
  so $\theta \to \frac{1/(t+3)}{1/(t+3) + 1/(t+1)} = \frac{t + 1}{2(t + 2)}$ and
  $1 - \theta \to \frac{t + 3}{2(t + 2)}$.
- Substituting into (A2) yields the exact limit
  $$R_{\mathrm{MixN}}^{(\infty)}(t) \;=\; \frac{t + 1}{2(t + 2)}\cdot\frac{t + 4}{t + 1}
    + \frac{t + 3}{2(t + 2)}\cdot\frac{t^2 + 8t + 14}{(t + 2)(t + 3)}
    \;=\; \frac{t^2 + 7t + 11}{(t + 2)^2}.$$

Now compare against the $N \to \infty$ limits of YMA (2019) Theorems 2 and 4 at $K = 2t + 4, M = tN/K$:
1. *YMA Theorem 2:* At $N \to \infty$, the $\ell = 1$ piece dominates and is linear in $\alpha \in [0, 1]$,
   maximizing at $\alpha \in \{0, 1\}$, so
   $$R_{\mathrm{YMA,2}}^{(\infty)}(t) \;=\; \max_{s \in \{1, \dots, K\}} (s - 1)\!\left(1 - \frac{st}{4t + 8}\right)
     \;\le\; \max_{s \in \mathbb{R}} (s - 1)\!\left(1 - \frac{st}{4t + 8}\right)
     \;=\; \frac{(3t + 8)^2}{16t(t + 2)}.$$
   The difference is
   $$\frac{t^2 + 7t + 11}{(t + 2)^2} - \frac{(3t + 8)^2}{16t(t + 2)}
     \;=\; \frac{7t^3 + 46t^2 + 16t - 128}{16t(t + 2)^2} \;>\; 0 \qquad (\forall t \ge 3),$$
   since at $t = 3$ the numerator is $523 > 0$ and every term with positive power of $t$ has positive
   coefficient.
2. *YMA Theorem 4:* For $n \ge t + 2$, $K - 2n - 1 = 2t + 3 - 2n < 0$, giving the first branch
   $R_{\mathrm{MAN}}^{(n)}(tN/K)$. For every $t + 2 \le n \le K - 2$,
   $$R_{\mathrm{MAN}}^{(n)} - R_{\mathrm{MAN}}^{(n+1)} \;=\; \frac{2(K + 1)(n - t)}{n(n + 1)(n + 2)} \;>\; 0,$$
   so the maximum over $n \ge t + 2$ occurs at $n = t + 2$ and equals $\frac{t^2 + 8t + 14}{(t+2)(t+3)}$,
   which lies strictly below $R_{\mathrm{MixN}}^{(\infty)}(t)$ by $\frac{2t + 5}{(t+2)^2(t+3)} > 0$.
   For $1 \le n \le t + 1$, $K - 2n - 1 > 0$, giving the second-branch limit
   $B_2(n) := \frac{2K - n + 1}{n + 1} - \frac{2(K - n)t}{n(n + 1)}$. For every $1 \le n \le t$,
   $$B_2(n + 1) - B_2(n) \;=\; \frac{2\bigl(2Kt - n(K + 1 + t)\bigr)}{n(n + 1)(n + 2)}
     \;\ge\; \frac{2t(K - 1 - t)}{n(n + 1)(n + 2)} \;=\; \frac{2t(t + 3)}{n(n + 1)(n + 2)} \;>\; 0,$$
   so the maximum over $1 \le n \le t + 1$ occurs at $n = t + 1$ and equals
   $B_2(t + 1) = \frac{t^2 + 5t + 8}{(t+1)(t+2)}$, which lies strictly below $R_{\mathrm{MixN}}^{(\infty)}(t)$
   by
   $$\frac{t^2 + 7t + 11}{(t + 2)^2} - \frac{t^2 + 5t + 8}{(t + 1)(t + 2)}
     \;=\; \frac{t^2 - 5}{(t + 1)(t + 2)^2} \;>\; 0 \qquad (\forall t \ge 3).$$
   Thus $R_{\mathrm{MixN}}^{(\infty)}(t) > \max\bigl(R_{\mathrm{YMA,2}}^{(\infty)}(t), R_{\mathrm{YMA,4}}^{(\infty)}(t)\bigr)$
   strictly for every $t \ge 3$, establishing strict dominance for all sufficiently large $N$. $\square$

### 4. Proof of Analytic Theorem B (Claim 6)

Because $z(f) = \sum_{i=f}^{N-1} \delta_i$, the RHS of YMA Lemma 5 (eq. (2)) is a linear functional of
$\delta = (\delta_0, \dots, \delta_{N-1})$ on the compact convex polytope
$$P_{N, M} \;:=\; \left\{\delta \in \mathbb{R}^N : 0 \le \delta_0 \le \delta_1 \le \dots \le \delta_{N-1} \le 1,\;\; \sum_{i=0}^{N-1} \delta_i \le M\right\}.$$
Let $\delta^*$ be any extreme point of $P_{N, M}$. Partition $\{0, \dots, N - 1\}$ into maximal blocks
on which $\delta^*$ is constant.
- If $\sum \delta^*_i < M$, then no block can take an interior value $v \in (0, 1)$ (otherwise perturbing
  that entire block by $\pm \varepsilon$ stays in $P_{N, M}$), so $\delta^*_i \in \{0, 1\}$ for all $i$,
  giving $\delta^*_i = \mathbf{1}_{i \ge a}$ with $N - a < M$.
- If $\sum \delta^*_i = M$, then at most **one** block can take an interior value $v \in (0, 1)$: if two
  distinct blocks of lengths $k_1, k_2 \ge 1$ took values $0 < v_1 < v_2 < 1$, then perturbing
  $(v_1, v_2) \mapsto (v_1 \pm \varepsilon/k_1, v_2 \mp \varepsilon/k_2)$ preserves monotonicity, bounds,
  and total sum $M$, contradicting extremality. Hence $\delta^*$ is uniquely determined by
  $0 \le a \le b \le N$ with $N - b \le M \le N - a$: $\delta^*_i = 0$ ($i < a$),
  $\delta^*_i = \theta = \tfrac{M - (N - b)}{b - a}$ ($a \le i < b$), and $\delta^*_i = 1$ ($i \ge b$).

Therefore the exact minimum of YMA Lemma 5 over $P_{N, M}$ is attained at one of these $O(N^2)$ explicit
extreme points. Since YMA Theorem 4 relaxes $P_{N, M}$ by dropping $\delta_i \le 1$ (and $z(f) \le N - f$),
Theorem B dominates YMA Theorem 4 everywhere and strictly improves it whenever the minimizing
trapezoid has $b < N$ (e.g., at $(12, 8, 2)$, where $z(10) \le 2 < M = 3$ forces a strict gain from
$3/2$ to $19/12$). $\square$

Selected exact rational comparisons (computed by `code/t2-expansion/verify_analytic_bounds.py`):

| $(N, K, t)$ | MAN | YMA Thm 2 | YMA Thm 4 | Theorem A (`MixN`) | Theorem B (`BSlope`) | Best Gain |
|---|---|---|---|---|---|---|
| $(15, 6, 2)$ | $4/3$ | $1$ | $5/4$ | **$381/298$** ($1.2785$) | $14/11$ ($1.2727$) | $+0.0285$ |
| $(9, 7, 2)$ | $5/3$ | $9/7$ | $3/2$ | $13/9$ ($1.4444$) | **$65/42$** ($1.5476$) | $+0.0476$ |
| $(10, 7, 2)$ | $5/3$ | $9/7$ | $7/5$ | **$31/21$** ($1.4762$) | $59/42$ ($1.4048$) | $+0.0762$ |
| $(40, 7, 2)$ | $5/3$ | $9/7$ | $41/27$ | $113/73$ ($1.5479$) | **$145/93$** ($1.5591$) | $+0.0406$ |
| $(9, 7, 3)$ | $1$ | $5/7$ | $13/15$ | **$24/25$** ($0.9600$) | $33/35$ ($0.9429$) | $+0.0933$ |
| $(11, 8, 2)$ | $2$ | $3/2$ | $5/3$ | $31/20$ ($1.5500$) | **$83/48$** ($1.7292$) | $+0.0625$ |
| $(12, 8, 2)$ | $2$ | $3/2$ | $3/2$ | $25/17$ ($1.4706$) | **$19/12$** ($1.5833$) | $+0.0833$ |
| $(10, 8, 3)$ | $5/4$ | $7/8$ | $11/10$ | **$137/115$** ($1.1913$) | $19/16$ ($1.1875$) | $+0.0913$ |
| $(11, 9, 4)$ | $1$ | $2/3$ | $19/21$ | **$59/61$** ($0.9672$) | $26/27$ ($0.9630$) | $+0.0625$ |
| $(16, 9, 4)$ | $1$ | $2/3$ | $41/45$ | **$50/51$** ($0.9804$) | $38/39$ ($0.9744$) | $+0.0693$ |

## Verification

All scripts and certificates live in `attempts/coded-caching-exact-tradeoff/code/t2-expansion/`:
- `fast_lp.py` — exact closed-subset, free-file-compressed partial-symmetry Shannon LP builder
  (regression-tested against `caching_lp.py` on $(6,6,2)$, $(8,6,2)$, $(9,6,2)$, reproducing the exact
  class and reduced-inequality counts $(668, 18831)$, $(876, 23566)$, $(4257, 207533)$ and exact optimal
  values to $< 10^{-14}$).
- `certify_fast.py` — subdifferential slope finder, iteratively reweighted L1 dual sparsifier, and
  sparse exact `fractions.Fraction` Gaussian-elimination dual repair.
- `verify_cert.py` — independent pure-Python + `fractions.Fraction` checker sharing no code with
  `fast_lp.py`/`certify_fast.py` and supporting arbitrary $N \ge 10$.
- `verify_analytic_bounds.py` — exact rational verifier for Theorems A and B.
- `certificates/{N11K6_t2,N8K7_t2,N9K7_t2,N10K7_t2}.json` — the four exact rational certificates.

**Independent checks performed:**
1. `python3 code/t2-expansion/verify_cert.py code/t2-expansion/certificates/*.json`:
   all four certificates printed `leftover=0` and `VERIFIED`.
2. **Cross-check with the pre-existing `code/man-corner-lp/check_certificate.py`:** converting `N8K7_t2.json`
   and `N9K7_t2.json` ($N \le 9$) into the legacy single-digit demand format and running the repo's
   pre-existing independent checker printed `leftover entropy terms: 0 ... VERIFIED` for both.
3. **Mutation testing:** on all four certificates, five independent mutations (doubling one elemental
   weight, dropping one elemental term, bumping RHS by $1/100$, bumping slope by $1/100$, swapping two
   entries of a demand) were tested — all 20/20 mutations were cleanly **REJECTED**.
4. `python3 code/t2-expansion/verify_analytic_bounds.py`:
   - verified exact slack identity (A1) on all 6,325 admissible $(N, K, n, \alpha)$ tuples with
     $3 \le K \le 12$, $K \le N \le 25$;
   - cross-checked Theorem B's extreme-point minimum against the exact LP on 69 instances (max diff $< 10^{-11}$);
   - verified the exact rational factorizations and asymptotic strict dominance of Claim 5 over both
     YMA Theorems 2 and 4 for all $t \in [3, 60]$.
5. **Reproduce from scratch** (from `attempts/coded-caching-exact-tradeoff/code/t2-expansion/`):
   ```sh
   python3 certify_fast.py 11 6 2 /tmp/N11K6_t2.json 1,1,2,3,4,5 1,1,1,6,7,8 1,1,1,9,10,11
   python3 certify_fast.py 8 7 2 /tmp/N8K7_t2.json 1,1,1,2,3,4,5 1,1,2,5,6,7,8 1,1,2,5,7,8,6 --rounds 3 --a 4/5
   python3 certify_fast.py 9 7 2 /tmp/N9K7_t2.json 1,1,1,2,3,4,5 1,1,2,6,7,8,9 1,1,2,7,8,9,6
   python3 certify_fast.py 10 7 2 /tmp/N10K7_t2.json 1,1,2,3,4,5,6 1,1,1,7,8,9,10 1,1,2,8,9,10,7 --rounds 3
   python3 verify_cert.py certificates/*.json /tmp/N*.json
   python3 verify_analytic_bounds.py
   ```
6. **Lean 4 status:** Claims 1, 3, 4, 5, 6 are **not** yet formalized in Lean 4 (this attempt did not edit
   `lean/`). Formalization follows the exact template of `CachingSixConverse` + `CachingFileGrouping`
   (replaying the four verified JSON certificates plus a short Lean proof of Theorems A and B and
   7-user $t = 2$ MAN achievability with $F = 21$).

## Dead ends

- **Direct resolution of $(15, 6, 2)$ (the lone remaining $K = 6, t \ge 2$ corner).**
  Every exact certificate so far covers all $N$ files. At $N = 15, K = 6$, 3-demand sets cannot include
  a `111xxx` triple while covering all 15 files with overlap: 3-demand sets covering 11–15 files (even
  augmented with YMA Lemma 5) peaked at $1.323443 < 4/3$ (`D11 + YMA5`, gap $9.89 \times 10^{-3}$).
  The highest-symmetry 4-demand set covering all 15 files (`D15_72`: `123456` + three disjoint `111xxx`
  demands, stabilizer order 72) builds cleanly in 15.8s with 17,658 classes and 1,116,472 inequalities,
  but HiGHS IPM (`run_crossover='off'`) reached only iteration 51 (duality gap $0.284$, still closing
  between primal $-0.835$ and dual $-1.443$ on the dualized model) at a 540s time limit. Restricting
  `D15_4A` to `max_B = 3` (at most 3 broadcasts per subset) + YMA Lemma 5 hit numerical failure in
  crossover-free IPM. Resolving $(15, 6, 2)$ directly requires either a ~15–20 min IPM solve /
  column-generation solver on `D15_72` or an analytic multi-demand converse for $K = 6, t = 2$.
- **Direct resolution of $(7, 7, 2)$.** Extending the two-demand screen of `2026-12-12` (peak $1.655353$)
  to 3-demand cyclic-shift sets (14 configurations) reached $1.660087$, and symmetric 4-demand cyclic
  orbits (`7,7,2 4cyc-F` and `4cyc-B`, 6,573 classes) reached $1.660433 < 5/3$ (gap $6.23 \times 10^{-3}$).
  Adding YMA Lemma 5 did not move the value at $(7, 7, 2)$.
- **Direct resolution of $(9, 7, 3)$ and $(11, 8, 2)$.** At $(9, 7, 3)$ (the lone remaining $K = 7, t \ge 3$
  corner), 3-demand sets reached $0.941420$, and 2-demand + YMA Lemma 5 reached $0.961843 < 1$ (barely
  above Theorem A's exact analytic $24/25 = 0.9600$). At $(11, 8, 2)$, the $K = 8$ cyclic-shift 3-demand
  analogue (`11123456`, `112789ab`, `11289ab7`, 10,425 classes, 751,493 inequalities) reached
  $1.992595 < 2$ (gap $7.40 \times 10^{-3}$, beating YMA's $5/3$ by $+0.326$).
- **Conditioning smaller-$(N', K)$ converses on $N - N'$ files.** Conditioning a symmetric $(N, K)$
  caching polymatroid $\bar{h}$ on $s = N - N'$ files yields a valid symmetric $(N', K)$ polymatroid with
  cache entropy $z(s)$ and rate $\le R$, immediately implying $R + a_{N'} z(N - N') \ge b_{N'}$ for any
  proved supporting line $R + a_{N'} M' \ge b_{N'}$ at $(N', K)$. However, in MAN-centered coordinates
  $\tilde{z}(s) := z(s) - \tfrac{t}{K}(N - s) \ge 0$, this reads $R - R_{\mathrm{MAN}} \ge -a_{N'} \tilde{z}(s)$,
  which carries the *same* negative RHS sign on $\tilde{z} > 0$ as YMA Lemma 5 and therefore does not
  penalize the adversarial flat-$z$ profile ($z(f) \approx M$ for $f \le N - \alpha$).

## References

- Prior attempts consulted:
  - `2026-11-30-claude-opus-5-5-man-corner-lp.md` (YMA evaluation, symmetry-reduced LP, `check_certificate.py`);
  - `2026-12-05-gemini-4-neon-t1-analytic-and-orbit-converse.md` (analytic $t = 1$ converse and `G_d` telescope);
  - `2026-12-07-claude-opus-5-5-t2-corner-6-6.md` (`(6,6,2)` certificate, Claim 3 $N_e \ge K - t$, `orbit_lp.py`);
  - `2026-12-11-codex-three.md` (`(8,6,2)` and `(9,6,2)` certificates);
  - `2026-12-11-codex-three-next.md` (grouped-placement converse and YMA Lemma 5 derivation);
  - `2026-12-12-claude-opus-5-5-file-grouping.md` (file-grouping reduction `R*(N,K,M) <= R*(cN,K,cM)`, `(12,6,2)`, `(18,6,2)`, and `(7,7,2)` two-demand screen).
- Manuscripts consulted: `paper/six-user-caching-corners/main.tex` and `REVIEW.md`; `paper/coded-caching-analytic-t1/main.tex`.
- M. A. Maddah-Ali and U. Niesen, "Fundamental limits of caching," *IEEE Trans. Inf. Theory*, 60(5):2856–2867, 2014.
- C. Tian, "Symmetry, outer bounds, and code constructions: A computer-aided investigation on the fundamental limits of caching," *Entropy*, 20(8):603, 2018 (arXiv:1611.00024v3).
- Q. Yu, M. A. Maddah-Ali, and A. S. Avestimehr, "The exact rate-memory tradeoff for caching with uncoded prefetching," *IEEE Trans. Inf. Theory*, 64(2):1281–1296, 2018.
- Q. Yu, M. A. Maddah-Ali, and A. S. Avestimehr, "Characterizing the rate-memory tradeoff in cache networks within a factor of 2," *IEEE Trans. Inf. Theory*, 65(1):647–663, 2019 (arXiv:1702.04563v2, Theorems 2 & 4 and Appendix F Lemma 5).
- D. Brembilla, Y. Ma, M. Belotti, F. Malucelli, and D. Tuninetti, "Computer-aided characterization of fundamental limits of coded caching with linear coding," *Proc. IEEE ICC*, 2026 (arXiv:2511.19639v1).

**Novelty check.** Compared against YMA (2019) Theorems 2 and 4 (evaluated in exact rational arithmetic via
`known_converses.py`), Tian (2018) ($K \le 4$ only), Brembilla et al. (2026) (linear coding only, small
$N, K \le 6$), and all prior attempts in this directory: (1) $(11, 6, 2)$ and its $11c$ family are new;
(2) $(8, 7, 2)$, $(9, 7, 2)$, $(10, 7, 2)$ and their infinite families $(8c, 7, 2)$, $(9c, 7, 2)$,
$(10c, 7, 2)$ are the first exact unrestricted coded-placement $t = 2$ MAN corners settled for any
$K \ge 7$ (where YMA Theorems 2 and 4 settle zero file counts); and (3) the closed-form Mixed-$n$
Slack-Cancellation Converse (Theorem A, including the asymptotic strict improvement over both YMA
Theorems 2 and 4 for all $t \ge 3, K = 2t + 4$) and the Bounded-Slope Concave-Polytope Converse
(Theorem B) are not present in YMA (2019) (which treats each $n$ separately and omits $\delta_i \le 1$
in its second branch) or any prior attempt. No exhaustive claim over unexamined older converses
(e.g. Ghasemi–Ramamoorthy 2017, Wang–Saeedi Bidokhti–Wigger 2018) is made for Theorem A/B's
non-exact bounds, though their known constant-factor gaps make matching the exact MAN corners at
$K = 6, 7$ impossible.

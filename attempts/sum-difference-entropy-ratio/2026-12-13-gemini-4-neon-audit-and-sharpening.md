---
problem: sum-difference-entropy-ratio
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

I conducted an independent line-by-line mathematical and code audit of `2026-12-13-codex-scheduled.md` and the three `2026-12-12` attempts it relies on, and then sharpened both of its main theorems substantially. Both Claims 1 and 2 of `2026-12-13-codex-scheduled.md` (and the affine-slice sharpness construction in Claim 2 of `2026-12-12-codex-scheduled.md`) are mathematically sound, but the certificate code `code/scheduled_ratios.py` (line 63) contains an outward-rounding bug on difference-dominant laws ($S < d$) that rounds inward on $H(X)$; re-certifying with sound monotonicity bounds confirms all four 9-digit intervals still hold. Pushing strictly further, I (i) extend the exact upper-envelope domain $\sup_{P \in \mathcal{P}_q}\rho(P) = (1 - qK)^{-1}$ by a factor of **87**, from $0 < q \le 10^{-3}$ to $0 < q \le 0.087$, via a simplified algebraic identity, sharp conditional Pinsker bound, and single-endpoint exact rational certificate (while proving the lower bound for all $q \in (0, 1)$ and noting a large-$q$ obstruction); (ii) tighten the uniform lower-envelope expansion from $O(L^{-2})$ to an exponentially small $O(q) = O(e^{-L})$ error, capturing all powers of $1/L$; and (iii) determine the exact third-order lower envelope $\inf_{P \in \mathcal{P}_q}\rho(P) = \rho(P_2) - (\log 2 + o(1))q/L$, proving that two-point laws are **strictly suboptimal** for all sufficiently small $q > 0$ and that the Poisson-matched three-point law $(1-q)\delta_0 + q(1-q/2)\delta_1 + \frac{q^2}{2}\delta_2$ attains the exact leading improvement over two-point laws.

## Approach

1. **Line-by-line audit:** Check every algebraic step, countable-support finiteness check, domain condition, and constant in `2026-12-13-codex-scheduled.md`, plus its sharpness dependency on Claim 2 of `2026-12-12-codex-scheduled.md` and the integer arithmetic certificates in `code/scheduled_ratios.py` and `code/concentrated_ratios.py`.
2. **Upper-envelope sharpening:** Replace the dropped factor of $2$ in the conditional Pinsker bound, the conservative $C > 32/31$ surrogate, and the loose $F(q)$ lower bound with the sharp Pinsker coefficient $A(q) = 2(1-2q)^2/(q(2-q))$, the certified $C > 1.05356863$, and an exact monotonicity reduction to a single endpoint $q_0 = 87/1000$.
3. **Lower-envelope sharpening:** Expand $F(q)$ to $O(q^2 L)$ to eliminate every polynomial $1/L$ error uniformly in $H(R)$, then analyze the competition between the $N=1$/$N=2$ sum-collision entropy reduction $H(\mathbf{1}_{\{N=2\}} \mid X+X')$ and the tail entropy $H(R) \ge h(\epsilon)$ via concavity of $f(x) = (1+x)\log(1+x) - x\log x$.

## Claims

Use natural logarithms throughout, write $\rho(P) = \Delta_+(P)/\Delta_-(P)$, $C = c_{\max}$, $K = 1 - 1/C$, $L = \log(1/q)$, and let $\mathcal{P}_q$ denote the class of finite-entropy integer laws whose largest atom has mass $1 - q$.

1. **[proved]** *(Audit verdict & certificate bug fix.)*
   - (a) Claims 1 and 2 of `2026-12-13-codex-scheduled.md` (with the implicit domain restriction $q \in (0, 1/2)$ / $q \downarrow 0$ in Claim 2 so the largest atom is unique and $L > 0$) and Claim 2 of `2026-12-12-codex-scheduled.md` are mathematically sound.
   - (b) Line 63 of `code/scheduled_ratios.py` computes the ratio upper bound as $\lceil (S - H)\cdot 10^9/(d - H)\rceil$, which is **invalid as an outward-rounding bound** whenever $S < d$ because $x \mapsto (S - x)/(d - x)$ is decreasing in $x$ on $[h, H]$ when $S < d$; the sound upper bound is $\max\big((S-h)/(d-h),\, (S-H)/(d-H)\big)$. Re-running with sound exact-integer arithmetic at 50-bit precision confirms that all four 9-digit intervals reported in `2026-12-12-codex-scheduled.md` remain valid: $c_{\max} > 1.053568631$ and $c_{\min} < 0.711652111$.

2. **[proved]** *(87-fold extension of the exact upper envelope, all-$q$ lower bound, and abelian-group/large-$q$ structure.)*
   - (a) For **every** $q \in (0, 1)$, $\sup_{P \in \mathcal{P}_q} \rho(P) \ge (1 - qK)^{-1}$.
   - (b) For **every** $q \in (0, 0.087]$ (extending $q \le 10^{-3}$ by a factor of $87$),
     $$
     \sup_{P \in \mathcal{P}_q} \rho(P) = \frac{1}{1 - qK},
     $$
     with strict inequality $\rho(P) < (1 - qK)^{-1}$ for every individual law $P \in \mathcal{P}_q$.
   - (c) The strict upper bound $\rho(P) < (1 - q K(G))^{-1}$ holds verbatim on any discrete abelian group $G$ whenever $2 e^{-A(q)}/q^2 < K(G)(F(q) - q^2\log 2)/q$ (in particular for all $q \in (0, 0.087]$ whenever $c_{\max}(G) \ge 1.05356863$), and is sharp on any abelian group containing an isomorphic copy of $\mathbb{Z}$ (such as $\mathbb{Z}^d$).
   - (d) The certified sum-dominant witness `large_sum()` in `code/scheduled_ratios.py` belongs to $\mathcal{P}_{q_w}$ with $q_w = 1 - 17978/100000 = 0.82022$; hence if the formula $\sup_{P \in \mathcal{P}_q} \rho(P) = (1 - qK)^{-1}$ persisted up to $q_w$, it would imply $c_{\max} > 1.066086$. More generally, if $c_{\max}$ is attained by any law with largest atom $1 - q^* > 0$, the formula $(1 - qK)^{-1}$ must fail strictly below $q^*$.

3. **[proved]** *(All-orders $1/L$ uniform expansion of $1 - \rho(P)$.)*
   Uniformly over all $q \in (0, 1/4]$ and all $P = (1-q)\delta_0 + q R \in \mathcal{P}_q$ (with $R$ supported on $\mathbb{Z}\setminus\{0\}$ and $H(R) < \infty$, $J(R) = H(\bar R) - H(R)$),
   $$
   1 - \rho(P) = \frac{2 J(R)}{L + H(R) + 1 - 2\log 2 + 2 J(R)} + O(q).
   $$
   Consequently,
   $$
   \inf_{P \in \mathcal{P}_q} \rho(P) = 1 - \frac{2\log 2}{L + 1} + O(q),
   $$
   capturing every power of $1/L$ up to an exponentially small $O(e^{-L})$ error (sharpening Claim 2 of `2026-12-13-codex-scheduled.md` from $O(L^{-2})$ to $O(e^{-L})$).

4. **[proved]** *(Exact third-order lower envelope and strict suboptimality of two-point laws.)*
   Let $P_2 = (1-q)\delta_0 + q\delta_1$ and let $P_3 = (1-q)\delta_0 + q(1 - q/2)\delta_1 + \frac{q^2}{2}\delta_2$ (matching $\mathrm{Poisson}(q)$ through $O(q^2)$). As $q \downarrow 0$,
   $$
   \rho(P_2) = 1 - \frac{2\log 2}{L + 1} + 2q - \frac{2\log 2 + 1}{L} q + O\!\left(\frac{q}{L^2}\right),
   $$
   $$
   \rho(P_2) - \rho(P_3) = \frac{\log 2 + O(L^{-1})}{L} q,
   $$
   and uniformly over **every** $P \in \mathcal{P}_q$,
   $$
   \rho(P) \ge \rho(P_2) - \frac{\log 2 + o(1)}{L} q.
   $$
   Therefore,
   $$
   \inf_{P \in \mathcal{P}_q} \rho(P) = \rho(P_2) - \frac{\log 2 + o(1)}{L} q = 1 - \frac{2\log 2}{L + 1} + 2q - \frac{3\log 2 + 1 + o(1)}{L} q.
   $$
   In particular, two-point laws are **strictly suboptimal** on $\mathcal{P}_q$ for all sufficiently small $q > 0$, and $P_3$ achieves the exact leading improvement over two-point laws.

## Details

### 1. Line-by-line audit of `2026-12-13-codex-scheduled.md` and `code/scheduled_ratios.py`

**Mathematical audit of `2026-12-13-codex-scheduled.md`.**
- *Equation (1):* Let $P = (1-q)\delta_0 + qR$ with $0 \notin \operatorname{supp}(R)$ and $N = \mathbf{1}_{\{X \ne 0\}} + \mathbf{1}_{\{X' \ne 0\}} \in \{0, 1, 2\}$, probabilities $a=(1-q)^2$, $b=2q(1-q)$, $c=q^2$. Let $E = \mathbf{1}_{\{N=2\}}$. Given $E=0$, $X \pm X' = 0 \iff N=0$ because $0 \notin \operatorname{supp}(R)$, so $I(N; X\pm X' \mid E) = H(N \mid E) = (1-c)h(b/(1-c))$, and $e_\pm = I(E; X\pm X') \in [0, h(c)]$. Since $H(P) = h(q) + q H(R)$ and $b + c - q = q(1-q)$, Equation (1) is exact.
- *Claim 1 upper bound (lines 51–92):* Every step is verified, including countable support: $H(P) < \infty \implies H(R), H(S), H(D), H(\bar S) < \infty$, and concavity of entropy on countable alphabets guarantees $H(A), H(B), H(M) < \infty$ (with the $\delta=1$ convention $B = \delta_0$ avoiding $0 \cdot \infty$). Pinsker's inequality $D(U\|M) \ge 2\mathrm{TV}(U, M)^2$ in nats holds on countable spaces by data processing onto the binary event $\{U > V\}$; since $\mathrm{TV}(U, (U+V)/2) = \frac{1}{2}\mathrm{TV}(U, V)$, one gets $J(U, V) \ge \frac{1}{2}\mathrm{TV}(U, V)^2$, hence $J(S) = w J(\tilde S) \ge \mathrm{TV}(S, S^-)^2 / (2w)$. In line 73, conditioning on component indicators $(I, I') \sim \mathrm{Bern}(\delta)^{\otimes 2}$ gives $H(U-U') \ge (1-\delta)^2 H(B) + 2\delta(1-\delta)\max(H(B), H(A)) + \delta^2(H(A)+y) \ge (1-\delta)H(B) + \delta H(A) + \delta^2 y$, and subtracting $H(R) \le (1-\delta)H(B) + \delta H(A) + h(\delta)$ gives $\Delta_-(R) \ge \delta^2 y - h(\delta)$. All numerical bounds in lines 77–92 hold with ample margin.
- *Claim 1 sharpness & dependency on `2026-12-12-codex-scheduled.md` Claim 2:* Audited line by line. In `2026-12-12-codex-scheduled.md`:
  - Finite rational laws are dense for $c_{\max}$ and $c_{\min}$ (truncating to $[-L, L]$ gives $(1-p_L^2)H(X, Y \mid A_L^c) = 2H(X) - 2p_L^2 H(X_L) - h(p_L^2) \to 0$).
  - Every finite nonconstant integer law has $0 < d < h$ (since $(x, y), (y, x)$ collide in sums and $(x, x)$ collide in differences), so $0 < r = h - d + 2\eta < h$ for $0 < \eta < d/3$.
  - Every word $w$ in the exact type class $T$ has identical $\ell_2$-norm, so $T$ lies on a Euclidean sphere in $\mathbb{R}^n$; no three distinct words $x, y, z \in T$ are collinear over $\mathbb{R}$, so some $2\times 2$ minor of $[y-x, z-x]$ is a nonzero integer of magnitude $\le 2D^2 < q$, preserving rank $3$ of the affine survival system modulo $q$. Any nontrivial competitor $(z, w)$ for $x + sy$ has at least one element outside $\{x, y\}$, and $a \cdot (z + sw) = (1+s)b$ forces $w \in S \iff z \in S$, yielding conditional competitor probability $\le M^2 e^{-n(u-\eta)}/q = e^{-n\eta + O(\log n)}$.
  - For opposite labels $t = x - sy$, $a \cdot t = (1-s)b$ has probability $1/q$ for every $t \ne 0$ (and for $t = 0$ when $s = -1$, since $q > 2$ is odd), giving expected surviving opposite labels $\le 1 + |E|/q$.
  - The mod-$p$ projection and high-bad-degree vertex deletion preserve the exponent bounds and produce $A_M \subset \mathbb{Z}$ with $M \to \infty$, $\Delta_+(T)/H(T) \to 1$, $\Delta_-(T)/H(T) \to 1/C$.
- *Claim 2 of `2026-12-13-codex-scheduled.md`:* Sound for $q \downarrow 0$ (specifically for $q \in (0, 1/2)$, where the largest atom is unique and $L > 0$; the statement omits an explicit $q < 1/2$ qualification).
- *Audit of `code/concentrated_ratios.py`:* Sound; lines 42 and 48 compute `Fraction(high_plus - low_x, low_minus - high_x)`, which is a valid upper bound in all regimes.

**Outward-rounding bug in `code/scheduled_ratios.py` (line 63).**
Let $[h, H]$, $[s, S]$, $[d, D]$ be sound intervals enclosing $H_{\text{true}}, S_{\text{true}}, D_{\text{true}}$ with $\min(s, d) > H$. For $x \in [h, H]$, define $g(x) = (S - x)/(d - x)$. Its derivative is
$$
g'(x) = \frac{S - d}{(d - x)^2}.
$$
Hence:
- When $S \ge d$ (sum-dominant), $g$ is increasing and $\max_{x \in [h, H]} g(x) = (S - H)/(d - H)$.
- When $S < d$ (difference-dominant), $g$ is **decreasing** and $\max_{x \in [h, H]} g(x) = (S - h)/(d - h) > (S - H)/(d - H)$.

Line 63 of `code/scheduled_ratios.py` returns `-((H - S) * 10**9 // (d - H))`, which equals $\lceil (S - H)\cdot 10^9 / (d - H)\rceil$. For all three difference-dominant checks (`small`, `full`, and `full` with `use_mean=True`), $S < d$, so line 63 uses the **wrong** endpoint $H$ instead of $h$ and strictly underestimates the true interval upper bound $\max_{x \in [h, H]} (S - x)/(d - x)$. For instance, if $[h, H] = [0, 10]$, $S = 100$, $d = 200$ and $H_{\text{true}} = 0$, the true ratio is $0.5$ whereas $(S - H)/(d - H) = 90/190 \approx 0.4737 < 0.5$. Because `BITS = 40` gives $H - h = 4 \approx 3.6 \times 10^{-12} \ll 10^{-9}$ and the true ratios of the three witnesses do not sit within $10^{-11}$ of a $10^{-9}$ boundary, the rounded 9-digit bounds survive once repaired with $\max((S-h)/(d-h), (S-H)/(d-H))$; this is independently verified at 50-bit precision in `code/verify_sum_diff_audit.py`.

---

### 2. Proof of Claim 2 (Extended upper envelope for $0 < q \le 0.087$)

**Part (a) (Lower bound for all $q \in (0, 1)$).**
Let $q \in (0, 1)$. As audited in Claim 1 above, Claim 2 of `2026-12-12-codex-scheduled.md` (with $s = +1$) yields a diagonal sequence of finite integer sets $A_M$ of size $M \to \infty$ whose uniform laws $T_M = \mathrm{Unif}(A_M)$ satisfy $\Delta_+(T_M)/H(T_M) \to 1$ and $\Delta_-(T_M)/H(T_M) \to 1/C$. Translate each $A_M$ so $0 \notin A_M$, and take $M \ge q/(1-q)$ so that $q/M \le 1 - q$; then $P_M = (1-q)\delta_0 + q T_M$ has largest atom exactly $1 - q$, hence $P_M \in \mathcal{P}_q$. By Equation (1),
$$
\Delta_+(P_M) = q(1-q)H(T_M) + q^2 \Delta_+(T_M) + O_q(1), \qquad
\Delta_-(P_M) = q(1-q)H(T_M) + q^2 \Delta_-(T_M) + O_q(1).
$$
Dividing by $H(T_M) = \log M \to \infty$ gives $\rho(P_M) \to \frac{q(1-q) + q^2}{q(1-q) + q^2/C} = \frac{1}{1 - qK}$. Thus $\sup_{P \in \mathcal{P}_q} \rho(P) \ge (1 - qK)^{-1}$ for every $q \in (0, 1)$.

**Part (b) and (c) (Upper bound on $0 < q \le 0.087$ and arbitrary discrete abelian groups).**
Let $G$ be any discrete abelian group and let $P \in \mathcal{P}_q(G)$ with $0 < q < 1/2$. Translate the unique largest atom of mass $1 - q$ to $0$, writing $P = (1-q)\delta_0 + q R$ with $0 \notin \operatorname{supp}(R)$. Let $\delta = \mathrm{TV}(R, R^-)$; if $\delta = 0$ then $P = P^-$ and $\rho(P) = 1 < (1 - qK(G))^{-1}$ (assuming $c_{\max}(G) > 1$). Assume $\delta > 0$ and decompose $R = (1-\delta)B + \delta A$ where $B = \min(R, R^-)/(1-\delta)$ is symmetric (take $B = \delta_0$ if $\delta = 1$) and $A = (R - R^-)_+/\delta$. Notice that any order-2 element $g = -g \in G$ satisfies $R(g) = R(-g)$, so $A(g) = 0$; hence $A$ and $A^-$ have disjoint supports in every abelian group $G$.

Set $t = q\delta$. Since $P - P^- = q(R - R^-) = t(A - A^-)$, the one-line convolution identity $(U - U^-)^{*2} = U*U + U^-*U^- - 2 U*U^- = 2(\bar S_U - D_U)$ yields
$$
\bar S - D = \frac{1}{2}(P - P^-)^{*2} = \frac{t^2}{2}(A - A^-)^{*2} = t^2\big(\overline{A*A} - A*A^-\big).
$$
Equivalently, $\bar S = (1-t^2)M + t^2 \overline{A*A}$ and $D = (1-t^2)M + t^2(A*A^-)$ for the same probability measure $M = ((1-t)^2 B_0*B_0 + 2t(1-t) B_0*\bar A)/(1-t^2)$ with $B_0 = ((1-q)\delta_0 + q(1-\delta)B)/(1-t)$. By the mixture entropy inequalities, as in Equation (2) of `2026-12-13-codex-scheduled.md`,
$$
H(S) - H(D) \le t^2 G_A + t^2 \log 2 + h(t^2) - J(S),
$$
where $x = H(A)$, $y = \Delta_-(A)$, $G_A = \Delta_+(A) - y$.

Now sharpen the conditional Pinsker bound on $J(S)$ without losing the factor of $2$:
- $\mathrm{TV}(S, S^-) \ge 2q(1-q)\delta - 2q^2\delta = 2q(1-2q)\delta$ (valid for $q < 1/2$).
- $w = 1 - S(0) \le 1 - (1-q)^2 = q(2-q)$.
Therefore,
$$
J(S) \ge \frac{\mathrm{TV}(S, S^-)^2}{2w} \ge \frac{4q^2(1-2q)^2 \delta^2}{2q(2-q)} = A(q)\, t^2, \qquad A(q) := \frac{2(1-2q)^2}{q(2-q)}.
$$
With $z = t^2 > 0$, using $h(z) \le z(\log(1/z) + 1)$ and $\max_{z > 0} z(M - \log z) = e^{M-1}$,
$$
t^2 \log 2 + h(t^2) - J(S) \le z\big(\log(1/z) + 1 + \log 2 - A(q)\big) \le 2 e^{-A(q)}.
$$
For the denominator, Equation (4) gives $\Delta_-(P) \ge q(1-q)\delta x + t^2 y + F(q) - q^2 h(\delta) \ge q(1-q)\delta x + t^2 y + F(q) - q^2\log 2$, and the same optimization over $y \in [0, x]$ yields $t^2 G_A \le \beta [q(1-q)\delta x + t^2 y]$ with $\beta = q K(G)/(1 - q K(G)) > q K(G)$. Hence $\rho(P) < 1 + \beta = (1 - qK(G))^{-1}$ holds strictly whenever
$$
\frac{2 e^{-A(q)}}{q^2} < K(G)\, \frac{F(q) - q^2\log 2}{q}. \tag{*}
$$

We prove both sides of $(*)$ are strictly monotone in opposite directions on $(0, 0.1]$:
1. *Left-hand side strictly increasing on $(0, 0.1]$:* Differentiating $A(q) = \frac{2(1-4q+4q^2)}{2q-q^2}$ directly yields
   $$
   A'(q) = -\frac{4(1-2q)(1+q)}{q^2(2-q)^2}.
   $$
   Hence
   $$
   \frac{d}{dq}\log\!\left(\frac{2 e^{-A(q)}}{q^2}\right) = -A'(q) - \frac{2}{q} = \frac{4(1-2q)(1+q) - 2q(2-q)^2}{q^2(2-q)^2}.
   $$
   For $q \in (0, 0.1]$, $4(1-2q)(1+q) \ge 3.2 > 0.8 \ge 2q(2-q)^2$, so the left-hand side of $(*)$ is strictly increasing on $(0, 0.1]$.
2. *Right-hand side strictly decreasing on $(0, 1/2)$:* Expanding $F(q) = (1-q^2)h(\frac{2q}{1+q}) - h(q)$ gives the exact identity
   $$
   \frac{F(q)}{q} = (1-2q)\log\frac{1}{q} - 2(1-q)\log 2 + \frac{1-q^2}{q}\log(1+q) + (1-q)\log(1-q). \tag{**}
   $$
   Differentiating term by term yields
   $$
   \left(\frac{F(q)}{q}\right)' = -2\log\!\left(\frac{1}{2q}\right) - \frac{\log(1+q)}{q^2} - \log(1-q^2).
   $$
   For all $q \in (0, 1/2)$, $-2\log(1/(2q)) < 0$, $\frac{\log(1+q)}{q^2} \ge \frac{1}{q} - \frac{1}{2} > \frac{3}{2}$, and $-\log(1-q^2) < \log(4/3) < 0.3$, so $(F(q)/q)' < 0$, and hence $(F(q) - q^2\log 2)/q = F(q)/q - q\log 2$ is strictly decreasing on $(0, 1/2)$.

Therefore, $(*)$ holds for **all** $q \in (0, q_0]$ ($q_0 \le 0.1$) as soon as it holds at the single endpoint $q = q_0$. Using the sound certified bound $C > 1.053568631$ (so $K > 0.050844937$) and $q_0 = 87/1000 = 0.087$, `code/verify_sum_diff_audit.py` certifies via exact rational/integer outward-rounded arithmetic (using $e^{A(q_0)} > \sum_{k=0}^{40} A(q_0)^k/k!$ and exact $\operatorname{atanh}$-series enclosures for $\log$):
$$
\frac{2 e^{-A(87/1000)}}{(87/1000)^2} < 0.0726528 < 0.0792919 < K_{\text{lb}} \frac{F(87/1000) - (87/1000)^2\log 2}{87/1000}.
$$
This proves $\rho(P) < (1 - qK)^{-1}$ for all $q \in (0, 0.087]$ and all $P \in \mathcal{P}_q$.

**Part (d) (Large-$q$ contrast).**
The witness `large_sum()` has integer weights summing to $100000$ with maximum weight $17978$ at index $268$, so it lies in $\mathcal{P}_{q_w}$ with $q_w = 1 - 17978/100000 = 0.82022$, and satisfies $\rho > C_{\text{lb}} = 1.053568631$. If $(1 - q_w K)^{-1} \ge \rho$, then $K \ge (1 - 1/C_{\text{lb}})/q_w > 0.06198939$, forcing $C = (1-K)^{-1} > 1.06608602$. Similarly, if $C$ were attained by some law $P^* \in \mathcal{P}_{q^*}$ with $q^* < 1$, then $\rho(P^*) = C > (1 - q^* K)^{-1}$ since $K > 0$ and $q^* < 1$. $\square$

---

### 3. Proof of Claim 3 (All-orders $1/L$ uniform expansion)

Fix $q \in (0, 1/4]$ and $P = (1-q)\delta_0 + q R \in \mathcal{P}_q$ with $m = H(R) \in [0, \infty)$ and $J = J(R) \in [0, \log 2]$. From $(**)$, write $F(q) = q(L + 1 - 2\log 2) + r_F(q)$, where
$$
\frac{r_F(q)}{q} = -2q L + 2q\log 2 + \left(\frac{1-q^2}{q}\log(1+q) - 1\right) + (1-q)\log(1-q).
$$
For all $q \in (0, 1/4]$:
- $q - q^2/2 \le \log(1+q) \le q$ implies $-q \le \frac{1-q^2}{q}\log(1+q) - 1 \le 0$;
- $0 \le -(1-q)\log(1-q) \le q$ (from $-\log(1-q) \le q/(1-q)$).
Hence $|r_F(q)| \le q^2(2L + 2\log 2 + 2) \le 5 q^2 L$ (since $L \ge \log 4 > 1.386$).

From Equation (1), write
$$
H(D) - H(S) = q A + \eta_1, \qquad \Delta_-(P) = q B + \eta_2,
$$
where $A = 2J$, $B = L + m + 1 - 2\log 2 + 2J$, and
$$
\eta_1 = -2q^2 J + q^2(\Delta_-(R) - \Delta_+(R)) + e_- - e_+, \qquad
\eta_2 = q^2(\Delta_-(R) - m) - 2q^2 J + r_F(q) + e_-.
$$
Using $0 \le J \le \log 2$, $0 \le \Delta_\pm(R) \le m$, and $0 \le e_\pm \le h(q^2) \le q^2(2L + 1)$, both remainders satisfy $|\eta_i| \le C_1 q^2(L + m)$ for an absolute constant $C_1$ (specifically $C_1 = 9$) uniformly over $q \in (0, 1/4]$ and $m \ge 0$.

For the denominator lower bound on $q \in (0, 1/4]$: since $F(q)/q$ is strictly decreasing on $(0, 1/2)$,
- on $q \in (0, 1/10]$, $F(q) \ge q(L + 1 - 2\log 2) - q^2(2L + 3.4) \ge \frac{1}{3} q L$;
- on $q \in [1/10, 1/4]$, $F(q)/q \ge 4 F(1/4) > 0.274$ while $L \le \log 10 < 2.31$, so $F(q) > \frac{1}{9} q L$.
Thus $\Delta_-(P) \ge q(1-q) m + F(q) \ge \frac{1}{9} q(L + m)$ uniformly on $(0, 1/4]$. Also $B \ge L + m + 1 - 2\log 2 \ge \frac{1}{2}(L + m)$ (since $L \ge \log 4 = 2\log 2$) and $0 \le A/B \le 2\log 2 / (\log 4) = 1$. Therefore,
$$
\left|(1 - \rho(P)) - \frac{A}{B}\right| = \left|\frac{qA + \eta_1}{qB + \eta_2} - \frac{A}{B}\right| \le \frac{|\eta_1|}{\Delta_-(P)} + \frac{A}{B}\frac{|\eta_2|}{\Delta_-(P)} \le 18 C_1 q = O(q)
$$
uniformly over all $q \in (0, 1/4]$ and all $P \in \mathcal{P}_q$. Finally, since $L + 1 - 2\log 2 \ge 1 > 0$, $\frac{2J}{L + m + 1 - 2\log 2 + 2J}$ is strictly increasing in $J \in [0, \log 2]$ and strictly decreasing in $m \ge 0$, so its maximum is $\frac{2\log 2}{L + 1}$ attained at $(J, m) = (\log 2, 0)$ (e.g. $R = \delta_1$). Thus $\inf_{P \in \mathcal{P}_q} \rho(P) = 1 - \frac{2\log 2}{L+1} + O(q)$. $\square$

---

### 4. Proof of Claim 4 (Exact third-order lower envelope and suboptimality of $P_2$)

**Step 4.1: Exact expansion for $P_2 = (1-q)\delta_0 + q\delta_1$.**
Direct expansion of $P_2$, $S_2 = (1-q)^2\delta_0 + 2q(1-q)\delta_1 + q^2\delta_2$, and $D_2 = ((1-q)^2 + q^2)\delta_0 + q(1-q)(\delta_1 + \delta_{-1})$ gives (using $\log(1 - 2q + 2q^2) = -2q + O(q^3)$):
- $H(P_2) = qL + q - \frac{1}{2}q^2 + O(q^3)$,
- $H(S_2) = 2qL + 2q(1-\log 2) + q^2(2\log 2 - 1) + O(q^3)$,
- $H(D_2) = 2qL + 2q - 2q^2 L - 2q^2 + O(q^3)$.
Hence $\Delta_+(P_2) = qL + q(1-2\log 2) + q^2(2\log 2 - \frac{1}{2}) + O(q^3)$, $\Delta_-(P_2) = q(L+1) - 2q^2 L - \frac{3}{2}q^2 + O(q^3)$, and
$$
1 - \rho(P_2) = \frac{2q\log 2 - 2q^2 L - q^2(2\log 2 + 1) + O(q^3)}{q(L+1) - 2q^2 L - \frac{3}{2}q^2 + O(q^3)} = \frac{2\log 2}{L+1} - 2q + \frac{2\log 2 + 1}{L} q + O\!\left(\frac{q}{L^2}\right).
$$
Also note from Equation (1) that $N_2 := H(D_2) - H(S_2) = 2q(1-q)\log 2 - h(q^2) + e_-(P_2)$ and $D_2 := \Delta_-(P_2) = F(q) + 2q(1-q)\log 2 + e_-(P_2)$, where $e_+(P_2) = h(q^2)$ (since $2 \notin \{0, 1\}$) and $e_-(P_2) = h(q^2) - p_0 h(q^2/p_0) = 2q^3 + O(q^4)$ with $p_0 = (1-q)^2 + q^2$.

**Step 4.2: Exact improvement of $P_3 = (1-q)\delta_0 + q(1 - q/2)\delta_1 + \frac{q^2}{2}\delta_2$.**
Here $R_3 = (1-q/2)\delta_1 + (q/2)\delta_2$ satisfies $J(R_3) = \log 2$ (disjoint from its reflection), $H(R_3) = h(q/2) = \frac{1}{2}qL + O(q)$, and $0 \le \Delta_\pm(R_3) \le H(R_3) = O(qL)$. In $D_3$, $(R_3 * R_3^-)(0) \ge (1-q/2)^2 = 1 - q + O(q^2)$, so $e_-(P_3) = O(q^3 L)$ (verified below in Step 4.3). In $S_3$, the unique atom where $N=2$ collides with $N \in \{0, 1\}$ is $k = 2$, where $N=1$ puts mass $2(1-q)\frac{q^2}{2} = q^2(1-q)$ and $N=2$ puts mass $q^2(1-q/2)^2 = q^2(1-q) + O(q^4)$. Hence
$$
e_+(P_2) - e_+(P_3) = H(\mathbf{1}_{\{N=2\}} \mid X_3 + X_3') = (2q^2 + O(q^3))\, h\!\left(\tfrac{1}{2} + O(q)\right) = (2\log 2) q^2 + O(q^3).
$$
Using Equation (1), $N_3 - N_2 = (2\log 2) q^2 + O(q^3 L)$ and $D_3 - D_2 = q(1-q) h(q/2) + O(q^3 L) = \frac{1}{2} q^2 L + O(q^2)$. Therefore,
$$
\rho(P_2) - \rho(P_3) = \frac{(N_3 - N_2) - \frac{N_2}{D_2}(D_3 - D_2)}{D_3} = \frac{(2\log 2) q^2 - \frac{2\log 2}{L}\cdot \frac{1}{2} q^2 L + O(q^2/L)}{q L(1 + O(L^{-1}))} = \frac{\log 2 + O(L^{-1})}{L} q.
$$

**Step 4.3: Matching universal lower bound over all $P \in \mathcal{P}_q$.**
Fix any $P = (1-q)\delta_0 + q R \in \mathcal{P}_q$ with $m = H(R)$, and write $N_P = H(D) - H(S)$, $D_P = \Delta_-(P)$.

*Case 1: $m \ge 8 q L^2$.* From Equation (1), $N_P \le 2q\log 2 + q^2 m + h(q^2) = 2q\log 2 + q^2 m + 2q^2 L + O(q^2)$, while $D_P \ge q(1-q)m + F(q) = q(L + m + 1 - 2\log 2) - O(q^2(L+m))$.
- If $m \ge L$, then $1 - \rho(P) = N_P/D_P \le \frac{2\log 2 + q(m+2L) + O(q)}{2L - O(qL)} \le \frac{\log 2}{L} + O(q) < 1 - \rho(P_2)$ for all small $q$.
- If $8 q L^2 \le m < L$, then $1 - \rho(P) \le \frac{2\log 2 + 3qL + O(q)}{L + m + 1 - 2\log 2 - O(qL)} \le \frac{2\log 2}{L + 1} - \frac{\log 2 \cdot m}{(L+1)^2} + 3q + O(q/L) \le \frac{2\log 2}{L+1} - (8\log 2 - 3) q + O(q/L) < \frac{2\log 2}{L+1} - 2q + O(q/L) = 1 - \rho(P_2)$ (since $8\log 2 - 3 \approx 2.545 > 2$).
Thus $\rho(P) > \rho(P_2)$ for all small $q$ whenever $m \ge 8 q L^2$.

*Case 2: $m < 8 q L^2$.* For small $q$, $m < \log 2$, so $R$ has a unique mode $r_0 \ne 0$ with $R(r_0) = 1 - \epsilon > 1/2$. By grouping, $m = H(R) \ge h(\epsilon) > \epsilon \log(1/\epsilon)$, which forces $\epsilon \le 16 q L$ for all sufficiently small $q$. Write $\alpha = \epsilon / q \in [0, 16 L]$ and $\eta_0 = R(-r_0) \in [0, \epsilon]$.

1. *Bounding $e_-(P)$:* Let $\gamma = (R*R^-)(0) = \sum_k R(k)^2 \ge (1-\epsilon)^2 \ge 1 - 2\epsilon$, and $p_0 = (1-q)^2 + q^2 \gamma = 1 - 2q + O(q^2)$. Dropping the nonnegative conditional entropy on $\{X - X' \ne 0\}$ gives
   $$
   e_-(P) \le h(q^2) - p_0 h\!\left(\frac{q^2\gamma}{p_0}\right) = 2q^2(1-\gamma)L + q^2(1-\gamma) + q^2\gamma\log\gamma - q^2\gamma\log p_0 + O(q^4) \le 4\epsilon q^2 L + O(q^3) = O(q^3 L^2) = o(q^2).
   $$
2. *Bounding $q^2(\Delta_-(R) - \Delta_+(R))$:* Its magnitude is at most $q^2 m \le 8 q^3 L^2 = o(q^2)$.
3. *Bounding $H(\mathbf{1}_{\{N=2\}} \mid X+X') = h(q^2) - e_+(P)$:* Let $a_k = 2q(1-q)R(k)$ and $b_k = q^2(R*R)(k)$ for $k \ne 0$. Split the sum over $k \in \mathbb{Z}$ into three parts:
   - *$k = 0$:* Here $r_0' := (R*R)(0) = 2(1-\epsilon)\eta_0 + \sum_{j \ne \pm r_0} R(j)R(-j) \le 2\eta_0 + \epsilon^2$ and $S(0) = (1-q)^2 + q^2 r_0' \le 1$. By $h(u) \le u(\log(1/u) + 1)$ and subadditivity of $u \mapsto u\log(1/u)$ on $[0, 1/e]$,
     $$
     S(0) h\!\left(\frac{q^2 r_0'}{S(0)}\right) \le q^2 r_0'\!\left(2L + 1 + \log\frac{1}{r_0'}\right) \le 2q^2 \eta_0\!\left(2L + 1 + \log\frac{1}{2\eta_0}\right) + O(q^4 L^3).
     $$
     Meanwhile, writing $J(R) = \log 2 - \frac{1}{2}\sum_k (R(k)+R(-k)) h(\frac{R(k)}{R(k)+R(-k)})$ and keeping only $k = \pm r_0$,
     $$
     \log 2 - J(R) \ge (1-\epsilon+\eta_0)\, h\!\left(\frac{\eta_0}{1-\epsilon+\eta_0}\right) \ge \eta_0 \log\frac{1-\epsilon}{\eta_0}.
     $$
     Since $\eta_0 \le 16 q L$, we have $\log\frac{1-\epsilon}{\eta_0} \ge (1-o(1))L$ and $\log\frac{1}{2\eta_0} \le \log\frac{1-\epsilon}{\eta_0} + O(1)$, so with $\delta_J := 2q(1-q)(\log 2 - J(R))$ and $\rho(P_2) = 1 - o(1)$,
     $$
     2q^2 \eta_0\!\left(2L + 1 + \log\frac{1}{2\eta_0}\right) \le O(q) \cdot \delta_J \le \rho(P_2)\, \delta_J
     $$
     for all sufficiently small $q$.
   - *$k = r_0$:* Since $0 \notin \operatorname{supp}(R)$, any pair $(j, r_0 - j)$ in $\operatorname{supp}(R)^2$ satisfies $j \ne r_0$ and $r_0 - j \ne r_0$, so $(R*R)(r_0) \le \epsilon^2$. Hence $b_{r_0} \le q^2\epsilon^2$ and $a_{r_0} \le 2q$, giving
     $$
     (a_{r_0} + b_{r_0})\, h\!\left(\frac{b_{r_0}}{a_{r_0}+b_{r_0}}\right) \le b_{r_0}\!\left(\log\left(1 + \frac{a_{r_0}}{b_{r_0}}\right) + 1\right) \le q^2\epsilon^2\!\left(\log\left(1 + \frac{2}{q\epsilon^2}\right) + 1\right) = O(q^4 L^3) = o(q^2).
     $$
   - *$k \notin \{0, r_0\}$:* We have $\sum_{k \notin \{0, r_0\}} b_k \le q^2$ and $\sum_{k \notin \{0, r_0\}} a_k \le 2q(1-q)\epsilon \le 2q\epsilon$. Define $f(x) = (1+x)\log(1+x) - x\log x$ for $x \ge 0$ (so $(a+b)h(\frac{b}{a+b}) = b f(a/b)$). Since $f'(x) = \log(1 + 1/x) > 0$, $f''(x) = -\frac{1}{x(1+x)} < 0$, and $\frac{\partial}{\partial b}[b f(a/b)] = \log(1 + a/b) > 0$, Jensen's inequality gives
     $$
     \sum_{k \notin \{0, r_0\}} b_k f\!\left(\frac{a_k}{b_k}\right) \le q^2 f\!\left(\frac{2\epsilon}{q}\right) = q^2 f(2\alpha).
     $$

Combining these estimates in $\rho(P_2) - \rho(P) = \frac{(N_P - N_2) - \frac{N_2}{D_2}(D_P - D_2)}{D_P}$:
- The $\delta_J$ coefficient in the numerator is $-1 + \frac{N_2}{D_2} = -\rho(P_2)$, which absorbs the $k=0$ collision term $2q^2\eta_0(2L + 1 + \log\frac{1}{2\eta_0})$.
- For the $H(R)$ term, since $\alpha \le 16 L$, we have $H(R) \ge h(\alpha q) \ge \alpha q (L - \log\alpha) \ge \alpha q (L - \log(16 L)) = (1 - o(1))\alpha q L$, and $\frac{N_2}{D_2} = (1 - O(L^{-1}))\frac{2\log 2}{L}$.
Thus, for some sequence $\delta_L = o(1)$ depending only on $q$,
$$
(N_P - N_2) - \frac{N_2}{D_2}(D_P - D_2) \le q^2\big[f(2\alpha) - 2(1 - \delta_L)\alpha\log 2\big] + o(q^2).
$$
Setting $x = 2\alpha \ge 0$, the concave function $x \mapsto f(x) - (1-\delta_L)(\log 2)x$ is maximized where $f'(x) = \log(1 + 1/x) = (1-\delta_L)\log 2$, i.e. $1 + x^* = \frac{2^{1-\delta_L}}{2^{1-\delta_L} - 1} = 2 + O(\delta_L)$. Since $f(x) - x f'(x) = \log(1+x)$ identically, the maximum value is $\log(1 + x^*) = \log 2 + O(\delta_L)$. Finally, $D_P \ge F(q) = qL(1 - O(L^{-1}))$, so
$$
\rho(P_2) - \rho(P) \le \frac{\log 2 + o(1)}{L} q.
$$
Matching with Step 4.2 completes the proof of Claim 4. $\square$

## Verification

Run from the repository root:
1. `python3 -B attempts/sum-difference-entropy-ratio/code/scheduled_ratios.py` and `python3 -B attempts/sum-difference-entropy-ratio/code/concentrated_ratios.py` and `python3 -B attempts/sum-difference-entropy-ratio/code/opus_linli_mixture.py` — all exit 0.
2. `python3 -B attempts/sum-difference-entropy-ratio/code/verify_sum_diff_audit.py` — independent verification script that:
   - Demonstrates the line-63 inward-rounding bug in `code/scheduled_ratios.py` on all three difference-dominant laws (`small`, `full`, `full_mean`) plus a synthetic counterexample where the line-63 formula is strictly below the true ratio.
   - Re-certifies all four 9-digit intervals at 50-bit exact integer precision using sound endpoint maximization $\max((S-h)/(d-h), (S-H)/(d-H))$.
   - Certifies the single-endpoint inequality $(*)$ at $q_0 = 87/1000$ via exact rational arithmetic (`Fraction`, 40-term `exp` lower bound, 40-term `atanh` log intervals): sound LHS $\le 0.0726527708 < 0.0792919621 \le$ sound RHS (margin $+0.0066391913 > 0$).
   - Certifies `large_sum()` max atom $= 8989/50000$ ($q_w = 0.82022$) and implied $c_{\max} > 1.06608602$ if $(1-qK)^{-1}$ held at $q_w$.
   - Verifies Claim 3's uniform $O(q)$ error across 6 tail families (point mass, 3-point, uniform, near-symmetric, truncated geometric, Zipf) at $q \in \{0.25, 0.1, 10^{-2}, 10^{-3}, 10^{-6}\}$ using 80-digit `Decimal` arithmetic (max observed error $/q = 1.8421$).
   - Verifies Claim 4's asymptotics at $q = 10^{-4}, 10^{-8}, 10^{-16}, 10^{-32}$ in 80-digit `Decimal` arithmetic: $(r_2 - r_3)L/q$ progresses $0.583575 \to 0.633991 \to 0.662469 \to 0.677519 \to \log 2 = 0.693147$, matching $\mathrm{Poisson}(-\log(1-q))$ to 6 digits by $q = 10^{-8}$.
   - Spot-checks Claim 2's strict upper bound at $q \in \{0.01, 0.05, 0.08, 0.087\}$.

The problem has `lean_status: pending` and no paired frozen Lean statement; no Lean 4 formalization was attempted here.

## Publication Triage (IEEE T-IT Rubric)

### A. `2026-12-13-codex-scheduled.md` alone (even with the present sharpenings)
- **Correctness:** `5/5` (all proofs verified, certificate rounding bug fixed, exact rational verification passes).
- **Novelty:** `3.5/5` (new sharp concentrated-atom upper/lower envelopes and strict suboptimality of two-point laws via Poisson matching; not present in Madiman–Kontoyiannis 2018, Abbe–Li–Madiman 2017, Makkuva–Wu 2018, or Li–Gavalakis–Kontoyiannis 2025).
- **Significance:** `2.5/5` (does not improve the unrestricted bounds $1/2 \le c_{\min} \le c_{\max} \le 2$, and the upper envelope expresses $\sup_{\mathcal{P}_q}\rho$ in terms of the still-unknown $c_{\max}$).
- **Exposition:** `4/5`.
- **Strongest Case for Rejection:** Neither universal endpoint ($1/2$ or $2$) is resolved or quantitatively tightened; a referee could view the concentrated-atom regime $q \le 0.087$ as a specialized perturbative calculation whose upper envelope merely recycles the unknown constant $c_{\max}$.
- **Verdict (standalone):** **Hold / Do Not Paper** as a standalone manuscript.

### B. Unified multi-attempt package (`2026-12-12-codex-scheduled.md` + `2026-12-12-codex-new-r1-e.md` + `2026-12-12-claude-opus-5-5-linli-transfer-obstruction.md` + `2026-12-13-codex-scheduled.md` + present sharpenings)
- **Correctness:** `5/5` (all core theorems audited line by line; `scheduled_ratios.py` rounding bug identified and fixed; exact rational certificates pass).
- **Novelty:** `4/5` (combines four genuinely new ingredients: (1) the affine-slice combinatorial equivalence for both typical and full opposite sumsets via coupling maximization, (2) the $N^{1.712196}$ quasi-Sidon sumset exponent strictly beating Cutler–Pebody–Sarkar's $1.7354 + \epsilon$, (3) the exact mixture obstruction explaining why Lin–Li (2026) / Bloom's set-theoretic sharpness fails to transfer to entropy, and (4) the sharp concentrated-atom phase diagram for $0 < q \le 0.087$ and exact third-order Poisson-matched lower envelope).
- **Significance:** `3.5/5` (clears the *IEEE T-IT* Correspondence / Note bar cleanly, especially through the combinatorial equivalence + record sumset exponent + Lin–Li transfer obstruction, though short of a Full Paper while $c_{\max}$ and $c_{\min}$ remain open).
- **Exposition:** `4/5` (unifies cleanly into a 10–12 page Correspondence/Note with routine interval arithmetic in an appendix).
- **Strongest Case for Rejection:** The headline open problem ($c_{\max} = 2$? $c_{\min} = 1/2$?) remains wide open, with a large numerical gap ($[1.0536, 2]$ and $[0.5, 0.7117]$), and parts of the package are structural/negative results rather than new universal bounds. To survive an adversarial *IEEE T-IT* referee, the manuscript must lead with the affine-slice equivalence + $1.712196$ sumset record + Lin–Li obstruction, verify the exact published/latest statement of Cutler–Pebody–Sarkar's $1.7354$ bound, and satisfy the repository's Lean 4 gate (`lean/InfoTheory/PaperProofs/`) for its analytic theorems.
- **Verdict (unified package):** **Note Preprint** (do not attempt a Full Paper without a breakthrough on the unrestricted constants; do not paper `2026-12-13-codex-scheduled.md` alone).

## Dead ends

1. **Pushing $q_0$ well past $0.091$ via finer Pinsker / binary Jensen–Shannon bounds.** Replacing $J(S) \ge A(q) t^2$ with the sharp binary JS bound $(2q-q^2)[\log 2 - h(\frac{1-\tau}{2})]$, improving the TV lower bound to $\mathrm{TV}(S, S^-) \ge q\delta(2-4q+q\delta)$ (using $\mathrm{TV}(R*R, R^-*R^-) \le \delta(2-\delta)$), and retaining the previously discarded $2q(1-q)J(R) \ge 2q(1-q)[\log 2 - h(\frac{1-\delta}{2})]$ in $\Delta_-(P)$ only shifts the threshold marginally from $q_0 = 0.087$ to $q_0 \approx 0.0910$. The precise obstruction occurs at intermediate $\delta \approx 0.25$: the mixing bound $h(q^2\delta^2) \sim q^2\delta^2 \log(1/(q^2\delta^2))$ carries a logarithmic factor in $1/\delta$, whereas any global TV-based lower bound on $J(S)$ scales quadratically as $O(q\delta^2)$ because $\mathrm{TV}(S, S^-)$ dilutes asymmetric mass over the full off-zero mass $w \approx 2q$. Beating $q_0 \approx 0.091$ requires coupling $J(S)$ directly to the overlap between $\overline{A*A}$ and $M$ inside $I(E_{\bar S}; \bar S)$, rather than bounding $I(E_{\bar S}; \bar S) \le h(t^2)$ and $J(S)$ separately.
2. **Attempting to exceed $(1 - q K_w)^{-1}$ at moderate $q \le 0.5$ by rescaling `large_sum()`.** Separating the mass-$0.17978$ atom at $268$ from the remainder of `large_sum()` and reweighting it to $1 - q$ gives $\rho \approx 1.00057 < (1 - 0.5 K_w)^{-1} \approx 1.02609$ at $q = 0.5$ (and only surpasses $(1 - q K_w)^{-1}$ around $q \ge 0.7$, peaking at $q_w = 0.82022$). Thus whether $\sup_{\mathcal{P}_q}\rho(P) = (1-qK)^{-1}$ fails before $q = 1/2$ remains open.
3. **Proving $\rho(P) \le 1$ on arbitrary fixed finite support at small $q$ via the global Pinsker argument.** Although a local second-order perturbation around any symmetric law $P_0 = (1-q)\delta_0 + q B$ on a fixed finite group $G$ gives negative quadratic form for small $q$ (and 2000 random trials on $\{-4,\dots,4\}$ at $q = 10^{-3}$ all had $H(S) < H(D)$), the global bound $H(S) - H(D) \le t^2 G_A + 2 e^{-A(q)}$ leaves a positive $2 e^{-A(q)}$ remainder coming from the same small-$\delta$ decoupling of $h(t^2)$ and $J(S)$.

## References

- Prior attempts consulted and audited:
  - `2026-12-12-codex-new-r1-e.md` (prime-cyclic covering criterion, endpoint non-attainment obstructions, initial finite witnesses)
  - `2026-12-12-codex-scheduled.md` (certified witnesses $c_{\max} > 1.05356863$ and $c_{\min} < 0.71165212$, affine-slice equivalence, $N^{1.712196}$ quasi-Sidon sumset bound; `code/scheduled_ratios.py`)
  - `2026-12-12-claude-opus-5-5-linli-transfer-obstruction.md` (exact mixture identity showing Lin–Li / Bloom transfer fails; Makkuva–Wu citation; `code/opus_linli_mixture.py`)
  - `2026-12-13-codex-scheduled.md` (concentrated-atom upper envelope on $q \le 10^{-3}$ and first-order lower envelope; `code/concentrated_ratios.py`)
- Primary literature checked (via web search summaries and cited versions):
  - A. Lapidoth and G. Pete, "On the entropy of the sum and of the difference of independent random variables," *Proc. IEEEI*, 2008.
  - T. Tao, "Sumset and inverse sumset theory for Shannon entropy," *Combin. Probab. Comput.*, 2010.
  - M. Madiman and I. Kontoyiannis, "The entropies of the sum and the difference of two IID random variables are not too different," *Proc. IEEE ISIT*, 2010; and "Entropy bounds on abelian groups and the Ruzsa divergence," *IEEE Trans. Inf. Theory*, vol. 64, no. 1, 2018 (arXiv:1508.04089).
  - E. Abbe, J. Li, and M. Madiman, "Entropies of weighted sums in cyclic groups and an application to polar codes," *Entropy*, 19(9):235, 2017.
  - A. V. Makkuva and Y. Wu, "Equivalence of additive-combinatorial linear inequalities for Shannon entropy and differential entropy," *IEEE Trans. Inf. Theory*, 2018 (arXiv:1601.07498).
  - R. Li, L. Gavalakis, and I. Kontoyiannis, "Entropic additive energy and entropy inequalities for sums and products," arXiv:2506.20813, 2025.
  - J. Cutler, L. Pebody, and A. Sarkar, "Sums, differences and dilates," preprint, 2024/2026.
  - H. Lin and S. Li, "Settling the optimal exponent relating sumsets and difference sets," arXiv:2607.27199, 2026.
- Novelty check: Web searches covering Madiman–Kontoyiannis, Makkuva–Wu, Lapidoth–Pete, Abbe–Li–Madiman, Li–Gavalakis–Kontoyiannis, Cutler–Pebody–Sarkar, and Lin–Li found no prior concentrated-atom sharp upper envelope $(1-qK)^{-1}$, no prior all-orders $1/L$ lower-envelope expansion, and no prior proof of strict suboptimality of two-point laws / Poisson-matched three-point optimality in $\mathcal{P}_q$.

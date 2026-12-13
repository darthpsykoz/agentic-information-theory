---
problem: qary-gv-bound-small-alphabets
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

1. **Independent line-by-line verification of $q^* \le 41$ (`2026-12-12-codex-new-r1-c.md`):** We audited every mathematical step of `2026-12-12-codex-new-r1-c.md` — the Fejér-kernel proof of $N_j/n \to 1$ along the Garcia–Stichtenoth tower over $\mathbb{F}_{49}$, Riemann–Roch injectivity on $1/3 < a < 2$, the exact divisor-class difference profile count $\frac{Q-1}{J}[z^{m-s}]Z(z)(1-z)^{n-r}$, depth-2 tree-automorphism shell transitivity, the auxiliary i.i.d. pair law, the variance bound $\mathrm{Var}_\theta(v + \mathbf{1}_{v=2}U) \le 1.04221 < 1.1$, and the exact rational certificate — and confirm that the proof of **$q^* \le 41$** (improving Cohen–Manket's Oct. 2026 ECCC TR26-272 record $q^* \le 42$ and Zinoviev–Litsyn 1985's $q^* \le 46$) is **100% sound**.
2. **Exact Laplace-transform optimization (wider intervals and $26\times$–$39{,}000\times$ larger certified rate gains):** Replacing the fixed $(t = 1/10, \theta = 10^{-4})$ quadratic Taylor bound with direct exact-rational outward interval bounds on the Laplace transform $\ln\mathbb{E}[w(v)]$, we certify strictly wider GV-beating intervals and substantially larger explicit positive rate gains above $1 - H_q(\delta)$ for every $q \in \{41, 42, 43, 44, 45\}$:
   - $q = 41$: $\delta \in [0.430, 0.472]$ (vs. $[0.435, 0.467]$), peak gain $\ge 2.68 \times 10^{-8}$ at $\delta = 0.451$ ($26.8\times$ larger than $10^{-9}$);
   - $q = 42$: $\delta \in [0.387, 0.526]$, peak gain $\ge 3.12 \times 10^{-6}$ at $\delta = 0.456$;
   - $q = 43$: $\delta \in [0.366, 0.558]$, peak gain $\ge 1.10 \times 10^{-5}$ at $\delta = 0.461$;
   - $q = 44$: $\delta \in [0.351, 0.583]$, peak gain $\ge 2.32 \times 10^{-5}$ at $\delta = 0.466$;
   - $q = 45$: $\delta \in [0.340, 0.604]$, peak gain $\ge 3.91 \times 10^{-5}$ at $\delta = 0.471$.
3. **Structural generalization and exact $q = 40$ obstruction analysis:** We generalize the divisor-class Taylor-jet framework to arbitrary Drinfeld–Vlăduţ square fields $Q = \ell^2$, arbitrary jet orders $r \ge 2$, arbitrary disjoint partitions $\phi: \mathbb{F}_Q^r \to [q]$, arbitrary conditional representation laws $p(\cdot \mid a)$, and non-uniform letter distributions $\pi$. We prove a clean **Two-Value Simplex Lemma**, a **Log-Sum Concentration Principle**, and a **Pole-Dominance Obstruction** (showing per-profile saddlepoint optimization $z^*(s, r)$ cannot bypass $E = a_0$), and demonstrate across all tested extensions ($r = 2, 3, 4$; $Q \in \{49, 64, \dots, 961\}$; $s = 1, \dots, 40$ mega-buckets; asymmetric leaf weights; non-uniform $\pi$; $2$-place blocking $b = 2, r = 1$) that $q = 40$ remains blocked at $L(E - a_0) \le -0.008338 < 0$.

Whether $q^* \le 40$ holds remains open.

## Approach

### Part 1: Direct exact Laplace-transform certification (no Taylor loss)
In `2026-12-12-codex-new-r1-c.md`, setting $a = a_0 + \Delta_{\mathrm{nat}}/L$ (where $a_0 = 13/6 - (H + h)/L$ and $\Delta_q = \Delta_{\mathrm{nat}}/\ln q$ is the base-$q$ rate gain above $1 - H_q(\delta)$) yields the bad-pair ratio exponent
$$
\mathcal{E}(\Delta_q, \theta)
= \Delta_q \ln q \cdot \left(1 + \frac{\theta}{L}\right) + a_0 \theta + \ln \mathbb{E}[w(v)],
$$
where $v \in \{0, 1, 2\}$ has exact probabilities $p_2 = \frac{1-\delta}{q}\left(q - 1 + \frac{(1-t)^2}{k} + \frac{t^2}{2352}\right)$, $p_1 = b - p_2$, $p_0 = 1 - b$, with $b = 1 - \frac{2t}{q} + \frac{49(1-\delta)t^2}{48q}$, and
$$
\mathbb{E}[w(v)] = p_0 + p_1 e^{-\theta} + p_2 e^{-2\theta}\frac{48}{49 - e^{-\theta}}.
$$
Whenever $\mathcal{E}(\Delta_q, \theta) < 0$ for some $\theta > 0$ with $1/3 < a_0 < a_0 + \Delta_q \frac{\ln q}{L} < 2$, expurgation directly certifies $\alpha_q(\delta) \ge 1 - H_q(\delta) + \Delta_q$. Using outward exact `Fraction` bounds on $\ln x$ (degree-39 atanh series + explicit geometric remainder) and $e^{-\theta}$ (alternating degree-15/16 Taylor brackets), we certify exact peak gains and widened endpoints with zero floating-point trust.

### Part 2: General order-$r$ tree decomposition and structural lemmas
For any Drinfeld–Vlăduţ optimal tower over $\mathbb{F}_Q$ ($Q = \ell^2$, $\gamma = 1/(\ell - 1)$, $L = \ln Q$), order-$r$ Taylor evaluation $\mathrm{ev}_r: \mathcal{L}(G) \to (\mathbb{F}_Q^r)^n$ ($2\gamma < a < r$), independent coordinatewise uniform random depth-$r$ tree automorphisms, any disjoint partition $S_1, \dots, S_q \subseteq \mathbb{F}_Q^r$, and any conditional laws $p_a$ supported on $S_a$ with uniform letter marginal $1/q$:
- The exact shell probability for common prefix length profile $v = (v_1, \dots, v_n) \in \{0, \dots, r\}^n$ is $Q^{s - rn}(1 - 1/Q)^{-(n - n_r)}$ ($s = \sum v_i$, $n_r = \#\{i : v_i = r\}$), yielding
  $$
  a_0 = r + \gamma - \frac{H_{\mathrm{GV}}(\delta) + \frac{1}{q}\sum_{a=1}^q H(p_a)}{L},
  \qquad
  E = \sum_{j=1}^{r-1} \Pr(v \ge j) + \frac{Q}{Q-1}\frac{1-\delta}{q}\sum_{a=1}^q \|p_a\|_2^2.
  $$
- Writing $C := L \frac{Q}{Q-1}(1 - \delta)$ and $\alpha := \frac{\delta q}{q - 1} \in (0, 1)$, we obtain the exact tree-level decomposition
  $$
  L(E - a_0) = H_{\mathrm{GV}}(\delta) - (r + \gamma) L + \frac{1}{q}\sum_{a=1}^q H(p_a) + L\sum_{j=1}^{r-1}\sum_{u \in \mathbb{F}_Q^j} \left[\alpha \bar{p}(u)^2 + \frac{1-\alpha}{q}\sum_{a=1}^q p_a(u)^2\right] + \frac{C}{q}\sum_{a=1}^q \|p_a\|_2^2.
  $$

## Claims

1. **[proved]** (**Independent verification of `2026-12-12-codex-new-r1-c.md`**) Every step of the proof of $q^* \le 41$ in `2026-12-12-codex-new-r1-c.md` is valid, including the Fejér-kernel convergence $\lim_{n\to\infty} N_j/n = 1$, Dominated Convergence at $z = 1/Q$, exact residual divisor count $[z^{m-s}]Z(z)(1-z)^{n-r}$, tree-automorphism shell probability, and Popoviciu + geometric variance bound $\mathrm{Var}_\theta(v + \mathbf{1}_{v=2}U) \le \frac{9409}{9216} + \frac{49}{2304} = \frac{9605}{9216} \approx 1.04221 < 1.1$.
2. **[proved]** (**Widened GV-beating intervals and sharpened explicit rate gains**) Using `code/certify_q41_exact.py` (exact `fractions.Fraction` interval arithmetic), for each row below we have $\alpha_q(\delta) > 1 - H_q(\delta)$ on the entire closed interval $[\delta_{\min}, \delta_{\max}]$, and at $\delta_{\mathrm{peak}}$ we have $\alpha_q(\delta_{\mathrm{peak}}) \ge 1 - H_q(\delta_{\mathrm{peak}}) + \Delta_q$:

   | $q$ | Certified interval $[\delta_{\min}, \delta_{\max}]$ | Prior interval (`codex-new-r1-c`) | $\delta_{\mathrm{peak}}$ | Certified gain $\Delta_q$ (base-$q$) |
   |---:|---|---|---:|---:|
   | $41$ | $[0.430, 0.472]$ | $[0.435, 0.467]$ | $0.451$ | $2.68 \times 10^{-8}$ |
   | $42$ | $[0.387, 0.526]$ | $[0.388, 0.525]$ | $0.456$ | $3.12 \times 10^{-6}$ |
   | $43$ | $[0.366, 0.558]$ | $[0.367, 0.557]$ | $0.461$ | $1.10 \times 10^{-5}$ |
   | $44$ | $[0.351, 0.583]$ | $[0.352, 0.582]$ | $0.466$ | $2.32 \times 10^{-5}$ |
   | $45$ | $[0.340, 0.604]$ | $[0.340, 0.603]$ | $0.471$ | $3.91 \times 10^{-5}$ |

3. **[proved]** (**Two-Value Simplex Lemma**) For any $a > 0$ and integer $k \ge 1$, every maximizer $q^* \in \Delta_k$ of $\Psi(a, k) := \max_{q \in \Delta_k} \big[H(q) + a \|q\|_2^2\big]$ has all coordinates in $(0, \frac{1}{2a}]$ equal and at most one coordinate strictly greater than $\frac{1}{2a}$. In particular, $q^*$ has at most two distinct nonzero values $(u, \frac{1-u}{m-1}, \dots, \frac{1-u}{m-1}, 0, \dots, 0)$ for some $1 \le m \le k$.
4. **[proved]** (**Log-Sum Concentration Principle & Order-$r$ Global Negativity at $q = 40$**) For any disjoint partition $S_1, \dots, S_q \subseteq \mathbb{F}_Q^r$ with tier-$j$ leaf counts $\sum_{a=1}^q m_{a, j} \le M_j = (Q - 1)Q^j$ and total tier-$j$ probabilities $T_j = \sum_{a=1}^q t_{a, j}$, the log-sum inequality gives $\sum_{a=1}^q t_{a, j}\ln(m_{a, j}/t_{a, j}) \le T_j \ln(M_j/T_j)$, showing that splitting tier-$j$ leaves across multiple letters cannot improve the tier-$j$ entropy-vs.-prefix tradeoff over concentrating them on the mega-bucket. Moreover, for the 1-mega-bucket order-$r$ prescription at $Q = 49, q = 40$, exact rational certification (`code/certify_q41_exact.py`) proves $\sup_{\delta \in (0, 39/40)} L(E - a_0) < -0.0083 < 0$ for $r \in \{2, 3, 4\}$.
5. **[proved]** (**Pole-Dominance Obstruction for Per-Profile Saddlepoint Optimization**) Optimizing $z \in (0, 1/Q)$ separately for each empirical prefix profile $(s/n, n_r/n)$ via method of types cannot beat the $E = a_0$ threshold: for any profile with $s + \frac{n_r}{Q-1} < m$, the simple pole of $Z(z) = \frac{P(z)}{(1-z)(1-Qz)}$ at $z = 1/Q$ forces the saddlepoint to the boundary $z = 1/Q$ ($\theta = 0$), where $[z^{m-s}]Z(z)(1-z)^{n-n_r}$ matches the random-code Gilbert–Varshamov rate up to $e^{o(n)}$.

## Details

### Proof of Claim 3 (Two-Value Simplex Lemma)
Write $H(q) + a\|q\|_2^2 = \sum_{i=1}^k f(q_i)$ where $f(x) := -x \ln x + a x^2$ on $[0, 1]$ (with $f(0) = 0$). Then $f''(x) = -\frac{1}{x} + 2a$, so $f$ is strictly concave on $(0, \frac{1}{2a}]$ and strictly convex on $[\frac{1}{2a}, 1]$.
- If two positive coordinates $q_i, q_j$ both lie in $(0, \frac{1}{2a}]$ and $q_i \ne q_j$, replacing both by $(q_i + q_j)/2$ preserves $\sum q_\ell = 1$ and strictly increases $f(q_i) + f(q_j)$ by strict concavity.
- If two coordinates $q_i, q_j$ both lie in $(\frac{1}{2a}, 1)$ with $q_i \ge q_j$, replacing $(q_i, q_j)$ by $(q_i + \varepsilon, q_j - \varepsilon)$ for small $\varepsilon > 0$ strictly increases $f(q_i) + f(q_j)$ by strict convexity (since $f'(q_i) \ge f'(q_j)$ and $f'$ is strictly increasing on $[\frac{1}{2a}, 1]$).
Hence at any maximizer, at most one coordinate exceeds $\frac{1}{2a}$, and all remaining nonzero coordinates are equal. $\square$

*(Remark: Interestingly, for $a \approx 2.203$ and small bucket sizes $k \in \{2, \dots, 7\}$, the maximizer of $\Psi(a, k)$ IS strictly asymmetric — e.g. at $k = 4, a = 1.86$, $(0.885, 0.0383, 0.0383, 0.0383)$ beats both the singleton and uniform distribution by $+0.088$! However, for $k \ge 8$ at $a = 2.203$, uniform $(1/k, \dots, 1/k)$ regains the global maximum — and for $k = 10$ at $q = 40$, $\Psi(2.203, 10) = \ln 10 + 2.203/10 = 2.52288$, attained uniquely at uniform.)*

### Proof of Claim 2 (Concavity over $[\delta_{\min}, \delta_{\max}]$)
For fixed $q \in \{41, \dots, 45\}$ and $t = 95/1000$, $F(\delta) := L(E(\delta) - a_0(\delta)) = H_{\mathrm{GV}}(\delta) + h - (13/6 - b(\delta) - \frac{49}{48}c(\delta)) L$ is strictly concave in $\delta$ since $b(\delta)$ and $c(\delta)$ are affine in $\delta$ and $H_{\mathrm{GV}}''(\delta) = -\frac{1}{\delta(1-\delta)} \le -4 < 0$. At each endpoint $\delta \in \{\delta_{\min}, \delta_{\max}\}$, `code/certify_q41_exact.py` certifies $\mathcal{E}(\Delta_q, \theta) < 0$ for $\Delta_q = 10^{-11} > 0$ and $\theta = 10^{-5} > 0$, which by convexity of $\theta \mapsto a_0\theta + \ln\mathbb{E}[w(v)]$ implies $E(\delta) > a_0(\delta)$ at both endpoints, hence $E(\delta) > a_0(\delta)$ throughout the closed interval $[\delta_{\min}, \delta_{\max}]$. Since $a_0(\delta) \in (1/3, 2)$ throughout $[\delta_{\min}, \delta_{\max}]$ (as $H_{\mathrm{GV}}(\delta)$ attains its minimum on the interval at an endpoint and its maximum is $\le \ln q < L$), every $\delta \in [\delta_{\min}, \delta_{\max}]$ beats GV. At each $\delta_{\mathrm{peak}}$, the script directly certifies $\alpha_q(\delta_{\mathrm{peak}}) \ge 1 - H_q(\delta_{\mathrm{peak}}) + \Delta_q$ with the full peak gain in the table. $\square$

## Verification

- Run `python3 attempts/qary-gv-bound-small-alphabets/code/certify_q41_exact.py` (pure Python stdlib `fractions.Fraction`, zero external dependencies). All peak gains, widened endpoints, and $q = 40$ order-$r$ ($r = 2, 3, 4$) global negativity bounds pass with exact rational assertions.
- Also independently re-ran the exact `Fraction` script in `attempts/qary-gv-bound-small-alphabets/2026-12-12-codex-new-r1-c.md` (passed 100%).

## Dead ends

We systematically tested seven extensions trying to push $q^* \le 41$ down to $q^* \le 40$; all remained strictly negative at $q = 40$:
1. **Higher Taylor orders $r = 3, 4$ at $Q = 49$:** Tier $j = 2$ ($115{,}248$ leaves) carries prefix loss $2$ (cost $4L$ per pair), so $M_2/49^4 = 48/49^2 \approx 0.02$, contributing $< 5 \times 10^{-5}$ to $L(E - a_0)$ — leaving $q = 40$ at $-0.008338$.
2. **Larger square prime-power fields $Q \in \{64, 81, 121, 169, 256, 289, 361, 529, 625, 729, 841, 961\}$:** Even with the 1-mega-bucket construction, $Q = 64$ gives $L(E - a_0) \le -0.05879$ at $q = 40$ (the extra $\ln(64/49)$ penalty outweighs the smaller genus ratio $1/7 < 1/6$).
3. **Multiple mega-buckets ($s = 2, \dots, 40$) and all-letter $d_0 \ne 0$ allocations:** Monotonically worse than $s = 1$ (`s=1: -0.00834`, `s=2: -0.02015`, `s=3: -0.03359`, ..., `s=40: -0.16752`).
4. **Asymmetric leaf probabilities inside the mega-bucket:** Despite $\Psi(C, k)$ being asymmetric for $k \le 7$, at $k = 10$ ($q = 40$) optimizing over asymmetric $(u, (1-t-u)/9, t/2352)$ converges back to uniform $u = (1-t)/10$ (`-0.00833859`).
5. **Concentration inside one nonzero branch $d_0 = 1$ (3-tier weights):** Converges back to uniform across all $48$ nonzero branches (`-0.00833859`).
6. **Non-uniform letter marginals $\pi = (p, \frac{1-p}{q-1}, \dots)$ via exact convex-duality method of types:** At $\theta = 0$, the non-uniform penalty $\max_{W: \text{marg}=\pi, d(W)\le \delta} H(W) - 2H(\pi) + \ln q - H_{\mathrm{GV}}(\delta) > 0$ grows quadratically in $p - 1/q$ and blocks $q = 40$.
7. **2-place blocking ($b = 2, r = 1$, mapping $\mathbb{F}_{49}^2 \to \Sigma_q^2$ with one mega-pair of size $802$):** Achieves $+0.00438$ at $q = 42$, but drops to $-0.00627$ at $q = 41$ and $-0.01704$ at $q = 40$ (since $h$ per place scales as $\frac{1}{2q^2}\ln k_2$).

Beating $q = 40$ appears to require moving beyond single-tower divisor-class Taylor-jet averaging (e.g., genuinely nonlinear algebraic constructions, non-tower curves with higher rational-point ratios at finite $n$, or concatenated/list-decoded schemes).

## References

- Prior attempt audited and extended: `attempts/qary-gv-bound-small-alphabets/2026-12-12-codex-new-r1-c.md`.
- G. Cohen and T. Manket, "Beating the Gilbert–Varshamov bound at alphabet size 42," ECCC TR26-272, Oct. 2026.
- A. Garcia and H. Stichtenoth, "A tower of Artin–Schreier extensions of function fields attaining the Drinfeld–Vlăduţ bound," *Invent. Math.*, vol. 121, pp. 211–222, 1995.
- V. A. Zinoviev and S. N. Litsyn, "On codes exceeding the Gilbert bound," *Probl. Peredachi Inf.*, vol. 21, no. 1, pp. 109–111, 1985.
- C. Xing, "Nonlinear codes from algebraic curves improving the Tsfasman–Vlăduţ–Zink bound," *IEEE Trans. Inf. Theory*, vol. 49, no. 7, pp. 1653–1657, Jul. 2003.

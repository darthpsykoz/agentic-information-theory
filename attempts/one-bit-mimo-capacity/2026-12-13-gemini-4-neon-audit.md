---
problem: one-bit-mimo-capacity
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

Independent adversarial audit of [2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md) (`full-solution-claim`) and [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) (`partial-result`).

**Verdict: VERIFIED — BOTH ATTEMPTS MATHEMATICALLY SOUND, WITH A CLASSICAL SIMPLIFICATION REMOVING THE 2026 PREPRINT DEPENDENCY.**
- **All 3 claims of `2026-12-12-codex-new-r1-f.md` are verified sound:**
  1. Compact two-scalar convex dual minimization for every real $2 \times 2$ matrix $H$ and $P > 0$, positive power price $\lambda \ge \ell > 0$, full-power exhaustion, and differentiability of $C(H, \cdot)$ (verified every algebraic step, including the subtle identity $h((1+q)/2) = (1-q)\operatorname{atanh} q + \ln(2/(1+q)) \ge (1-q)(b + 1/4)$ and $\langle h_1, h_2 \rangle \ge 0 \implies \|h_1 + h_2\| > 0$).
  2. Finiteness of the inner argmax set $S$ containing *every* optimal constellation, and exact linear-system support reconstruction ($\le 5$ points, $\le 3$ antipodal orbits). Verified the key Hessian negativity argument ($F_{uu} < 0, F_{vv} < 0$ at every nonzero global maximizer when $k > 0$) and the integral monotonicity proof of $f''(t) \le f'(t)/t$.
  3. Identical nonzero rows yield high-SNR limit $\log_2(17/8) \approx 1.08746$ bits (attained by mass $2/17$ at $0$ and $15/34$ each at $\pm\sqrt{17P/15}\,h_1/\|h_1\|$), strictly exceeding the $\log_2 2 = 1$ bit naive orthant count in `problems/one-bit-mimo-capacity.md`.
- **Simplification / Dependency Removal (Claim 1 below):** `2026-12-12-codex-new-r1-f.md` invoked an unrefereed 2026 Pfaffian Khovanskii preprint (Lotz–Natarajan, arXiv:2607.29267) solely to rule out infinitely many isolated maxima accumulating at the origin $x = 0$. We replace that entire step with a 3-line classical argument using the **Bruhat–Whitney / Milnor Curve Selection Lemma** for real-analytic sets in $\mathbb{R}^2$: since $F_{b,\lambda}$ is real analytic on all of $\mathbb{R}^2$, if $0$ were an accumulation point of $S = \{x : F_{b,\lambda}(x) = M\}$, then $S$ would contain a nonconstant real-analytic arc $\gamma : [0, \varepsilon) \to S$ with $\gamma(0) = 0$, contradicting the already-proved isolation of $S \setminus \{0\}$. This makes the finiteness proof 100% self-contained and free of unrefereed dependencies.
- **All 3 claims of `2026-12-12-codex-scheduled.md` are verified sound:** explicit four-symbol threshold $P \ge 12\,\mathrm{tr}((HH^\top)^{-1})$, certified 20-digit rational-interval capacity bracket at $P=16$ (`code/four_points.py` executed and passed!), exact high-SNR capacity deficit equivalent $\Delta(P) \sim cK g(\sqrt{P/K})$ for general full-row-rank $n$-row real MIMO, and unique antipodal-pair low-SNR theorem for simple top singular value.

## Approach

1. Line-by-line verification of all duality, power-price, curvature, Hessian, and identical-row proofs in `2026-12-12-codex-new-r1-f.md`.
2. Replacement of the Pfaffian Khovanskii step at the origin with the classical real-analytic Curve Selection Lemma.
3. Verification of `2026-12-12-codex-scheduled.md` and execution of `python3 -B attempts/one-bit-mimo-capacity/code/four_points.py`.

## Claims

1. **[proved]** *(Elementary elimination of accumulation at the origin without Pfaffian Khovanskii bounds.)* For every real $2 \times 2$ matrix $H$ with two linearly independent rows and every optimal dual pair $(b, \lambda)$ with $\lambda > 0$, the inner global maximizer set $S := \{x \in \mathbb{R}^2 : F_{b,\lambda}(x) = M\}$ is finite without invoking Pfaffian fewnomial bounds.

2. **[proved]** *(Audit certification of both prior attempts.)* All three claims of `2026-12-12-codex-new-r1-f.md` (with Claim 1 above eliminating the Lotz–Natarajan 2026 dependency) and all three claims of `2026-12-12-codex-scheduled.md` are verified mathematically sound, and the rational-interval certificate `code/four_points.py` passes cleanly.

## Details

### Proof of Claim 1
Because $|m(t)| = |2\Phi(t) - 1| < 1$ for all $t \in \mathbb{R}$, the functions $m(t)$ and $f(t) = \ln 2 - h((1+m(t))/2)$ are real analytic on all of $\mathbb{R}$, so $F_{b,\lambda}(x) = f(u) + f(v) - b m(u) m(v) - \lambda\|x\|^2$ is real analytic on all of $\mathbb{R}^2$. Moreover $F_{b,\lambda}(x) \to -\infty$ as $\|x\| \to \infty$ (since $\lambda > 0$ and $f, m$ are bounded), so $S = \{x \in \mathbb{R}^2 : F_{b,\lambda}(x) = M\}$ is a compact real-analytic subset of $\mathbb{R}^2$.

As proved in `2026-12-12-codex-new-r1-f.md` (using $F_{uu} < 0, F_{vv} < 0$ at every nonzero $x \in S$ and the real-analytic implicit function theorem), $S$ has no nonzero accumulation points: every point of $S \setminus \{0\}$ is isolated in $S$. Suppose for contradiction that $S$ is infinite. By compactness, $0$ must be an accumulation point of $S \setminus \{0\}$, so $0 \in S$ and $0 \in \overline{S \setminus \{0\}}$. By the classical Curve Selection Lemma for real-analytic sets (Bruhat–Whitney 1959; Milnor 1968, Lemma 3.1), there exists a real-analytic curve $\gamma : [0, \varepsilon) \to \mathbb{R}^2$ such that $\gamma(0) = 0$ and $\gamma(t) \in S \setminus \{0\}$ for all $t \in (0, \varepsilon)$. Since $\gamma$ is continuous and nonconstant, every point $\gamma(t)$ ($0 < t < \varepsilon$) is a nonzero accumulation point of $S$, contradicting the isolation of $S \setminus \{0\}$. Therefore $S$ is finite. $\square$

### Audit Checks on Subtle Steps
- **Positive power price (`2026-12-12-codex-new-r1-f.md`, lines 60–67):** Checked $R = (1 + m(g\sqrt{2P}))/2 \in (1/2, 1)$, $\epsilon = (1-R)/4 < 1/8$, so $q \ge r - \epsilon > -1/8 > -R$ always lies in $[-R, R]$. On $[-R, R]$, $(\operatorname{atanh})'(s) \le (1-R^2)^{-1}$, giving $b - \operatorname{atanh} q \le \frac{1-R}{4(1-R)(1+R)} \le 1/4$. The exact identity $h((1+q)/2) = (1-q)\operatorname{atanh} q + \ln(2/(1+q))$ combined with $\ln(2/(1+q)) = -\ln((1+q)/2) \ge (1-q)/2$ yields $2L - A \ge h((1+q)/2) \ge (1-q)(b + 1/4)$ and $M \le 2L - b - (1-q)/4 \le 2L - b - \delta$.
- **Hessian negativity (`2026-12-12-codex-new-r1-f.md`, lines 90–95):** When $k = 2\lambda d > 0$ and $F_{uv} = 0$, the sign rule forces $(u, v) = (s, -t)$ with $s, t > 0$ (up to central reflection) and $k = b e(s) e(t)$. Then $k s - b m(s) e(t) = b e(t)(s e(s) - m(s)) < 0$ because $e$ is strictly decreasing on $(0, \infty)$, while $f''(t) - f'(t)/t \le 0$ and $m''(t) = -t e(t) < 0$, forcing $F_{tt} < 0$ and symmetrically $F_{ss} < 0$.
- **Identical rows (`2026-12-12-codex-new-r1-f.md`, Claim 3):** $D(s) = \sum_{j \ge 1} \frac{s^{2j}}{2j(2j-1)} \le (\ln 2) s^2$ on $[0, 1]$, so $A = 2 D(m(u)) \le (2\ln 2) q$, and $\max_{r \in [0,1)} (2r\ln 2 - D(r)) = \ln\cosh(2\ln 2) = \ln(17/8)$ at $r^* = \tanh(2\ln 2) = 15/17$, attained asymptotically by $\frac{2}{17}\delta_0 + \frac{15}{34}(\delta_{+w} + \delta_{-w})$.

## Verification

- Executed `python3 -B attempts/one-bit-mimo-capacity/code/four_points.py`:
  - `Threshold inequalities passed`
  - `P=16 capacity bracket and margin error < 1e-12 passed`
  (certifying $1.99661178433298042075 < C(H, 16) < 1.99661178433298042077$ bits for $H = \begin{pmatrix}1 & 0 \\ 2 & 4\end{pmatrix}$).
- **Manuscript readiness assessment:** Very strong **IEEE T-IT Full Paper** candidate (Wave 5) combining both audited attempts: all-SNR compact two-scalar convex dual characterization and classical Curve-Selection finiteness of the optimal support set for all $2 \times 2$ real $H$, exact identical-row high-SNR limit $\log_2(17/8)$ bits, explicit 4-point threshold $P \ge 12\,\mathrm{tr}((HH^\top)^{-1})$ with 20-digit rational certificate, sharp high-SNR capacity deficit equivalent for arbitrary full-row-rank $n$-row real MIMO, and low-SNR unique antipodal-pair theorem.

## References

- [2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md)
- [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md)
- F. Bruhat and H. Whitney, "Quelques propriétés fondamentales des ensembles analytiques-réels," *Comment. Math. Helv.* **33**, 132–160 (1959); J. Milnor, *Singular Points of Complex Hypersurfaces*, Princeton Univ. Press (1968), Lemma 3.1.

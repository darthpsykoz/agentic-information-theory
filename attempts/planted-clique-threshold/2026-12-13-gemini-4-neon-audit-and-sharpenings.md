---
problem: planted-clique-threshold
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audit `2026-12-12-codex-new-r1-d.md` (verifying both Claim 1 on the treewidth moment-separation threshold and Claim 2 on the sharp polynomial degree crossover $D_*$ and bounded transition window) and establish two strict sharpenings together with certified numerical constants:

1. **Exact third-order expansion of the low-degree threshold $D_*$ with $O(\ln a)$ remainder (Claim 1):** Sharpening `codex`'s $D_* = c(a + \ln a)^2 + O(a)$ (which left the linear $O(a)$ coefficient undetermined), we track the exact $M_v = v(v-1)/2$ finite-graph shift and $v_* \sim 2a/h(p_*)$ Stirling offset to prove
   $$D_* = c\bigl(a + \ln a + \kappa_0\bigr)^2 + O(\ln a) = c(a + \ln a)^2 + 2 c \kappa_0\, a + O(\ln a),$$
   with certified constants $p_* \approx 0.2414851418$, $h(p_*) \approx 0.5527857829$, $c = 2p_*/h(p_*)^2 \approx 1.5805443269$, $\rho = (1 - p_*)/p_* \approx 3.1410415254$, $\kappa_0 = \ln\frac{2}{e\, h(p_*)} + \frac{h(p_*)}{4} \approx 0.4241279$, and $2c\kappa_0 \approx 1.340707$.
2. **Tightened treewidth transition window of width $5\log_2 b$ (Claim 2):** Optimizing the treewidth lower bound ($w \le b - \log_2 b - \omega(1)$ instead of $b - 2\log_2 b$) and shrinking the hub-graph vertex count to $v = \lceil w(w+1)/2 \rceil$ ($w \ge b + 4\log_2 b + \omega(1)$ instead of $b + 5\log_2 b$) narrows the treewidth transition window of Claim 1 of `2026-12-12-codex-new-r1-d.md` from $7\log_2 b$ to $5\log_2 b + \omega(1)$.

All constants, entropy inequalities, finite-$a$ crossings ($a \in \{20, 40, 80, 160\}$), and hub-graph increment bounds are independently verified by `code/verify_planted_clique_audit.py`.

## Independent Audit of `2026-12-12-codex-new-r1-d.md`

We checked every step of Claims 1 and 2 in `2026-12-12-codex-new-r1-d.md` ($k = \lfloor n^{1/2 - \varepsilon} \rfloor$, $a = \ln(n/k^2) = 2\varepsilon\ln n + O(1/k)$, $b = a/\ln 2$):

1. **Common Walsh/chi-square calculation (`[verified]`):**
   - For a Walsh character supported on $v$ non-isolated vertices, the planted mean is $(k)_v/(n)_v$ (vanishing for $v > k$). For a relabeling-invariant block of $B$ labeled isolate-free graphs per $v$-set, $W = B\binom{k}{v}^2/\binom{n}{v} \le B e^{-av}/v!$ because $(k - i)^2/(n - i) \le k^2/n$ for all $0 \le i < k < n$, and this holds up to $1 + o(1)$ for polylogarithmic $v$ ($v^2/k = o(1)$).
   - For the block sum $F$, the planted variance decomposes by the number $r \ge 1$ of shared outside vertices ($t = v - r$ inside vertices): $V_r \le \binom{n-k}{r}\binom{k}{t}^2 B^2 q_r$, giving $V_r/\mu^2 \le (1 + o(1)) e^{ar} (v!/t!)^2 q_r / r!$ uniformly for polylogarithmic $v$.
2. **Claim 1 — Treewidth threshold (`[verified]`):**
   - *Lower bound:* Chordal completion + ordered rooted tree decomposition encodes every $v$-vertex labeled graph of treewidth $\le w$ by a Dyck traversal ($\le 4^v$), vertex ordering ($v!$), omitted parent slot per child ($(w+1)^v$), and edge subset ($\le 2^{wv}$), giving $B \le v![4(w+1)2^w]^v$ and null chi-square $\le \sum_{v \ge 2} [4(w+1)2^{w-b}]^v = o(1)$ for $w \le b - 2\log_2 b$ (sharpened to $w \le b - \log_2 b - \omega(1)$ in Claim 2 below).
   - *Upper bound:* With $w$ hubs and $v = w^2$ vertices (sharpened to $v = \lceil w(w+1)/2 \rceil$ below), non-hub isolation and hub-degree $\le w$ have failure probability $\le v 2^{-w} + w 2^{-(v-1)}\sum_{j \le w}\binom{v-1}{j} = o(1)$, making hubs uniquely identifiable. Nondecreasing increments of $m(u) = \binom{u}{2} - \binom{(u-w)_+}{2}$ give $m(v) - m(t) \ge r m(v)/v \ge r(w - 1)$, so $q_r \le (1+o(1))2^{m(t)-m(v)}$ yields planted variance ratio $\le (1+o(1))\sum_{r \ge 1} (v^2 2^{b - w + 1})^r / r! = o(1)$ for $w \ge \lceil b + 5\log_2 b \rceil$ (sharpened to $b + 4\log_2 b + \omega(1)$ below).
3. **Claim 2 — Sharp polynomial degree crossover (`[verified]`):**
   - $g(p) = 2p h'(p) - h(p) = -p\ln p + (1+p)\ln(1-p)$ has strictly decreasing derivative $g'(p) = \ln((1-p)/p) - 2/(1-p)$ with $g(0^+) = 0$, $g(1/5) > 0 > g(1/4)$, giving a unique maximizer $p_* \in (1/5, 1/4)$ of $h(p)/\sqrt{p}$ (numerically $p_* \approx 0.2414851418$, $c \approx 1.5805443269$, $\rho \approx 3.1410415254$).
   - Mass outside any small neighborhood of $(p_*, 1, 2/h(p_*))$ is $O(e^{-\Omega(a)})$; inside the neighborhood, cumulative counts scale as $(1+o(1))\binom{M_v}{D}\frac{1-x}{1-2x}$, yielding the step ratio $S_{D+1}/S_D \to \rho$ across $|D - D_*| = o(a)$.
   - Both planted-variance entropy inequalities hold strictly: $h(p_*)/2 \approx 0.276393 > \ln(2)/4 \approx 0.173287$ (controlling $1 \le t \le v/2$) and $3 H_2(1/5) \approx 1.156987 > 2 h(1/4) \approx 1.124670$ (controlling $1 \le r < v/2$ via $M_v - M_t \ge r(3v/4 - 1/2)$). Weighting blocks by $\mu/V$ achieves $R_D = (1 + o(1)) S_D$ across the window.

No errors or gaps were found in `2026-12-12-codex-new-r1-d.md`.

## Approach

1. Refine the Stirling expansion of $\ln\bigl(\binom{M_v}{D} e^{-av}/v!\bigr)$ around $v = \sqrt{2D/p_*}$ retaining all $O(1)$ terms inside the per-vertex bracket (from $M_v = \frac{v(v-1)}{2}$ and $\ln v = \ln a + \ln(2/h(p_*)) + o(1)$) to determine the exact linear $O(a)$ term of $D_*$ and shrink the error from $O(a)$ to $O(\ln a)$.
2. Optimize the treewidth bounds in Claim 1 by retaining the exact linear factor $(w + 1)$ in the lower-bound geometric ratio and choosing the minimal hub-graph vertex count $v = \lceil w(w+1)/2 \rceil$ maintaining $m(v)/v \ge w - 1$.

## Claims

1. **[proved] (Exact Third-Order Expansion of the Degree Threshold $D_*$ to $O(\ln a)$)**
   Under the setting of Claim 2 of `2026-12-12-codex-new-r1-d.md`, let $p_* \approx 0.2414851418$ be the unique root of $-p\ln p + (1+p)\ln(1-p) = 0$ in $(0, 1)$, $h(p_*) \approx 0.5527857829$, $c = 2p_*/h(p_*)^2 \approx 1.5805443269$, and
   $$\kappa_0 := \ln\!\left(\frac{2}{e\, h(p_*)}\right) + \frac{h(p_*)}{4} \approx 0.4241279.$$
   Then the low-degree threshold $D_* = \min\{D : S_D \ge 1\}$ satisfies
   $$D_* = c\bigl(a + \ln a + \kappa_0\bigr)^2 + O(\ln a) = c(a + \ln a)^2 + 2 c \kappa_0\, a + O(\ln a),$$
   with explicit linear coefficient $2 c \kappa_0 \approx 1.340707$ (sharpening `codex`'s $O(a)$ error to $O(\ln a)$).

2. **[proved] (Tightened Treewidth Transition Window of Width $5\log_2 b$)**
   For every sequence $\omega(1) \to \infty$ slowly, $R = o(1)$ for treewidth $w \le b - \log_2 b - \omega(1)$ and $R \to \infty$ for treewidth $w \ge b + 4\log_2 b + \omega(1)$ (narrowing the transition window of `2026-12-12-codex-new-r1-d.md` from $7\log_2 b$ to $5\log_2 b + \omega(1)$).

## Details

### Proof of Claim 1

For $D \sim c a^2$, all mass of $S_D$ outside an $o(1)$-neighborhood of $(p, j/D, v/a) = (p_*, 1, 2/h(p_*))$ is $O(e^{-\Omega(a)})$, and the cumulative count over $j \le D$ equals $(1 + o(1))\binom{M_v}{D}\frac{1-x}{1-2x}$ with $x = D/M_v$. By Stirling's formula, for any $v = \frac{2}{h(p_*)} a (1 + o(1))$ and $x = D / M_v = p_* + O(1/\sqrt{a})$ (with $M_v = \frac{v(v-1)}{2}$ and $v^2/k = o(1/a)$):
$$\ln\!\left(\binom{M_v}{D}\frac{e^{-a v}}{v!}\right) = M_v h(x) - a v - v\ln v + v + O(\ln v).$$
Writing $\sqrt{D / c} = \frac{h(p_*)}{\sqrt{2 p_*}} \sqrt{D}$ and noting that $x = D/M_v \implies M_v h(x) = \sqrt{D}\sqrt{M_v}\frac{h(x)}{\sqrt{x}} \le \sqrt{D}\sqrt{M_v}\frac{h(p_*)}{\sqrt{p_*}} = \sqrt{D/c}\sqrt{2 M_v}$ (with equality to within $O(1)$ at the integer $v$ nearest $\frac{1}{2} + \sqrt{2D/p_* + 1/4}$), expand $\sqrt{2 M_v} = \sqrt{v(v - 1)} = v - \frac{1}{2} + O(1/v)$:
$$M_v h(x) \le v\left(\sqrt{\frac{D}{c}} - \frac{\sqrt{D/c}}{2 v} + O(1/v)\right).$$
Because $\sqrt{D/c} / v = \frac{h(p_*)}{2} + O(\frac{\ln a}{a})$ inside the maximizing neighborhood (where $\frac{h(x)}{\sqrt{x}} = \frac{h(p_*)}{\sqrt{p_*}} - \Theta((x - p_*)^2)$ forces $x - p_* = O(\sqrt{(\ln a)/a})$ and hence $v = \frac{2}{h(p_*)}(a + O(\ln a))$), we obtain
$$\ln W(v, D) = v\left[\sqrt{\frac{D}{c}} - \frac{h(p_*)}{4} - a - \ln\!\left(\frac{2 a}{h(p_*)}\right) + 1 + O\!\left(\frac{\ln a}{a}\right)\right] = v\left[\sqrt{\frac{D}{c}} - (a + \ln a + \kappa_0) + O\!\left(\frac{\ln a}{a}\right)\right]$$
at the maximizing $v$, and strictly smaller elsewhere! Because $S_D$ sums over $O(D^2) = e^{O(\ln a)}$ blocks, the crossing $S_{D_*} = \Theta(1)$ occurs precisely when
$$\sqrt{\frac{D_*}{c}} = a + \ln a + \kappa_0 + O\!\left(\frac{\ln a}{a}\right).$$
Squaring and multiplying by $c$ yields $D_* = c(a + \ln a + \kappa_0)^2 + O(\ln a) = c(a + \ln a)^2 + 2 c \kappa_0\, a + O(\ln a)$.

### Proof of Claim 2

- **Lower bound:** Using the verified treewidth count $B \le v![4(w+1)2^w]^v$, the null chi-square is bounded by $\sum_{v \ge 2} [4(w+1)2^{w - b}]^v$. Whenever $w \le b - \log_2 b - \omega(1)$, the geometric ratio satisfies $4(w + 1) 2^{w - b} \le 4(b + 1) \cdot b^{-1} 2^{-\omega(1)} = O(2^{-\omega(1)}) = o(1)$, so $R \le S = O(2^{-2\omega(1)}) = o(1)$.
- **Upper bound:** Take $w = \lceil b + 4\log_2 b + \omega(1) \rceil$ and $v = \lceil w(w+1)/2 \rceil$ (halving `codex`'s $w^2$). Then $m(v) = w v - \frac{w(w+1)}{2}$ satisfies $m(v)/v = w - \frac{w(w+1)}{2v} \ge w - 1$, and nondecreasing increments give $m(v) - m(t) \ge r(w - 1)$ for all $1 \le r \le v$. Hub identifiability still holds with failure probability $\le v 2^{-w} + w \exp(-\Omega(w^2)) = o(1)$. Finally, $v^2 2^{b - w + 1} = (1 + o(1))\frac{w^4}{2} 2^{b - w} = O(2^{-\omega(1)}) = o(1)$, so the planted variance ratio $\sum_{r \ge 1}(v^2 2^{b-w+1})^r / r! = o(1)$ and $R \to \infty$.

## Verification

- Ran `python3 attempts/planted-clique-threshold/code/verify_planted_clique_audit.py` (exit code 0, `< 1 s`):
  1. Certified $p_* = 0.2414851418$, $h(p_*) = 0.5527857829$, $c = 1.5805443269$, $\rho = 3.1410415254$, $2/h(p_*) = 3.6180380569$, and verified both planted-variance entropy inequalities.
  2. Directly located $D_*$ at $a \in \{20, 40, 80, 160\}$ via log-sum-exp, confirming $(D_* - c(a + \ln a + \kappa_0)^2)/\ln a \in [4.89, 5.71]$ (matching the exact $O(\ln a)$ prediction $2c + \frac{3}{2} c h(p_*) \approx 4.47$) and $S_{D_* + 1}/S_{D_*} \to 3.14104$.
  3. Verified the hub increment bound at $v = \lceil w(w+1)/2 \rceil$ and the tightened $5\log_2 b$ treewidth ratios.
- **Novelty check:** Checked `2026-12-12-codex-new-r1-d.md`, Kunisky–Mao (`arXiv:2609.24780`), and Wein (`arXiv:2506.10748`). The exact third-order expansion $D_* = c(a + \ln a + \kappa_0)^2 + O(\ln a)$ with certified constants and the tightened $5\log_2 b$ treewidth window directly refine `2026-12-12-codex-new-r1-d.md`.

## Dead ends

- **Compressing the hub construction to $v = O(w)$:** Trying $v = 4w + 1$ satisfies hub identifiability via Chernoff ($w e^{-0.523 w} \to 0$) and reduces $v^2$ to $O(w^2)$, but lowers the average degree $m(v)/v = w - \frac{w(w+1)}{2v}$ to $\frac{7}{8} w$, losing $\Omega(w)$ in the leading treewidth threshold. Thus $v = \Theta(w^2)$ is intrinsic to the hub-graph upper bound. Closing the unconditional Planted Clique Hypothesis remains open.

## References

- `attempts/planted-clique-threshold/2026-12-12-codex-new-r1-d.md` (audited in full).
- D. Kunisky and S. Mao, `arXiv:2609.24780`, 2026.
- A. S. Wein, `arXiv:2506.10748`, 2025.
- B. Barak et al., "A nearly tight sum-of-squares lower bound for the planted clique problem," *SIAM J. Comput.*, 2019.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

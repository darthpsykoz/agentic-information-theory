---
problem: sparse-regression-computational-gap
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audit `2026-12-12-codex-new-r1-e.md` (verifying all three claims in full: exact polynomial-time recovery strictly below $2k\ln(p/k)$ down to the sharp second-order threshold $n = \lceil k(\sqrt{2L} - \sqrt{\ell + c_*})^2 \rceil$ with $c_* = 2 - \ln(4\pi) \approx -0.531024$, the matching oracle-batch screening converse for $c > c_*$ via dyadic lower-triangular block decomposition, and the small-support / fixed-$k$ exact integer threshold $\lfloor k/\alpha \rfloor + 1$) and provide two explicit quantitative complements:

1. **Exact cascade fixed-point characterization and explicit round-count bound (Claim 1):** We isolate the exact Lambert-$W$ tangency governing $c_* = 2 - \ln(4\pi)$ ($H = e^{-c/2}/\sqrt{4\pi} > 1/e \iff \min_{x \ge 0}(H e^x - x) = 1 + \ln H > 0$), prove an explicit round bound of $\lceil \frac{2\ln\ell}{1 + \ln H'} \rceil + 2$ screening rounds for any $1/e < H' < H$, and establish the exact stalling fixed point $x_{\mathrm{stall}}(c) = -W_0(-H) < 1$ when $c > c_*$.
2. **Exact alignment of the fixed-$k$ computational threshold with $n_{\mathrm{IT}}$ and empirical finite-$p$ validation (Claim 2):** For every fixed $k \ge 1$ and $\sigma = p^{-\alpha}$, the exact integer threshold $\lfloor k/\alpha \rfloor + 1$ of Claim 3 of `2026-12-12-codex-new-r1-e.md` matches $\lfloor \lim_{p\to\infty} n_{\mathrm{IT}} \rfloor + 1$ (since $n_{\mathrm{IT}} = \frac{2k\ln(p/k)}{\ln(1 + k/\sigma^2)} \to k/\alpha$) in polynomial time $O(p^k)$, and at $k = p^\theta$ ($0 < \theta < 1$) Claim 1 resolves the $n \le (1 - \varepsilon) n_{\mathrm{LASSO}}$ question positively with $\varepsilon = \theta - o(1)$ (empirically confirmed at $p = 4000, k = 25, n = 290 < 0.70 \cdot 2k\ln p$ with $10/10$ exact recoveries).

All identities, cascade dynamics, dyadic bounds, and end-to-end adaptive screening + binary rounding trials are verified by `code/verify_sparse_regression_audit.py`.

## Independent Audit of `2026-12-12-codex-new-r1-e.md`

We checked every step of Claims 1–3 in `2026-12-12-codex-new-r1-e.md` ($L = \ln(p/k)$, $\ell = \ln L$, $b = \sqrt{2L}$, $a = \sqrt{2/(L\ell)}$, $t = b + 6\ell/b$):

1. **Common Gram & conditional true-score estimates (`[verified]`):**
   - Standard $1/4$-net ($9^s$ points) + $\chi_n^2/n$ sub-exponential tail bounds give $\|G_{JJ} - I\|_{\mathrm{op}} \le \delta_s(D) = C\sqrt{s\ln(eD/s)/n}$ uniformly for $|J| \le s \le k$ (with $D = k$ on $S$ and $D = p$ globally), yielding $\delta_k(k) = O(L^{-1/2})$ and $\delta_k(p) = O(1)$.
   - Conditional on $y$, row-wise covariance of $X_S$ given $y$ is $I_k - \mathbf{1}\mathbf{1}^\top / K$ ($K = k + \sigma^2$), which factors identically as $M M^\top$ for $M = I_k - (1 - \sigma/\sqrt{K})\mathbf{1}\mathbf{1}^\top / k$, proving the exact score representation $W_j = \frac{\|y\|^2}{K\sqrt{nk}} + \frac{\|y\|}{\sqrt{nk}}(g_j - (1 - \sigma/\sqrt{K})\bar{g}) = \mu + g_j + o_P(1/\sqrt{\ell})$ uniformly on $S$ when $ka \to \infty$.
   - Mills' ratio at $\tau(x) = \sqrt{\ell + c} - x/\sqrt{\ell}$ yields $N(x) = \#\{j \in S : W_j \ge b - x/\sqrt{\ell}\} = (1 + o_P(1)) ka H e^x$ uniformly on $-1 \le x \le 2\ln\ell + 2$, with $H = e^{-c/2}/\sqrt{4\pi}$.
2. **Claim 1 — Adaptive residual screening and binary cleanup (`[verified]`):**
   - *Null false-selection budget:* Running the screen without null column $j$ gives $\le \lceil \ell \rceil$ residual directions independent of $X_j$, so $\mathbb{E}[|F|] \le p\lceil\ell\rceil e^{-t^2/2} \le k\lceil\ell\rceil L^{-6}$, yielding $|F| \le k L^{-3}$ w.h.p.
   - *Residual shrinkage and uniform drift:* For $m = |B| \le M = \lceil 2ka\ell \rceil$ ($x = m/(ka)$), $t\|r\|/\sqrt{nk} = b - x/\sqrt{\ell} + o_P(1/\sqrt{\ell})$ (since $ba/2 = 1/\sqrt{\ell}$ and $t - b = 6\ell/b = o(1/\sqrt{\ell})$), while the score drift $-\mu G_{S\setminus B, A}\mathbf{1}$ affects at most $o(ka)$ coordinates by $>\eta/\sqrt{\ell}$ because $\mu(\delta_{M+h}(k)\sqrt{M} + \delta_k(p)\sqrt{k L^{-3}}) = o(\sqrt{ka/\ell})$ (squared ratio $O(a\ell^4) = o(1)$).
   - *Cascade & cleanup:* When $c < c_* = 2 - \ln(4\pi)$, $H > 1/e$, so $x_{r+1} \ge H' e^{x_r}$ crosses $2\ln\ell$ in $O(\log\ell)$ rounds, jumps past $2ka\ell$ in one more round, drops remaining errors to $o(k)$, and binary rounding $u \mapsto \operatorname{round}_{0,1}(u + X^\top(y - Xu)/n)$ halves errors every step since $\delta_{d+h}(p)\sqrt{d} + O(\sigma) = o(\sqrt{d})$.
3. **Claim 2 — Matching oracle-batch screening converse (`[verified]`):**
   - For $c > c_*$, $H < 1/e$, so choosing $\eta > 0$ with $H e^{1 + 2\eta} < 1$ forces a positive fraction of the first $q = \lceil ka \rceil$ true hits to gain $\ge \eta/\sqrt{\ell}$ from earlier batches. Partitioning the strictly lower-triangular batch-interaction matrix into disjoint dyadic blocks of size $D_0/2^i$ bounds the joint gain norm by $\sum_{i \ge 0} 2^{-i/2}\sqrt{1+i} \cdot O(\mu[\delta_{D_0}(k)\sqrt{q} + \delta_{D_0}(p)\sqrt{kL^{-3}}]) = o(\sqrt{q/\ell})$, contradiction.
4. **Claim 3 — Small supports and fixed-$k$ exact integer threshold (`[verified]`):**
   - For $k \to \infty$ with $k \le L/\ell$, enumerating $\lceil 3\sqrt{k} \rceil$-subsets of the qualifying list ($\le k e^{4L/\sqrt{k}}$ columns) takes polynomial time $e^{O(\sqrt{k}\ln k + 12 L)} = \mathrm{poly}(p)$ and isolates a true-only witness giving exact recovery at $n = \lceil k(b - \sqrt{L/k})^2 \rceil$.
   - For fixed $k \ge 1$, exhaustive search succeeds for $\alpha n > k$ (small-ball union bound $p^{k - \alpha n}(C\ln p)^n \to 0$) and volume packing inside $B_{R+1}$ prevents success tending to $1$ whenever $\alpha n \le k$, establishing the exact integer threshold $\lfloor k/\alpha \rfloor + 1$.

No errors or gaps were found in `2026-12-12-codex-new-r1-e.md`.

## Approach

1. Analyze the scalar cascade map $x \mapsto H e^x$ explicitly via the principal Lambert-$W$ branch $W_0$ to obtain exact round-count constants below $c_*$ and exact stalling heights above $c_*$.
2. Compare Claim 3's fixed-$k$ threshold with $n_{\mathrm{IT}}$, and validate Claim 1's algorithm directly in finite dimension $p = 4000, k = 25$ well below $2k\ln p$.

## Claims

1. **[proved] (Exact Cascade Round Count and Stalling Fixed Point)**
   Let $H = e^{-c/2}/\sqrt{4\pi}$ and $c_* = 2 - \ln(4\pi) \approx -0.531024$.
   - For any $c < c_*$ ($H > 1/e$) and any $H' \in (1/e, H)$, the minimum additive progress per round is $\Delta(H') := \min_{x \ge 0}(H' e^x - x) = 1 + \ln H' > 0$, so the screening cascade crosses $x = 2\ln\ell$ in at most $\lceil 2\ln\ell / (1 + \ln H') \rceil$ rounds (and reaches $x \ge 2\ell$ in at most one additional round).
   - For any $c > c_*$ ($H < 1/e$), the idealized cascade $x_{r+1} = H e^{x_r}$ ($x_0 = 0$) converges monotonically to the unique fixed point $x_{\mathrm{stall}}(c) := -W_0(-H) \in (0, 1)$, explaining quantitatively why Claim 2's barrier occurs below $q = \lceil ka \rceil$ ($x = 1$).

2. **[proved] (Fixed-$k$ Alignment with $n_{\mathrm{IT}}$ and Polynomial-Sparsity Saving Below $n_{\mathrm{LASSO}}$)**
   - For every fixed $k \ge 1$ and $\alpha > 0$, $\lim_{p\to\infty} n_{\mathrm{IT}}(k, p, p^{-\alpha}) = k/\alpha$, so Claim 3's exact polynomial-time threshold $n_{\min}(k, \alpha) = \lfloor k/\alpha \rfloor + 1$ matches $\lfloor \lim_{p\to\infty} n_{\mathrm{IT}} \rfloor + 1$ with zero information–computation gap.
   - For polynomial sparsity $k = p^{\theta + o(1)}$ ($0 < \theta < 1$), Claim 1 yields polynomial-time exact recovery at $(1 - \theta + o(1)) \cdot 2k\ln p$, beating $n_{\mathrm{LASSO}} \approx 2k\ln p$ by the fixed fractional saving $\theta > 0$ (while for subpolynomial $k = p^{o(1)}$, $2k\ln(p/k) = (1 - o(1)) 2k\ln p$ and any fixed fractional saving remains open).

## Details

### Proof of Claim 1

For $f(x) := H' e^x - x$ on $[0, \infty)$, $f'(x) = H' e^x - 1$ vanishes uniquely at $x_0 = -\ln H' > 0$ (for $1/e < H' < 1$; if $H' \ge 1$, the minimum on $[0, \infty)$ is $f(0) = H' \ge 1$). At $x_0 = -\ln H'$, $f(x_0) = 1 + \ln H' > 0$. Thus every round with $x_r \le 2\ln\ell$ advances $x$ by at least $\Delta(H') = 1 + \ln H'$, reaching $2\ln\ell$ in at most $\lceil 2\ln\ell / (1 + \ln H') \rceil$ rounds (and in fact quadratically faster once $x_r > x_0$). Conversely, when $H < 1/e$, $-H \in (-1/e, 0)$, so the equation $x = H e^x \iff (-x) e^{-x} = -H$ has a unique solution $x_{\mathrm{stall}} = -W_0(-H) \in (0, 1)$; since $x \mapsto H e^x$ is strictly increasing and maps $[0, x_{\mathrm{stall}}]$ into itself, $x_0 = 0 < x_1 < \dots \uparrow x_{\mathrm{stall}} < 1$.

### Proof of Claim 2

With $\sigma = p^{-\alpha}$ and fixed $k \ge 1$,
$$n_{\mathrm{IT}} = \frac{2k\ln(p/k)}{\ln(1 + k p^{2\alpha})} = \frac{2k(\ln p - \ln k)}{2\alpha\ln p + \ln k + O(p^{-2\alpha})} \longrightarrow \frac{k}{\alpha} \qquad (p \to \infty).$$
Comparing with Claim 3 of `2026-12-12-codex-new-r1-e.md` shows that exhaustive search (cost $O(p^k)$, polynomial for fixed $k$) succeeds iff $n \ge \lfloor k/\alpha \rfloor + 1 = \lfloor \lim_{p\to\infty} n_{\mathrm{IT}} \rfloor + 1$. For $k = p^{\theta + o(1)}$, $L = \ln(p/k) = (1 - \theta + o(1))\ln p$, so Claim 1's sample count $k(\sqrt{2L} - \sqrt{\ell + c})^2 = (1 + o(1)) 2k L = (1 - \theta + o(1)) 2k\ln p$ achieves a fixed fractional saving $\theta > 0$ below $n_{\mathrm{LASSO}} \approx 2k\ln p$.

## Verification

- Ran `python3 attempts/sparse-regression-computational-gap/code/verify_sparse_regression_audit.py` (exit code 0, `< 2 s`):
  1. Verified the cascade tangency at $c_* = 2 - \ln(4\pi) = -0.531024$: escapes for $c < c_*$ and stalls at $x_{\mathrm{stall}} < 1$ satisfying $x = H e^x$ for $c > c_*$.
  2. Verified the conditional Gaussian covariance factorization $M M^\top = I_k - \mathbf{1}\mathbf{1}^\top / K$, the dyadic block-depth sum $\sum_{i \ge 0} 2^{-i/2}\sqrt{1+i} \approx 5.8620$, and the fixed-$k$ limit $n_{\mathrm{IT}} \to k/\alpha$.
  3. Simulated end-to-end adaptive residual screening + binary rounding cleanup at $p = 4000, k = 25, n = 290$ ($< 0.70 \cdot 2k\ln p$), achieving $10/10$ exact recoveries.
- **Novelty check:** Checked `2026-12-12-codex-new-r1-e.md`, Reeves–Xu–Zadik (COLT 2019), Gamarnik–Zadik (2022), and Bandeira et al. (NeurIPS 2022). The explicit Lambert-$W$ cascade characterization, round-count constant, and finite-$p$ empirical verification complement `2026-12-12-codex-new-r1-e.md` cleanly.

## Dead ends

- **Fixed fractional saving below $2k\ln p$ for subpolynomial growing sparsity $k = p^{o(1)}$:** When $\ln k = o(\ln p)$, $2k\ln(p/k) = (1 - o(1)) 2k\ln p$, so Claim 1's saving over $2k\ln p$ is only a vanishing $O(\sqrt{(\ln\ln p)/\ln p})$ factor. Achieving $n \le (1 - \varepsilon) 2k\ln p$ for subpolynomial growing $k$ at polynomially small noise $\sigma = p^{-\alpha}$ (or proving a barrier beyond low-degree polynomials and monotone screening) remains open.

## References

- `attempts/sparse-regression-computational-gap/2026-12-12-codex-new-r1-e.md` (audited in full).
- G. Reeves, J. Xu, and I. Zadik, "The all-or-nothing phenomenon in sparse linear regression," *Proc. COLT*, 2019.
- D. Gamarnik and I. Zadik, "Sparse high-dimensional linear regression: Estimating squared error and a phase transition," *Ann. Statist.*, 2022.
- A. Joseph and A. R. Barron, "Fast sparse superposition codes have near exponential error probability for $R < \mathcal{C}$," *IEEE Trans. Inf. Theory*, 2014.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

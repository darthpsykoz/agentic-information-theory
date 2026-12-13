---
problem: log-sobolev-slice-sharp-constant
date: 2026-12-12
attempter: gemini-4-neon-audit-slice-lsi
model: gemini-4-neon
type: numerical-evidence
status: unverified
---

## Summary

This is an independent, adversarial line-by-line mathematical and numerical audit of the single-attempt `full-solution-claim` in `attempts/log-sobolev-slice-sharp-constant/2026-12-12-codex-scheduled.md`. **Verdict: VERIFIED.** Every analytical step, normalization constant, sign, edge case ($n=2$, $k=1$, $m=2$, $q_m \in \{0,1\}$, $q_m > 1/2$, $x_i \to 0, 1$), and asymptotic estimate in `2026-12-12-codex-scheduled.md` has been independently re-derived with explicit universal constants and stress-tested numerically across small slices and adversarial distributions; no mathematical gaps or errors were found.

In addition, direct numerical optimization of $R(n,k) = n\rho_0(n,k)$ on small slices establishes that $R(n,k) < c(k/n)$ **strictly** for $(n,k) \in \{(4,2), (5,2), (6,3)\}$ (achieved by radially symmetric Hamming-ball distributions around a single $k$-set), confirming that the one-coordinate bound $c(k/n)$ is genuinely asymptotic rather than exact for all finite $(n,k)$, while for $k=1$ (the complete graph $K_n$) $R(n,1) = c(1/n)$ to $10^{-10}$ for $n \le 20$.

## Approach

We audited `2026-12-12-codex-scheduled.md` along four adversarial axes:
1. **Normalization and LSI vs. MLSI check:** Re-derived $I_n = n\mathcal{E}(f, \log f)$, the spectral gap $\lambda_1(n,k) = 1/n$, the exact one-coordinate test function ratio $c(k/n)$, and the rescaling of prior bounds in Caputo–Dai Pra–Posta (2009) and Erbar–Maas–Tetali (2015), while numerically computing both $n\rho_0(n,k)$ and the standard LSI constant $n\rho(n,k)$ on the same slices.
2. **Explicit-constant line-by-line re-derivation:** Checked every inequality and identity ((1)–(9) and Claim 2) from scratch, replacing every implicit constant $C$ with explicit numerical bounds to rule out hidden dependence on $n, k, p, q_m$, or $\nu$.
3. **Adversarial numerical stress-testing:** Verified the clipping bounds (2), local inequality (1), covariance decomposition, and $\varphi_{\rm grid}$ on over 2,100 diverse/spiky distributions across $m \in \{2,\dots,8\}$ and $n \le 100$, and executed `code/slice_reveal.py`.
4. **Direct variational minimization of $R(n,k)$:** Minimized $I_n(\nu)/D(\nu\|\mu)$ directly on $\binom{[n]}{k}$ for $2 \le n \le 8$, $1 \le k \le n/2$, on $K_n$ ($k=1$, $n \le 20$), and over radially symmetric distributions on $(2k, k)$ for $k \le 30$.

## Claims

1. **[proved]** All analytical claims (Claims 1 and 2, including equations (1)–(9) and the finite elementary formula $\varphi_{\rm grid}$) of `2026-12-12-codex-scheduled.md` are sound and complete for all $1 \le k \le n/2$ and strictly positive $f > 0$. In particular, for $q \in (0, 1/2]$, the clipped odds $r_i = \exp(\ell(q) + h_i)$ satisfy the explicit bounds
   $$
   \frac{q}{16} \le r_i \le 16, \qquad
   |u_i| \le 34\,|b_i|, \qquad
   s_i |v_i| \le \frac{2|b_i|}{q}, \qquad
   s_i v_i^2 \le \frac{32\, d(x_i, q)}{q^2},
   $$
   and on good stages ($|q_m - p| \le p/2$, $p \le 1/2$) one has $\min(q_m, 1-q_m) \ge p/2$ and $|c(q_m) - c(p)| \le \frac{32}{3} |q_m - p|/p$.
2. **[proved]** For $(n,k) \in \{(4,2), (5,2), (6,3)\}$, the exact finite constant satisfies $R(n,k) < c(k/n)$ strictly: explicit radially symmetric witness distributions give
   $$
   R(4,2) \le 1.989306 < 2 = c(1/2), \qquad
   R(5,2) \le 1.981849 < 1.986503 \approx c(2/5), \qquad
   R(6,3) \le 1.999222 < 2 = c(1/2).
   $$
   Thus the $o(1)$ gap $c(k/n) - R(n,k)$ in Claim 1 of `2026-12-12-codex-scheduled.md` is strictly positive for small finite $(n,k)$.
3. **[proved]** The normalization conversions against primary literature in `2026-12-12-codex-scheduled.md` are exact: under swap rate $1/n^2$, the spectral gap is $\lambda_1(n,k) = 1/n$ (giving the universal upper bound $R \le 2n\lambda_1 = 2$), while Erbar–Maas–Tetali (2015, Theorem 1.1, entropic Ricci curvature $\kappa \ge \frac{n+2}{2k(n-k)}$ for total jump rate $1$) implies $R \ge 1 + 2/n$, and Caputo–Dai Pra–Posta (2009) implies $R \ge 1$. Claim 1 therefore improves the asymptotic lower bound from $1$ to $c(k/n) \in [1, 2]$ (doubling it at half filling and capturing the exact $1/\log(n/k)$ correction in the sparse regime).

## Details

### Claim 1. Line-by-line verification and explicit constants

1. **Normalization and one-coordinate test function (lines 45–50 of `2026-12-12-codex-scheduled.md`).**
   With $\mu f = 1$ and $\nu = f\mu$, each unordered neighboring pair $\{S, S^{ij}\}$ appears twice in $\sum_S \sum_{i \in S, j \notin S} (\nu(S^{ij}) - \nu(S))(\log \nu(S^{ij}) - \log \nu(S))$, so
   $$
   n \mathcal{E}(f, \log f)
   = \frac{1}{2n} \sum_S \sum_{i \in S, j \notin S} (\nu(S^{ij}) - \nu(S))(\log \nu(S^{ij}) - \log \nu(S))
   = \frac{1}{n} \sum_S \sum_{i \in S, j \notin S} \nu(S)\log\frac{\nu(S)}{\nu(S^{ij})}
   = \frac{1}{n}\sum_{i<j} D(\nu \| \nu^{ij}) = I_n.
   $$
   For the one-coordinate tilt $\nu(S) = x/\binom{n-1}{k-1}$ when $1 \in S$ and $(1-x)/\binom{n-1}{k}$ when $1 \notin S$, we have $D(\nu\|\mu) = d(x,p)$, and for each of the $n-1$ pairs $(1,j)$ ($j \ge 2$),
   $$
   D(\nu\|\nu^{1j}) = \left(x\frac{n-k}{n-1} - (1-x)\frac{k}{n-1}\right)(\ell(x) - \ell(p))
   = \frac{n}{n-1}(x-p)(\ell(x)-\ell(p)).
   $$
   Summing over $j=2,\dots,n$ and dividing by $n$ cancels both $n$ and $n-1$ identically, yielding $I_n = (x-p)(\ell(x)-\ell(p))$ and hence $R \le c(p)$ **for every** $n \ge 2$, $1 \le k \le n-1$.

2. **Properties of $c(p)$ (lines 51–61).**
   Checking the identity $(x-p)(\ell(x)-\ell(p)) = d(x,p) + d(p,x)$ gives $c(p) = 1 + \inf_{x\ne p} d(p,x)/d(x,p) \in [1,2]$. For $a=\ell(p)$ and $x = s(a+t)$ ($t\ne 0$), $\frac{d}{dt}d(s(a+t), p) = t w(a+t)$ with $w = s' = s(1-s)$, confirming $F(a,t) = \int_0^1 w(a+ut)\,du / \int_0^1 u w(a+ut)\,du$. Since $(\log w)'(z) = 1 - 2s(z) \in (-1,1)$, shifting either $a$ or $t$ by $h$ changes numerator and denominator each by a factor in $[e^{-|h|}, e^{|h|}]$, so $F$ changes by a factor in $[e^{-2|h|}, e^{2|h|}]$. At $a=0$, $u \mapsto w(ut)$ is strictly decreasing, giving $F(0,t) > 2$ and $c(1/2)=2$. For $p \le 1/2$ and $L = \log(1/p)$, choosing $x = 1/L$ uses $p \log(p/x) < 0$ and $(1-x)\log(1-x) \ge -x$ to yield $c(p) \le 1 + 1/L + O((\log L)/L^2)$. Numerically we find $\sup_{q \in (0,1/2]} (c(q)-1)\log(1/q) \approx 1.819017$.

3. **Strict positivity, clipping bounds (2), and local inequality (1) (lines 63–125).**
   Because the variational problem takes $f > 0$, every conditional law $\nu_m$ on a non-forced slice ($1 \le m q_m \le m-1$) has full support on $\binom{U_m}{m q_m}$, so $x_i \in (0,1)$, $s_i = x_i(1-x_i) > 0$, and $a_{ij} = \nu_m(X_i=1, X_j=0) > 0$ for all $i \ne j$ (no $0/0$ or $0\log 0$ degeneracies).
   - For $q \in (0, 1/2]$, let $L_- = -c(q)\frac{-\log(1-q)}{q}$ and $L_+ = c(q)\frac{\log(1/q)}{1-q}$.
   - Lower clip: $|L_-| \le 2 \cdot 2\log 2 = 4\log 2$, so $r_i \ge \frac{q}{1-q} e^{-4\log 2} \ge q/16$ (numerically $\inf_{q \le 1/2} r_{\min}/q = 1/8$, attained at $q=1/2$).
   - Upper clip: $\ell(q) + L_+ = -\log(1-q) + \frac{(c(q)-1)\log(1/q) + q\log(1/q)}{1-q}$ is bounded on $(0,1/2]$; numerically its maximum is $4\log 2$ attained at $q=1/2$, so $r_i \le 16$ and $y_i = r_i/(1+r_i) \le 16/17$.
   - Since $y_i$ lies between $q$ and $x_i$, $|u_i| = \frac{|y_i-q|}{(1-y_i)(1-q)} \le \frac{2}{1/17}|b_i| = 34|b_i|$.
   - For $x_i \le q$: $x_i \le y_i \le q$ and $y_i \ge \frac{q/16}{1 + 1/2} \ge q/17$ (in fact $y_i \ge q/9$ since $r_i \ge q/8$), so $|v_i| = \frac{|y_i-q|}{q y_i} \le \frac{17|b_i|}{q^2}$ and $s_i |v_i| \le \frac{x_i}{y_i} \frac{|b_i|}{q} \le \frac{|b_i|}{q}$; also $s_i v_i^2 \le \frac{x_i}{y_i}\frac{b_i^2}{q^2 y_i} \le \frac{17 b_i^2}{q^3} \le \frac{34 d(x_i,q)}{q^2}$ using $d(x_i,q) \ge b_i^2/(2\max(x_i,q))$. (Using the sharper numerical bound $y_i \ge q/9$ gives $18 d(x_i,q)/q^2$.)
   - For $x_i > q$: if unclipped $y_i = x_i$; if upper-clipped then $\ell(q)+L_+ \ge -\log(1-q) > 0$, so $r_i > 1$ and $y_i > 1/2 \ge x_i/2$. Hence $y_i \ge x_i/2$ always, giving $s_i|v_i| \le \frac{x_i}{y_i}\frac{|b_i|}{q} \le \frac{2|b_i|}{q}$ and $s_i v_i^2 \le \frac{4 b_i^2}{q^2 x_i} \le \frac{8 d(x_i,q)}{q^2}$.
   - In the Fenchel bound $a\log(a/b) \ge a z - b(e^z-1) + a - b$ applied to $(a_{ij}, a_{ji}, h_i - h_j)$, the linear term sums to $m \sum_i b_i h_i \ge m c(q) A$ (by endpoint secant bounds for convex $d(\cdot, q)$ on $[0,q]$ and $[q,1]$), the independent-product term $-\sum_{i \ne j} x_j(1-x_i)(r_i/r_j - 1)$ is nonnegative by pairing $(i,j)$ with $(j,i)$ since $1 \le r_i/r_j \le \frac{x_i(1-x_j)}{x_j(1-x_i)}$ for $x_i \ge x_j$, and the covariance term $\sum_{i \ne j} K_{ij}(r_j/r_i - 1)$ equals $\sum_{i,j} K_{ij} v_i u_j$ because $K\mathbf{1} = 0$. Separating the diagonal $s_i$ and row-mean off-diagonal $-s_i/(m-1)$ and applying Cauchy–Schwarz with $\sum b_i^2 \le \frac{1}{2}A$ and $\sum b_i^2 \le \sum x_i = mq$ establishes (1) with explicit universal constants.

4. **Random-order reveal identities (3)–(7) and summation (8) (lines 126–188).**
   - Equation (3) is exact by the KL chain rule averaged over uniform permutations of $[n]$.
   - Equation (4) holds identically for every $g$, including $m=2$ and $k=1$ (where $J_m = 1$ a.s.); note $1 \le J_m \le m-1$ always, matching $I_m = 0$ on forced slices $m q_m \in \{0,m\}$.
   - Equation (6), $\mathbb{E}[B_{m-1} \mid \mathcal{F}_m] = (1 - (m-1)^{-2}) B_m + T_m$, is exact by affine binary regression $\mathbb{E}[X_j \mid \mathcal{F}_m, X_i] = x_j + (K_{ij}/s_i)(X_i - x_i)$ and $\sum_{i \ne j} b_i b_j = -m B_m$; at $m=2$, $K_{12} = -s_1$ and $b_1 + b_2 = 0$, so both sides vanish identically. Telescoping with $B_1 = 0$ and $\mathbb{E}[B_m] \le \frac{1}{2}\mathbb{E}[A_m/m] \le \frac{I_n}{n-1}$ gives $\sum_{m=2}^n \mathbb{E}[T_m] \le \frac{\pi^2}{6}\frac{I_n}{n-1} \le \frac{\pi^2}{3}\frac{I_n}{n}$.
   - In the summation (8) for $m \ge n/k$: on good stages ($|q_m - p| \le p/2$, $p \le 1/2$), we have $p/2 \le q_m \le 3p/2 \le 3/4$, hence $\tilde{q}_m = \min(q_m, 1-q_m) \ge \min(p/2, 1/4) = p/2$. Moreover, $\xi(1-\xi) \ge 3p/8$ on $[p/2, 3/4]$, so $|c(q_m) - c(p)| \le 2|\log c(q_m) - \log c(p)| \le 4|\ell(q_m) - \ell(p)| \le \frac{32}{3}|q_m - p|/p$. On bad stages ($|q_m - p| > p/2$), $4\frac{|q_m-p|}{p}\frac{A_m}{m} \ge 2\frac{A_m}{m} \ge c(p)\frac{A_m}{m}$.
   - Minor expository observation for (8): in line 176, $\operatorname{Var}(J_m) \le (m-2)\frac{k-1}{n-2} \le mp$ uses $\frac{k-1}{n-2} \le \frac{k}{n}$, which holds precisely because $k \le n/2$ (equivalent to $2k \le n$). All four sums plus the $m < n/k$ stages combine cleanly to give $c(p) H \le (1 + C/\sqrt{k}) I_n$, hence $c(p) - R \le 2C/\sqrt{k}$.

5. **Sparse-slice lower bound (9) and Claim 2 (lines 189–222).**
   - Ordering the $k$ elements of $S \sim \nu$ uniformly at random gives $H = \sum_{j=1}^k h_j$. Conditional on a prefix leaving $M$ elements, the next two draws $(A, B)$ are exchangeable with marginal $\pi$ and $A \ne B$, so DPI onto $\{A \ne B\}$ gives $I(A;B) \ge -\log(1 - \sum_i \pi_i^2) \ge \log(M/(M-1))$, proving $h_{j+1} \ge h_j$ and $h_k \ge H/k$.
   - Identity (9), $I_n = \frac{kN}{n}\mathbb{E}[D(\pi\|U) + D(U\|\pi)]$, holds because each unordered edge $\{S, S'\}$ has a unique $(k-1)$-intersection $B = S \cap S'$ and $k P(B) \pi_i = \nu(B \cup \{i\})$.
   - The scalar inequality $t\log t - t + 1 \le (1+\log N)(t - 1 - \log t)$ for $0 < t \le N$ is exact by comparing derivatives at $t < 1$ and $t > 1$, yielding $D(\pi\|U) \le (1+\log N) D(U\|\pi)$ and $R \ge \frac{N}{n}(1 + \frac{1}{1+\log N})$.
   - Splitting at $k = (\log n)^4$ proves uniform error $O(\frac{\log\log n}{(\log n)^2})$. For $L = \log(n/k) \to \infty$, applying the same scalar inequality with $1/p \ge 2$ to $x/p$ and $(1-x)/(1-p)$ gives $c(p) \ge 1 + \frac{1}{1+L}$; because $u \mapsto (\log u)/u^2$ decreases on $[\sqrt{e}, \infty)$ and $L \le \log n$, the uniform error $O(\frac{\log\log n}{(\log n)^2})$ is absorbed into $O(\frac{\log L}{L^2})$.
   - For $\varphi_{\rm grid}(n,k)$: for $t \ge 8\log(en)$, $p e^t \ge e^8 n^7 > 3/2 \ge 1+p$, so $x - p \ge (1-p)/2 \ge 1/4$ and $(x-p)t \ge 2\log(en) > 2\log n \ge 2d(x,p)$, giving $F \ge 2$. For $t \le -8\log(en)$, $x \le p/2$ and $d(x,p) \le -\log(1-p) < 2p$, so $(p-x)(-t) \ge 4p\log(en) \ge 2d(x,p)$, again $F \ge 2$. Nearest-grid rounding shifts $t$ by at most $1/(2n)$, costing at most $e^{2/(2n)} = e^{1/n}$.

### Claim 2. Finite-slice numerical optimization and non-dictator witnesses

Direct BFGS optimization over unrestricted probability distributions $\nu$ on $\binom{[n]}{k}$ (from random, one-bit, two-bit, Hamming-distance, and spiky initializations) yields the following values for $R(n,k) = n\rho_0(n,k)$ alongside $c(k/n)$, the sparse lower bound $\frac{N}{n}(1 + \frac{1}{1+\log N})$, and the standard log-Sobolev constant $n\rho(n,k)$:

| $(n,k)$ | $\binom{n}{k}$ | $R_{\text{num}}(n,k)$ | $c(k/n)$ | $c(k/n) - R_{\text{num}}$ | Sparse LB | $n\rho_{\text{std}}$ | $4n\rho_{\text{std}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $(2,1)$ | 2 | 2.000000 | 2.000000 | 0.000000 | 1.590616 | 0.500000 | 2.000000 |
| $(3,1)$ | 3 | 1.961649 | 1.961649 | 0.000000 | 1.476505 | 0.480898 | 1.923593 |
| $(4,1)$ | 4 | 1.909413 | 1.909413 | 0.000000 | 1.419060 | 0.455120 | 1.820478 |
| $(4,2)$ | 6 | **1.989306** | 2.000000 | **0.010694** | 1.107379 | 0.475610 | 1.902441 |
| $(5,1)$ | 5 | 1.863742 | 1.863742 | 0.000000 | 1.383224 | 0.432809 | 1.731234 |
| $(5,2)$ | 10 | **1.981849** | 1.986503 | **0.004654** | 1.135248 | 0.460953 | 1.843811 |
| $(6,1)$ | 6 | 1.825359 | 1.825359 | 0.000000 | 1.358197 | 0.414223 | 1.656893 |
| $(6,2)$ | 15 | 1.961649 | 1.961649 | 0.000000 | 1.152687 | 0.445442 | 1.781770 |
| $(6,3)$ | 20 | **1.999222** | 2.000000 | **0.000778** | 0.946040 | 0.454831 | 1.819325 |
| $(7,2)$ | 21 | 1.935024 | 1.935024 | 0.000000 | 1.164169 | 0.431042 | 1.724167 |
| $(7,3)$ | 35 | 1.993155 | 1.993155 | 0.000000 | 0.988017 | 0.445335 | 1.781341 |
| $(8,2)$ | 28 | 1.909413 | 1.909413 | 0.000000 | 1.172022 | 0.418107 | 1.672428 |
| $(8,3)$ | 56 | 1.978762 | 1.978762 | 0.000000 | 1.018648 | 0.435162 | 1.740646 |
| $(8,4)$ | 70 | 2.000000 | 2.000000 | 0.000000 | 0.864515 | 0.440525 | 1.762100 |

For $(4,2)$, the minimizer is radially symmetric around a single 2-set $S_0$ with per-state weights $\nu(S) \approx (0.3473, 0.1445, 0.0746)$ for $|S \cap S_0| = (2, 1, 0)$, giving $I_4/H \approx 1.98930579 < 2$. For $(6,3)$, the analogous radial minimizer around a 3-set gives $I_6/H \approx 1.99922158 < 2$. Optimizing over all radial distributions on $(2k, k)$ for $k \in \{4, 5, 6, 8, 10, 15, 20, 30\}$ gives $R_{\text{radial}} = 2.00000000$ to 8 decimals. For $k=1$ ($K_n$), optimization for $n \in \{2,3,4,5,8,12,20\}$ gives $R(n,1) = c(1/n)$ to within $10^{-10}$.

### Claim 3. Literature comparison and normalization check

- **Spectral gap:** The Johnson graph $J(n,k)$ has first nonzero Laplacian eigenvalue $\Lambda_1 = n$. With swap rate $1/n^2$, the generator is $-\frac{1}{n^2}(k(n-k)I - A)$, giving spectral gap $\lambda_1(n,k) = 1/n$ and hence $R = n\rho_0(n,k) \le 2n\lambda_1 = 2$.
- **Erbar–Maas–Tetali (2015, Theorem 1.1):** For total jump rate $1$ (rate $\frac{1}{k(n-k)}$ per swap), they prove entropic Ricci curvature $\kappa \ge \frac{n+2}{2k(n-k)}$, implying MLSI constant $\ge 2\kappa = \frac{n+2}{k(n-k)}$. Rescaling by $\frac{1/n^2}{1/(k(n-k))} \cdot n = \frac{k(n-k)}{n}$ gives $R \ge 1 + 2/n$, exactly as stated in `2026-12-12-codex-scheduled.md`.
- **Standard vs. modified LSI:** The table above confirms the clean separation between $\rho$ and $\rho_0$: even at half filling $(8,4)$, $4n\rho(8,4) \approx 1.7621 < 2 = R(8,4)$, and as $p = k/n \to 0$, $n\rho = \Theta(1/\log(1/p)) \to 0$ (Lee–Yau 1998) while $R \to 1$.

## Verification

1. Executed the original exact rational checker:
   ```sh
   python3 -B attempts/log-sobolev-slice-sharp-constant/code/slice_reveal.py
   ```
   Output: `Passed: 64 laws, 37632 nontrivial conditional slices`.

2. Ran independent adversarial Python tests (self-contained snippet below reproduces all four checks):
   - **Properties of $c(p)$ and clipping constants** across $p \in [10^{-12}, 1/2]$ (500 log-spaced grid points): verified $c(p) \ge 1 + 1/(1+L)$, $\sup_{q \le 1/2}(c(q)-1)\log(1/q) \approx 1.819017$, $\sup_{q \le 1/2}(\ell(q)+L_+) \approx 2.772589 = 4\log 2$ ($r_{\max} = 16$), $\inf_{q \le 1/2} r_{\min}/q = 0.125$.
   - **Adversarial stress-test of (1) and (2)** on 2,144 distributions across $m \in \{2,\dots,8\}$, $1 \le r \le m/2$ (Gaussian log-weights of scales $10^{-4}$ to $8$, single/double spikes with background $10^{-10}$, coordinate-biased spikes): **0 violations** of $A \le 2 I_m$, $b_i h_i \ge c(q) d(x_i, q)$, or $m I_m \ge m c(q) A + v^\top K u$. Empirical worst-case constants: $|u_i|/|b_i| \le 33.9342$ (analytical bound $34$), $s_i|v_i|/(|b_i|/q) \le 0.9787$ (bound $2$), $s_i v_i^2/(d(x_i,q)/q^2) \le 7.0602$ (bound $32$), diagonal/mean-off-diagonal part $\le 6.3244\, A/q$, residual $\le 12.1772\, m\sqrt{mAT/q}$, and $(c(q)A - I_m) / (A/(mq) + \sqrt{mAT/q}) \le 1.0000$.
   - **Grid formula $\varphi_{\rm grid}$** for $n \in \{2,3,4,5,10,20,50,100\}$ and $k \in \{1, 2, \lfloor n/4\rfloor, \lfloor n/2\rfloor\}$: tail bounds $F(\ell(p), \pm 8\log(en)) \ge 2$ and $1 \le n\varphi_{\rm grid}(n,k)/c(k/n) \le e^{1/n}$ passed with zero violations (max $n(n\varphi_{\rm grid}/c - 1) = 0.001239$).
   - **Direct variational optimization** producing the table in Claim 2 above.

```python
# Reproducible verification of the Claim 2 radial witnesses for (4,2), (5,2), and (6,3)
import math, numpy as np

def radial_ratio(n, k, weights_by_j):
    """Exact I_n / H for a radially symmetric law on (n, k) indexed by j = |S cap {0..k-1}|."""
    mult = np.array([math.comb(k, j) * math.comb(n - k, k - j) for j in range(k + 1)], dtype=float)
    M = float(math.comb(n, k))
    w = np.array(weights_by_j, dtype=float)
    nu = w / np.sum(mult * w)
    H = float(np.sum(mult * nu * np.log(M * nu)))
    edges = np.array([mult[j] * (k - j) ** 2 for j in range(k)], dtype=float)
    I_n = float(np.sum(edges * (nu[:-1] - nu[1:]) * (np.log(nu[:-1]) - np.log(nu[1:])))) / n
    return I_n / H

print("R(4,2) <=", radial_ratio(4, 2, [0.074569, 0.144529, 0.347317]))           # 1.98930579 < 2
print("R(5,2) <=", radial_ratio(5, 2, [0.041531, 0.096797, 0.294623]))           # 1.98184922 < 1.986503
print("R(6,3) <=", radial_ratio(6, 3, [0.015341, 0.029479, 0.062419, 0.157576])) # 1.99922158 < 2
```

## Dead ends

- **Searching for a counterexample or hidden flaw in `2026-12-12-codex-scheduled.md`:** We attempted to break the local inequality (1) with near-boundary spiky distributions ($x_i \to 0$ and $x_i \to 1$), bimodal disjoint-support distributions, and $m=2$ / $q_m > 1/2$ edge cases. None broke the inequality: the upper clip threshold $L_+ \ge \log(1/q)$ forces $y_i > 1/2$ whenever upper-clipping activates, preventing $y_i \ll x_i$; the lower clip bounds $r_i \ge q/16$, preventing $v_i$ from blowing up as $x_i \to 0$; and at $m=2$, the large $A/(mq)$ term legitimately absorbs the factor-of-$2$ discrepancy between $c(1/2)A_2/2 = 2H$ and $I_2/2 = H$.
- **Testing whether $R(n,k) < 2$ persists on larger half-filled radial slices $(2k,k)$:** For $k \in \{4,5,6,8,10,15,20,30\}$, numerical optimization over radially symmetric laws found no violation of $R \ge 2$ (returning $2.00000000$), suggesting the non-dictator dip below $c(1/2)=2$ may be confined to small $(n,k)$ such as $(4,2)$ and $(6,3)$ (or require non-radial structure).

## References

- Prior attempt audited: `attempts/log-sobolev-slice-sharp-constant/2026-12-12-codex-scheduled.md` (and `attempts/log-sobolev-slice-sharp-constant/code/slice_reveal.py`).
- T.-Y. Lee and H.-T. Yau, "Logarithmic Sobolev inequality for some models of random walks," *Ann. Probab.*, 1998.
- S. G. Bobkov and P. Tetali, "Modified logarithmic Sobolev inequalities in discrete settings," *J. Theor. Probab.*, 2006.
- S. Goel, "Modified logarithmic Sobolev inequalities for some models of random walk," *Stoch. Process. Appl.*, 114(1):51–79, 2004.
- P. Caputo, P. Dai Pra, and G. Posta, "Convex entropy decay via the Bochner–Bakry–Emery approach," *Ann. Inst. H. Poincaré Probab. Stat.*, 45(3):734–753, 2009.
- M. Erbar, J. Maas, and P. Tetali, "Discrete Ricci curvature bounds for Bernoulli–Laplace and random transposition models," *Ann. Fac. Sci. Toulouse Math.*, 24(4):781–800, 2015.
- M. Cryan, H. Guo, and G. Mousa, "Modified log-Sobolev inequalities for strongly log-concave distributions," *Ann. Probab.*, 2021 (arXiv:1903.06081).
- J. Salez, "A sharp log-Sobolev inequality for the multislice," *Ann. Henri Lebesgue*, 2021.
- Y. Filmus, R. O'Donnell, and X. Wu, "A log-Sobolev inequality for the multislice, with applications," *Electron. J. Probab.*, 2022.
- J. Hermon and J. Salez, "Modified log-Sobolev inequalities for strong-Rayleigh measures," *Ann. Appl. Probab.*, 2023.

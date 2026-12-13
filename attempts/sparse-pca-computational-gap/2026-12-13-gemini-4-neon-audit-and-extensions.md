---
problem: sparse-pca-computational-gap
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audit `2026-12-12-codex-new-r1-b.md` (verifying both Claim 1 on the exhaustive signed scan and Claim 2 on the unconditional total-variation lower bound $O(\sqrt{q\lambda/n} + DM)$ for $q$ adaptive linear measurements followed by a batch of polynomials of total degree $\le D$) and establish two concrete sharpenings and generalizations:

1. **Exact explicit-constant Herglotz relative-derivative inequality and $>13\times$ sharper vectorized constant (Claim 1):** We certify the exact scalar Herglotz bound $\Pr(|\nabla f(Z)\cdot Y| > u|f(Z)|) \le \frac{2D}{u + D}$ and replace Markov on $|a\cdot U|$ by the exact Gaussian tail $\operatorname{erfc}(\tau/\sqrt{2})$ with optimized Paley–Zygmund cutoff $\theta = 0.45, \tau = 2.5$, improving the vectorized constant in $\Pr(\|\nabla U(Z)\|_F > u\|U(Z)\|) \le C_{\mathrm{vec}} D / u$ from $2560$ to $C_{\mathrm{vec}} \le 191 < 200$.
2. **Extension to the general rectangular $(n, p, k, \lambda)$ sparse PCA phase diagram (Claim 2):** Decoupling sample size $n$ from ambient dimension $p$, we show that for any $(n, p, k, \lambda)$ with $k \ll \sqrt{p}$, $A := \ln(p/k^2)$, $m := k^2/(n\lambda^2) \to \infty$, $M := (m A^3)^{-1/4}$, and $\lambda/p \le M^3$, the exact same unconditional total-variation bound holds with $p$ in the linear-query term and $(n, p)$ separated in $M$:
   $$\mathrm{TV}(P_0, P_1) = O\!\left(\sqrt{\frac{q\lambda}{p}} + D\left(\frac{n\lambda^2}{k^2 (\ln(p/k^2))^3}\right)^{1/4}\right),$$
   covering general rectangular regimes $p = n^\beta$ ($\beta > 0$) inside the Berthet–Rigollet / Gao–Ma–Zhou hard phase.

All inequalities, overlap MGFs, Herglotz bounds, and the truncated Gaussian rotation identity are independently verified by `code/verify_sparse_pca_audit.py`.

## Independent Audit of `2026-12-12-codex-new-r1-b.md`

We checked every step of Claims 1 and 2 in `2026-12-12-codex-new-r1-b.md`:

1. **Claim 1 — Exhaustive signed scan (`[verified]`):** Under $H_0$, chi-square Chernoff gives $\Pr(\|Xw\|^2/n > 1 + \lambda/2) \le e^{-c_0 n\lambda^2}$ ($c_0 = 1/16 - o(1)$), so the union bound over $2^k\binom{n}{k} \le (2en/k)^k$ vectors vanishes since $1 - 2\gamma > \alpha$; under $H_1$, $\|Xv\|^2/n \sim (1+\lambda)\chi_n^2/n$ exceeds $1 + \lambda/2$ w.p. $1 - o(1)$.
2. **Claim 2 — Shift moments (`[verified]`):** Representing $X = Z + S$ with $S = \sqrt{\lambda}\,g v^\top$ matches $\mathcal{N}(0, I_n + \lambda vv^\top)^{\otimes n}$ identically. For $b_j = \|\mathbb{E}[S^{\otimes 2j}]\|_F^{1/(2j)} = (\mathbb{E}\langle S, S'\rangle^{2j})^{1/(4j)}$, conditioning on $g$ gives $\|g^\top g'\|_{L^{2j}} \le C\sqrt{nj}$ ($1 \le j \le n$); for $T = |\mathrm{supp}(v)\cap\mathrm{supp}(v')|$, $\mathbb{E}[\binom{T}{\ell}] = \binom{k}{\ell}^2/\binom{n}{\ell} \le e^{-A\ell}/\ell! \implies \mathbb{E}[e^{AT}] \le e$; splitting $T^{2j} \le (4j/(eA))^{2j} e^{AT - A/2}$ on $T \ge 1$ gives $b_j \le C m^{-1/4} j^{3/4} A^{-1/2} e^{-A/(8j)} \le C M j w_j$ with $w_j = \min(j/A, A/j)^{1/4}$.
3. **Claim 2 — Herglotz relative-derivative bound & simultaneous $K(Z)$ (`[verified]`):** Reflecting roots of $z^D f(Z\cos\theta + Y\sin\theta)$ into $|a_\ell| \le 1$ gives $h'/h = \frac{1}{2}\operatorname{Im} H(z)$ with $\operatorname{Re} H \ge 0$ and $H(0) = 2D$; harmonic mean value of $\operatorname{Re}(H/(u+H))$ yields $\Pr(|\nabla f(Z)\cdot Y| > u|f(Z)|) \le 2D/(u + D) \le 2D/u$. Vectorizing via $f = a \cdot U$ ($\mathbb{E}[(a^\top \nabla U Y)^4 \mid Z] \le 9\|\nabla U\|_F^4$) and dyadic averaging of $\sqrt{R_i}$ yields $\Pr(K > x) \le C/x$ with $\|\nabla^j U\|_F \le (CDK/w_j)^j \|U\|$.
4. **Claim 2 — Exterior-wedge moving gradient span, rotation TV, and adaptive prefix (`[verified]`):** Adding $\varepsilon$-padded noise guarantees full row rank of $F = (f_1, \dots, f_r)$. Expanding $U = \nabla f_1 \wedge \cdots \wedge \nabla f_r$ around $Z$ gives $\|\iota_s U(Z+tS)\| = \|P_t s\|\|U(Z+tS)\|$, and differentiating at most $j$ factors yields RMS bounds $\frac{\|\nabla^j U\|_F}{j!} b_j^j$ and $\frac{\sqrt{j}\|\nabla^j U\|_F}{j!} b_{j+1}^{j+1}$. On event $G$ (with $\Pr(G^c) = O(DM)$), $\|P_t S\| \le 2M$ for all $t \in [0, 1]$. The truncated Gaussian identity $c\,\mathbb{E}_Z[\mathbf{1}_G\partial_t h] = \mathbb{E}_{Z, Y}[(\nabla_Z h\cdot Y)\mathbf{1}_G(Y\cdot u)\mathbf{1}_{|Y\cdot u| \le \|u\|}]$ (with $c = \operatorname{erf}(1/\sqrt{2}) - \sqrt{2/\pi}e^{-1/2} \approx 0.19875$) and rotation integration by parts ($O(D)$ roots and jumps) bound the integral over $t \in [0, 1]$ by $O(DM)$. Finally, orthogonalizing $q$ adaptive linear queries gives null-to-planted KL $\le q\lambda/(2n)$, Pinsker cost $O(\sqrt{q\lambda/n})$, and untouched latent prior on the orthogonal complement.

No errors or gaps were found in `2026-12-12-codex-new-r1-b.md`.

## Approach

1. Retain the exact denominator $u + D$ in the Herglotz circular mean and replace Markov's $1/\tau^2$ tail on $|a \cdot U|$ by the exact standard normal tail $\operatorname{erfc}(\tau/\sqrt{2})$ in the Paley–Zygmund vectorization step.
2. Track $n$ and $p$ separately throughout the covariance, overlap MGF, and $P_0 S$ variance bounds to obtain the rectangular $(n, p, k, \lambda)$ theorem.

## Claims

1. **[proved] (Explicit Herglotz and Sharpened Vectorized Relative-Derivative Constants)**
   For any nonzero scalar polynomial $f$ of degree $D \ge 1$ and independent standard Gaussians $Z, Y$,
   $$\Pr\big(|\nabla f(Z) \cdot Y| > u |f(Z)|\big) \ \le\ \frac{2 D}{u + D} \qquad \forall u > 0.$$
   For any nonzero vector polynomial $U$ of degree at most $D \ge 1$,
   $$\Pr\big(\|\nabla U(Z)\|_F > u \|U(Z)\|\big) \ \le\ \frac{191 D}{u} \qquad \forall u > 0$$
   (sharpening the Markov-based constant $2560$ by $>13\times$).

2. **[proved] (Rectangular $(n, p, k, \lambda)$ Adaptive-Linear + Polynomial TV Bound)**
   In the general rectangular Gaussian spiked-covariance model $X = Z \in \mathbb{R}^{n \times p}$ ($H_0$) vs. $X = Z + \sqrt{\lambda}\, g v^\top$ ($H_1$) with $k$-sparse $v \in \{0, \pm 1/\sqrt{k}\}^p$, $k < \sqrt{p}$, put
   $$A := \ln(p/k^2) > 0, \qquad m := \frac{k^2}{n\lambda^2}, \qquad M := (m A^3)^{-1/4}.$$
   Assume $\lambda / p \le M^3$ and $D \le \min(n, p) - 1$. Then for any $q$ adaptive scalar linear queries followed by a transcript-chosen batch of real polynomials of total degree at most $D$, the total variation distance between the joint transcript (plus $(g, v)$) laws under $H_0$ and $H_1$ is
   $$O\!\left(\sqrt{\frac{q\lambda}{p}} + D M\right).$$

## Details

### Proof of Claim 1

For scalar $f$ of degree $D$, $H(z) = \sum_{\ell=1}^{2D} \frac{1 + a_\ell z}{1 - a_\ell z}$ has $\operatorname{Re} H \ge 0$ on $\mathbb{D}$ and $H(0) = 2D$. For $v > 0$, $\operatorname{Re}\frac{H}{v + H} = \frac{v\operatorname{Re} H + |H|^2}{|v + H|^2} \in [0, 1]$ is at least $1/2$ on $|H| \ge v$. By harmonic mean value on $|z| = r \uparrow 1$ and Fatou's lemma, $\Pr(|H| \ge v) \le 2\operatorname{Re}\frac{H(0)}{v + H(0)} = \frac{4D}{v + 2D}$. Setting $v = 2u$ (since $|\nabla f(Z)\cdot Y|/|f(Z)| = \frac{1}{2}|\operatorname{Im} H| \le \frac{1}{2}|H|$) gives $\Pr(|\nabla f(Z)\cdot Y| > u|f(Z)|) \le \frac{2D}{u + D}$.

For vector $U$ and $a \sim \mathcal{N}(0, I)$, conditional on $Z$ the random variable $W := a^\top \nabla U(Z) Y$ satisfies $\mathbb{E}[W^2 \mid Z] = \|\nabla U\|_F^2$ and $\mathbb{E}[W^4 \mid Z] \le 9\|\nabla U\|_F^4$, while $a \cdot U / \|U\| \sim \mathcal{N}(0, 1)$. By Paley–Zygmund at $\theta = 0.45$, $\Pr(|W| \ge 0.45\|\nabla U\|_F \mid Z) \ge (1 - 0.45^2)^2/9 > 0.07067$, while $\Pr(|a\cdot U| > 2.5\|U\| \mid Z) = \operatorname{erfc}(2.5/\sqrt{2}) < 0.01242$. Hence conditional on $Z$, the event $\{|W|/|a\cdot U| \ge \frac{0.45}{2.5}\|\nabla U\|_F/\|U\|\}$ has probability at least $0.05825$. Applying the scalar bound at $u' = \frac{0.45}{2.5} u$ yields
$$\Pr(\|\nabla U\|_F > u\|U\|) \le \frac{1}{0.05825} \cdot \frac{2D}{\frac{0.45}{2.5} u} < \frac{190.76 D}{u} < \frac{191 D}{u}.$$

### Proof of Claim 2

In $\mathbb{R}^{n \times p}$, $\operatorname{Cov}(S) = \lambda\, \mathbb{E}[g g^\top] \otimes \mathbb{E}[v v^\top] = \frac{\lambda}{p} I_{np}$.
- **Adaptive prefix:** For each unit query $a_i \in \mathbb{R}^{n \times p}$ orthogonalized against past queries, $\mathbb{E}[\langle a_i, S\rangle^2] = \lambda/p$, so the chain-rule null-to-planted KL divergence over $q$ adaptive queries is at most $q\lambda/(2p)$, giving Pinsker TV cost $O(\sqrt{q\lambda/p})$.
- **Shift moments:** For $1 \le j \le n$, $\|g^\top g'\|_{L^{2j}} \le C\sqrt{nj}$ as before, while $T = |\mathrm{supp}(v) \cap \mathrm{supp}(v')|$ is Hypergeometric$(p, k, k)$, giving $\mathbb{E}[\binom{T}{\ell}] = \binom{k}{\ell}^2/\binom{p}{\ell} \le (k^2/p)^\ell/\ell! = e^{-A\ell}/\ell!$ and $\mathbb{E}[e^{AT}] \le e$. Consequently,
  $$b_j = \big(\mathbb{E}\langle S, S'\rangle^{2j}\big)^{1/(4j)} \le C\,\lambda^{1/2}(nj)^{1/4} k^{-1/2} j^{1/2} A^{-1/2} e^{-A/(8j)} = C m^{-1/4} j^{3/4} A^{-1/2} e^{-A/(8j)} \le C M j w_j.$$
- **Event $G$ and TV integration:** Since $\mathbb{E}[\|P_0 S\|^2] \le r\lambda/p \le D\lambda/p$, Markov gives $\Pr(\|P_0 S\| > M) \le D\lambda/(p M^2) \le D M$ under the hypothesis $\lambda/p \le M^3$. The exterior-wedge bounds, rotation integration by parts, and $\varepsilon \downarrow 0$ weak-convergence step depend only on $b_j \le C M j w_j$ and $D$, giving TV bound $O(DM)$ and total $O(\sqrt{q\lambda/p} + DM)$.

## Verification

- Ran `python3 attempts/sparse-pca-computational-gap/code/verify_sparse_pca_audit.py` (exit code 0, `< 2 s`):
  1. Verified the Herglotz bound $2D/(u+D)$ on random degree-$2$ and degree-$3$ polynomials in $\mathbb{R}^4$ ($40{,}000$ samples) and certified $C_{\mathrm{vec}} = 190.76 < 191$.
  2. Verified the exact Hypergeometric overlap MGF $\mathbb{E}[e^{AT}] \le e$ and $T^{2j} \le (4j/(eA))^{2j} e^{AT - A/2}$ across rectangular $(p, k) \in \{(40, 4), (100, 5), (200, 7)\}$.
  3. Verified the truncated Gaussian rotation identity with $c = \operatorname{erf}(1/\sqrt{2}) - \sqrt{2/\pi} e^{-1/2} \approx 0.198748$.
- **Novelty check:** Checked `2026-12-12-codex-new-r1-b.md`, Ding–Kunisky–Wein–Bandeira (`arXiv:1907.11635`), and Brennan–Bresler (`arXiv:1902.07380`). The explicit $191 D/u$ constant and rectangular $(n, p, k, \lambda)$ separation directly extend `2026-12-12-codex-new-r1-b.md`.

## Dead ends

- **Extending $D$ beyond $(m A^3)^{1/4}$:** In the moving-gradient-span proof, bounding $\|U_j\|$ and $\|\iota_{QS} U_j\|$ via $b_j^j \sim (M j w_j)^j$ requires $D M \ll 1$, i.e., $D = o((m A^3)^{1/4})$, which is sublinear in the full $n p$ matrix dimension and does not rule out general polynomial-time algorithms. Establishing unconditional or worst-case-based hardness for Sparse PCA without the Planted Clique Hypothesis remains open.

## References

- `attempts/sparse-pca-computational-gap/2026-12-12-codex-new-r1-b.md` (audited in full).
- Q. Berthet and P. Rigollet, "Complexity theoretic lower bounds for sparse principal component detection," *Proc. COLT*, 2013.
- Y. Ding, D. Kunisky, A. S. Wein, and A. S. Bandeira, `arXiv:1907.11635`, 2019.
- M. Brennan and G. Bresler, "Reducibility and statistical–computational gaps from secret leakage," *Proc. COLT*, 2020.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

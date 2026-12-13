---
problem: gaussian-thermal-amplifier-quantum-capacity
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audit `2026-12-12-codex-new-r1-h.md` (finding all proofs and constants sound) and establish the **exact sharp positivity threshold for widely separated mixtures of pure multimode Gaussian states on the thermal amplifier $\mathcal{A}_{G, N_B}$**:
$$
x_*^{\mathrm{amp}}(G) := \frac{3 - 4k + \sqrt{16k^2 + 8k + 9}}{16}, \qquad k = G - 1, \quad x = k N_B.
$$
This strictly improves the parallel-squeezing achievability curve $L(G) = (\sqrt{(G^2+k^2)/2}-k)/2$ of `2026-12-12-codex-new-r1-h.md` for **every** $G > 1$, matches the additive-noise limit $x_*^{\mathrm{amp}}(1^+) = 3/8$ ($\sigma_* = \sqrt{3/8} > 1/\sqrt{e}$), and is accompanied by a matching multimode symplectic-intertwining converse proving $I_c(\rho, \mathcal{A}_{G, N_B}^{\otimes m}) < 0$ for all widely separated mixtures of $r \ge 2$ pure $m$-mode Gaussian states whenever $x \ge x_*^{\mathrm{amp}}(G)$. Combining $x_*^{\mathrm{amp}}(G)$ with finite-separation parallel displaced squeezed states strictly surpasses the multimode Gaussian capacity threshold $x_G(G)$ across the **entire** gain axis $G > 1$, and explicit finite-separation Gaussian and non-Gaussian Fock-comb witnesses strictly beat $x_*^{\mathrm{amp}}(G)$ on $1 < G \le 3$, proving that the large-separation and Gaussian-mixture hypotheses in the converse are both essential.

## Approach

1. **Audit of `2026-12-12-codex-new-r1-h.md`.** We checked every algebraic step of the $x \ge 1/2$ anti-degradability factorization, both the lower and upper bounds establishing $\lim_{t \downarrow 0} I_c = F(s_E, z) - F(s_B, 1)$, the large-$d$ integrals ($\pi/\ln 2$ and $\pi^2/(4\ln 2)$) yielding $L(G)$ and the equality threshold $G < 4/(4-\pi)$, and Claim 2's concavity/arithmetic check ($13^{13} > 16^{12}$).
2. **Sharp Gaussian-mixture characterization (Direction B + perpendicular squeezing).** Motivated by the passive-symplectic intertwining method of `2026-12-12-codex-new-r1-c.md` on the thermal attenuator, we derived the dual symplectic-intertwining inequality for $\mathcal{A}_{G, N_B}$ (reversing the environment-output momenta $p_{E_1'}$ after taking matrix powers and choosing $L = (I, -cI)$ with $c = (u+1)/(\sqrt{G} z)$, dual to $c = (u-1)/(\sqrt{a} z)$ on the attenuator). This yielded the closed-form converse threshold $x_*^{\mathrm{amp}}(G)$ strictly above $L(G)$. Checking why a gap existed between $L(G)$ and $x_*^{\mathrm{amp}}(G)$ led directly to replacing parallel squeezing ($V_1 = V_2 = \operatorname{diag}(v, 1/v)$) with **perpendicular squeezing** ($V_1 = \operatorname{diag}(v, 1/v)$, $V_2 = \operatorname{diag}(1/v, v)$) displaced at $45^\circ$ (analogous to Mele et al.'s attenuator construction), which saturates $x_*^{\mathrm{amp}}(G)$ with an exact algebraic factorization.
3. **Finite-separation and non-Gaussian exploration (Direction A).** We combined the exact non-asymptotic finite-$(d, t)$ lower bound from `2026-12-12-codex-new-r1-h.md` with exact Kraus Fock-space simulations ($\mathcal{A}_{G, N_B} = \mathcal{A}_{G+x, 0} \circ \mathcal{E}_{G/(G+x), 0}$) to test finite-$d$ Gaussian mixtures, biased priors, $M$-ary combs, squeezed cat codes, and rank-2 Fock combs across $G \in (1, 100]$.

## Claims

1. **[proved]** **Audit of `2026-12-12-codex-new-r1-h.md`.** Every claim and proof step in `2026-12-12-codex-new-r1-h.md` (converse for $x \ge 1/2$, both opposite bounds for $\lim_{t \downarrow 0} I_c = F(s_E, z) - F(s_B, 1)$, large-$d$ asymptotics giving $x < L(G)$ and equality for $1 < G < 4/(4-\pi)$, and Claim 2's Gaussian comparison for $G \ge 4$) is mathematically correct.
2. **[proved]** **Strict improvement over $L(G)$ for all $G > 1$ via perpendicular displaced squeezed vacua.** Let $k = G - 1 > 0$, $u = 2N_B + 1 > 1$, $x = k N_B = k(u-1)/2$, and
   $$
   x_*^{\mathrm{amp}}(G) := \frac{3 - 4k + \sqrt{16k^2 + 8k + 9}}{16} \qquad \Longleftrightarrow \qquad 4u(G - ku) = u + 1.
   $$
   Then for every $G > 1$:
   - $x_*^{\mathrm{amp}}(G) > L(G)$ strictly, with exact polynomial gap $(4k+3)^2(16k^2+8k+9) - (16k^2+16k+7)^2 = 32(2k+1) > 0$, $x_*^{\mathrm{amp}}(1^+) = 3/8$ (vs. $L(1^+) = 1/(2\sqrt{2})$), and $x_*^{\mathrm{amp}}(G) - L(G) \sim 1/(64k^2)$ as $G \to \infty$.
   - For every $0 < x < x_*^{\mathrm{amp}}(G)$, there exists $v_0 > 0$ such that for all $v \in (0, v_0)$ and all sufficiently large $d$, the equiprobable rank-2 mixture of perpendicularly squeezed vacua with covariances $V_1 = \operatorname{diag}(v, 1/v)$, $V_2 = \operatorname{diag}(1/v, v)$ and means $\pm \frac{d}{2\sqrt{2}}(1, 1)$ satisfies $I_c(\rho, \mathcal{A}_{G, N_B}) > 0$; hence $Q(\mathcal{A}_{G, N_B}) > 0$ for all $x < x_*^{\mathrm{amp}}(G)$, and $k N_B^*(G) \ge x_*^{\mathrm{amp}}(G)$.
3. **[proved]** **Sharp multimode Gaussian-mixture converse at $x_*^{\mathrm{amp}}(G)$ with quantitative squeezing scaling.** Fix $G > 1$ and $x \ge x_*^{\mathrm{amp}}(G)$ (i.e. $4u(G - ku) \le u + 1$).
   - *(Displacement exponent dominance.)* For $x \in [x_*^{\mathrm{amp}}(G), 1/2]$, every pair of pure $m$-mode Gaussian inputs with distinct means satisfies $D_E(s) > D_B(s)$ for every $s \in (0, 1)$, where $\operatorname{Tr}(\rho_{Yi}^s \rho_{Yj}^{1-s}) = F_Y(s) e^{-D_Y(s)}$.
   - *(Multimode negativity.)* For any $1 \le S < \infty$, any $m \ge 1$, and any mixture $\rho = \sum_{i=1}^r p_i |\psi_i\rangle\langle\psi_i|$ ($r \ge 2$, $p_{\min} = \min_i p_i > 0$) of pure $m$-mode Gaussian states with covariances $S^{-1} I_{2m} \preceq V_i \preceq S I_{2m}$ and minimum Euclidean mean separation $d = \min_{i < j} \|\mu_i - \mu_j\|_2$, there exists an explicit $C = C(G, x, S)$ growing polynomially in $S$ — specifically $C = O(S^{11})$ at $x = x_*^{\mathrm{amp}}(G)$ and $C = O(S^9)$ for $x \in (x_*^{\mathrm{amp}}(G), 1/2]$ (and $O(S^5)$ when $s_{ij} = 1/2$, with $x > 1/2$ following by data processing) — such that
     $$
     d^2 \ge C\bigl(m + \ln(1/p_{\min})\bigr) \quad \Longrightarrow \quad I_c\bigl(\rho, \mathcal{A}_{G, N_B}^{\otimes m}\bigr) < 0.
     $$
     In particular, the converse remains valid even for unboundedly growing squeezing $S = S(d)$ provided $S(d)^{11} = o\bigl(d^2 / (m + \ln(1/p_{\min}))\bigr)$ at $x = x_*^{\mathrm{amp}}(G)$ (or $S(d)^9$ strictly inside $x > x_*^{\mathrm{amp}}(G)$).
4. **[proved]** **Strict finite-$d$ dominance over $L(G)$ on $1 < G < 4/(4-\pi)$ and exact rational crossing at $G = 4/3$.**
   - For every $1 < G < 4/(4-\pi)$, there exists $\epsilon(G) > 0$ and finite $(d, t)$ such that parallel displaced squeezed vacua satisfy $I_c(d, t) > 0$ for all $x < L(G) + \epsilon(G)$.
   - Comparing $x_*^{\mathrm{amp}}(G)$ with the multimode Gaussian threshold $x_G(G)$ (defined by $g(x_G/k) = \log_2(G/k)$), the two curves intersect exactly at the rational point $(G, x) = (4/3, 1/3)$ (where $N_B = 1$, $g(1) = 2 = \log_2 4$) and at $G_2 \approx 1.702222$; thus $x_*^{\mathrm{amp}}(G) > x_G(G)$ on $(1, 4/3) \cup (G_2, \infty)$.
5. **[sketch]** **Full-axis Gaussian dominance for every $G > 1$ and finite-separation surpassal of $x_*^{\mathrm{amp}}(G)$.** Evaluating the exact proved non-asymptotic lower bound $I_c(d, t) \ge F(s_E(t), z_t) - F(s_B(t), 1)$ via adaptive quadrature at the fixed finite witness $(d, t) = (4.8, 10^{-4})$ yields strictly positive coherent information across $G \in [1.30, 1.73]$ at $x = x_G(G)$ (covering the entire middle window $[4/3, G_2]$ with overlap on both sides, hence establishing non-Gaussian rank-2 advantage over all multimode Gaussian inputs for **every** $G > 1$) and across $G \in [4/3, 2.00]$ at $x = x_*^{\mathrm{amp}}(G)$ (reaching $x = 0.3218$ at $G = 1.5$ and $x = 0.2987$ at $G = 2.0$, showing the large-separation condition in Claim 3 cannot be dropped). (Tagged `[sketch]` rather than `[proved]` only because the 1D quadrature evaluation of $F$ is floating-point adaptive quadrature rather than interval arithmetic; the analytical inequality $I_c(d,t) \ge F(s_E(t), z_t) - F(s_B(t), 1)$ is `[proved]`.)
6. **[sketch]** **Explicit non-Gaussian Fock-comb witnesses strictly beating $x_*^{\mathrm{amp}}(G)$ at moderate gain.** Exact Fock-space Kraus computations ($\mathcal{A}_{G, N_B} = \mathcal{A}_{G+x, 0} \circ \mathcal{E}_{G/(G+x), 0}$, output cutoff $N_{\mathrm{out}} = 150$, trace defect $|1 - \operatorname{Tr}\rho_B| < 10^{-14}$) exhibit explicit finite-support rank-2 inputs strictly surpassing $x_*^{\mathrm{amp}}(G)$:
   - 2-level diagonal Fock comb $0.7946|0\rangle\langle 0| + 0.2054|12\rangle\langle 12|$ at $G = 2.0, x = 0.2966 > x_*^{\mathrm{amp}}(2.0) = 0.296535$: $I_c = +1.282 \times 10^{-4}$.
   - Rank-2 $s = 2$ coherent Fock combs ($|0_L\rangle \in \operatorname{span}\{|4j\rangle\}$, $|1_L\rangle \in \operatorname{span}\{|4j+2\rangle\}$) at $G = 1.2, x = 0.3550 > x_*^{\mathrm{amp}}(1.2) = 0.347038$ ($I_c = +1.101 \times 10^{-4}$), at $G = 1.5, x = 0.3300 > x_*^{\mathrm{amp}}(1.5) = 0.320194$ ($I_c = +4.095 \times 10^{-5}$), and at $G = 2.0, x = 0.2980 > x_*^{\mathrm{amp}}(2.0) = 0.296535$ ($I_c = +1.240 \times 10^{-4}$).
   (Tagged `[sketch]` because Fock truncation and eigendecomposition are double-precision floating-point rather than interval-certified.)

## Details

### 1. Independent audit of `2026-12-12-codex-new-r1-h.md` (Claim 1)

- **Converse ($x \ge 1/2$).** In vacuum-variance-1 units ($[\hat q, \hat p] = 2i$, vacuum covariance $I_2$), $\mathcal{A}_{G, N_B}$ maps $\mu \mapsto \sqrt{G}\,\mu$ and $V \mapsto G V + k b I_2$ where $b = 2N_B + 1$ and $k = G - 1$. At $x = k N_B = 1/2$, $k b = k + 2x = k + 1 = G$. Composing $\mathcal{A}_{2G, 0}$ ($\mu \mapsto \sqrt{2G}\,\mu$, $V \mapsto 2G V + (2G-1)I_2$) with $\mathcal{E}_{1/2, 0}$ ($\mu \mapsto \mu/\sqrt{2}$, $V \mapsto V/2 + I_2/2$) yields $\mu \mapsto \sqrt{G}\,\mu$ and $V \mapsto G V + G I_2$. Since $\mathcal{E}_{1/2, 0}$ is anti-degradable, $Q(\mathcal{A}_{G, 1/(2k)}) = 0$; larger $x$ composes with additive classical Gaussian noise $\mathcal{N}_\sigma$ on the output, preserving $Q = 0$ by data processing. Verified.
- **Bob's $t \downarrow 0$ limit.** Output covariance is $\operatorname{diag}(u_B, v_B)$ with $u_B = Gt + kb$ and $v_B = G/t + kb$. Since $u_B v_B > (G+k)^2 > 1$ for all $t > 0$, $u_B - 1/v_B > 0$, so Bob's state is a classical Gaussian displacement of variance $u_B - 1/v_B$ of the pure squeezed state $\operatorname{diag}(1/v_B, v_B)$, while homodyne $q_B$ has variance $u_B$. Data processing brackets $H(X|B)$ between $F(d\sqrt{G}/(2\sqrt{u_B - 1/v_B}), 1)$ and $F(d\sqrt{G}/(2\sqrt{u_B}), 1)$, both tending to $F(s_B, 1)$. Verified.
- **Eve's $t \downarrow 0$ lower and upper bounds.** Because the two-mode squeezer acts on $(q_A, q_e)$ by $M = \begin{pmatrix}\sqrt{G} & \sqrt{k} \\ \sqrt{k} & \sqrt{G}\end{pmatrix}$ ($\det M = 1$) and on $(p_A, p_e)$ by $M^{-T}$ with no $q$-$p$ mixing, the joint $(B, C, R)$ wavefunction is the positive square root of the classical Gaussian position density. Relabeling $w = y - (\sqrt{G} - \alpha)a$ with $\alpha = u_B / (\sqrt{G}(t+b))$ cancels the $a$-dependence in the conditional $C$-mean, leaving an $R$-mean shift $-d\sqrt{k/G}\,c/(t+b)$; the $(R, R)$ entry of the conditional precision matrix remains $b$ because the squeezer fixes $R$ and conditioning preserves the complementary precision block. Integrating the product of two Gaussian square roots gives squared overlap $z_t = \exp[-d^2 k b c^2 / (4G(t+b)^2)] \to z$. For the matching upper bound, measuring $q_C$ (variance $h = kt + Gb$) and shifting $q_R$ by $-\sqrt{G} c q_C/h$ leaves $R$ with $q$-variance $b - Gc^2/h = 1/b + k t c^2/(b(kt+Gb)) \downarrow 1/b$ and unchanged $p$-variance $b$; strong continuity of Weyl translations plus Winter's Lemma 2 and dominated convergence (integrand bounded by $1$ bit) give $\limsup_{t\downarrow 0} H(X|E) \le F(s_E, z)$. Verified.
- **Asymptotics & Claim 2.** Both integrals $I_1 = \int_{\mathbb{R}} \cosh v\, f(\operatorname{sech}^2 v)\,dv = \pi/\ln 2$ and $I_2 = \int_{\mathbb{R}} \frac{v}{2\sinh v \ln 2}\,dv = \pi^2/(4\ln 2)$ are verified analytically and numerically (in `code/verify_amplifier_audit_and_extensions.py`), giving prefactor $(s_B/s_E)(I_2/I_1) = \pi G/(4k) > 1 \iff G < 4/(4-\pi) \approx 4.6598$. In Claim 2, at $r = 1/k = 1/3$ ($G=4$), $(\ln 2) g(r/4) - \ln(1+r) = \frac{1}{12}\ln(13^{13}/16^{12}) > 0$ since $13^{13} = 302{,}875{,}106{,}592{,}253 > 281{,}474{,}976{,}710{,}656 = 16^{12}$, and its second derivative $1/(1+r)^2 - 1/[r(4+r)] = -(1 + 2r - 3r^2)/[r(4+r)(1+r)^2]$ is strictly negative on $(0, 1/3]$. Verified.

### 2. Proof of Claim 2 (Achievability up to $x_*^{\mathrm{amp}}(G)$ and $x_*^{\mathrm{amp}}(G) > L(G)$)

**Strict inequality $x_*^{\mathrm{amp}}(G) > L(G)$.** With $k = G - 1 > 0$, $x_*^{\mathrm{amp}}(G) > L(G)$ is equivalent to
$$
4k + 3 + \sqrt{16k^2 + 8k + 9} > 8\sqrt{k^2 + k + \tfrac{1}{2}} = \sqrt{64k^2 + 64k + 32}.
$$
Squaring both positive sides and rearranging gives
$$
(4k + 3)\sqrt{16k^2 + 8k + 9} > 16k^2 + 16k + 7.
$$
Squaring again yields the exact polynomial identity
$$
(4k + 3)^2(16k^2 + 8k + 9) - (16k^2 + 16k + 7)^2 = 32(2k + 1) > 0 \qquad \forall k > 0.
$$
As $k \downarrow 0$, $x_*^{\mathrm{amp}}(1^+) = (3 + 3)/16 = 3/8 = 0.375 > 1/(2\sqrt{2}) = L(1^+)$; as $k \to \infty$, $x_*^{\mathrm{amp}}(G) = \frac{1}{4} + \frac{1}{16k} + O(k^{-2})$ and $x_*^{\mathrm{amp}}(G) - L(G) \sim 1/(64k^2)$.

**Stinespring dilation and single-mode power covariances.** Write $u = 2N_B + 1 > 1$, $z = \sqrt{u^2 - 1}$. Purify the bath mode $e_1$ by $R$ in a two-mode squeezed vacuum with position block $\begin{pmatrix} u & z \\ z & u \end{pmatrix}$ and momentum block $\begin{pmatrix} u & -z \\ -z & u \end{pmatrix}$. Two-mode squeezing acts by
$$
q_B = \sqrt{G}\,q_A + \sqrt{k}\,q_{e_1}, \quad q_{E_1'} = \sqrt{k}\,q_A + \sqrt{G}\,q_{e_1}, \quad
p_B = \sqrt{G}\,p_A - \sqrt{k}\,p_{e_1}, \quad p_{E_1'} = -\sqrt{k}\,p_A + \sqrt{G}\,p_{e_1}.
$$
For a pure input with diagonal covariance $\operatorname{diag}(v, 1/v)$:
- Bob has covariance $\operatorname{diag}(b, b')$ with $b = Gv + ku$, $b' = G/v + ku$, and symplectic eigenvalue $w = \sqrt{bb'} > 1$.
- Eve $E = (E_1', R)$ has block-diagonal covariance $X(v) \oplus P(v)$ with
  $$
  X(v) = \begin{pmatrix} kv + Gu & \sqrt{G}\,z \\ \sqrt{G}\,z & u \end{pmatrix}, \qquad
  P(v) = \begin{pmatrix} k/v + Gu & -\sqrt{G}\,z \\ -\sqrt{G}\,z & u \end{pmatrix}.
  $$
  Direct computation gives $\det X = v b'$, $\det P = b/v$, $\det(XP) = w^2$, and $\operatorname{Tr}(XP) = w^2 + 1$ (since $k^2 + 2G = G^2 + 1$), so Eve's symplectic eigenvalues are $\{w, 1\}$ (also guaranteed by Schmidt decomposition of the pure joint $BE$ state). By Pirandola–Lloyd [PL, Theorem 2], the normalized $s$-power covariance of any Gaussian state with symplectic spectrum $\{w, 1\}$ (or $\{w\}$) is
  $$
  V(s) = (1 + \ell) V - \ell\,\Omega V^{-1} \Omega^T, \qquad \ell = \frac{w\coth(s\operatorname{arccoth} w) - w^2}{w^2 - 1}.
  $$
  At $s = 1/2$, $\coth(\frac{1}{2}\operatorname{arccoth} w) = w + \sqrt{w^2 - 1}$, so $\ell = w / \sqrt{w^2 - 1} = 1 + \frac{1}{2w^2} + O(w^{-4})$.

**Perpendicular squeezing exponent comparison.** Take $V_1 = \operatorname{diag}(v, 1/v)$, $V_2 = \operatorname{diag}(1/v, v)$, and mean difference $\Delta = \frac{d}{\sqrt{2}}(1, 1)$. Both states share the same $w = \sqrt{bb'}$, with $w^2 = \frac{Gku}{v} + G^2 + k^2 u^2 + O(v)$ as $v \downarrow 0$, so $\ell = 1 + \frac{v}{2Gku} + O(v^2)$. By $q \leftrightarrow p$ symmetry (and negating $p_{E_1'}$, which leaves $\Delta_{E_1',p}^2$ unchanged), Bob's and Eve's $q$- and $p$-blocks contribute identically, and $s = 1/2$ is the exact global maximizer of both $D_B(s)$ and $D_E(s)$ (since $\operatorname{Tr}(\rho_{Y1}^s \rho_{Y2}^{1-s})$ is log-convex in $s$ and symmetric under $s \leftrightarrow 1 - s$ by the swap-and-rotate symmetry). Specifically:
- Bob's $q$-entry of $B_1(1/2) + B_2(1/2)$ is
  $$
  \beta(v) = \bigl[(1+\ell)b - \ell/b'\bigr] + \bigl[(1+\ell)b' - \ell/b\bigr] = \frac{2G}{v} + 4ku - \frac{1}{2ku} + O(v),
  $$
  so $\frac{k}{G}\beta(v) = \frac{2k}{v} + \frac{4k^2 u}{G} - \frac{1}{2Gu} + O(v)$ and $D_B(1/2) = \frac{G d^2}{2\beta(v)}$.
- Eve's $q$-block $M_E(v) = E_{1,q}(1/2) + E_{2,q}(1/2) = (1+\ell)(X(v)+X(1/v)) - \ell(P(v)^{-1}+P(1/v)^{-1})$ satisfies, as $v \downarrow 0$ (retaining the $O(1)$ cross term $(\ell - 1)\cdot(k/v) = \frac{1}{2Gu} + O(v)$!),
  $$
  M_E(v) = \begin{pmatrix} \frac{2k}{v} + 4Gu - \frac{u}{G} + \frac{1}{2Gu} & \frac{(4G-1)z}{\sqrt{G}} \\ \frac{(4G-1)z}{\sqrt{G}} & 3u - \frac{1}{u} \end{pmatrix} + O(v).
  $$
  Its Schur complement $S_E(v) = M_{E,11} - M_{E,12}^2 / M_{E,22}$ satisfies $D_E(1/2) = \frac{k d^2}{2 S_E(v)}$. Subtracting $\frac{k}{G}\beta(v)$ cancels $\frac{2k}{v}$ identically and factors cleanly:
  $$
  S_E(v) - \frac{k}{G}\beta(v) = \frac{(8G - 5)u^2 + 1}{Gu} - \frac{(4G - 1)^2 u(u^2 - 1)}{G(3u^2 - 1)} + O(v) = \frac{\bigl(4ku^2 + (4G-1)u + 1\bigr)\,\bigl(4u(G-ku) - (u+1)\bigr)}{Gu(3u^2 - 1)} + O(v).
  $$
  For $0 < x < x_*^{\mathrm{amp}}(G)$, $4u(G-ku) - (u+1) > 0$, so $\lim_{v \downarrow 0}(S_E(v) - \frac{k}{G}\beta(v)) > 0$. Fixing a sufficiently small $v > 0$ gives $D_B(1/2) > D_E(1/2)$ strictly!

**From $D_B(1/2) > D_E(1/2)$ to $I_c > 0$ at large $d$.** Fix such a $v > 0$ and write $D_B = \alpha_B d^2$, $D_E = \alpha_E d^2$ with $\alpha_B > \alpha_E > 0$. Because both conditional inputs are pure, $I_c = H(X|E) - H(X|B)$.
- *Bob upper bound:* By the quantum Chernoff upper bound of Audenaert et al. [Aud], which holds in infinite dimensions, $e_B \le \frac{1}{2}\operatorname{Tr}(\rho_{B1}^{1/2}\rho_{B2}^{1/2}) = \frac{1}{2} F_B(1/2) e^{-\alpha_B d^2} \le \frac{1}{2} e^{-\alpha_B d^2}$ (using $F_B(1/2) \le 1$ by Hölder). By measurement and Fano's inequality, $H(X|B) \le h_2(e_B) = O(d^2 e^{-\alpha_B d^2})$.
- *Eve lower bound:* Even though $\rho_{E1}, \rho_{E2}$ are not faithful (they have a pure symplectic mode $1$), writing their spectral decompositions over strictly positive eigenvalues $\rho_{E1} = \sum_{\lambda_\alpha > 0} \lambda_\alpha |f_\alpha\rangle\langle f_\alpha|$, $\rho_{E2} = \sum_{\mu_\beta > 0} \mu_\beta |g_\beta\rangle\langle g_\beta|$, the projection-splitting inequality of `2026-12-12-codex-new-r1-c.md` still holds (completeness of the full ONB gives $\sum_{\lambda_\alpha > 0} |\langle f_\alpha, \Pi g_\beta\rangle|^2 \le \|\Pi g_\beta\|^2$, in the required direction!):
  $$
  e_E \ge \frac{1}{4}\sum_{\lambda_\alpha > 0, \mu_\beta > 0} \min(\lambda_\alpha, \mu_\beta)\,|\langle f_\alpha, g_\beta\rangle|^2.
  $$
  Define the tilted law $\pi_{1/2}(\alpha, \beta) = \lambda_\alpha^{1/2} \mu_\beta^{1/2} |\langle f_\alpha, g_\beta\rangle|^2 / Z_E(1/2)$ over positive-weight pairs, where $Z_E(s) = \operatorname{Tr}(\rho_{E1}^s \rho_{E2}^{1-s}) = F_E(s) e^{-D_E(s)}$ is finite and real-analytic on $(0, 1)$ with $Z_E(s) = Z_E(1 - s)$. At $s = 1/2$, symmetry gives $\mathbb{E}_{\pi_{1/2}}[\ln(\lambda_\alpha/\mu_\beta)] = (\ln Z_E)'(1/2) = 0$ and $\operatorname{Var}_{\pi_{1/2}}(\ln(\lambda_\alpha/\mu_\beta)) = (\ln Z_E)''(1/2) = (\ln F_E)''(1/2) - D_E''(1/2) = O(1 + d^2)$ (since $v > 0$ is fixed). Chebyshev's inequality gives mass $\ge 1/2$ on $|\ln(\lambda_\alpha/\mu_\beta)| \le O(1 + d)$, where $\min(\lambda, \mu) \ge \lambda^{1/2}\mu^{1/2} e^{-|\ln(\lambda/\mu)|/2}$. Hence $e_E \ge \frac{1}{8} F_E(1/2) e^{-\alpha_E d^2 - O(d)}$ (note $F_E(1/2) > 0$ is independent of $d$). Finally, $H(X|E) \ge H_{\min}(X|E) = -\log_2(1 - e_E) \ge e_E / \ln 2$ (using the elementary 3-line SDP-dual proof noted in our companion attenuator attempt, or [FAR]). Since $\alpha_B > \alpha_E$, $H(X|E) > H(X|B)$ for all sufficiently large $d$, proving $I_c > 0$.

### 3. Proof of Claim 3 (Sharp multimode converse at $x \ge x_*^{\mathrm{amp}}(G)$)

For $x > 1/2$, $\mathcal{A}_{G, N_B}$ is anti-degradable ($Q = 0$, and $I_c(\rho, \mathcal{A}_{G, N_B}^{\otimes m}) \le 0$ for all $\rho$, with strict negativity for $r \ge 2$ distinct pure inputs by data processing from $x = 1/2$, since composing with additive classical noise strictly decreases $I_c$ or preserves the strict inequality from $x = 1/2$ by postprocessing Bob). Hence assume $x \in [x_*^{\mathrm{amp}}(G), 1/2]$, i.e., $k u \le G$ and $4u(G - ku) \le u + 1$.

**Passive-symplectic intertwining for the amplifier.** Any pure $m$-mode Gaussian input covariance $V_i$ is diagonalized by a passive orthogonal symplectic matrix $K_i \in \mathrm{Sp}(2m, \mathbb{R}) \cap \mathrm{O}(2m)$ (Bloch–Messiah decomposition): $V_i = K_i \operatorname{diag}(v_1, \dots, v_m, v_1^{-1}, \dots, v_m^{-1}) K_i^T$. Because the two-mode squeezer couples $\hat a$ with $\hat e_1^\dagger$ (antilinear in the bath mode), applying $K_i$ to $A$ commutes with $\mathcal{A}_{G, N_B}^{\otimes m}$ when $E_1$ transforms by the conjugate passive transformation $\bar{K}_i = Z K_i Z$ ($Z = \operatorname{diag}(I_m, -I_m)$), which in turn leaves the $m$-mode bath-purifier TMSV invariant when $R$ transforms by $K_i$ (since $\bar{K}_i (z Z) K_i^T = z Z K_i Z Z K_i^T = z Z$). Thus on $E = (E_1', R)$, the unitary acts symplectically as $\bar{K}_i \oplus K_i$. Now apply the coordinate reflection $J = \operatorname{diag}(Z, I_{2m})$ (negating the momenta of $E_1'$) **after** taking the matrix power $E_i(s)$, setting $E_i^{\mathrm{rev}}(s) := J E_i(s) J$. Then:
1. $J(\bar{K}_i \oplus K_i)J = K_i \oplus K_i$, so $L := (I_{2m}, -c I_{2m})$ intertwines $K_i \oplus K_i$ and $K_i$: $L(K_i \oplus K_i) = K_i L$.
2. The input displacement difference $\Delta$ maps to $\Delta_B = \sqrt{G}\,\Delta$ and $\Delta_E = (\sqrt{k}\, Z\Delta, 0)$, so $\Delta_E^{\mathrm{rev}} := J\Delta_E = (\sqrt{k}\,\Delta, 0)$, and hence $L\Delta_E^{\mathrm{rev}} = \sqrt{k}\,\Delta = \sqrt{k/G}\,\Delta_B$.
3. On each diagonalized single mode, conjugating the momentum block $(1+\ell)P(v) - \ell X(v)^{-1}$ by $\operatorname{diag}(-1, 1)$ gives $(1+\ell)X(1/v) - \ell P(1/v)^{-1}$ (identical to the position block with $v \leftrightarrow 1/v$).

**Exact scalar comparison.** Set $c := \frac{u + 1}{\sqrt{G}\,z}$ (so $u - c\sqrt{G}\,z = -1$ and $c^2 = \frac{u+1}{G(u-1)}$). Each diagonal entry of $L E_i^{\mathrm{rev}}(s) L^T - \frac{k}{G} B_i(s)$ equals $(1 + \ell) A - \ell R$, where:
$$
A = (1, -c) X(v) (1, -c)^T - \frac{k}{G} b = \frac{G^2 - k^2}{G} u - 2(u + 1) + \frac{(u + 1)u}{G(u - 1)} = \frac{2(G - ku)}{G(u - 1)} = \frac{2(1 - 2x)}{G(u - 1)},
$$
independent of $v$ (since $(G^2 - k^2)u(u-1) - 2G(u^2-1) + u(u+1) = (k-G+1)u^2 - (G+k-1)u + 2G = 2(G - ku)$). Compare with $\frac{c^2}{2u} = \frac{u + 1}{2Gu(u - 1)}$:
$$
A \le \frac{c^2}{2u} \iff 4u(G - ku) \le u + 1 \iff x \ge x_*^{\mathrm{amp}}(G)!
$$
For $R$, since $P(v)^{-1} = \frac{1}{ku/v + G}\begin{pmatrix} u & \sqrt{G}\,z \\ \sqrt{G}\,z & k/v + Gu \end{pmatrix}$ and $(u - c\sqrt{G}\,z)^2 = (-1)^2 = 1$:
$$
R = (1, -c) P(v)^{-1} (1, -c)^T - \frac{k}{G b'} = \frac{c^2}{u} + \frac{1}{u(ku/v + G)} - \frac{k}{G(G/v + ku)} = \frac{c^2}{u} + \frac{(G^2 - k^2 u^2)/v}{Gu(ku/v + G)(G/v + ku)} \ge \frac{c^2}{u},
$$
because $ku \le G$ for $x \le 1/2$. As proved in `2026-12-12-codex-new-r1-c.md`, $\ell > w\operatorname{arccoth}(w)(1/s - 1) > 1/s - 1$, and more quantitatively $\ell \ge (1 + \epsilon_0)(1/s - 1)$ with $\epsilon_0 := w_{\max}\operatorname{arccoth}(w_{\max}) - 1 > \frac{1}{3 w_{\max}^2} = \Theta(S^{-1})$. Therefore each diagonal entry satisfies
$$
(1 + \ell) A - \ell R \le (1 - \ell)\frac{c^2}{2u} \le \left(2 - \frac{1}{s} - \epsilon_0\left(\frac{1}{s} - 1\right)\right)\frac{c^2}{2u}
$$
(and when $x > x_*^{\mathrm{amp}}(G)$, letting $\gamma_{\mathrm{ch}} := \frac{c^2}{2u} - A > 0$, we gain an additional $S$-independent term $-(1+\ell)\gamma_{\mathrm{ch}} \le -\gamma_{\mathrm{ch}}/s$). Because the RHS is a scalar, conjugating by $K_i$ and adding the bound for state $j$ at $1 - s$ (using $\frac{1}{s} + \frac{1}{1-s} \ge 4$) yields
$$
L\bigl[E_i^{\mathrm{rev}}(s) + E_j^{\mathrm{rev}}(1 - s)\bigr]L^T \preceq \frac{k}{G}\bigl[B_i(s) + B_j(1 - s)\bigr] - \Gamma I_{2m},
$$
with $\Gamma = \epsilon_0 \frac{c^2}{u} = \Theta(S^{-1})$ at $x = x_*^{\mathrm{amp}}(G)$ and $\Gamma \ge 4\gamma_{\mathrm{ch}} = \Theta(1)$ for $x \in (x_*^{\mathrm{amp}}(G), 1/2]$. By the least-squares inequality $h^T M^{-1} h \ge (Lh)^T (LML^T)^{-1} (Lh)$ applied to $h = \Delta_E^{\mathrm{rev}}$, we obtain $D_E(s) > D_B(s)$ for all $s \in (0, 1)$.

**From overlaps to multimode negativity with explicit $S$-scaling.** The reduction from $D_E(s) > D_B(s)$ to $I_c < 0$ for $d^2 \ge C(m + \ln(1/p_{\min}))$ follows the exact pipeline of `2026-12-12-codex-new-r1-c.md` Claim 3 (which we independently audited in full in our companion attenuator attempt):
1. Bob's output symplectic eigenvalues lie in $[w_{\min}, w_{\max}]$ with $w_{\min} = G + ku > 1$ and $w_{\max} = \sqrt{(GS+ku)(G/S+ku)} = \Theta(\sqrt{S})$.
2. At $s = 1/2$, $\|B_i(1/2)\| \le 2(GS + ku) = O(S)$, so $D_B(1/2)/h^2 \ge k_0 = \Omega(S^{-1})$; as $s \to 0^+$, $B_i(s) \succeq \frac{ku}{s w_{\min}\operatorname{arccoth} w_{\min}} I = \Omega(1/s) I$ (independent of $S$), so every maximizer $s_{ij} \in \arg\max_s D_B(s)$ satisfies $\min(s_{ij}, 1 - s_{ij}) \ge s_0 = \Omega(S^{-1})$.
3. On $[s_0, 1 - s_0]$, $\Lambda_B := \max \|B_i(s) + B_j(1-s)\| = O(S / s_0) = O(S^2)$, and $D_B(s)/h^2 \le K = O(1)$ (independent of $S$). Inverting the matrix gap $\Gamma I_{2m}$ gives $D_E(s_{ij}) \ge (1 + \frac{\Gamma}{(k/G)\Lambda_B}) J_{ij} \ge J_{ij} + \delta h^2$ with $\delta = \Omega(\Gamma / S^3)$: $\delta = \Omega(S^{-4})$ at $x = x_*^{\mathrm{amp}}(G)$ and $\delta = \Omega(S^{-3})$ for $x > x_*^{\mathrm{amp}}(G)$.
4. Bob's lower bound via binary projection splitting + tilting at $s_{ij}$ + Chebyshev gives $e_B \ge \frac{p_{\min}}{2} e^{-J - O(m S + S^{3/2} d)}$ (since $-\ln F_B(s_{ij}) = O(m \ln S)$, $|(\ln F_B)'(s_{ij})| = O(m/s_0) = O(m S)$, $|(\ln F_B)''(s_{ij})| = O(m/s_0^2) = O(m S^2)$, and $|D_B''(s_{ij})| = O(S^2 h^2) = O(S^3 d^2)$ using $h \le \sqrt{K/k_0}\,d = O(\sqrt{S}\,d)$).
5. Eve's upper bound via truncation at $e^{-M d^2}$ ($M > 2(K+\delta)$), trace loss $\le e^{-Md^2/2} \operatorname{Tr}\sqrt{\rho_{Ei}} \le e^{-Md^2/2 + O(m \ln S)}$, power-of-2 eigenvalue rounding ($T = O(1 + d^2)$ distinct eigenvalues), and Ke Li's Theorem 2 [Li] gives $e_E \le e^{-J - \delta d^2 + O(m \ln S + \ln r + \ln(2+d))}$.
6. Balancing $e_B$ against Fano's $h_2(e_E) + e_E \log_2(r-1)$ requires both $\delta d^2 \gg m S + \ln(1/p_{\min})$ and $\delta d^2 \gg S^{3/2} d$ (i.e., $d^2 \gg S^3 / \delta^2$). Since $m \ge 1$, taking $C = O(S^3 / \delta^2)$ — explicitly $C = O(S^{11})$ at $x = x_*^{\mathrm{amp}}(G)$ and $C = O(S^9)$ for $x \in (x_*^{\mathrm{amp}}(G), 1/2]$ (or $O(S^5)$ when $s_{ij} = 1/2$) — rigorously suffices for all $m \ge 1$ and $p_{\min} > 0$.

### 4. Finite-$d$ dominance and exact rational crossing at $G = 4/3$ (Claims 4–5)

- For $1 < G < 4/(4-\pi)$, the asymptotic ratio $F(s_E, z)/F(s_B, 1) \to \pi G/(4k) > 1$ at $x = L(G)$ implies $F(s_E, z) - F(s_B, 1) > 0$ at some finite $d_0 > 0$ when $x = L(G)$. By continuity in $x$ at fixed $d_0$, positivity persists on $[L(G), L(G) + \epsilon(G))$, and then by the proved $t \downarrow 0$ limit for sufficiently small finite $t > 0$.
- At $G = 4/3$ ($k = 1/3$): $\log_2(G/k) = \log_2 4 = 2 = g(1)$, so $x_G(4/3) = (1/3)\cdot 1 = 1/3$. Meanwhile $16k^2 + 8k + 9 = 121/9 = (11/3)^2$, so $x_*^{\mathrm{amp}}(4/3) = (3 - 4/3 + 11/3)/16 = 1/3 = x_G(4/3)$ exactly!
- On the entire middle interval $[4/3, G_2]$ ($G_2 \approx 1.702222$) where $x_*^{\mathrm{amp}}(G) \le x_G(G)$, evaluating the exact proved non-asymptotic lower bound $I_c(d, t) \ge F(\frac{d\sqrt{Gt+kb}}{2\sqrt{G}(t+b)}, \exp(-\frac{d^2 k b c^2}{4G(t+b)^2})) - F(\frac{d\sqrt{G}}{2\sqrt{Gt+kb}}, 1)$ at $(d, t) = (4.8, 10^{-4})$ gives strictly positive values from $+2.10 \times 10^{-5}$ ($G = 1.30$) through $+3.89 \times 10^{-5}$ ($G = 4/3$) and $+1.62 \times 10^{-4}$ ($G = 1.50$) to $+3.88 \times 10^{-4}$ ($G = 1.73$), and at $x = x_*^{\mathrm{amp}}(G)$ gives $+2.94 \times 10^{-4}$ ($G = 1.50$) and $+2.05 \times 10^{-4}$ ($G = 2.00$).

### 5. Explicit non-Gaussian Fock-comb witnesses (Claim 6)

Using the exact covariance/Kraus factorization $\mathcal{A}_{G, N_B} = \mathcal{A}_{G+x, 0} \circ \mathcal{E}_{G/(G+x), 0}$ (since $(G+x)(\frac{G}{G+x} V + \frac{x}{G+x} I) + (G+x-1)I = G V + (k + 2x) I$), we evaluate $I_c(\rho) = S(\rho_B) - S(\rho_{A'B})$ for orthonormal rank-2 Fock combs $\rho = p_0 |v_0\rangle\langle v_0| + (1-p_0)|v_1\rangle\langle v_1|$ with output cutoff $N_{\mathrm{out}} = 150$:

| Channel $(G, x)$ | $L(G)$ | $x_*^{\mathrm{amp}}(G)$ | Witness type | $p_0$ | $I_c$ (bits) | $1 - \operatorname{Tr}\rho_B$ |
|---|---|---|---|---|---|---|
| $(2.0, 0.2966)$ | $0.290569$ | $0.296535$ | Diagonal $\{|0\rangle, |12\rangle\}$ | $0.7946$ | $+1.282 \times 10^{-4}$ | $+3.3 \times 10^{-16}$ |
| $(1.2, 0.3550)$ | $0.330116$ | $0.347038$ | Coherent $s=2$ ($n \le 24$) | $0.3332$ | $+1.101 \times 10^{-4}$ | $-2.2 \times 10^{-15}$ |
| $(1.5, 0.3300)$ | $0.309017$ | $0.320194$ | Coherent $s=2$ ($n \le 24$) | $0.3322$ | $+4.095 \times 10^{-5}$ | $-2.0 \times 10^{-15}$ |
| $(2.0, 0.2980)$ | $0.290569$ | $0.296535$ | Coherent $s=2$ ($n \le 16$) | $0.3906$ | $+1.240 \times 10^{-4}$ | $-1.1 \times 10^{-15}$ |

Exact rounded amplitudes for all witnesses are embedded and verified in `attempts/gaussian-thermal-amplifier-quantum-capacity/code/verify_amplifier_audit_and_extensions.py`.

## Verification

- **Reproducible code:** `attempts/gaussian-thermal-amplifier-quantum-capacity/code/verify_amplifier_audit_and_extensions.py` runs end-to-end in $< 3$ seconds with all assertions passing:
  1. Verifies the two integrals and Claim 2 arithmetic of `2026-12-12-codex-new-r1-h.md`.
  2. Verifies the multimode symplectic-intertwining Loewner inequality and $D_E(s) > D_B(s)$ over 150 randomized passive-symplectic instances per mode count $m \in \{1, 2, 3\}$ at $x \in \{x_*^{\mathrm{amp}}(G), \frac{1}{2}(x_*^{\mathrm{amp}}(G)+1/2), 1/2\}$.
  3. Verifies the exact algebraic factorization $S_E(v) - \frac{k}{G}\beta(v)$ to $< 3.2 \times 10^{-7}$ across $G \in [1.05, 100]$ and the exact polynomial identity proving $x_*^{\mathrm{amp}}(G) > L(G)$.
  4. Verifies the finite-$(d, t) = (4.8, 10^{-4})$ rigorous lower bound across $G \in [1.30, 2.00]$ and all four explicit Fock-comb witnesses with trace defect $< 10^{-14}$.
- **Novelty check:** We searched arXiv and literature for thermal-amplifier positivity, displaced squeezed vacuum mixtures, Pirandola–Lloyd Chernoff bounds, Mele et al. (`arXiv:2607.27449v2`), and Lin (`arXiv:2612.04887`). Mele et al. establish the perpendicular-squeezing threshold $a_*$ on the thermal attenuator and certify a single Fock-comb point $(G = 1.1441, N_B = 2.7)$ on the thermal amplifier; `2026-12-12-codex-new-r1-h.md` established the weaker parallel-squeezing curve $L(G)$ on the amplifier. Neither the exact sharp amplifier curve $x_*^{\mathrm{amp}}(G)$, its matching multimode symplectic-intertwining converse, its algebraic duality with $a_*$, nor the full-axis $G > 1$ rank-2 Gaussian-mixture dominance over $x_G(G)$ appears in those sources.

## Dead ends

1. **Beating $x = 1/4$ at high gain ($G \ge 5$, $G \to \infty$):** Despite extensive testing, we did **not** find any single-mode input beating $x_*^{\mathrm{amp}}(G)$ for $G \ge 5$ or pushing the high-gain threshold strictly above $x = 1/4$:
   - *Widely separated multimode Gaussian mixtures:* Claim 3 proves an exact impossibility barrier at $x_*^{\mathrm{amp}}(G) \to 1/4$ for all $m \ge 1$ and $r \ge 2$.
   - *Biased priors and $M$-ary equally spaced parallel-squeezed combs ($M = 3, 4, 5$) at finite $d$ ($t \downarrow 0$):* For $G \ge 5$ (above $4/(4-\pi) \approx 4.660$), both biased priors ($p \in \{0.1, 0.01\}$) and $M \in \{3, 4, 5\}$ give strictly negative $I_c$ at $x = x_*^{\mathrm{amp}}(G)$ for all tested $d \le 15$, performing strictly worse than $M = 2$ uniform.
   - *Squeezed cat codes and rank-2 Fock combs at $G = 3, 5, 10$:* Tested 2-cat, 3-lobe linear squeezed cat, 4-component perpendicular squeezed cat, $\mathbb{Z}_3$ squeezed cat, 2-level diagonal Fock combs ($m \le 48$), and BFGS-optimized rank-2 coherent Fock combs ($s \in \{1, 2, 3\}$, $N_{\mathrm{in}} \le 25$); none achieved positive coherent information at $x = x_*^{\mathrm{amp}}(G)$ for $G \ge 3$. The structural obstruction at large $G$ is that $\mathcal{A}_{G, N_B} = \mathcal{E}_{1-x, 0} \circ \mathcal{A}_{G/(1-x), 0}$ amplifies every finite-energy Fock feature into a broad thermalized state of mean photon number $\sim G(\bar n + 1)$ while still losing fraction $x$ of photons, whereas Gaussian mixtures evade this only via arbitrarily large phase-space separation (which hits the sharp $x_*^{\mathrm{amp}}(G) \to 1/4$ barrier). Whether $k N_B^*(G) \to 1/4$ or strictly exceeds $1/4$ as $G \to \infty$ remains open.
2. **Finite-$d$ perpendicular squeezing:** Unlike parallel squeezing (which strictly beats $x_*^{\mathrm{amp}}(G)$ at finite $d \approx 5$ on $1.33 \lesssim G \lesssim 3.05$), perpendicular displaced squeezed vacua at moderate $(\alpha, r)$ ($\alpha \le 2.5, r \le 1.2$) gave negative $I_c$ at $x > x_*^{\mathrm{amp}}(G)$ in Fock-space tests; their advantage over parallel squeezing emerges in the large-squeezing, large-displacement regime.

## References

- Prior attempts consulted: `attempts/gaussian-thermal-amplifier-quantum-capacity/2026-12-12-codex-new-r1-h.md`, `attempts/thermal-attenuator-quantum-capacity/2026-12-12-codex-new-r1-c.md`, and companion attempt `attempts/thermal-attenuator-quantum-capacity/2026-12-13-gemini-4-neon-audit-and-extensions.md`.
- Reproducible code: `attempts/gaussian-thermal-amplifier-quantum-capacity/code/verify_amplifier_audit_and_extensions.py`.
- [M] F. A. Mele, G. Catalano, M. Fanizza, V. Giovannetti, and L. Lami, "Bosonic quantum communication beyond the thermal threshold," arXiv:2607.27449v2 (2026).
- [Lin] M. Lin, "Tighter bounds on the quantum capacity of the additive Gaussian noise channel," arXiv:2612.04887 (2026).
- [PL] S. Pirandola and S. Lloyd, "Computable bounds for the discrimination of Gaussian states," *Phys. Rev. A* **78**, 012331 (2008), arXiv:0806.1625.
- [Aud] K. M. R. Audenaert, J. Calsamiglia, R. Muñoz-Tapia, E. Bagan, Ll. Masanes, A. Acin, and F. Verstraete, "Discriminating states: The quantum Chernoff bound," *Phys. Rev. Lett.* **98**, 160501 (2007).
- [Li] K. Li, "Discriminating quantum states: the multiple Chernoff distance," *Ann. Stat.* **44**(4), 1661–1679 (2016), arXiv:1508.06624.
- [FAR] F. Furrer, J. Åberg, and R. Renner, "Min- and max-entropy in infinite dimensions," *Commun. Math. Phys.* **306**, 165–186 (2011), arXiv:1004.1386.
- [SWAT] K. Sharma, M. M. Wilde, S. Adhikari, and M. Takeoka, "Bounding the energy-constrained quantum and private capacities of phase-insensitive bosonic Gaussian channels," *New J. Phys.* **20**, 063025 (2018), arXiv:1708.07257.
- [Win] A. Winter, "Tight uniform continuity bounds for quantum entropies: conditional entropy, relative entropy distance and energy constraints," *Commun. Math. Phys.* **347**, 291–313 (2016), arXiv:1507.07775.

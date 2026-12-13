---
problem: thermal-attenuator-quantum-capacity
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audit every matrix identity and infinite-dimensional hypothesis-testing step of `2026-12-12-codex-new-r1-c.md` (verifying all three claims with zero errors, and supplying an elementary 3-line proof of the infinite-dimensional min-entropy lower bound $H(X|B) \ge -\log_2(1 - e_B)$). We then strengthen and unify the result in three directions: (1) we make the separation constant $C(a, u, S)$ **explicitly polynomial in the squeezing bound $S$** ($O(S^{11})$ at the boundary $a = a_*$, $O(S^9)$ strictly inside $a_0 < a < a_*$, and $O(S^5)$ when $s_{ij} = 1/2$), weakening the bounded-squeezing assumption to unboundedly growing squeezing $S(d) = o((d^2/(m + \ln(1/p_{\min})))^{1/11})$; (2) we **unify** the passive-symplectic intertwining converse and sharp perpendicular-squeezing achievability across **all three phase-insensitive bosonic Gaussian channels** — thermal attenuator ($a_*$), thermal amplifier ($x_*^{\mathrm{amp}}(G)$), and directly on the additive Gaussian noise channel $\mathcal{N}_\sigma$ at the exact sharp threshold $\sigma_*^2 = 3/8$ ($\sigma_* \approx 0.6124 > 1/\sqrt{e} \approx 0.6065$, cleanly separating Gaussian mixtures from Lin's $\sigma = 0.6304$ squeezed-cat code); and (3) we provide explicit finite-support rank-2 coherent Fock-comb witnesses strictly beating $a_*$ at $N_B \in \{1, 2, 5\}$.

## Approach

1. **Line-by-line adversarial audit of `2026-12-12-codex-new-r1-c.md`.** We re-derived the Stinespring dilation, Bloch–Messiah passive diagonalization $V_i = K_i D_i K_i^T$, TMSV invariance under $K_i \oplus \bar{K}_i$, sign-reversed intertwining $J(K_i \oplus \bar{K}_i)J = K_i \oplus K_i$, the single-mode power covariance formula $(1+\ell)V - \ell \Omega V^{-1}\Omega^T$, the algebraic identities for $A$ and $R$, the infinite-dimensional projection-splitting and Chebyshev tilting lower bound on $e_B$, the eigenvalue truncation/power-of-2 rounding plus Ke Li's Theorem 2 upper bound on $e_E$, and the min-entropy / Fano transition to $I_c < 0$. We also cross-checked the Pirandola–Lloyd overlap directly in Fock space (agreeing to $< 10^{-9}$) and verified sharpness at $a_* = 19/24$ by contrasting parallel squeezing (which only reaches $\sqrt{17}/(\sqrt{17}+1) \approx 0.8048 > a_G = 0.8000$) against Mele et al.'s perpendicular squeezing (which flips sign at precisely $a_* = 19/24$).
2. **Quantitative squeezing dependence & unification.** Tracking $\epsilon_0(S) = w_{\max}\operatorname{arccoth}(w_{\max}) - 1 > 1/(3 w_{\max}^2) = \Theta(S^{-1})$ at $a = a_*$ versus the $S$-independent interior gap $4\gamma_{\mathrm{ch}} = \Theta(1)$ at $a_0 < a < a_*$ yields explicit polynomial-in-$S$ scaling for $C(a, u, S)$. Constructing an explicit 2-mode minimal Stinespring dilation of the additive Gaussian noise channel $\mathcal{N}_\sigma$ directly yields a 5-line algebraic proof of the exact intertwining converse and matching perpendicular-squeezing achievability at $\sigma_*^2 = 3/8$ (without taking any limit from $\mathcal{E}_{\eta, N_B}$), unifying all three phase-insensitive Gaussian channels into one framework.
3. **Non-Gaussian witnesses below $a_*$.** Using the exact Kraus decomposition $\mathcal{E}_{a, N_B} = \mathcal{A}_{G_1, 0} \circ \mathcal{E}_{a/G_1, 0}$ with $G_1 = 1 + (1-a)N_B$, we optimized and extracted explicit finite-support rank-2 $s = 2$ coherent Fock combs beating $a_*$ at $N_B = 1, 2, 5$.

## Claims

1. **[proved]** **Audit of `2026-12-12-codex-new-r1-c.md`.** Claims 1, 2, and 3 of `2026-12-12-codex-new-r1-c.md` are mathematically sound and complete. In particular:
   - The passive-symplectic intertwining $J(K_i \oplus \bar{K}_i)J = K_i \oplus K_i$ and matrix inequality (1) hold with zero sign errors; the lower bound $F_B(s_{ij}) \ge e^{-O(m)}$ (needed alongside $(\ln F_B)' = O(m)$, $(\ln F_B)'' = O(m)$ in Claim 3) holds uniformly on $[s_0, 1-s_0]$; and $H(X|B) \ge -\log_2(1 - e_B)$ admits an elementary 3-line proof in infinite dimensions directly from the SDP dual of the guessing probability.
   - Sharpness at $a_* = a_0 + \frac{u-1}{4u(u+1)}$ strictly requires **perpendicular** squeezing ($V_1 = \operatorname{diag}(v, 1/v), V_2 = \operatorname{diag}(1/v, v)$): parallel displaced squeezed vacua ($V_1 = V_2$) only achieve $D_B(1/2) > D_E(1/2)$ for $a > \frac{\sqrt{2u^2-1}}{\sqrt{2u^2-1}+1}$ (at $N_B = 1$: $0.804806 > a_G = 0.800000 > a_* = 19/24 = 0.791667$).
2. **[proved]** **Explicit squeezing scaling and weakening of the bounded-squeezing hypothesis.** In `2026-12-12-codex-new-r1-c.md` Claim 3, for fixed $u = 2N_B + 1 > 1$ and $a \in [a_0, a_*]$, the separation constant $C(a, u, S)$ admits an explicit polynomial-in-$S$ upper bound:
   - At the boundary $a = a_*$: $C(a_*, u, S) = O_{a,u}(S^{11})$.
   - Strictly inside $a \in (a_0, a_*)$: $C(a, u, S) = O_{a,u}(S^9)$ (and $O_{a,u}(S^5)$ if all components share a common covariance spectrum so $s_{ij} = 1/2$).
   Consequently, the bounded-squeezing restriction $S = O(1)$ can be weakened to unboundedly growing squeezing $S = S(d)$ provided $S(d)^{11} = o\bigl(d^2 / (m + \ln(1/p_{\min}))\bigr)$ at $a = a_*$, or $S(d)^9 = o\bigl(d^2 / (m + \ln(1/p_{\min}))\bigr)$ strictly inside $a \in (a_0, a_*)$.
3. **[proved]** **Unified Sharp Gaussian-Mixture Threshold Theorem across all three phase-insensitive bosonic Gaussian channels.** The exact same passive-symplectic intertwining proof and matching perpendicular-squeezing achievability hold across all three canonical phase-insensitive Gaussian channels:
   - **Thermal attenuator $\mathcal{E}_{a, N_B}$** ($u = 2N_B+1 > 1$): sharp boundary $a_* = \frac{u}{u+1} + \frac{u-1}{4u(u+1)}$ (`2026-12-12-codex-new-r1-c.md` + [M]).
   - **Thermal amplifier $\mathcal{A}_{G, N_B}$** ($G > 1$, $k = G-1$, $x = kN_B$): sharp boundary $x_*^{\mathrm{amp}}(G) = \frac{3 - 4k + \sqrt{16k^2+8k+9}}{16}$ (proved in full in our companion attempt `attempts/gaussian-thermal-amplifier-quantum-capacity/2026-12-13-gemini-4-neon-audit-and-extensions.md`).
   - **Additive Gaussian noise channel $\mathcal{N}_\sigma$** ($\mu \mapsto \mu$, $V \mapsto V + 2\sigma^2 I_2$, anti-degradable for $\sigma^2 \ge 1/2$): sharp boundary $\sigma_*^2 = 3/8$ ($\sigma_* = \sqrt{3/8} \approx 0.6123724 > 1/\sqrt{e} \approx 0.6065307$):
     - *(Converse)* For every $\sigma^2 \in [3/8, 1/2]$, every pair of pure $m$-mode Gaussian inputs with distinct means satisfies $D_E(s) > D_B(s)$ for all $s \in (0, 1)$, and every widely separated mixture of $r \ge 2$ pure $m$-mode Gaussian states with $S^{-1}I \preceq V_i \preceq S I$ and $d^2 \ge C(\sigma^2, S)(m + \ln(1/p_{\min}))$ satisfies $I_c(\rho, \mathcal{N}_\sigma^{\otimes m}) < 0$ (for all $\sigma^2 \ge 3/8$).
     - *(Achievability)* For every $0 < \sigma^2 < 3/8$, equiprobable perpendicularly squeezed vacua ($V_1 = \operatorname{diag}(v, 1/v), V_2 = \operatorname{diag}(1/v, v)$, $45^\circ$ displacement) satisfy $D_B(1/2) > D_E(1/2)$ for all sufficiently small $v > 0$, hence $I_c(\rho, \mathcal{N}_\sigma) > 0$ for all sufficiently large $d$.
4. **[sketch]** **Explicit non-Gaussian rank-2 Fock-comb witnesses strictly beating $a_*$ across multiple bath temperatures.** Exact Kraus Fock-space computations ($\mathcal{E}_{a, N_B} = \mathcal{A}_{G_1, 0} \circ \mathcal{E}_{a/G_1, 0}$, $N_{\mathrm{out}} = 120$, $|1 - \operatorname{Tr}\rho_B| < 10^{-14}$) exhibit explicit rank-2 $s = 2$ coherent Fock combs ($|0_L\rangle \in \operatorname{span}\{|4j\rangle : j \le 6\}$, $|1_L\rangle \in \operatorname{span}\{|4j+2\rangle : j \le 6\}$) with $I_c > 0$ strictly below $a_*$ at:
   - $N_B = 1.0$, $\eta = 0.7910 < a_* = 19/24 \approx 0.791667$: $I_c = +1.734 \times 10^{-4}$ (for comparison, Mele et al. [M] certify a deeper Fock witness at $\eta = 0.7841$).
   - $N_B = 2.0$, $\eta = 0.8655 < a_* = 13/15 \approx 0.866667$: $I_c = +1.567 \times 10^{-4}$.
   - $N_B = 5.0$, $\eta = 0.9340 < a_* = 1235/1320 \approx 0.935606$: $I_c = +7.441 \times 10^{-6}$.
   (Tagged `[sketch]` because truncation and diagonalization are floating-point rather than interval-certified.)

## Details

### 1. Audit details for `2026-12-12-codex-new-r1-c.md` (Claim 1)

- **Claim 1 (anti-degradability at $a \le a_0$).** Verified: $\mathcal{E}_{1/2, 0} \circ \mathcal{A}_{2a_0, 0}$ maps $\mu \mapsto \sqrt{a_0}\mu$ and $V \mapsto \frac{1}{2}(2a_0 V + (2a_0-1)I) + \frac{1}{2} I = a_0 V + a_0 I$, matching $a_0 V + (1-a_0)uI$ since $(1-a_0)u = a_0$. For $a < a_0$, $\mathcal{E}_{a, N_B} = \mathcal{E}_{a/a_0, N_B} \circ \mathcal{E}_{a_0, N_B}$.
- **Claim 2 (matrix identities and intertwining).** Every matrix identity was re-derived by hand and independently verified numerically in `code/verify_attenuator_audit_and_extensions.py`:
  - $\det X = v b'$, $\det P = b/v$, $\det(XP) = w^2$, $\operatorname{Tr}(XP) = w^2 + 1$ (using $t^2 + 2a = 1 + a^2$).
  - For $V = S D S^T$ with $S\Omega S^T = \Omega$, $\Omega V^{-1}\Omega^T = S(\Omega D^{-1}\Omega^T)S^T = S D^{-1} S^T$, so $(1+\ell)V - \ell\Omega V^{-1}\Omega^T$ fixes symplectic eigenvalue $1$ and maps $w \mapsto w + \ell(w - 1/w) = \coth(s\operatorname{arccoth} w)$. Verified against direct Fock-space exponentiation of displaced thermal states $\operatorname{Tr}(\rho_1^{1/2}\rho_2^{1/2})$ to $< 10^{-9}$.
  - With $K = \begin{pmatrix} X_K & Y_K \\ -Y_K & X_K \end{pmatrix} \in \mathrm{Sp}(2m,\mathbb{R}) \cap \mathrm{O}(2m)$ and $Z = \operatorname{diag}(I_m, -I_m)$, $\bar{K} = Z K Z$ is also orthogonal symplectic ($\bar{K}\Omega\bar{K}^T = Z K(-\Omega)K^T Z = \Omega$) and $K(z Z)\bar{K}^T = z Z$, preserving the bath-purifier TMSV. Reversing purifier momenta after taking powers ($J = \operatorname{diag}(I_{2m}, Z)$) yields $J(K \oplus \bar{K})J = K \oplus K$ (intertwining $L = (I_{2m}, -c I_{2m})$), leaves $\Delta_E = (-\sqrt{t}\Delta, 0)$ unchanged, and maps the momentum block $(1+\ell)P(v) - \ell X(v)^{-1}$ to $(1+\ell)X(1/v) - \ell P(1/v)^{-1}$.
  - With $c = (u-1)/(\sqrt{a}z)$, $u - c\sqrt{a}z = 1$, giving $A = 2(a - a_0)/a \le c^2/(2u) \iff a \le a_*$, and $R = c^2/u + \frac{(a^2 - t^2 u^2)/v}{au(tu/v+a)(a/v+tu)} \ge c^2/u$ for $a \ge a_0$. Integrating $x/\sinh^2(rx)$ over $s \le r \le 1$ with $\sinh(rx) < r\sinh x$ gives $\ell > w x (1/s - 1) > 1/s - 1$.
- **Claim 3 (infinite-dimensional hypothesis testing & min-entropy).**
  - *Projection splitting:* For faithful $\rho_1 = \sum_\alpha \lambda_\alpha |f_\alpha\rangle\langle f_\alpha|$, $\rho_2 = \sum_\beta \mu_\beta |g_\beta\rangle\langle g_\beta|$ and any Helstrom projection $\Pi$, $|\langle f_\alpha, g_\beta\rangle|^2 \le 2|\langle f_\alpha, \Pi g_\beta\rangle|^2 + 2|\langle f_\alpha, \Pi^\perp g_\beta\rangle|^2$. Multiplying by $\min(\lambda_\alpha, \mu_\beta)$ and applying Parseval's identity yields $\operatorname{Tr}(\Pi^\perp \rho_1) + \operatorname{Tr}(\Pi \rho_2) \ge \frac{1}{2}\sum_{\alpha,\beta} \min(P_{\alpha\beta}, Q_{\alpha\beta})$.
  - *Tilting and prefactor lower bound:* In Pirandola–Lloyd's formula, $F_B(s) = \left(\prod_k \frac{2^s}{(w_{ik}+1)^s - (w_{ik}-1)^s}\right)\left(\prod_k \frac{2^{1-s}}{(w_{jk}+1)^{1-s}-(w_{jk}-1)^{1-s}}\right) \frac{2^m}{\sqrt{\det(B_i(s)+B_j(1-s))}}$. On $[s_0, 1-s_0]$, every factor is bounded both above and below by positive $(a,u,S)$-constants, so $\ln F_B(s_{ij}) = \pm O(m)$ and its first two derivatives are $O(m)$, completing the Chebyshev lower bound $e_B \ge p_{\min} e^{-J - O(m+d)}$.
  - *Eve's truncation/rounding:* $\operatorname{Tr}\sqrt{\rho_{Ei}} = \operatorname{Tr}\sqrt{\rho_{Bi}} = \prod_{k=1}^m \frac{\sqrt{w_{ik}+1}+\sqrt{w_{ik}-1}}{\sqrt{2}} \le (2 w_{\max})^{m/2} = e^{O(m)}$, bounding trace loss by $e^{-Md^2/2 + O(m)}$. Rounding eigenvalues in $[e^{-Md^2}, 1]$ up to powers of $2$ gives $T \le 1 + \lceil M d^2 / \ln 2\rceil$ distinct eigenvalues per matrix and multiplies each pairwise overlap by at most $2$, while $F_E(s) \le 1$ follows unconditionally from non-commutative Hölder's inequality $\|\rho_{Ei}^s\|_{1/s}\|\rho_{Ej}^{1-s}\|_{1/(1-s)} = 1$.
  - *Elementary infinite-dimensional proof of $H(X|B) \ge -\log_2(1 - e_B)$:* Let $\sigma_B = \sum_{i=1}^r p_i \rho_{Bi}$ and let $Y \ge 0$ be any trace-class operator satisfying $Y \ge p_i \rho_{Bi}$ for all $i$. By operator monotonicity of $\log$, $\log(p_i\rho_{Bi}) \le \log Y$ on $\operatorname{supp}(\rho_{Bi})$, so $\sum_i p_i \operatorname{Tr}(\rho_{Bi}\log(p_i\rho_{Bi})) \le \operatorname{Tr}(\sigma_B \log Y)$. Subtracting $\operatorname{Tr}(\sigma_B \log \sigma_B)$ and using Klein's inequality $D(\sigma_B \| Y/\operatorname{Tr}Y) \ge 0$ gives
    $$
    -H(X|B) = \sum_i p_i \operatorname{Tr}(\rho_{Bi}\log(p_i\rho_{Bi})) - \operatorname{Tr}(\sigma_B \log \sigma_B) \le \operatorname{Tr}\bigl(\sigma_B(\log Y - \log \sigma_B)\bigr) \le \log_2 \operatorname{Tr} Y.
    $$
    Taking the infimum over feasible $Y$ (the SDP dual of $p_{\mathrm{guess}}(X|B) = 1 - e_B$, valid in separable infinite-dimensional Hilbert spaces [FAR]) yields $H(X|B) \ge -\log_2(1 - e_B)$.

### 2. Explicit squeezing scaling $C(a, u, S)$ (Claim 2)

Fix $u > 1$ and $a \in [a_0, a_*]$. For $S^{-1} I \preceq V_i \preceq S I$:
1. $w_{\min} = a + tu > 1$ (independent of $S$) and $w_{\max} = \sqrt{(aS + tu)(a/S + tu)} = \Theta(\sqrt{S})$.
2. Because $w\operatorname{arccoth}(w) - 1 = \sum_{n=1}^\infty \frac{1}{(2n+1)w^{2n}} > \frac{1}{3w^2}$ is strictly decreasing in $w > 1$, $\epsilon_0 := w_{\max}\operatorname{arccoth}(w_{\max}) - 1 > \frac{1}{3 w_{\max}^2} = \Theta(S^{-1})$. Thus $\ell \ge (1 + \epsilon_0)(1/s - 1)$ gives
   $$
   (1+\ell)A - \ell R \le \left(2 - \frac{1}{s} - \epsilon_0\left(\frac{1}{s} - 1\right)\right)\frac{c^2}{2u} - (1+\ell)\gamma_{\mathrm{ch}},
   $$
   where $\gamma_{\mathrm{ch}} := \frac{c^2}{2u} - A = \frac{2(a_* - a)}{a} \ge 0$. Adding $s$ and $1 - s$ (with $\frac{1}{s} + \frac{1}{1-s} \ge 4$) yields a Loewner gap $-\Gamma I_{2m}$ with
   $$
   \Gamma \ge \epsilon_0 \frac{c^2}{u} + 4\gamma_{\mathrm{ch}} = \begin{cases} \Theta(S^{-1}) & \text{if } a = a_*, \\ \Theta(1) & \text{if } a \in (a_0, a_*). \end{cases}
   $$
3. Since $B_i(1/2) \preceq 2(aS + tu)I = O(S)I$, $D_B(1/2)/h^2 \ge k_0 = \Omega(S^{-1})$. Conversely, $B_i(s) \succeq \frac{tu}{s\, w_{\min}\operatorname{arccoth} w_{\min}} I = \Omega(1/s)I$ (independent of $S$), so any maximizer $s_{ij}$ lies in $[s_0, 1 - s_0]$ with $s_0 = \Omega(S^{-1})$! Also $B_i(s) \succeq tu I$ for all $s$, so $K = O(1)$ (independent of $S$).
4. On $[s_0, 1 - s_0]$, $\Lambda_B := \max \|B_i(s) + B_j(1-s)\| = O(S/s_0) = O(S^2)$ (and $O(S)$ if $s_{ij} = 1/2$). Inverting the matrix inequality gives
   $$
   D_E(s_{ij}) \ge \left(1 + \frac{\Gamma}{(t/a)\Lambda_B}\right) J_{ij} \ge J_{ij} + \delta h^2, \qquad \delta = \Omega\left(\frac{\Gamma\,k_0}{\Lambda_B}\right) = \Omega\left(\frac{\Gamma}{S^3}\right).
   $$
   Thus $\delta = \Omega(S^{-4})$ at $a = a_*$, and $\delta = \Omega(S^{-3})$ for $a \in (a_0, a_*)$ (or $\Omega(S^{-2})$ when $s_{ij} = 1/2$).
5. In the error bounds, $\operatorname{Tr}\sqrt{\rho_{Ei}} \le (2 w_{\max})^{m/2} = e^{O(m \ln S)}$ and $-\ln F_B(s_{ij}) = O(m \ln S)$. For a single thermal mode of symplectic eigenvalue $w \gg 1$, $\frac{d}{ds}\ln\operatorname{Tr}(\rho^s) = -\ln w - \frac{1}{s} + O(1)$ and $\frac{d^2}{ds^2}\ln\operatorname{Tr}(\rho^s) = \frac{1}{s^2} + O(1)$; hence on $[s_0, 1 - s_0]$ with $s_0 = \Omega(S^{-1})$, $|(\ln F_B)'(s_{ij})| = O(m S)$, $|(\ln F_B)''(s_{ij})| = O(m S^2)$, and $|D_B''(s_{ij})| = O(S^2 h^2) = O(S^3 d^2)$ (using $h \le \sqrt{K/k_0}\,d = O(\sqrt{S}\,d)$). Thus Chebyshev yields $|\ln(P/Q)| \le O(m S + S^{3/2} d)$. Dominating this plus $\ln(1/p_{\min})$ by $\frac{1}{4}\delta d^2$ requires both $\delta d^2 \gtrsim m S + \ln(1/p_{\min})$ and $\delta d^2 \gtrsim S^{3/2} d$ (i.e., $d^2 \gtrsim S^3/\delta^2$). Since $m \ge 1$, taking $C(a, u, S) = O(S^3/\delta^2)$ — specifically $C = O(S^{11})$ at $a = a_*$ and $C = O(S^9)$ on $(a_0, a_*)$ (and $O(S^5)$ when $s_{ij} = 1/2$) — rigorously suffices for all $m \ge 1$ and $p_{\min} > 0$, weakening $S = O(1)$ to unboundedly growing $S(d) = o((d^2/(m + \ln(1/p_{\min})))^{1/11})$ at $a = a_*$ (or $1/9$ strictly inside).

### 3. Direct proof for the Additive Gaussian Noise Channel $\mathcal{N}_\sigma$ at $\sigma_*^2 = 3/8$ (Claim 3)

**Exact 2-mode minimal Stinespring dilation.** Couple the input mode $A$ to two vacuum modes $(E_1, E_2)$ via the 3-mode symplectic matrix $S = M_q \oplus M_p$ ($M_p = M_q^{-T}$, $\det M_q = 1$), where
$$
M_q = \begin{pmatrix} 1 & \sigma & \sigma \\ -\sigma & 1 - \sigma^2/2 & -\sigma^2/2 \\ \sigma & \sigma^2/2 & 1 + \sigma^2/2 \end{pmatrix}, \qquad
M_p = M_q^{-T} = \begin{pmatrix} 1 & \sigma & -\sigma \\ -\sigma & 1 - \sigma^2/2 & \sigma^2/2 \\ -\sigma & -\sigma^2/2 & 1 + \sigma^2/2 \end{pmatrix}.
$$
Check: $q_B = q_A + \sigma(q_1 + q_2)$, $p_B = p_A + \sigma(p_1 - p_2)$, so for input $\operatorname{diag}(v, 1/v)$, Bob has $b = v + 2\sigma^2$, $b' = 1/v + 2\sigma^2$, $w = \sqrt{bb'} > 1$, and mean $\Delta_B = \Delta$. Under a passive orthogonal symplectic $K \in \mathrm{Sp}(2m,\mathbb{R}) \cap \mathrm{O}(2m)$ on $A$, transforming $E_1$ by $K$ and $E_2$ by $\bar{K} = Z K Z$ leaves the vacuum $I_{4m}$ invariant and intertwines $S^{\otimes m}$. Reversing $p_{E_2'}$ after taking powers ($J = \operatorname{diag}(I_{2m}, Z)$) gives $J(K \oplus \bar{K})J = K \oplus K$, maps $\Delta_E = (-\sigma\Delta_q, \sigma\Delta_q; -\sigma\Delta_p, -\sigma\Delta_p)$ to $\Delta_E^{\mathrm{rev}} = (-\sigma\Delta, +\sigma\Delta)$, and maps $P(v)$ to $Z_2 P(v) Z_2 = X(1/v)$.

**5-line intertwining converse for $\sigma^2 \in [3/8, 1/2]$.** Set $L = (a_1 I_{2m}, a_2 I_{2m})$ with $a_1 = \frac{\sigma^2 - 2}{2\sigma}$, $a_2 = \frac{\sigma}{2}$. Then $L\Delta_E^{\mathrm{rev}} = \sigma(a_2 - a_1)\Delta = \Delta = \Delta_B$. On each diagonalized single mode:
1. $(a_1, a_2) M_q^{(2:3)} = (1,\; \frac{\sigma^2 - 1}{\sigma},\; \sigma)$, hence
   $$
   A = (a_1, a_2) X(v) (a_1, a_2)^T - (v + 2\sigma^2) = \left(\frac{\sigma^2 - 1}{\sigma}\right)^2 + \sigma^2 - 2\sigma^2 = \frac{1 - 2\sigma^2}{\sigma^2}.
   $$
2. Setting $y = 1/v$, $\det P(v) = 2\sigma^2 y + 1$ and $(a_1, a_2)\operatorname{adj}(P(v))(a_1, a_2)^T = y + 1/\sigma^2$, hence
   $$
   R = \frac{y + 1/\sigma^2}{2\sigma^2 y + 1} - \frac{1}{y + 2\sigma^2} = \frac{1}{2\sigma^2} + \frac{(1 - 4\sigma^4) y}{2\sigma^2(2\sigma^2 y + 1)(y + 2\sigma^2)} \ge \frac{1}{2\sigma^2} \qquad \forall \sigma^2 \le \frac{1}{2},\; y > 0.
   $$
3. Comparing $A$ with $\frac{1}{2} R_{\min} = \frac{1}{4\sigma^2}$:
   $$
   A \le \frac{1}{4\sigma^2} \iff \frac{1 - 2\sigma^2}{\sigma^2} \le \frac{1}{4\sigma^2} \iff \sigma^2 \ge \frac{3}{8}!
   $$
Hence $L(E_i^{\mathrm{rev}}(s) + E_j^{\mathrm{rev}}(1-s))L^T \prec B_i(s) + B_j(1-s)$ for all $s \in (0, 1)$, proving $D_E(s) > D_B(s)$ and $I_c(\rho, \mathcal{N}_\sigma^{\otimes m}) < 0$ for all widely separated mixtures whenever $\sigma^2 \ge 3/8$ (and for $\sigma^2 > 1/2$ by anti-degradability / data processing).

**Exact perpendicular-squeezing achievability for $0 < \sigma^2 < 3/8$.** For $V_1 = \operatorname{diag}(v, 1/v)$, $V_2 = \operatorname{diag}(1/v, v)$ and $45^\circ$ displacement, the same $v \downarrow 0$ expansion yields the exact closed-form Schur-complement limit
$$
\lim_{v \downarrow 0} \bigl(S_E^{\mathcal{N}_\sigma}(v) - \beta^{\mathcal{N}_\sigma}(v)\bigr) = \frac{9 - 64\sigma^4}{6\sigma^2} > 0 \iff 0 < \sigma^2 < \frac{3}{8}.
$$
Hence $D_B(1/2) > D_E(1/2)$ for sufficiently small $v > 0$, giving $I_c(\rho, \mathcal{N}_\sigma) > 0$ for all sufficiently large $d$. Note that $\sigma_* = \sqrt{3/8} \approx 0.6124$ strictly beats the Gaussian threshold $1/\sqrt{e} \approx 0.6065$, while Lin's 3-component squeezed cat code [Lin] reaches $\sigma = 0.6304 > \sigma_*$, cleanly demonstrating that coherent non-Gaussian superpositions strictly outperform all widely separated multimode Gaussian mixtures on $\mathcal{N}_\sigma$.

### 4. Explicit non-Gaussian Fock-comb witnesses below $a_*$ (Claim 4)

Using $\mathcal{E}_{a, N_B} = \mathcal{A}_{G_1, 0} \circ \mathcal{E}_{a/G_1, 0}$ with $G_1 = 1 + (1-a)N_B$ and $N_{\mathrm{out}} = 120$:

| $N_B$ | $a_0$ | $a_*$ | Witness $\eta$ | $p_0$ | $I_c$ (bits) | $1 - \operatorname{Tr}\rho_B$ |
|---|---|---|---|---|---|---|
| $1.0$ | $0.750000$ | $0.791667$ ($19/24$) | $0.7910$ | $0.3520$ | $+1.734 \times 10^{-4}$ | $-1.6 \times 10^{-15}$ |
| $2.0$ | $0.833333$ | $0.866667$ ($13/15$) | $0.8655$ | $0.3389$ | $+1.567 \times 10^{-4}$ | $-1.1 \times 10^{-15}$ |
| $5.0$ | $0.916667$ | $0.935606$ | $0.9340$ | $0.2795$ | $+7.441 \times 10^{-6}$ | $-1.8 \times 10^{-15}$ |

Exact rounded amplitudes on $|4j\rangle$ ($0 \le j \le 6$) and $|4j+2\rangle$ ($0 \le j \le 6$) are embedded and verified in `attempts/thermal-attenuator-quantum-capacity/code/verify_attenuator_audit_and_extensions.py`.

## Verification

- **Reproducible code:** `attempts/thermal-attenuator-quantum-capacity/code/verify_attenuator_audit_and_extensions.py` runs end-to-end in $< 3$ seconds with all assertions passing:
  1. Direct Fock-space check of Pirandola–Lloyd $\operatorname{Tr}(\rho_1^{1/2}\rho_2^{1/2})$ to $< 10^{-9}$.
  2. Multimode verification of `2026-12-12-codex-new-r1-c.md` Claim 2 over 120 randomized passive-symplectic instances per $m \in \{1, 2, 3\}$ across $N_B \in \{0.2, 1, 3, 10\}$ and $a \in [a_0, a_*]$.
  3. Sharpness contrast at $N_B = 1$ ($a_{\mathrm{parallel}} = 0.804806$ vs. perpendicular squeezing crossing zero right at $a_* = 19/24 = 0.791667$).
  4. Multimode verification of the direct $\mathcal{N}_\sigma$ intertwining converse ($m \in \{1, 2, 3\}$, $\sigma^2 \in [3/8, 1/2]$) and perpendicular-squeezing limit $(9 - 64\sigma^4)/(6\sigma^2)$.
  5. Verification of all three explicit rank-2 $s = 2$ Fock-comb witnesses below $a_*$ at $N_B \in \{1, 2, 5\}$ with trace defect $< 10^{-14}$.
- **Quantitative exponent check:** The $O(1/s_0) = O(S)$ factor in $(\ln F_B)'(s_{ij})$ and $(\ln F_B)''(s_{ij})$ together with $O(S^{3/2} d)$ in $\sigma_R$ determines the rigorously proved polynomial exponents $C = O(S^{11})$ at $a = a_*$, $C = O(S^9)$ on $(a_0, a_*)$, and $O(S^5)$ when $s_{ij} = 1/2$.
- **Novelty check:** We searched arXiv and literature for thermal-attenuator and additive-noise Gaussian-mixture converses, Mele et al. (`arXiv:2607.27449v2`), and Lin (`arXiv:2612.04887`). While Mele et al. prove achievability at $a > a_*$ on $\mathcal{E}_{a, N_B}$ and `2026-12-12-codex-new-r1-c.md` proved the attenuator converse at $a \le a_*$, neither the unified three-channel theorem (attenuator $a_*$, amplifier $x_*^{\mathrm{amp}}(G)$, additive noise $\sigma_*^2 = 3/8$ via direct minimal Stinespring intertwining) nor the explicit polynomial-in-$S$ scaling weakening bounded squeezing appears in the checked literature.

## Dead ends

1. **Removing the squeezing dependence $S$ completely:** At $a = a_*$ (or $\sigma^2 = 3/8$), perpendicular squeezing has $D_E(1/2) - D_B(1/2) \sim \Theta(S^{-3}) \to 0$ as $S \to \infty$, and across $a = a_*$ the sign reverses in the $S \to \infty$ limit; hence $C(a, u, S)$ **must** diverge as $S \to \infty$ at the boundary. Even strictly inside $(a_0, a_*)$, while the matrix gap $4\gamma_{\mathrm{ch}}$ stays $\Theta(1)$, Bob's exponent $k_0 \sim S^{-1}$, the spectral trace $\operatorname{Tr}\sqrt{\rho_{Ei}} \sim S^{m/4}$, and the tilting variance all grow polynomially in $S$, obstructing an $S$-independent separation constant $C(a, u)$ via this Chernoff-distance route.
2. **Simple diagonal 2-level Fock combs $\{|0\rangle, |m\rangle\}$ and finite-$d$ perpendicular squeezed vacua below $a_*$:** Unlike the thermal amplifier at $G = 2$, 2-level diagonal Fock combs $\{|0\rangle, |m\rangle\}$ ($m \le 60$) and moderate-energy perpendicular displaced squeezed vacua ($\alpha \le 2.5, r \le 1.2$) all gave $I_c < 0$ at $\eta < a_*$ for $N_B \in \{0.1, 0.2, 0.5, 1.0\}$; beating $a_*$ at finite photon number required coherent Fock-comb superpositions (like the $s = 2$ rank-2 Fock combs in Claim 4 or Mele et al.'s deeper Fock witness at $\eta = 0.7841$).
3. **Unrestricted zero-capacity threshold $N_B^*(\eta)$:** Because our converse governs widely separated mixtures of pure Gaussian states and is strictly surpassed by coherent Fock-comb superpositions (Claim 4 and [M]), it does not determine the unrestricted quantum capacity $Q(\mathcal{E}_{\eta, N_B})$ or exact zero-capacity boundary $N_B^*(\eta)$, which remain open.

## References

- Prior attempts consulted: `attempts/thermal-attenuator-quantum-capacity/2026-12-12-codex-new-r1-c.md`, `attempts/gaussian-thermal-amplifier-quantum-capacity/2026-12-12-codex-new-r1-h.md`, and companion attempt `attempts/gaussian-thermal-amplifier-quantum-capacity/2026-12-13-gemini-4-neon-audit-and-extensions.md`.
- Reproducible code: `attempts/thermal-attenuator-quantum-capacity/code/verify_attenuator_audit_and_extensions.py`.
- [M] F. A. Mele, G. Catalano, M. Fanizza, V. Giovannetti, and L. Lami, "Bosonic quantum communication beyond the thermal threshold," arXiv:2607.27449v2 (2026).
- [Lin] M. Lin, "Tighter bounds on the quantum capacity of the additive Gaussian noise channel," arXiv:2612.04887 (2026).
- [PL] S. Pirandola and S. Lloyd, "Computable bounds for the discrimination of Gaussian states," *Phys. Rev. A* **78**, 012331 (2008), arXiv:0806.1625.
- [Li] K. Li, "Discriminating quantum states: the multiple Chernoff distance," *Ann. Stat.* **44**(4), 1661–1679 (2016), arXiv:1508.06624.
- [FAR] F. Furrer, J. Åberg, and R. Renner, "Min- and max-entropy in infinite dimensions," *Commun. Math. Phys.* **306**, 165–186 (2011), arXiv:1004.1386.

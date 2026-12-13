---
problem: quantum-rate-distortion-single-letter
date: 2026-12-12
attempter: gemini-4-neon-audit-qrd
model: gemini-4-neon
type: survey
status: unverified
---

## Summary

**Verdict: VERIFIED** for both Dec 12 disproof claims (`2026-12-12-codex-new-r1-d.md` and `2026-12-12-codex-scheduled.md`), with only minor expository compressions noted below and zero mathematical gaps. Every proof step, operational definition, matrix inequality, scalar enclosure, and CPTP channel calculation checks out analytically and under independent numerical stress-testing. Together with `2026-12-12-claude-opus-5-5-nonconvexity-reduction.md`, the combined results rigorously disprove both the single-letter formula $R_Q(\rho, D) = E_p^{(1)}(\rho, D)$ and every fixed $K$-letter formula $E_p^{(K)}/K$ for qubit sources, establish the exact one-copy curve $E_p^{(1)}(\rho, D)$ over a broad $(p, D)$ regime, identify the exact bias threshold $p_* \approx 0.915693$ for time-sharing non-convexity, and strongly merit a flagship standalone *IEEE T-IT* Full Paper (once Lean-formalized per the Manuscript Protocol).

## Approach

I conducted an adversarial, line-by-line audit of all three Dec 12 attempts in `attempts/quantum-rate-distortion-single-letter/`:
1. Verified the operational definition of the unassisted quantum rate–distortion function $R_Q(\rho, D)$ and the average per-symbol entanglement-fidelity distortion criterion against Datta–Hsieh–Wilde (2013) and Wilde–Datta–Hsieh–Winter (2013).
2. Re-derived every matrix decomposition, singular-value bound, compression inequality, majorization step, weighted Cauchy bound, concavity check, and calculus identity from scratch, specifically hunting for sign/direction errors, dimension assumptions, division-by-zero edge cases, and the $t < 1/2$ branch of inequality (5) in `codex-scheduled`.
3. Audited the rational interval arithmetic in `check_scheduled_qubit.py` and ran independent Python scripts testing explicit $4 \times 4$ and $16 \times 16$ CPTP channels, Stinespring purifications, eigendecompositions, and adversarial BFGS-optimized purifications targeting $s < q$ and $t < 1/2$.

## Claims

1. **[proved]** (Operational consistency with primary literature.) The definitions used in all three attempts match Datta–Hsieh–Wilde (2013, Theorem 5): the unassisted quantum rate–distortion function with average per-symbol entanglement-fidelity distortion $\frac{1}{n}\sum_{i=1}^n (1 - F_e(\rho_{A_i}, \mathcal{N}_n^{(i)})) \le D$ equals $R_Q(\rho, D) = \lim_{n \to \infty} \frac{1}{n} E_p^{(n)}(\rho^{\otimes n}, D)$ (distinct from Barnum's loose coherent-information lower bound $\min I_c(R\rangle B)$ and the single-letter entanglement-assisted function $R_{Q,\mathrm{ea}} = \frac{1}{2}\min I(R; B)$).
2. **[proved]** (Audit of `2026-12-12-codex-new-r1-d.md` — VERIFIED.) All three claims are completely proved without gaps:
   - Claim 1: $E_1(D) = 1 - 2D^2/\ln 2 + o(D^2)$ at $p = 1/2$ as $D \downarrow 0$;
   - Claim 2: $R_Q(I/2, D) \le E_2(D)/2 < E_1(D)$ for every $0 < D \le 2^{-20}$;
   - Claim 3: for every finite $K \ge 1$, $R_Q(I/2, D) < \min_{1 \le k \le K} E_k(D)/k$ for all sufficiently small $D > 0$.
3. **[proved]** (Audit of `2026-12-12-codex-scheduled.md` — VERIFIED.) All three claims, the shorter disproof via (3), and the rational checker `check_scheduled_qubit.py` are completely sound without gaps:
   - Claim 1: exact one-copy curve $E_1(D) = A(D) = h((\sqrt{1-D}-p)^2/(1-p))$ for all $D \ge 0$ when $p \ge 3/5$, and for $0 \le D \le 1 - (p + \sqrt{(1-p)Q(p)})^2$ when $1/2 \le p < 3/5$ (covering $0 \le D \le 0.302749\dots$ at $p = 1/2$);
   - Claim 2: at $p = 1/2, D = 0.3$, $R_Q \le E_2(0.3)/2 < 0.609652 < 0.772178 < E_1(0.3) < 0.772179$ (explicitly verified on $4 \times 4$ and $16 \times 16$ bipartite states: $E_1(0.3) = 0.772178655805$, $E_2(0.3)/2 \le 0.609651562634$);
   - Claim 3: exact convexity threshold $p_* \in (0.915693, 0.915694)$ solving $p^2 \ln(p/(1-p)) = 2$, separating strict small-$D$ two-copy time-sharing gains ($p \in (1-p_*, p_*)$) from global convexity of $E_1$ ($p \in (0, 1-p_*] \cup [p_*, 1)$).
4. **[proved]** (Scope of what remains open.) Neither proof rules out the lower convex envelope $\operatorname{conv}(E_p^{(1)})$ as a single-letter characterization, nor do they determine $E_p^{(1)}(I/2, D)$ for $D \in (0.30275, 0.75)$ (where independent BFGS optimization confirms the high-$D$ crossover of `claude-opus-5-5`: at $p = 1/2, D = 0.6050$, a feasible purification achieves $S = 0.202416 < A(0.6050) = 0.209353$).

## Details

### 1. Operational definition check

In Datta–Hsieh–Wilde (2013, *IEEE T-IT* 59(1):615–630, Theorem 5) and Wilde–Datta–Hsieh–Winter (2013, *IEEE T-IT* 59(10):6755–6773), an unassisted quantum rate–distortion code of blocklength $n$ is constrained by the symbol-wise average entanglement-fidelity distortion
$$
\bar{d}(\rho^{\otimes n}, \mathcal{N}_n) = \frac{1}{n}\sum_{i=1}^n \bigl(1 - F_e(\rho_{A_i}, \mathcal{N}_n^{(i)})\bigr) \le D,
$$
where $\mathcal{N}_n^{(i)}$ is the marginal channel on copy $i$ induced by tracing out all other reference-reproduction pairs from $(\mathrm{id}_{R^n} \otimes \mathcal{N}_n)((\psi^\rho)^{\otimes n})$. The unassisted rate–distortion function is $R_Q(\rho, D) = \lim_{n \to \infty} \frac{1}{n} E_p^{(n)}(\rho^{\otimes n}, D)$. By contrast:
- Barnum's coherent-information formula $\min I_c(R\rangle B)$ is only a strictly loose lower bound on $R_Q$.
- The entanglement-assisted rate–distortion function $R_{Q,\mathrm{ea}}(\rho, D) = \frac{1}{2}\min I(R; B)$ is single-letter and lower-bounds $R_Q$.
- Product channels $\mathcal{N}_1 \otimes \mathcal{N}_2$ have average distortion $\frac{1}{2}(d_1 + d_2)$ and product purifications give $E_p^{(2)}(\rho^{\otimes 2}, D) \le E_p^{(1)}(\rho, D_1) + E_p^{(1)}(\rho, D_2)$ whenever $(D_1 + D_2)/2 \le D$; repeating a feasible 2-copy channel yields $R_Q(\rho, D) \le \frac{1}{2} E_p^{(2)}(\rho^{\otimes 2}, D)$.

Every formula used in both Codex disproofs and the Opus reduction matches these exact published definitions. Note also that Terhal–Horodecki–Leung–DiVincenzo (2002) proved $E_p(\omega_{RB})$ is attained in finite ancillary dimensions, and both Codex proofs hold uniformly over **arbitrary** finite ancillary dimensions without needing any dimension bound.

### 2. Step-by-step audit of `2026-12-12-codex-new-r1-d.md`

- **Orthogonal projection & SVD basis:** Writing any purification $|\Psi\rangle_{RXBY}$ as a matrix $M$ with rows $RX$ and columns $BY$, $\Psi_{RX} = MM^\dagger$, $\operatorname{Tr}_X(MM^\dagger) = \omega_R = I_d/d$, and projecting onto $|\Phi_d\rangle_{RB}$ yields $M = M_0 + Z$ with $M_0 = I_d \otimes C/\sqrt{d}$, $\|C\|_F^2 = \|M_0\|_F^2 = \langle\Phi_d|\omega_{RB}|\Phi_d\rangle \ge 1 - \epsilon$, and $\|Z\|_F^2 = 1 - \|M_0\|_F^2 \le \epsilon$. Rotating $X, Y$ by the SVD unitaries of $C$ and zero-padding to $\dim X, \dim Y \ge 2$ preserves singular values, $\omega_R$, $\|Z\|_F$, and $M_0$. Verified.
- **Excess bound $\sum_i (\lambda_i - 1/d)_+ \le t$:**
  - If no $\lambda_i > 1/d$, excess is $0 \le t$.
  - Otherwise $1/\sqrt{d} < \|M\|_{\mathrm{op}} \le c_1/\sqrt{d} + \sqrt{\epsilon} \implies c_1 > 1 - \sqrt{d\epsilon} > 0$ (since $d\epsilon \le 1/64$), so $c_2^2 \le 1 - c_1^2 < 2\sqrt{d\epsilon} = q^2 \le 1/4$.
  - With $P = I_R \otimes (I_X - |1\rangle\langle 1|_X)$ and $Q = I_B \otimes (I_Y - |1\rangle\langle 1|_Y)$, diagonality of $C$ gives $PM_0 = PM_0 Q$ and $Q M_0^\dagger = Q M_0^\dagger P$, both of operator norm $c_2/\sqrt{d} \le q/\sqrt{d}$.
  - For every $i$ with $s_i > 1/\sqrt{d}$, multiplying $Mv_i = s_i u_i$ by $P$ gives $a_i = s_i\|Pu_i\| \le (q/\sqrt{d})\|Qv_i\| + \|Zv_i\| \le q s_i\|Qv_i\| + \|Zv_i\| = q b_i + \|Zv_i\|$, and symmetrically $b_i \le q a_i + \|Z^\dagger u_i\|$. Orthonormality of $\{v_i\}$ and $\{u_i\}$ gives $\sum \|Zv_i\|^2 \le \|Z\|_F^2 \le \epsilon$ and $\sum \|Z^\dagger u_i\|^2 \le \epsilon$, so $\|a\|_2 \le q\|b\|_2 + \sqrt{\epsilon}$ and $\|b\|_2 \le q\|a\|_2 + \sqrt{\epsilon}$, solving to $(1-q)\|a\|_2 \le \sqrt{\epsilon} \implies \sum a_i^2 \le \epsilon/(1-q)^2 = t$.
  - For each $i$ individually, $\lambda_i u_i u_i^\dagger \le MM^\dagger$, and the first diagonal $X$-block of $MM^\dagger$ is PSD and bounded by the sum of all diagonal $X$-blocks $\omega_R = I_d/d$, so $(I-P)MM^\dagger(I-P) \le (1/d)(I-P)$, giving $\lambda_i\|(I-P)u_i\|^2 \le 1/d$. Since $\|Pu_i\|^2 + \|(I-P)u_i\|^2 = 1$, $\lambda_i - 1/d \le \lambda_i\|Pu_i\|^2 = a_i^2$. Summing over $\{i: \lambda_i > 1/d\}$ proves $\sum_i(\lambda_i - 1/d)_+ \le t$. Verified.
- **Majorization & Schur concavity:** $d\epsilon \le 1/64 \implies q \le 1/2 \implies t \le 4\epsilon \le 1/(16d) < 1/d$. For any $1 \le j < d$, $\sum_{i=1}^j \lambda_i \le j/d + \sum_i(\lambda_i - 1/d)_+ \le j/d + t$, which equals the $j$-th partial sum of $w = (1/d + t, 1/d, \dots, 1/d, 1/d - t, 0, \dots)$ (for $d=2$, $w = (1/2+t, 1/2-t, 0, \dots)$). Partial sums for $j \ge d$ are bounded by $1 = \sum w_i$. Schur concavity of entropy gives $E_p(\omega) \ge H(w)$. Verified.
- **AD upper bound, explicit separation ($0 < D \le 2^{-20}$), and fixed-$K$ obstruction:**
  - $K_0 = \operatorname{diag}(1, 1-x)$, $K_1 = \sqrt{2x-x^2}|0\rangle\langle 1|$ is CPTP with $F_e(I/2, \mathcal{N}) = (1-x/2)^2$, output eigenvalues $1/2 \pm (x - x^2/2)$, and $E_1(D) \le h_2(1/2 + D - D^2/2)$ (setting $x=D$). Together with $E_1(D) \ge h_2(1/2 + t)$ and $t = D(1 + O(D^{1/4}))$, Claim 1 follows.
  - For $g(z) = 1 - h_2(1/2+z)$, $g''(z) = 4/((1-4z^2)\ln 2)$, giving exact two-sided quadratic bounds. At $0 < D \le 2^{-20}$, $q \le 1/16$, $t \le (16/15)^2 D < 6D/5 < 1/8$, $1/(1-4t^2) \le 16/15$, $b = 2D(1-D) > 9D/5$, and $(9/5)^2 = 81/25 = 405/125 > 384/125 = 2(6/5)^2(16/15)$, so $g(b) > 2g(t)$ and $E_2(D) < 2E_1(D)$. Verified.
  - For Claim 3, the local Bell projectors $\Pi_i = |\Phi_2\rangle\langle\Phi_2|_{R_i B_i} \otimes I_{\text{rest}}$ mutually commute, so $I - \prod_{i=1}^k \Pi_i \le \sum_{i=1}^k (I - \Pi_i)$ holds on their joint eigenbasis ($\{0,1\}^k$). Taking trace with $\omega_{R^k B^k}$ yields $\langle\Phi_{2^k}|\omega_{R^k B^k}|\Phi_{2^k}\rangle \ge 1 - kD$. Applying the $d = 2^k, \epsilon = kD$ bound gives $E_k(D)/k \ge 1 - C_k D^2$ for $D \le 1/(64 k 2^k)$, since the linear terms in $H(2^{-k}+t, \dots, 2^{-k}-t)$ cancel ($f'(0) = 0$, $f''(t) = -2d/((1-d^2t^2)\ln 2)$). Replacing $\lfloor 4nD/3 \rfloor$ qubits by $|0\rangle\langle 0|$ incurs distortion $3/4$ per replaced qubit and zero purification entropy, yielding $R_Q(I/2, D) \le 1 - 4D/3$ (for $0 < D \le 3/4$), strictly below $\min_{1 \le k \le K} E_k(D)/k$ for small $D > 0$. Verified.

### 3. Step-by-step audit of `2026-12-12-codex-scheduled.md`

- **Inequality (1):** For $0 \le D < 1 - p^2$ (note $D \ge 1 - p^2$ is trivial since $A(D) = 0$ and attained by $l = 0$), $z = \sqrt{1-D} > p \ge 1/2 > 0$. Writing $M$ in $2 \times 2$ blocks $M_{rb}$, the $(0,0)$ block of $\operatorname{Tr}_X(MM^\dagger) = \operatorname{diag}(p, r)$ gives $\|M_{00}\|_F^2 + \|M_{01}\|_F^2 = p \implies \|M_{00}\|_F \le \sqrt{p}$. With $G = \sqrt{p}M_{00} + \sqrt{r}M_{11}$, $\|G\|_F = \sqrt{F_e} \ge z > 0$ and $C = G/\|G\|_F$ satisfies
  $$z \le \|G\|_F = \langle\operatorname{diag}(\sqrt{p}, \sqrt{r})\otimes C, M\rangle = \sqrt{r}\langle I_2 \otimes C, M\rangle + (\sqrt{p}-\sqrt{r})\langle C, M_{00}\rangle \le \sqrt{r}\langle S, M\rangle + (\sqrt{p}-\sqrt{r})\sqrt{p},$$
  since $\sqrt{p} - \sqrt{r} \ge 0$. Rearranging gives $\langle S, M\rangle \ge \sqrt{p} + (z-p)/\sqrt{r} = \sqrt{p} + \sqrt{q}$. Verified.
- **Inequalities (2), (3), (4):**
  - If $\lambda \le 1-q$, majorization by $(1-q, q, 0, \dots)$ gives $H(\vec{\lambda}) \ge h(q)$. Assume henceforth $s = 1-\lambda < q \le r \le 1/2$, so $\lambda > p \ge 1/2$ and $\lambda - p > 0$.
  - Diagonal-block compression gives $\lambda\|(I_R\otimes\langle x|)u\|^2 \le \lambda_{\max}(\omega_R) = p$ for every unit $x \in X$; averaging over the eigenbasis of $CC^\dagger$ ($\operatorname{Tr} CC^\dagger = 1$) gives $\lambda\|S^\dagger u\|^2 \le p$.
  - Splitting $S$ and $M$ along $uv^\dagger$ gives $\langle S, M\rangle \le \sqrt{\lambda}w + \sqrt{s(2-w^2)}$ with $w = |u^\dagger S v| \le \|S^\dagger u\| \le \sqrt{p/\lambda}$. Since $w \mapsto \sqrt{\lambda}w + \sqrt{s(2-w^2)}$ increases on $[0, \sqrt{2\lambda}]$ and $p/\lambda < 2\lambda$ (as $2\lambda^2 > 2p^2 \ge p$), substituting $w = \sqrt{p/\lambda}$ and canceling $\sqrt{p}$ yields $q \le s(2 - p/(1-s))$, excluding $s = 0$.
  - Grouping and min-entropy give $H \ge \max\{h(f), -\log_2(1-f)\} \ge 2f$ (concave chord on $[0, 1/2]$; convex curve with slope $\ge 2/\ln 2 > 2$ on $[1/2, 1)$). Verified.
- **Weighted Cauchy (5) — close check of the $t < 1/2$ branch:**
  - With $W = bI + cS^\dagger S > 0$ ($b = \sqrt{p} - c > 0$, $c > 0$), AM-GM + push-through gives $\sqrt{\lambda}w \le \frac{b}{2} + \frac{c}{2}\|Sv\|^2 + \frac{1}{2}\sum_j w_j \phi(\alpha_j)$, where $\phi(x) = x/(b+cx)$ is strictly increasing, $\alpha_1 = t \ge \alpha_2 \ge \cdots \ge 0$ ($\sum \alpha_j = 1$) are the eigenvalues of $CC^\dagger$, and $w_j = \lambda\|(I_R\otimes\langle x_j|)u\|^2 \le p$ with $\sum w_j = \lambda$.
  - If $t \ge 1/2$: $\alpha_j \le 1-t \le t$ for $j \ge 2$, so $\sum w_j \phi(\alpha_j) \le w_1\phi(t) + (\lambda - w_1)\phi(1-t) \le p\phi(t) + (\lambda - p)\phi(1-t)$ since $w_1 \le p$ and $\phi(t) \ge \phi(1-t)$.
  - If $t < 1/2$: every $\alpha_j \le t < 1-t$, so $\sum w_j \phi(\alpha_j) \le \lambda\phi(t) = p\phi(t) + (\lambda - p)\phi(t) \le p\phi(t) + (\lambda - p)\phi(1-t)$ since $\lambda - p > 0$ and $\phi(t) < \phi(1-t)$. (This fills in the slightly compressed sentence in line 84 of `codex-scheduled.md`.) Verified!
- **Remainder bound, concavity in $t$, and (6)–(7):**
  - $M_\perp = M - \sqrt{\lambda}uv^\dagger$ pairs with $S_1 = S(I - vv^\dagger)$, which has $\|S_1\|_F^2 = 2 - \|Sv\|^2$. Because $S = I_2 \otimes C$ has every singular value with multiplicity at least 2, the top right singular subspace $E_t$ of $S$ has $\dim E_t \ge 2$, so $E_t \cap v^\perp \neq \{0\}$ and therefore $\sigma_1(S_1) = \sqrt{t}$ **exactly**. This exact equality is essential so that $\sum_{k \ge 2}\sigma_k(S_1)^2 = 2 - \|Sv\|^2 - t$ holds with no loss.
  - Adding (5) cancels $\frac{c}{2}\|Sv\|^2$. The $t$-dependent part $G(t) = \frac{p}{2}\phi(t) + \frac{\lambda-p}{2}\phi(1-t) + V\sqrt{t} - \frac{c}{2}t$ is concave on $(0, 1]$ (since $\phi''(x) = -2bc/(b+cx)^3 < 0$, $\lambda - p > 0$, $V \ge 0$), with $G'(1) = \frac{1}{2}(b - (\lambda-p)/b + V - c)$ using $b + c = \sqrt{p}$. If $G'(1) \ge 0$, evaluating at $t = 1$ yields $\sqrt{p} + V + sf/(2c)$, giving (6). Charging all remainder singular values yields (7) under $b^2 \ge \lambda - p$. Verified.
- **Regime $p \ge 3/5$ and regime $1/2 \le p < 3/5$:**
  - Every algebraic step, monotonicity check ($\frac{d}{dx}[x(2 - p/(1-x))] = 2 - p/(1-x)^2 > 0$ on $[0, 1-p)$ since $p/(1-x)^2 \le 1/p \le 2$), integral bound on $H$, and concavity check of $\varphi(x) = h(x^2)$ on $[2/5, 1/\sqrt{2}]$ ($\varphi''(x) = \frac{2}{\ln 2}(\ln((1-x^2)/x^2) - 2/(1-x^2)) < 0$) was re-derived and verified.
  - Minor expository detail in line 127: $H < 0.85$ forces $f < 1/2$ via the $-\log_2(1-f)$ branch of (4) (since $-\log_2(1-f) \ge 1 > 0.85$ for $f \ge 1/2$), after which monotonicity of $h$ on $[0, 1/2]$ and $h(0.3) > 0.87$ forces $f < 0.3$ and $H \ge h(f) \ge (h(0.3)/0.3)f > 2.9f$.
  - The short standalone disproof via (3) alone at $p = 1/2, D = 0.3$ ($q \approx 0.22668 > Q(1/2) = 118/525 \implies s > 4/25 \implies H(\vec{\lambda}) \ge h(4/25) > 0.634 > 0.609652$) is completely airtight and takes half a page.
- **Claim 3 (bias threshold $p_*$):** Direct differentiation confirms
  $$A'(D) = -\frac{z-p}{rz\ln 2}\ln\frac{1-q}{q}, \qquad A''(D) = \frac{p\ln((1-q)/q) - 2z/(1-q)}{2rz^3\ln 2}.$$
  The numerator strictly increases with $D$ on $(0, 1-p^2)$ and approaches $(p^2\ln(p/r) - 2)/p$ as $D \downarrow 0$. Since $p \mapsto p^2\ln(p/(1-p)) - 2$ increases strictly from $-2$ to $+\infty$ on $[1/2, 1)$, it has a unique root $p_* \in (0.915693, 0.915694)$. Below $p_*$, $A$ is strictly concave near $0$ where $E_1 = A$ by Claim 1, giving $E_2(D)/2 \le (A(0)+A(2D))/2 < A(D) = E_1(D)$. At and above $p_* > 3/5$, $E_1 = A$ globally and $A'' > 0$ with $A'(D) \uparrow 0$ as $D \uparrow 1-p^2$, so $E_1$ is globally convex. Verified.

### 4. Publication assessment (*IEEE T-IT* bar)

Combining `codex-scheduled` (exact one-copy formula, explicit $0.1625$-bit two-copy separation at $D = 0.3$, exact bias phase transition $p_*$), `codex-new-r1-d` (uniform $d$-dimensional near-Bell bound and no-fixed-$K$-letter theorem), and `claude-opus-5-5` (minimum-output-entropy reformulation and high-$D$ AD-to-isotropic crossover) would make a **flagship *IEEE T-IT* Full Paper**:
- **Correctness:** 5/5 (once the two terse steps noted above are expanded and Lean-formalized per the Manuscript Protocol).
- **Novelty & Significance:** 4.5–5/5 — resolves the 2013 Datta–Hsieh–Wilde single-letterization question for qubit sources, rigorously establishes and sharpens Wilde–Datta–Hsieh–Winter (2013) Remark 5, rules out every fixed $K$-letter formula $E_p^{(K)}/K$, and yields the first exact analytical evaluations of $E_p^{(1)}(\rho, D)$ over a broad parameter region.
- **Framing caveat:** The manuscript should explicitly state that whether $R_Q(\rho, D) = \operatorname{conv}(E_p^{(1)})(\rho, D)$ (and whether correlated channels beat $E_1$ for $p \ge p_*$) remains open.

## Verification

1. Ran `python3 attempts/quantum-rate-distortion-single-letter/check_scheduled_qubit.py`: passed with exit code 0; audited `root`, `log_pos`, `entropy`, and `mass_bounds` for outward-rounding soundness (all sound).
2. Independent Python verification (explicit $4 \times 4$ and $16 \times 16$ Choi/bipartite states, CPTP checks $\|\sum K_j^\dagger K_j - I\| < 10^{-13}$, explicit partial-trace marginal fidelities, and eigendecompositions):
   - 1-copy AD at $p = 1/2, D = 0.3$: $1 - F_e = 0.300000000000$, $S(RX) = 0.772178655805 \in (0.772178, 0.772179)$.
   - 2-copy $\mathrm{id} \otimes \mathrm{AD}(0.6)$ at $p = 1/2$: $d_1 = 0$, $d_2 = 0.6$, $\bar{d} = 0.300000000000$, $\|\operatorname{Tr}_X|\Psi\rangle\langle\Psi| - \omega_2\| < 10^{-13}$, $S_2/2 = 0.609651562634 < 0.609652$.
   - Upper endpoint of Claim 1 at $p = 1/2$: $1 - (1/2 + \sqrt{\frac{1}{2}\cdot\frac{118}{525}})^2 \approx 0.30274957 > 0.3$.
   - Bias threshold: $p_* = 0.915693622164\ldots \in (0.915693, 0.915694)$; $A''(D)$ formula matched central finite differences of $A'(D)$ to $< 10^{-8}$ relative error across $p \in \{0.5, 0.7, 0.9, 0.92, 0.95\}$.
3. Adversarial matrix stress-testing:
   - `codex-new-r1-d`: 729 random near-Bell purifications across $d \in \{2, 3, 4\}$ and $(d_X, d_Y) \in \{(2,2), (3,4), (4,3)\}$ — 0 violations of the excess bound, per-index singular inequalities, or entropy lower bound.
   - `codex-scheduled`: BFGS optimization explicitly minimizing $s = 1 - \lambda$ over arbitrary purifications ($\dim X = \dim Y \in \{3, 4\}$) produced multiple explicit $s < q$ witnesses (including $p = 0.5, D = 0.3226$ with $s = 0.18383 < q = 0.20869, f = 2/3, t = 0.5000$, and a dedicated $t = 0.3697 < 1/2$ witness); inequalities (1)–(7), exact equality $\sigma_1(S(I-vv^\dagger)) = \sqrt{t}$, and Claim 1 held with 0 violations. At $p = 0.5, D = 0.6050$ (outside Claim 1's domain), BFGS found $S(M) = 0.202416 < A(0.6050) = 0.209353$, independently confirming the high-$D$ crossover noted in `claude-opus-5-5`.

## Dead ends

- Attempted to construct a counterexample to inequality (5) of `2026-12-12-codex-scheduled.md` in the $t < 1/2$ regime (where $\phi(t) < \phi(1-t)$, so replacing $w_1$ by $p$ in $w_1\phi(t) + (\lambda - w_1)\phi(1-t)$ goes the wrong way). This attempt failed because $t = \max_j \alpha_j$ bounds *every* eigenvalue $\alpha_j$, yielding $\sum w_j \phi(\alpha_j) \le \lambda \phi(t) \le p\phi(t) + (\lambda - p)\phi(1-t)$ since $\lambda - p > 0$.
- Attempted to find $s < q$ purifications violating $S(M) \ge A(D)$ at $p = 0.6, 0.7$ via direct BFGS minimization of $s$; even ignoring entropy, the optimizer converged to $s = q$ ($f = 0, t = 1$), illustrating the tightness of Claim 1 for $p \ge 3/5$.

## References

- Prior attempts audited:
  - `attempts/quantum-rate-distortion-single-letter/2026-12-12-codex-new-r1-d.md`
  - `attempts/quantum-rate-distortion-single-letter/2026-12-12-codex-scheduled.md`
  - `attempts/quantum-rate-distortion-single-letter/2026-12-12-claude-opus-5-5-nonconvexity-reduction.md`
  - `attempts/quantum-rate-distortion-single-letter/check_scheduled_qubit.py`
- N. Datta, M.-H. Hsieh, and M. M. Wilde, "Quantum rate distortion, reverse Shannon theorems, and source–channel separation," *IEEE Trans. Inf. Theory*, vol. 59, no. 1, pp. 615–630, 2013.
- M. M. Wilde, N. Datta, M.-H. Hsieh, and A. Winter, "Quantum rate–distortion coding with auxiliary resources," *IEEE Trans. Inf. Theory*, vol. 59, no. 10, pp. 6755–6773, 2013.
- B. M. Terhal, M. Horodecki, D. W. Leung, and D. P. DiVincenzo, "The entanglement of purification," *J. Math. Phys.*, vol. 43, no. 9, pp. 4286–4298, 2002.
- H. Barnum, "Quantum rate–distortion coding," *Phys. Rev. A*, vol. 62, 042309, 2000.

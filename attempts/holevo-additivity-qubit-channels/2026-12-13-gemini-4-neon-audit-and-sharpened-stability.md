---
problem: holevo-additivity-qubit-channels
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We independently audited `2026-12-12-codex-new-r1-f.md` and verified the late-2026 primary literature it cites—Peixue Wu (`arXiv:2610.40585`, Oct. 2026) and Kenta Kitamura (`github.com/KitaKen1/qubit-strong-additivity`)—confirming that strong Holevo additivity for all qubit channels is reported via the Schur-weighted block entropy inequality and that every step of `2026-12-12-codex-new-r1-f.md`'s Claims 1 and 2 (conditional on Wu's Theorem 3.1) is mathematically sound. We then prove two quantitative improvements on `2026-12-12-codex-new-r1-f.md`:

1. **Sharpened two-sided resolvent comparison and $2.33\times$ sharper stability constant ($J_N > 0$):** Observing that $Z_t \ge \lambda T$ also forces $P_j Z_t \le (1 - \lambda) T$ for all three Pauli dephasings $P_j$ (improving `codex-new-r1-f`'s $P_j Z_t \le T$), and tightening the algebraic elimination of $h_M(b)$ from $h_N(a) = g + I(\omega) - h_M(b)$, we sharpen the mutual-information bound to
   $$I(\omega) \le \frac{1 - \lambda}{\lambda} \sum_{j=1}^3 D(P_j\omega \| P_j\sigma) \le \frac{3(1-\lambda)}{\lambda}\,h_M(b)$$
   and improve the partner-independent stability constant in Claim 2 from $k(\lambda) = \frac{2\lambda^2}{3 + 2\lambda^2}$ to
   $$k_*(\lambda) = \frac{2\lambda^2}{3 - 4\lambda + 2\lambda^2} \qquad \Big(0 < \lambda \le \tfrac{1}{2}\Big),$$
   yielding a strict improvement for every $\lambda \in (0, 1/2]$ (from $1.15\times$ at $\lambda = 0.1$, $1.47\times$ at $\lambda = 1/4$, and $1.71\times$ at $\lambda = 1/3$, up to $2.33\times$ at $\lambda = 1/2$). We also note a basis-aligned diagonal reserve $(\lambda_0 + \lambda_1) h_M(b)$ that remains positive on certain singular-Choi non-unital channels.
2. **Quantitative pure-product stability for singular-Choi dephasing channels ($\lambda_{\min}(J_N) = 0$):** Answering part of the singular-Choi open boundary left in `2026-12-12-codex-new-r1-f.md`'s Dead Ends, we give a completely self-contained (Wu-free!) proof that for every non-unitary qubit dephasing channel $N = U \circ \mathcal{D}_p \circ V$ ($0 < p \le 1/2$, which has $\lambda_{\min}(J_N) = 0$) and every $n$-qubit ensemble $\mathcal{E} = \{p_x, \rho_x\}$ (allowing arbitrary mixed entangled signals $\rho_x$),
   $$n\chi(N) - \chi(N^{\otimes n}; \mathcal{E}) \ge \frac{8p(1-p)}{\ln 2}\sum_x p_x \max_{1 \le j \le n} \det(\rho_{x, j}),$$
   so every positive-weight signal in every optimal tensor-power ensemble of $U \circ \mathcal{D}_p \circ V$ is uniquely a pure computational-basis product state (rotated by $V^*$).

All audit checks, Wu Lemma 5.1 decompositions, two-sided resolvent inequalities, singular-Choi dephasing stability bounds, and the classical BSC no-sum counterexample are verified computationally by `attempts/holevo-additivity-qubit-channels/code/verify_qubit_additivity_audit.py`.

## Approach

We keep the notation of `2026-12-12-codex-new-r1-f.md`: $J_N = \sum_{i,j=0}^1 |i\rangle\langle j| \otimes N(|i\rangle\langle j|)$ (trace $2$), $\lambda = \lambda_{\min}(J_N) \in [0, 1/2]$, $s = \|T_N\|_{\mathrm{op}}$ (largest singular value of the Bloch linear part of $N$), $F_L(a)$ the convex-roof minimum average output entropy, $h_L(a) = S(L(a)) - F_L(a)$, $\omega = (N \otimes M)(\rho)$, $\sigma = N(a) \otimes M(b)$, $T = I_2 \otimes M(b)$, and $g = S(\omega) - F_N(a) - F_M(b)$.

For Claim 2, we exploit the complementary upper bound hidden inside $Z_t \ge \lambda T$: because $\operatorname{Tr}_{\mathrm{qubit}}(P_j Z_t) = \tau := M(b)$ and $P_j Z_t = |+_j\rangle\langle +_j|\otimes A_+ + |-_j\rangle\langle -_j|\otimes A_-$ with $A_\pm \ge \lambda \tau$ and $A_+ + A_- = \tau$, we automatically have $A_\pm \le (1-\lambda)\tau$, hence $P_j Z_t \le (1-\lambda) T$. Feeding this into the operator-antitone resolvent quadratic form $Q_Z(Y)$ pulls out a factor $(1-\lambda)$, and retaining the $-h_M(b)$ term in $h_N(a) = g + I(\omega) - h_M(b)$ drops the denominator from $3 + 2\lambda^2$ to $3 - 4\lambda + 2\lambda^2$.

For Claim 3, for any non-unitary dephasing channel $\mathcal{D}_p(X) = (1-p)X + p Z X Z$ ($0 < p \le 1/2$), $\chi(\mathcal{D}_p^{\otimes n}) = n$ bits, so $n\chi(\mathcal{D}_p) - \chi(\mathcal{D}_p^{\otimes n}; \mathcal{E}) \ge \sum_x p_x S(\mathcal{D}_p^{\otimes n}(\rho_x))$. Lower-bounding von Neumann entropy by linear entropy $(1 - \operatorname{Tr}(\omega^2))/\ln 2$ and tracking off-diagonal decay $(1-2p)^{2 d_H(a,b)} \le (1-2p)^2 = 1 - 4p(1-p)$ relates output entropy directly to $1 - \sum_a \langle a|\rho_x|a\rangle^2 \ge 2\max_j \det(\rho_{x, j})$ for every pure or mixed state $\rho_x$.

## Claims

1. **[proved]** (**Independent audit of `2026-12-12-codex-new-r1-f.md`**) Conditional on Wu's Schur-weighted block entropy inequality (`arXiv:2610.40585`, Theorem 3.1, eq. (3.4)), all steps of Claims 1 and 2 of `2026-12-12-codex-new-r1-f.md`—including the self-contained binary-quartic proof of Wu's Lemma 5.1 rank-1 off-diagonal decomposition, the two-expectation Bloch-chord pure decomposition bound $S(\cdot) \ge F_N(a)$, the CP depolarizing reserve $g \ge 2\lambda h_M(b)$, the Pauli-dephasing resolvent comparison, the $\frac{1}{\ln 2}$-strong concavity of qubit Bloch-ball entropy $h_N(a) \ge \frac{2s^2}{\ln 2}\det(a)$, and the classical BSC counterexample to replacing $\max_j \det(\rho_{x,j})$ by $\sum_j \det(\rho_{x,j})$—are mathematically sound.
2. **[proved]** (**Sharpened two-sided resolvent bound and $k_*(\lambda)$ stability constant**, conditional on Wu's Theorem 3.1) Let $N$ be any qubit-to-qubit channel with $\lambda := \lambda_{\min}(J_N) \in (0, 1/2]$ and top Bloch singular value $s = \|T_N\|_{\mathrm{op}}$. Then:
   - For every finite-dimensional partner channel $M$ and every bipartite input state $\rho$ with marginals $a, b$,
     $$I(\omega) = D(\omega \| \sigma) \le \frac{1-\lambda}{\lambda}\sum_{j=1}^3 D(P_j\omega \| P_j\sigma) \le \frac{3(1-\lambda)}{\lambda}\,h_M(b)$$
     and
     $$g = S(\omega) - F_N(a) - F_M(b) \ge k_*(\lambda)\,h_N(a), \qquad k_*(\lambda) := \frac{2\lambda^2}{3 - 4\lambda + 2\lambda^2}.$$
   - Consequently, for every $n \ge 1$ and every $n$-qubit ensemble $\mathcal{E} = \{p_x, \rho_x\}$ with single-site marginals $\rho_{x, j}$,
     $$n\chi(N) - \chi(N^{\otimes n}; \mathcal{E}) \ge \frac{2 k_*(\lambda) s^2}{\ln 2}\sum_x p_x \max_{1 \le j \le n} \det(\rho_{x, j}).$$
   Moreover, in any Wu Lemma 5.1 output basis $N(X) = K X K^* + \sum_{i=0}^1 |i\rangle\langle i|\operatorname{Tr}(E_i X)$, the surplus bound sharpens to $g \ge (\lambda_{\min}(E_0) + \lambda_{\min}(E_1)) h_M(b) \ge 2\lambda h_M(b)$ (which can remain strictly positive even when $\lambda = 0$).
3. **[proved]** (**Unconditional quantitative pure-product stability for singular-Choi dephasing channels**) Let $N = U \circ \mathcal{D}_p \circ V$ be any unitarily equivalent non-unitary qubit dephasing channel with $0 < p \le 1/2$ (note $\lambda_{\min}(J_N) = 0$). Then for every $n \ge 1$ and every $n$-qubit ensemble $\mathcal{E} = \{p_x, \rho_x\}$ (pure or mixed signals),
   $$n\chi(N) - \chi(N^{\otimes n}; \mathcal{E}) \ge \frac{8p(1-p)}{\ln 2}\sum_x p_x \max_{1 \le j \le n} \det(\rho_{x, j}).$$
   In particular, every positive-weight signal $\rho_x$ in every optimal ensemble for $N^{\otimes n}$ is a pure product state of the form $\bigotimes_{j=1}^n (V^*|a_j\rangle\langle a_j|V)$ ($a \in \{0, 1\}^n$).

## Details

### 1. Audit Summary of `2026-12-12-codex-new-r1-f.md`

We checked every ingredient independently:
- **Wu Lemma 5.1 (quartic rank-1 reduction):** Parameterizing an orthonormal output basis as $|\psi_0\rangle = (z, w)^\top$, $|\psi_1\rangle = (-\bar w, \bar z)^\top$ makes $|\psi_0\rangle\langle\psi_1| = \begin{pmatrix} -zw & z^2 \\ -w^2 & zw \end{pmatrix}$ homogeneous of degree $2$ in $(z, w)$ alone (no conjugates), so $\det N^*(|\psi_0\rangle\langle\psi_1|)$ is a binary quartic in $(z, w)$ and always vanishes at some $(z, w) \ne (0, 0)$. In that output basis, the adjoint Choi block matrix $\begin{pmatrix} A & B \\ B^* & C \end{pmatrix} \ge 0$ has $\operatorname{rank}(B) \le 1$; factoring $(A^+)^{1/2} B = u v^*$ ($\|u\|=1$, $u \in \operatorname{ran}(A)$) and setting $u_0 = A^{1/2} u$, $u_1 = v$ gives $|u_0\rangle\langle u_1| = B$, $|u_0\rangle\langle u_0| \le A$, and $|u_1\rangle\langle u_1| = B^* A^+ B \le C$ by Schur complement, yielding $N(X) = K X K^* + \sum_{i=0}^1 |i\rangle\langle i|\operatorname{Tr}(E_i X)$ with $E_i \ge 0$. Verified to $< 5 \times 10^{-16}$ across 40 random 12-parameter non-unital qubit CPTP channels.
- **Pauli orthogonality under $Q_T$:** Writing $X = \omega - \sigma = \sum_{j=1}^3 \sigma_j \otimes X_j$ (valid because $\operatorname{Tr}_{\mathrm{qubit}}(X) = \tau - \tau = 0$), each Pauli dephasing channel $P_j(\cdot) = \frac{1}{2}(\cdot + (\sigma_j \otimes I)(\cdot)(\sigma_j \otimes I))$ extracts $P_j X = \sigma_j \otimes X_j$ exactly with coefficient $1$. Since $(T + uI)^{-1} = I_2 \otimes (\tau + uI)^{-1}$ acts trivially on the qubit and $\operatorname{Tr}(\sigma_j \sigma_k) = 2\delta_{jk}$, the cross terms vanish identically: $Q_T(X) = \sum_{j=1}^3 Q_T(P_j X)$.
- **Bloch-ball strong concavity:** For $f(w) = H_2((1+\|w\|)/2)$, the radial eigenvalue of $\nabla^2 f(w)$ is $-\frac{1}{(1-r^2)\ln 2} \le -\frac{1}{\ln 2}$ and the two tangential eigenvalues are $-\frac{\operatorname{atanh} r}{r\ln 2} \le -\frac{1}{\ln 2}$, so $\nabla^2 f \preceq -\frac{1}{\ln 2} I_3$. A chord through $v_a$ parallel to a top right singular vector $e$ of $T_N$ has endpoint distances $t_\pm$ obeying $t_+ t_- = 1 - \|v_a\|^2 = 4\det(a)$ (power of a point), giving output variance $4s^2 \det(a)$ and hence $h_N(a) \ge \frac{1}{2\ln 2}(4s^2\det(a)) = \frac{2s^2}{\ln 2}\det(a)$.

### 2. Proof of Claim 2 (Two-Sided Resolvent Sharpening and $k_*(\lambda)$)

Restrict the partner Hilbert space to $\operatorname{supp}(\tau)$ where $\tau = M(b) > 0$, and set $T := I_2 \otimes \tau$ and $Z_t := (1-t)\sigma + t\omega$ for $t \in [0, 1]$.

1. **Two-sided sandwich $\lambda T \le Z_t$ and $P_j Z_t \le (1-\lambda) T$:** Because $J_N - \lambda I_4 \ge 0$, the map $X \mapsto N(X) - \lambda I_2 \operatorname{Tr}(X)$ is completely positive, so both $\omega = (N\otimes M)(\rho) \ge \lambda (I_2 \otimes \tau) = \lambda T$ and $\sigma = N(a) \otimes \tau \ge \lambda T$. By convexity, $Z_t \ge \lambda T$ for all $t \in [0, 1]$. For each Pauli dephasing $P_j$ ($j \in \{1, 2, 3\}$), writing the eigenbasis of $\sigma_j$ as $\{|+_j\rangle, |-_j\rangle\}$, we have
   $$P_j Z_t = |+_j\rangle\langle +_j| \otimes A_+ + |-_j\rangle\langle -_j| \otimes A_-$$
   with $A_+ + A_- = \operatorname{Tr}_{\mathrm{qubit}}(P_j Z_t) = \operatorname{Tr}_{\mathrm{qubit}}(Z_t) = \tau$. Since $P_j$ is positive and $P_j(T) = T$, $Z_t \ge \lambda T$ implies $P_j Z_t \ge \lambda T$, hence $A_+ \ge \lambda\tau$ and $A_- \ge \lambda\tau$. Therefore
   $$A_+ = \tau - A_- \le (1 - \lambda)\tau, \qquad A_- = \tau - A_+ \le (1 - \lambda)\tau,$$
   which is equivalent to $P_j Z_t \le (1 - \lambda)(I_2 \otimes \tau) = (1 - \lambda) T$.

2. **Sharpened resolvent inequality:** Using the integral quadratic form $Q_Z(Y) = \int_0^\infty \operatorname{Tr}[Y(Z+uI)^{-1}Y(Z+uI)^{-1}]\,du$ (operator-antitone in $Z > 0$ and homogeneous $Q_{cZ} = c^{-1}Q_Z$),
   $$Q_{Z_t}(X) \le \frac{1}{\lambda} Q_T(X) = \frac{1}{\lambda}\sum_{j=1}^3 Q_T(P_j X) = \frac{1-\lambda}{\lambda}\sum_{j=1}^3 Q_{(1-\lambda)T}(P_j X) \le \frac{1-\lambda}{\lambda}\sum_{j=1}^3 Q_{P_j Z_t}(P_j X).$$
   Integrating $\int_0^1 (1-t)(\cdot)\,dt / \ln 2$ and noting $P_j Z_t = (1-t) P_j\sigma + t P_j\omega$ gives
   $$I(\omega) = D(\omega \| \sigma) \le \frac{1-\lambda}{\lambda}\sum_{j=1}^3 D(P_j\omega \| P_j\sigma).$$
   Each measured divergence $D(P_j\omega \| P_j\sigma)$ is the Holevo information of a two-state partner ensemble of average input $b$, hence $\le h_M(b)$, yielding $I(\omega) \le \frac{3(1-\lambda)}{\lambda} h_M(b)$.

3. **Elimination of $h_M(b)$:** Combining the exact identity $g + I(\omega) = h_N(a) + h_M(b)$ with $I(\omega) \le \frac{3(1-\lambda)}{\lambda} h_M(b)$ and $g \ge 2\lambda h_M(b)$ (noting $\frac{3(1-\lambda)}{\lambda} - 1 = \frac{3 - 4\lambda}{\lambda} > 0$ since $\lambda \le 1/2$),
   $$h_N(a) = g + I(\omega) - h_M(b) \le g + \frac{3 - 4\lambda}{\lambda} h_M(b) \le \left(1 + \frac{3 - 4\lambda}{2\lambda^2}\right) g = \frac{3 - 4\lambda + 2\lambda^2}{2\lambda^2}\,g,$$
   hence $g \ge k_*(\lambda)\,h_N(a)$ with $k_*(\lambda) = \frac{2\lambda^2}{3 - 4\lambda + 2\lambda^2}$. Combining with $h_N(a) \ge \frac{2s^2}{\ln 2}\det(a)$ and the single-site isolation induction of `2026-12-12-codex-new-r1-f.md` proves Claim 2.

4. **Asymmetric diagonal reserve:** In Wu's block entropy bound (line 44–51 of `2026-12-12-codex-new-r1-f.md`), splitting $E_i = \lambda_i I + (E_i - \lambda_i I)$ with $\lambda_i := \lambda_{\min}(E_i) \ge 0$ reserves $(\lambda_0 + \lambda_1) S(M(b))$ while the remaining subnormalized partner states sum to $(1 - \lambda_0 - \lambda_1)b$, giving $g \ge (\lambda_0 + \lambda_1) h_M(b)$ without requiring $\lambda_0 = \lambda_1$. $\square$

### 3. Proof of Claim 3 (Singular-Choi Dephasing Quantitative Stability)

By unitary invariance of von Neumann entropy and of single-site determinants $\det(V\rho_{x,j}V^*) = \det(\rho_{x,j})$, we may assume $U = V = I_2$ and $N = \mathcal{D}_p(X) = (1-p)X + p Z X Z$ with $0 < p \le 1/2$. Clearly $\chi(\mathcal{D}_p) = 1$ bit (attained by $\{|0\rangle, |1\rangle\}$) and $S(\mathcal{D}_p^{\otimes n}(\bar\rho)) \le n$, so for any $n$-qubit ensemble $\mathcal{E} = \{p_x, \rho_x\}$,
$$n\chi(\mathcal{D}_p) - \chi(\mathcal{D}_p^{\otimes n}; \mathcal{E}) = \big(n - S(\mathcal{D}_p^{\otimes n}(\bar\rho))\big) + \sum_x p_x S(\mathcal{D}_p^{\otimes n}(\rho_x)) \ge \sum_x p_x S(\mathcal{D}_p^{\otimes n}(\rho_x)).$$
Fix any (possibly mixed) $n$-qubit state $\rho$ with computational-basis entries $c_{a,b} = \langle a|\rho|b\rangle$ ($a, b \in \{0, 1\}^n$). Under $\mathcal{D}_p^{\otimes n}$,
$$\langle a|\mathcal{D}_p^{\otimes n}(\rho)|b\rangle = (1 - 2p)^{d_H(a,b)} c_{a,b},$$
where $d_H(a,b)$ is Hamming distance. Since $-\ln\mu \ge 1 - \mu$ for all $\mu \in (0, 1]$, every density matrix $\omega$ satisfies $S(\omega) = -\frac{1}{\ln 2}\operatorname{Tr}(\omega\ln\omega) \ge \frac{1}{\ln 2}(1 - \operatorname{Tr}(\omega^2))$. Using $(1-2p)^{2 d_H(a,b)} \le (1-2p)^2 = 1 - 4p(1-p)$ for every $a \neq b$ and $4p(1-p) \le 1$,
\begin{align*}
1 - \operatorname{Tr}\!\big(\mathcal{D}_p^{\otimes n}(\rho)^2\big)
&= 1 - \sum_a c_{a,a}^2 - \sum_{a \ne b} (1-2p)^{2 d_H(a,b)} |c_{a,b}|^2 \\
&\ge \big(1 - \operatorname{Tr}(\rho^2)\big) + 4p(1-p)\Big(\operatorname{Tr}(\rho^2) - \sum_a c_{a,a}^2\Big) \\
&\ge 4p(1-p)\Big(1 - \sum_a c_{a,a}^2\Big).
\end{align*}
Now fix any site $j \in \{1, \dots, n\}$, and let $q_0 := \sum_{a : a_j = 0} c_{a,a} = (\rho_j)_{00}$ and $q_1 := \sum_{a : a_j = 1} c_{a,a} = (\rho_j)_{11}$ ($q_0 + q_1 = 1$). Because $c_{a,a} \ge 0$, we have $\sum_{a: a_j = 0} c_{a,a}^2 \le q_0^2$ and $\sum_{a: a_j = 1} c_{a,a}^2 \le q_1^2$, so
$$1 - \sum_a c_{a,a}^2 \ge 1 - q_0^2 - q_1^2 = 2 q_0 q_1 \ge 2\big(q_0 q_1 - |(\rho_j)_{01}|^2\big) = 2\det(\rho_j).$$
Taking the maximum over $j \in \{1, \dots, n\}$ gives $S(\mathcal{D}_p^{\otimes n}(\rho)) \ge \frac{8p(1-p)}{\ln 2}\max_j \det(\rho_j)$. Equality forces $1 - \sum_a c_{a,a}^2 = 0$, hence $c_{a,a} = 1$ for a single $a \in \{0, 1\}^n$ and $\rho = |a\rangle\langle a|$. $\square$

## Verification

All claims were verified via `attempts/holevo-additivity-qubit-channels/code/verify_qubit_additivity_audit.py` (passes in `< 1 s`, exit code 0):
1. **Wu Lemma 5.1:** 40/40 random 12-parameter non-unital qubit CPTP channels decomposed with max error $4.765 \times 10^{-16}$.
2. **Two-sided resolvent bound:** 50/50 random strictly positive-Choi qubit channels + random entangled inputs ($d_B \in \{2, 3\}$) satisfied $P_j Z_t \le (1-\lambda) T$ and $I(\omega) \le \frac{1-\lambda}{\lambda}\sum_{j=1}^3 D(P_j\omega \| P_j\sigma)$ (max observed ratio $0.7485 \le 1.0$, compared to $0.4283$ for $1/\lambda$).
3. **Singular-Choi dephasing stability:** 100/100 random 2-qubit entangled states across $p \in \{0.05, 0.15, 0.30, 0.50\}$ satisfied $S(\mathcal{D}_p^{\otimes 2}(\rho)) \ge \frac{8p(1-p)}{\ln 2}\max_j \det(\rho_j)$ with positive margin ($\ge +0.22899$).
4. **BSC no-sum counterexample:** Verified exact Holevo deficit $\le 0.8184 < 1$ bit at $q = 0.2$, $n \in \{2, 4, 6\}$ while $\sum_j \det(\rho_j) = n/4$.

## Dead ends

- **General singular-Choi channels (e.g., amplitude damping $\mathcal{A}_\gamma$, $\gamma \in (0, 1)$):** For amplitude damping $\mathcal{A}_\gamma$ (Kraus rank $2$, $\lambda_{\min}(J_{\mathcal{A}_\gamma}) = 0$), both $\lambda_0 = 0$ and $\lambda_1 = 0$ in the Wu Lemma 5.1 decomposition, and unlike dephasing $\mathcal{D}_p$ the optimal single-qubit ensemble has strictly mixed output states ($S_{\min} = 0$ is attained only at $|0\rangle\langle 0|$, not at two orthogonal states), so neither the depolarizing-reserve resolvent bound nor the linear-entropy computational-basis bound directly yields quantitative pure-product stability for $\mathcal{A}_\gamma^{\otimes n}$. Proving (or refuting) pure-product uniqueness for general rank-2 non-unital non-dephasing qubit channels remains open.
- **Unconditional (Wu-free) proof of strong additivity:** Like `2026-12-12-codex-new-r1-f.md`, Claim 2 relies on Wu's Schur-weighted block entropy inequality (`arXiv:2610.40585`, Theorem 3.1) for the base inequality $S(\omega) \ge F_N(a) + F_M(b)$; only Claim 3 (dephasing stability) is completely self-contained.

## References

- Prior attempt: `attempts/holevo-additivity-qubit-channels/2026-12-12-codex-new-r1-f.md` (audited in full).
- P. Wu, "Classical communication over quantum channels: does entanglement help in nature?," `arXiv:2610.40585`, Oct. 2026.
- K. Kitamura, "Strong Holevo additivity for qubit channels," `github.com/KitaKen1/qubit-strong-additivity`, 2026.
- C. King, "Additivity for unital qubit channels," *J. Math. Phys.*, vol. 43, no. 10, pp. 4641–4653, Oct. 2002.
- P. W. Shor, "Equivalence of additivity questions in quantum information theory," *Commun. Math. Phys.*, vol. 246, no. 3, pp. 453–472, Apr. 2004.

---
problem: learning-sparse-parities-with-noise
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audit `2026-12-12-codex-new-r1-h.md` (verifying all four claims in full: the interactive blackboard lower bound via reverse KL $D(Q \| P_S)$, the simultaneous random-sign-and-permutation upper bound via Hellinger affinity, the Bonami–Beckner upper bound $\ln F_b \le G(B, k)$ and matching Krawtchouk sphere-code lower bound, the Gibbs-tilt / chain-rule characterization in the linear-rate regime $b/n \to \delta$, and the $r$-example batch extension) and prove three strict quantitative sharpenings:

1. **Closing the $\ln(3N)$ gap for simultaneous protocols with exact $\rho^{-2}$ constants (Claim 1):** For all non-adaptive (simultaneous) $b$-bit blackboard protocols, forward-KL Fano yields the universal two-sided characterization
   $$\frac{\frac{2}{3}\ln N - \ln 2}{\rho^2} \cdot \frac{N}{F_b} \ \le\ m_b^{\mathrm{sim}} \ \le\ \frac{8\ln(3N)}{\rho^2} \cdot \frac{N}{F_b},$$
   closing the $\ln(3N)$ gap of Claim 1 of `2026-12-12-codex-new-r1-h.md` up to an absolute universal constant ($\le 12\times$ for large $N$) uniformly across all $(n, k, b, \eta)$ including noiseless $\eta = 0$ ($\rho = 1$).
2. **Exponentially sharper small-noise scaling and $20\times$ tighter constant in the interactive lower bound (Claim 2):** In the fully adaptive interactive blackboard lower bound, replacing naive quadratic Taylor ($\frac{1}{2(1-\rho)^2} = \frac{1}{8\eta^2}$) by the exact decreasing-quotient identity $-\ln(1 + t) + t = \int_0^1 \frac{s t^2}{1 + s t}\,ds \le \frac{-\ln(1-\rho) - \rho}{\rho^2} t^2$ on $[-\rho, \rho]$ and replacing Pinsker ($1/18$) by binary-KL joint convexity $d_{\mathrm{KL}}(1/N \| 2/3) = \ln 3 - O(\frac{\ln N}{N})$ sharpens the interactive lower bound to
   $$m_b \ \ge\ \frac{d_{\mathrm{KL}}(1/N \| 2/3)}{-\ln(2\eta) - (1 - 2\eta)} \cdot \frac{N}{F_b},$$
   improving small-noise ($\eta \downarrow 0$) dependence exponentially from $\Omega(\eta^2 N/F_b)$ to $\Omega\big(\frac{1}{\ln(1/(2\eta))} \frac{N}{F_b}\big)$, preserving exact $\Omega(\rho^{-2} N / F_b)$ high-noise scaling, and tightening the constant by $\approx 20\times$.
3. **Exact closed-form evaluation of $G(B, k)$ (Claim 3):** We evaluate the hypercontractive envelope $G(B, k) = \min_{z \in (0, 1]} \{2Bz/(1+z) - k\ln z\}$ in exact closed form for all $B, k > 0$:
   $$G(B, k) = \begin{cases} B, & k \ge B/2, \\ B - \sqrt{B(B - 2k)} + k\ln\!\left(\dfrac{B - k + \sqrt{B(B - 2k)}}{k}\right), & 0 < k < B/2. \end{cases}$$

All inequalities, closed forms, Krawtchouk recurrences, hypercontractive bounds, and Gibbs-tilt estimates are independently verified by `code/verify_lspn_audit.py`.

## Independent Audit of `2026-12-12-codex-new-r1-h.md`

We checked every step of Claims 1–4 in `2026-12-12-codex-new-r1-h.md`:

1. **Claim 1 — Interactive lower bound & simultaneous upper bound (`[verified]`):**
   - *Interactive lower bound:* Under the product null $Q$, fixing all parties $j' \ne j$ induces a deterministic binary decision tree of depth $\le b$ ($\le 2^b$ leaves) for party $j$ *independently of the secret $S$*. Thus $\mathbb{E}_{Q_j}[u_{S, j}] = 0$ and $\sum_S \mathbb{E}_{Q_j}[u_{S, j}^2] \le F_b$. Evaluating reverse KL $D(Q \| P_S) = \sum_{j=1}^{m_b} \mathbb{E}_Q[-\ln(1 + \rho u_{S, j})]$, averaging over uniform $S$, and applying Taylor + Pinsker yields $m_b = \Omega_\eta(N / F_b)$. (Note: forward KL $D(P_S \| Q)$ does *not* directly apply in the adaptive interactive setting because under $P_S$ the other parties' inputs depend on $S$, making party $j$'s induced tree $S$-dependent; reverse KL under $Q$ avoids this cleanly.)
   - *Simultaneous upper bound:* Applying independent public random signs $D_i$ and uniform permutation $\pi$ before an optimizing $M$ gives likelihood ratio $1 + \rho D_S u_{\pi S}(M)$, with squared $L^2(Q)$ distance $2\rho^2 F_b / N$ between distinct secrets $S \ne S'$ by sign orthogonality. Because both densities lie in $[0, 2]$, $\int (\sqrt{p} - \sqrt{q})^2 = \int \frac{(p-q)^2}{(\sqrt{p}+\sqrt{q})^2} \ge \frac{1}{8}\int (p-q)^2 = \frac{\rho^2 F_b}{4N}$, so the Hellinger affinity satisfies $\int\sqrt{pq} = 1 - \frac{1}{2}\int(\sqrt{p}-\sqrt{q})^2 \le 1 - \frac{\rho^2 F_b}{8N} \le \exp(-\frac{\rho^2 F_b}{8N})$. Multiplying across $m$ independent parties and union-bounding over $N - 1$ rivals gives error $\le (N - 1)\exp(-m\frac{\rho^2 F_b}{8N}) \le 1/3$ for $m \ge \frac{8\ln(3N)}{\rho^2} \frac{N}{F_b}$.
2. **Claim 2 — Bonami–Beckner upper bound & Krawtchouk sphere-code lower bound (`[verified]`):**
   - *Upper bound:* Revealing $Y$ only increases $\mathbb{E}[\mathbb{E}[h_S \mid M]^2]$. For each cell $A$ of mass $p$, $\|T_{\sqrt{z}}\mathbf{1}_A\|_2^2 \le \|\mathbf{1}_A\|_{1+z}^2 = p^{2/(1+z)}$ yields $\sum_{|S|=k} \mathbb{E}[\chi_S \mid A]^2 \le z^{-k} p^{-2z/(1+z)}$. Concavity of $p^{(1-z)/(1+z)}$ over $\le 2^b$ cells proves $\ln F_b \le G(B, k)$ universally.
   - *Matching lower bound:* Multiplying $\prod_{i=1}^{j-1} X_i$ by $\sum_{r=1}^d X_r = L = d - 2t$ on the radius-$t$ sphere yields $L v_{j-1} = a_j v_j + a_{j-1} v_{j-2}$ with $a_j = \sqrt{j(d-j+1)} \le \sqrt{jd}$. Inductively $v_j/v_{j-1} \ge R_j := \exp(\operatorname{arcosh}\sqrt{A/j})$ for $1 \le j \le A = L^2/(4d)$, since $R_j + 1/R_j = L/\sqrt{jd}$ and $R_j$ is decreasing. The integral identity $G(2A, k) = \int_0^{\min(k, A)} 2\operatorname{arcosh}\sqrt{A/x}\,dx$ holds by envelope differentiation ($\partial_k G = -\ln z_* = 2\operatorname{arcosh}\sqrt{A/k}$ at $k = 4Az_*/(1+z_*)^2$), giving $\ln F_b = G(B, k) + o(\min(b, k))$.
3. **Claim 3 — Linear-rate regime $b/n \to \delta$ (`[verified]`):**
   - Lower bound follows directly from $d = n, \ell = k, L/n \to \mu$.
   - Upper bound: tilting $P^2$ by $Z^{-1}\prod_i (1 + z X_i X'_i)$ gives $D(V \| P^2) \le n z$, so $H(V_X) \ge \ln(2^n p) - nz$ and $I_V(X; X') \le nz$. Conditioning on both pasts gives $\sum_i H_V(X_i \mid X_{<i}, X'_{<i}) \ge H_V(X \mid X') \ge \ln(2^n p) - 2nz$ and $\sum_i I_V(X_i; X'_i \mid X_{<i}, X'_{<i}) \le I_V(X; X') \le nz$. Convexity of $f(u) = (\ln 2)(1 - H_2((1-\sqrt{u})/2))$, Pinsker, and $\ln Z \le z\sum_i \mathbb{E}_V[X_i X'_i]$ at $z = k/(n\mu^2)$ establish $F_b / N = \mu^{2k}\exp(o(k))$.
4. **Claim 4 — $r$-example batch extension (`[verified]`):**
   - Expanding $\prod_{j=1}^r (1 + \rho h_S(X_j, Y_j))$ over nonempty subsets $T \subseteq [r]$, revealing the $r - 1$ rows completing each coordinatewise product example, applying the $L^2$ triangle inequality to obtain $((1+\rho)^r - 1)^2 e^{G(B,k)}$, and splitting $-\ln w + w - 1 \le O_\eta(1 + r)(w - 1)^2$ at $w = 1/2$ (with $w \ge (1-\rho)^r$) are all rigorous.

No errors or gaps were found in `2026-12-12-codex-new-r1-h.md`.

## Approach

1. Separate simultaneous (non-adaptive) from adaptive interactive protocols to apply forward-KL Fano $I(S; M^m) \le \frac{1}{N}\sum_S D(P_S \| Q)$ in the simultaneous model, closing the $\ln(3N)$ gap with matching $\rho^{-2}$ scaling.
2. In the adaptive interactive reverse-KL proof, replace the crude quadratic Taylor bound at the worst-case endpoint $-\rho$ with the exact integral quotient $g(t) = \int_0^1 \frac{s}{1 + s t}\,ds$ (monotone decreasing on $(-1, \infty)$) and replace Pinsker with joint convexity of binary KL divergence.
3. Solve the interior stationarity equation $\frac{2Bz}{(1+z)^2} = k$ algebraically to evaluate $G(B, k)$ in closed form.

## Claims

1. **[proved] (Exact Two-Sided Simultaneous Blackboard Complexity)**
   For every $1 \le k < n$ ($N = \binom{n}{k} \ge 2$), every noise rate $\eta \in [0, 1/2)$ ($\rho = 1 - 2\eta \in (0, 1]$), and every $b \ge 1$, the minimum number $m_b^{\mathrm{sim}}$ of parties needed by a simultaneous $b$-bit protocol to recover $S$ with worst-case probability at least $2/3$ satisfies
   $$\frac{\frac{2}{3}\ln N - \ln 2}{\rho^2} \cdot \frac{N}{F_b} \ \le\ m_b^{\mathrm{sim}} \ \le\ \frac{8\ln(3N)}{\rho^2} \cdot \frac{N}{F_b}.$$
   (For $N \ge 3$, $\frac{2}{3}\ln N - \ln 2 > 0$; for $N = 2$, $d_{\mathrm{KL}}(2/3 \| 1/2) = \ln 2 - h_e(1/3) \approx 0.0566$ gives $m_b^{\mathrm{sim}} \ge \frac{0.0566}{\rho^2}\frac{N}{F_b}$.)

2. **[proved] (Exponentially Sharper Noise Scaling and Constant in the Interactive Lower Bound)**
   For every $1 \le k < n$ ($N \ge 2$), $\eta \in (0, 1/2)$ ($\rho = 1 - 2\eta$), and $b \ge 1$, any fully adaptive interactive $b$-bit blackboard protocol with worst-case success at least $2/3$ requires
   $$m_b \ \ge\ \frac{d_{\mathrm{KL}}(1/N \| 2/3)}{-\ln(2\eta) - (1 - 2\eta)} \cdot \frac{N}{F_b},$$
   where $d_{\mathrm{KL}}(1/N \| 2/3) = \frac{1}{N}\ln\frac{3}{2N} + (1 - \frac{1}{N})\ln\frac{3(1-1/N)}{1} = \ln 3 - O\big(\frac{\ln N}{N}\big)$.

3. **[proved] (Exact Closed Form of $G(B, k)$)**
   For all $B > 0$ and $k > 0$,
   $$G(B, k) := \min_{0 < z \le 1} \left\{\frac{2 B z}{1 + z} - k\ln z\right\} = \begin{cases} B, & k \ge B/2, \\ B - \sqrt{B(B - 2k)} + k\ln\!\left(\dfrac{B - k + \sqrt{B(B - 2k)}}{k}\right), & 0 < k < B/2. \end{cases}$$

## Details

### Proof of Claim 1

The upper bound follows immediately from the Hellinger affinity calculation in Claim 1 of `2026-12-12-codex-new-r1-h.md` (audited above). For the lower bound, let $M_1, \dots, M_m$ be the messages of a simultaneous protocol (given public coins $R$, each $M_j = M_j(X_j, Y_j; R)$ is a fixed map of range $\le 2^b$ independent of $S$). Under secret $S$, the messages are conditionally independent given $R$, with likelihood ratio $1 + \rho u_{S, j}(M_j)$ relative to $Q$, where $\mathbb{E}_{Q_j}[u_{S, j}] = 0$ and $|u_{S, j}| \le 1$. Since $(1 + t)\ln(1 + t) - t \le t^2$ for all $t \in [-1, 1]$ (check: $\phi(t) := t^2 + t - (1+t)\ln(1+t)$ has $\phi(0) = 0$, $\phi'(t) = 2t - \ln(1+t)$, $\phi''(t) = 2 - \frac{1}{1+t}$, so $\phi'(t) \ge 0$ on $[0, 1]$ and on $[-1, 0]$ $\phi(-1) = 1 > 0$, while $\phi'(t) = 0$ only at $t = 0$ and one root $t_* \approx -0.715$ where $\phi(t_*) > 0$, or directly $\ln(1+t) \le t \implies (1+t)\ln(1+t) - t \le (1+t)t - t = t^2$ in ONE line!), we obtain
$$D(P_S \| Q) = \sum_{j=1}^m \mathbb{E}_R\,\mathbb{E}_{Q_j}\Big[(1 + \rho u_{S, j})\ln(1 + \rho u_{S, j}) - \rho u_{S, j}\Big] \le \rho^2 \sum_{j=1}^m \mathbb{E}_R\,\mathbb{E}_{Q_j}[u_{S, j}^2].$$
Averaging over uniform $S \in \binom{[n]}{k}$ gives
$$I(S; M^m, R) = \frac{1}{N}\sum_S D(P_S \| \bar{P}) \le \frac{1}{N}\sum_S D(P_S \| Q) \le \rho^2 \frac{m F_b}{N}.$$
By Fano's inequality (for any estimator $\hat{S}(M^m, R)$ with error $\le 1/3$),
$$I(S; M^m, R) \ge \ln N - h_e(1/3) - \frac{1}{3}\ln(N - 1) \ge \frac{2}{3}\ln N - \ln 2,$$
and by data processing on the success indicator $\mathbf{1}[\hat{S} = S]$ we also have $\frac{1}{N}\sum_S D(P_S \| Q) \ge d_{\mathrm{KL}}(2/3 \| 1/N)$ (which stays strictly positive at $N = 2$). Rearranging gives Claim 1.

### Proof of Claim 2

For all $t \in (-1, \infty)$,
$$-\ln(1 + t) + t = \int_0^1 \left(t - \frac{t}{1 + s t}\right) ds = t^2 \int_0^1 \frac{s}{1 + s t}\,ds.$$
Because $t \mapsto \frac{s}{1 + s t}$ is strictly decreasing on $(-1, \infty)$ for every $s \in (0, 1]$, the quotient $g(t) := (-\ln(1 + t) + t)/t^2$ is strictly decreasing on $(-1, \infty)$. Therefore, for every $t = \rho u \in [-\rho, \rho]$ (with $1 - \rho = 2\eta > 0$),
$$-\ln(1 + \rho u) + \rho u \le g(-\rho)\, \rho^2 u^2 = \big(-\ln(2\eta) - (1 - 2\eta)\big)\, u^2.$$
In the reverse-KL proof of Claim 1 of `2026-12-12-codex-new-r1-h.md`, taking expectation over $Q$ (where $\mathbb{E}_Q[u_{S, j}] = 0$) and averaging over $S$ gives
$$\frac{1}{N}\sum_S D(Q \| P_S) \le \big(-\ln(2\eta) - (1 - 2\eta)\big)\,\frac{m_b F_b}{N}.$$
On the other hand, let $p_S := \Pr_{P_S}(\hat{S} = S) \ge 2/3$ and $q_S := \Pr_Q(\hat{S} = S)$ ($\frac{1}{N}\sum_S q_S = 1/N$). By data processing of KL divergence under $\mathbf{1}[\hat{S} = S]$ and joint convexity of binary KL divergence $d_{\mathrm{KL}}(q \| p)$ on $[0, 1]^2$:
$$\frac{1}{N}\sum_S D(Q \| P_S) \ge \frac{1}{N}\sum_S d_{\mathrm{KL}}(q_S \| p_S) \ge d_{\mathrm{KL}}\!\left(\frac{1}{N} \,\Big\|\, \frac{1}{N}\sum_S p_S\right) \ge d_{\mathrm{KL}}\!\left(\frac{1}{N} \,\Big\|\, \frac{2}{3}\right),$$
using that $p \mapsto d_{\mathrm{KL}}(1/N \| p)$ is strictly increasing on $[1/N, 1]$ and $\frac{1}{N}\sum_S p_S \ge 2/3 > 1/N$ (for all $N \ge 2$). Dividing by $-\ln(2\eta) - (1 - 2\eta)$ yields Claim 2.

### Proof of Claim 3

Let $\psi(z) := \frac{2Bz}{1+z} - k\ln z$ on $(0, 1]$. Then $\psi'(z) = \frac{2B}{(1+z)^2} - \frac{k}{z} = \frac{2Bz - k(1+z)^2}{z(1+z)^2}$. Since $\max_{z \in (0, 1]} \frac{z}{(1+z)^2} = \frac{1}{4}$ (at $z = 1$), if $k \ge B/2$ then $\psi'(z) \le 0$ on $(0, 1]$, so the minimum is $\psi(1) = B$. If $0 < k < B/2$, $\psi'(z) = 0$ has a unique root in $(0, 1)$, namely
$$z_* = \frac{B - k - \sqrt{B(B - 2k)}}{k}, \qquad \frac{1}{z_*} = \frac{B - k + \sqrt{B(B - 2k)}}{k}.$$
Rationalizing the denominator in $\frac{2Bz_*}{1+z_*}$ with $1 + z_* = \frac{B - \sqrt{B(B-2k)}}{k}$ gives
$$\frac{2 B z_*}{1 + z_*} = \frac{2B(B - k - \sqrt{B(B-2k)})(B + \sqrt{B(B-2k)})}{B^2 - B(B - 2k)} = B - \sqrt{B(B - 2k)},$$
yielding the claimed formula.

## Verification

- Ran `python3 attempts/learning-sparse-parities-with-noise/code/verify_lspn_audit.py` (exit code 0, `< 3 s`):
  1. Verified the integral representation and decreasing-quotient reverse-KL bound on $[-\rho, \rho]$ for $\rho \in \{0.1, 0.5, 0.9, 0.99\}$, the forward-KL inequality $(1+t)\ln(1+t) - t \le t^2$ on $[-1, 1]$, and $d_{\mathrm{KL}}(1/N \| 2/3) \to \ln 3$.
  2. Verified the closed-form formula for $G(B, k)$ against numerical minimization across $24$ $(B, k)$ pairs and verified the integral identity $G(2A, k) = \int_0^{\min(k, A)} 2\operatorname{arcosh}\sqrt{A/x}\,dx$ to $10^{-8}$.
  3. Verified the Krawtchouk 3-term recurrence and ratio lower bound $v_j/v_{j-1} \ge \exp(\operatorname{arcosh}\sqrt{A/j})$ on $(d = 12, t \in \{2, 3\})$ and $(d = 200, t = 60)$.
  4. Verified $F_b \le \exp(G(B, k))$ on $n = 6, k = 2, b \in \{1, 2, 3\}$ and the Claim 3 Gibbs-tilt inequality $\ln Z \le z\sum_i \mathbb{E}_V[X_i X'_i]$.
- **Novelty check:** Checked `2026-12-12-codex-new-r1-h.md` and Steinhardt–Valiant–Wager (COLT 2016). Closing the $\ln(3N)$ simultaneous gap with matching universal $\rho^{-2}$ constants, improving the interactive small-noise dependence from $\eta^2$ to $1/\ln(1/(2\eta))$ via the decreasing-quotient reverse-KL bound, and giving the exact closed form of $G(B, k)$ directly sharpen `2026-12-12-codex-new-r1-h.md`.

## Dead ends

- **Closing the $\ln(3N)$ gap in the adaptive interactive blackboard model:** Forward KL $D(P_S \| Q)$ fails in the adaptive interactive model because under $P_S$ the other parties' transcripts depend on $S$, making party $j$'s induced decision tree $M_j^{(S)}$ depend on $S$ and preventing $\sum_S \mathbb{E}_Q[u_{S,j}(M_j^{(S)})^2] \le F_b$. Conversely, reverse KL $D(Q \| P_S)$ avoids $S$-dependent trees but is bounded below by $d_{\mathrm{KL}}(1/N \| 2/3) \le \ln 3$ rather than $\Omega(\ln N)$. Closing this $\ln N$ factor for adaptive interactive protocols — as well as bounding the unrestricted time exponent $c(\eta)$ — remains open.

## References

- `attempts/learning-sparse-parities-with-noise/2026-12-12-codex-new-r1-h.md` (audited in full).
- J. Steinhardt, G. Valiant, and S. Wager, "Memory, communication, and statistical queries," *Proc. COLT*, PMLR vol. 49, 2016.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge Univ. Press, 2014, Ch. 9.
- A. Blum, A. Kalai, and H. Wasserman, "Noise-tolerant learning, the parity problem, and the statistical query model," *J. ACM*, 2003.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

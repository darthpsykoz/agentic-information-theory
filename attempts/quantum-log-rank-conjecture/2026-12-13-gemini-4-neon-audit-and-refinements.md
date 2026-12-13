---
problem: quantum-log-rank-conjecture
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audit `2026-12-12-codex-new-r1-a.md` (verifying all three claims in full: the quantum list-sampling POVM and $3\eta + \sqrt{2e}$ total-variation bound, the derivative projection-error doubling recurrence $\mathbb{E}_t[e'] \le 1 - (1-e)^2 \le 2e$, Hoeffding majority amplification, and the $2^{1-d}$ inner-product obstruction) and prove two strict quantitative improvements:

1. **Parseval last-step collapse and $4\times$ sharper $L^2$ tolerance (Claim 1):** At depth $d - 1$, the iterated derivative $s_{d-1}$ is a signed Walsh character $\pm \chi_a$. By Parseval's identity on $W_{d-1}$, at most $2 D_{d-1}$ characters satisfy $\|P_{W_{d-1}} \chi_a\|_2^2 \ge 1/2$. Replacing the $d$-th quantum list-sampling round by a single classical list index eliminates the last quantum round, reduces the exponential factor from $2^d$ to $2^{d-1}$ (yielding a purely classical $0$-quantum protocol at $d = 1$ and a $1$-quantum-round protocol at $d = 2$), and relaxes the required row-wise squared $L^2$ tolerance $4\times$ from $2^{-d}/256$ to $2^{-d}/64$.
2. **Quadratic margin speedup for $\gamma$-approximate sign rank via an explicit Chebyshev-integral polynomial (Claim 2):** Generalizing Claim 2 of `2026-12-12-codex-new-r1-a.md` from $1/3$-approximate rank ($\gamma = 1/2$) to arbitrary $\gamma$-margin approximate sign rank $a_\gamma$ ($\exists A$ of rank $a_\gamma$ with $S_{xy} A_{xy} \in [\gamma, 1]$ for all $x, y$), we construct an explicit elementary odd polynomial $P_{2m+1}$ of degree $O(\gamma^{-1}(d + \log(1/\gamma)))$ via integration of Chebyshev polynomials, proving
   $$Q^*(f) = O\!\left(\frac{d + \log(1/\gamma)}{\gamma}\, 2^{d-1} \log(a_\gamma + 2)\right),$$
   improving quadratically in $1/\gamma$ over Hoeffding majority amplification ($O(\gamma^{-2} d 2^d \log(a_\gamma + 2))$) and reducing the fixed-margin $\gamma = 1/2$ amplification degree by $>3.5\times$ (e.g., degree $33$ vs. $121$ at $d = 10$).

All constructions, POVMs, error budgets, and bounds are independently verified by `code/verify_quantum_log_rank_audit.py`.

## Independent Audit of `2026-12-12-codex-new-r1-a.md`

We checked every step of Claims 1–3 in `2026-12-12-codex-new-r1-a.md`:

1. **Claim 1 — Quantum list-sampling step (`[verified]`):**
   - For $W$ of dimension $D$ containing constants with $L^2(G)$-orthonormal basis $u(z)$ ($\mathbb{E}[u u^T] = I_D$, $\mathbb{E}[\|u\|^2] = D$), discarding $\|u(z_i)\|^2 > D/\eta$ removes expected fraction $\le \eta$ by Markov, and $B = m^{-1}\sum_{i\text{ kept}} u(z_i)u(z_i)^T$ has $\mathbb{E}[B] \preceq I_D$ and $\mathbb{E}[\|B - \mathbb{E}B\|_F^2] \le m^{-1}\mathbb{E}[\|u\|^4\mathbf{1}_{\mathrm{kept}}] \le D^2/(m\eta) \le \eta^3$ for $m = \lceil D^2/\eta^4\rceil$, giving $\Pr(B \npreceq (1+\eta)I_D) \le \Pr(\|B - \mathbb{E}B\|_F^2 > \eta^2) \le \eta$.
   - On a passing list, $(Kv)_i = u(z_i)^T v / \sqrt{m(1+\eta)}$ satisfies $K^\dagger K = B/(1+\eta) \preceq I_D$, so $\{K, (I_D - B/(1+\eta))^{1/2}\}$ is a valid measurement. Measuring after Hadamard on the branch bit of $\frac{1}{\sqrt{2}}|0\rangle|\mathbf{1}\rangle + \frac{1}{\sqrt{2}}|1\rangle|\hat{p}\rangle + \sqrt{e/2}|\mathrm{abort}\rangle$ gives kept-index outcome $(i, b)$ with exact probability $(1 + b p(z_i))^2/(4 m (1+\eta))$.
   - Comparing against the thinned ideal distribution $q_{\mathrm{thin}}(i, b) = (1 + b s(z_i))^2 / (4m(1+\eta))$ gives $\mathrm{TV}(P_{\mathrm{ideal}}, P_{\mathrm{thin}}) = \Pr_{P_{\mathrm{thin}}}(\mathrm{abort}) \le 3\eta$. For the amplitude vectors $\alpha_{i,b} = \frac{1 + b p(z_i)}{2\sqrt{m(1+\eta)}}$ and $\beta_{i,b} = \frac{1 + b s(z_i)}{2\sqrt{m(1+\eta)}}$ (both of norm $\le 1$), including the abort complement mass gives $\mathrm{TV}(P_{\mathrm{thin}}, P_{\mathrm{actual}} \mid \text{list}) \le \sum |\alpha_{i,b}^2 - \beta_{i,b}^2| \le 2\|\alpha - \beta\|_2 \le \sqrt{\frac{2}{m}\sum_i (p(z_i) - s(z_i))^2}$, so averaging and applying Jensen gives $\mathrm{TV} \le 3\eta + \sqrt{2e}$ with zero wrong signs when $e = 0$.
2. **Claim 1 — Derivative recursion (`[verified]`):**
   - For $s_{k+1}(z) = s_k(z)s_k(z+t)$ and $W_{k+1} = \mathrm{span}\{v(z)w(z+t) : v, w \in W_k\}$, $\dim W_{k+1} \le D_k^2$, and since $(z, z+t)$ is i.i.d. uniform on $G^2$ for independent uniform $t$, $\mathbb{E}_t[e_{k+1}(t)] \le \mathbb{E}_{z,t}[(s_k(z)s_k(z+t) - p_k(z)p_k(z+t))^2] = 1 - (1 - e_k)^2 \le 2 e_k$.
   - Over $\mathbb{F}_2$, each derivative drops positive degree by at least $1$, and summing $3\eta + \sqrt{2 \cdot 2^k \cdot 2^{-d}/256}$ over $k = 0, \dots, d-1$ with $\eta = 1/(100d)$ gives $\le 0.03 + \frac{\sqrt{2}}{16(\sqrt{2}-1)} \approx 0.2434 < 1/3$ at total cost $O(2^d \log(R + 2))$.
3. **Claims 2 and 3 (`[verified]`):**
   - Hoeffding majority on $B = \frac{3}{4} A$ ($S_{xy} B_{xy} \in [1/2, 1]$) with odd $L \ge 8(d+5)$ gives squared error $\le 4 e^{-2(d+5)} < 2^{-d}/256$ and rank $\le (a+1)^L$, yielding $O(d 2^d \log(a+2))$.
   - The inner-product witness $f(x, (z, w)) = (x \cdot z)\prod_{j=1}^{d-1} w_j$ has $\deg_{\mathbb{F}_2}(f(x, \cdot)) \le d$, squared $L^2$ distance exactly $2^{1-d}$ from $g = \mathbf{1}_{w \ne \mathbf{1}}$ ($R = 1$), and $Q^*(f) \ge Q^*(\mathrm{IP}_m) = \Omega(m)$ by Cleve–van Dam–Nielsen–Tapp (1999).

No errors or gaps were found in `2026-12-12-codex-new-r1-a.md`.

## Approach

1. **Exploiting the degree-$1$ structure at depth $d - 1$:** After $d - 1$ discrete derivatives of a degree-$\le d$ Boolean polynomial $f(x, \cdot)$, the residual sign function $s_{d-1}$ has $\mathbb{F}_2$-degree at most $1$, so $s_{d-1} = \pm \chi_a$ is a single Walsh character. Because Walsh characters form an orthonormal basis of $L^2(\mathbb{F}_2^n)$, Parseval's identity bounds the number of characters that are close to any $D_{d-1}$-dimensional subspace $W_{d-1}$ by $O(D_{d-1})$, letting Alice send a classical index instead of executing a $d$-th quantum list-sampling round.
2. **Chebyshev-integral sign approximation for general margin $\gamma$:** For $S_{xy} A_{xy} \in [\gamma, 1]$, Hoeffding majority wastes a quadratic factor $\gamma^{-2}$ in degree because the binomial central limit theorem requires $\Theta(\gamma^{-2})$ samples. Integrating the scaled Chebyshev polynomial $T_m\big(\frac{1+\gamma^2-2v^2}{1-\gamma^2}\big)$ (which oscillates in $[-1,1]$ on $[\gamma, 1]$ while growing as $\ge \frac{1}{2}e^{m\gamma}$ on $[0, \gamma/2]$) produces an explicit odd sign-approximating polynomial of degree $O(\gamma^{-1}\log(1/(\gamma\varepsilon)))$ with zero black-box machinery.

## Claims

1. **[proved] (Parseval Last-Step Collapse and $4\times$ Sharper $L^2$ Tolerance)**
   Suppose $d \ge 1$ and $\deg_{\mathbb{F}_2} f(x, \cdot) \le d$ for every $x$. If a real subspace $V \subseteq \mathbb{R}^{\mathbb{F}_2^n}$ of dimension $R$ satisfies
   $$\max_x \operatorname{dist}_2(S_x, V)^2 \le \frac{2^{-d}}{64},$$
   then $Q^*(f) = O(2^{d-1}\log(R + 2))$ using only $d - 1$ quantum list-sampling rounds followed by a single classical index of at most $2^{d-1}\log_2(R+1) + 2$ bits. In particular:
   - At $d = 1$, $Q^*(f) \le D_{\mathrm{1\text{-}way}}(f) \le \lceil\log_2(4(R+1))\rceil$ (purely classical when $e_0 < 1/2$, deterministic when $e_0 = 0$).
   - At $d = 2$, $f$ admits a $1$-quantum-round protocol of cost $O(\log(R + 2))$.
   - Together with Claim 3 of `2026-12-12-codex-new-r1-a.md`, the $R = 1$ squared-error threshold $\tau^*(d)$ is bracketed within $2^{-d}/64 \le \tau^*(d) \le 2^{1-d}$.

2. **[proved] (Quadratic Margin Speedup for $\gamma$-Approximate Sign Rank)**
   Suppose $d \ge 1$, $\deg_{\mathbb{F}_2} f(x, \cdot) \le d$ for every $x$, and there exists a real matrix $A$ of rank $a_\gamma$ such that $S_{xy} A_{xy} \in [\gamma, 1]$ for all $x, y$, where $\gamma \in (0, 1]$. Then
   $$Q^*(f) = O\!\left(\frac{d + \log(1/\gamma)}{\gamma}\, 2^{d-1} \log(a_\gamma + 2)\right).$$

## Details

### Proof of Claim 1

Start with $W_0 = V + \langle 1 \rangle$ ($D_0 \le R + 1$) and $e_0 \le 2^{-d}/64$. Run the quantum list-sampling protocol of `2026-12-12-codex-new-r1-a.md` for only $d - 1$ steps ($k = 0, \dots, d - 2$) with $\eta = 1/(300 d)$ (for $d = 1$, zero quantum steps are run). After step $d - 2$, Alice and Bob share the shifts $t_0, \dots, t_{d-2}$, the returned signs $b_0, \dots, b_{d-2} \in \{\pm 1\}$, and the publicly known subspace $W_{d-1}$ of dimension $D_{d-1} \le D_0^{2^{d-1}}$.

Because each discrete derivative drops $\mathbb{F}_2$-degree by at least $1$, the remaining function $s_{d-1}(z)$ has $\deg_{\mathbb{F}_2} \le 1$, so $s_{d-1} = \sigma \chi_a$ for a unique sign $\sigma \in \{\pm 1\}$ and Walsh character $\chi_a(z) = (-1)^{\langle a, z \rangle}$ ($a \in \mathbb{F}_2^n$), both known to Alice. Because $\{\chi_a : a \in \mathbb{F}_2^n\}$ is an orthonormal basis of $L^2(\mathbb{F}_2^n)$, Parseval's identity gives
$$\sum_{a \in \mathbb{F}_2^n} \|P_{W_{d-1}} \chi_a\|_2^2 = \operatorname{Tr}(P_{W_{d-1}}) = D_{d-1}.$$
Consequently, the publicly known set
$$\mathcal{L}_{d-1} := \Big\{ a \in \mathbb{F}_2^n : \|P_{W_{d-1}} \chi_a\|_2^2 \ge \frac{1}{2} \Big\}$$
has cardinality $|\mathcal{L}_{d-1}| \le 2 D_{d-1}$ (and when $e_0 = 0$, $s_{d-1} \in W_{d-1}$ lies in the even smaller set of at most $D_{d-1}$ characters with $\|P_{W_{d-1}} \chi_a\|_2^2 = 1$). Note that $a \in \mathcal{L}_{d-1} \iff e_{d-1} = 1 - \|P_{W_{d-1}} \chi_a\|_2^2 \le 1/2$.

In the final round, if $e_{d-1} \le 1/2$, Alice sends the index of $a$ in $\mathcal{L}_{d-1}$ together with the sign $\sigma$ in $\lceil \log_2(4 D_{d-1}) \rceil \le 2^{d-1}\log_2(R + 1) + 2$ classical bits; otherwise Alice sends an abort flag. Bob evaluates $\sigma \chi_a(y)$ locally and outputs $\sigma \chi_a(y) \prod_{k=0}^{d-2} b_k$, which equals $S_x(y)$ identically whenever all prior steps followed the ideal path and $e_{d-1} \le 1/2$.

**Error analysis.** Under an ideal history $(t_0, \dots, t_{d-2})$, the doubling recurrence $\mathbb{E}[e_k] \le 2^k e_0$ gives $\mathbb{E}[e_{d-1}] \le 2^{d-1} e_0$, so Markov's inequality bounds the final-step abort probability by
$$\Pr(e_{d-1} > 1/2) \le 2\,\mathbb{E}[e_{d-1}] \le 2^d e_0 \le \frac{1}{64}.$$
By the hybrid telescoping bound, the total error across the $d - 1$ quantum rounds and the final classical round is at most
$$3(d - 1)\eta + \sum_{k=0}^{d-2} \sqrt{2 \cdot 2^k \cdot \frac{2^{-d}}{64}} + \frac{1}{64} < 0.01 + \frac{1}{8\sqrt{2}} \cdot \frac{1}{1 - 2^{-1/2}} + \frac{1}{64} = 0.01 + \frac{\sqrt{2} + 1}{8} + \frac{1}{64} \approx 0.32740 < \frac{1}{3}.$$
The total communication cost is $\sum_{k=0}^{d-2} O(2^k\log(R+2) + \log(2d)) + O(2^{d-1}\log(R+2)) = O(2^{d-1}\log(R+2))$. (For $d = 1$ and $e_0 = 0$, $D_0 \le R + 1$ and the protocol sends one deterministic classical message of $\lceil\log_2(2(R+1))\rceil$ bits.)

### Proof of Claim 2

If $\gamma = 1$, then $A = S$ already has exact rank $a_1$ and $e_0 = 0$, so Claim 1 gives $Q^*(f) = O(2^{d-1}\log(a_1 + 2))$. Now fix $\gamma \in (0, 1)$, let $\varepsilon := 2^{-d/2}/8$ (so $\varepsilon^2 = 2^{-d}/64$), and let $T_m$ be the degree-$m$ Chebyshev polynomial of the first kind ($T_m(\cos\theta) = \cos(m\theta)$ on $[-1, 1]$, $T_m(\cosh\theta) = \cosh(m\theta)$ on $[1, \infty)$). Define the even polynomial of degree $2m$:
$$q_m(v) := T_m\!\left(\frac{1 + \gamma^2 - 2v^2}{1 - \gamma^2}\right),$$
and the odd polynomial of degree $2m + 1$:
$$P_{2m+1}(u) := \frac{\int_0^u q_m(v)\,dv}{\int_0^1 q_m(v)\,dv}.$$
Check the behavior of $x(v) := \frac{1 + \gamma^2 - 2v^2}{1 - \gamma^2}$ on $[0, 1]$:
- For $v \in [\gamma, 1]$, $x(v) \in [-1, 1]$, so $|q_m(v)| \le 1$.
- For $v \in [0, \gamma]$, $x(v) \ge 1$, so $q_m(v) \ge 1$.
- For $v \in [0, \gamma/2]$, $x(v) \ge \frac{1 + \gamma^2/2}{1 - \gamma^2} \ge 1 + \frac{3}{2}\gamma^2$. Because $\cosh(\gamma) = 1 + \sum_{k \ge 1}\frac{\gamma^{2k}}{(2k)!} \le 1 + (\cosh(1) - 1)\gamma^2 < 1 + 0.55\gamma^2 < 1 + \frac{3}{2}\gamma^2$ for all $\gamma \in (0, 1)$, we have $\operatorname{arccosh}(x(v)) \ge \gamma$ and therefore $q_m(v) = \cosh(m\operatorname{arccosh}(x(v))) \ge \frac{1}{2} e^{m\gamma}$ for all $v \in [0, \gamma/2]$.

Setting $I_0 := \int_0^\gamma q_m(v)\,dv$, we obtain $I_0 \ge \int_0^{\gamma/2} \frac{1}{2} e^{m\gamma}\,dv = \frac{\gamma}{4} e^{m\gamma}$, while $|\int_\gamma^u q_m(v)\,dv| \le 1 - \gamma < 1$ for every $u \in [\gamma, 1]$. Choosing
$$m := \left\lceil \frac{1}{\gamma} \ln\frac{4(1 + 1/\varepsilon)}{\gamma} \right\rceil = O\!\left(\frac{d + \log(1/\gamma)}{\gamma}\right)$$
ensures $\frac{\gamma}{4} e^{m\gamma} \ge 1 + 1/\varepsilon$, so for every $u \in [\gamma, 1]$,
$$|P_{2m+1}(u) - 1| = \frac{\left|\int_u^1 q_m(v)\,dv\right|}{\left|I_0 + \int_\gamma^1 q_m(v)\,dv\right|} \le \frac{1}{\frac{\gamma}{4} e^{m\gamma} - 1} \le \varepsilon.$$
By oddness of $P_{2m+1}$, $|P_{2m+1}(u) + 1| \le \varepsilon$ for every $u \in [-1, -\gamma]$ as well.

Applying $P_{2m+1}$ entrywise to $A$ yields a real matrix $\tilde{A} = P_{2m+1}^\circ(A)$ satisfying $|\tilde{A}_{xy} - S_{xy}| \le \varepsilon$ for all $x, y$, hence $\max_x \operatorname{dist}_2(S_x, \operatorname{rowspan}(\tilde{A}))^2 \le \varepsilon^2 = 2^{-d}/64$. Because $P_{2m+1}$ is an odd polynomial of degree $2m + 1$ and $\operatorname{rank}(A^{\circ k}) \le a_\gamma^k$, we have
$$R := \operatorname{rank}(\tilde{A}) \le \sum_{j=0}^m a_\gamma^{2j+1} \le (a_\gamma + 1)^{2m + 1}.$$
Applying Claim 1 to $V = \operatorname{rowspan}(\tilde{A})$ yields
$$Q^*(f) = O\big(2^{d-1}\log(R + 2)\big) = O\big((2m + 1)\, 2^{d-1}\log(a_\gamma + 2)\big) = O\!\left(\frac{d + \log(1/\gamma)}{\gamma}\, 2^{d-1}\log(a_\gamma + 2)\right).$$

## Verification

- Ran `python3 attempts/quantum-log-rank-conjecture/code/verify_quantum_log_rank_audit.py` (exit code 0, `< 1 s`):
  1. Explicitly constructed the quantum list-sampling contraction $K$, verified $I - K^\dagger K \succeq 0$, exact measurement probabilities $(1 + b p(z_i))^2 / (4m(1+\eta))$, and exact derivative error recurrence $\mathbb{E}_t[e'] \le 1 - (1 - e)^2 \le 2e$ on $\mathbb{F}_2^4$.
  2. Verified Parseval's identity $\sum_a \|P_W \chi_a\|_2^2 = \dim(W)$, list bound $\le 2\dim(W)$, exact error budget $< 0.3275 < 1/3$ for all $1 \le d \le 24$ at $e_0 = 2^{-d}/64$, and exact single-step Walsh collapse for random degree-$2$ polynomials on $\mathbb{F}_2^4$.
  3. Verified the Chebyshev-integral polynomial $P_{2m+1}$ error bound across $\gamma \in \{0.5, 0.25, 0.1\}$ via high-order Gauss–Legendre quadrature, confirming degree $33$ vs. Hoeffding's $121$ at $(d = 10, \gamma = 1/2)$.
  4. Verified Claim 3's exact squared distance $2^{1-d}$ for $d \in \{1, 2, 3, 4\}$ and verified that the quadratic bent function $(-1)^{z_0 z_1 + z_2 z_3}$ on $\mathbb{F}_2^4$ has a $16$-dimensional orthogonal translate span while its single-shift derivative space $W_1$ has dimension $1$.
- **Novelty check:** Checked `2026-12-12-codex-new-r1-a.md`, Zhang (2014, XOR quantum log-rank), Song–Zhang (`2612.01226v1`), and Eremenko–Yuditskii / Sherstov sign-approximation literature. The Parseval last-step collapse (cutting depth to $d-1$, relaxing $e_0$ to $2^{-d}/64$) and the self-contained Chebyshev-integral margin speedup for one-sided low-degree rows appear new in this form.

## Dead ends

- **Breaking the $2^{d-1}$ exponential dependence on $d$:** Even with the Parseval last-step collapse, every intermediate step $k \in \{0, \dots, d-2\}$ multiplies the subspace $W_k$ by its own translate $W_k(\cdot + t_k)$, squaring the dimension $D_{k+1} \le D_k^2$ and producing $\log D_{d-1} \le 2^{d-1} \log D_0$. For a single quadratic bent function $S(z) = (-1)^{z_1 z_2 + \dots + z_{2m-1} z_{2m}}$, the full translate space $\mathrm{span}\{S(\cdot + t)\}$ already has dimension $2^{2m}$ (verified in `verify_quantum_log_rank_audit.py`), so fixing a common translate-invariant space fails even at $d = 2$. Reducing the dependence on $d$ from $2^{d-1}$ to $\mathrm{poly}(d)$ (which would resolve the Quantum Log-Rank Conjecture for $d = \mathrm{poly}(\log r)$) remains open.

## References

- `attempts/quantum-log-rank-conjecture/2026-12-12-codex-new-r1-a.md` (audited in full).
- S. Zhang, "Efficient quantum protocols for XOR functions," *Proc. ACM-SIAM SODA*, 2014.
- R. Cleve, W. van Dam, M. Nielsen, and A. Tapp, "Quantum entanglement and the communication complexity of the inner product function," *LNCS 1509*, pp. 61–74, 1999.
- A. Chattopadhyay, N. S. Mande, and S. Sherif, "The log-approximate-rank conjecture is false," *Proc. ACM STOC*, 2019.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.

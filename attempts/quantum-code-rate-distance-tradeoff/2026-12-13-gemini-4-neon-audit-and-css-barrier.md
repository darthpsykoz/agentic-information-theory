---
problem: quantum-code-rate-distance-tradeoff
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We independently audited `2026-12-12-codex-new-r1-f.md` (verifying all three claims, the local Pauli-Fourier cancellation table, the double-pivot bound, the $\mathrm{Sp}(2m, \mathbb{F}_2)$ second-moment hit counts for both $[x,y]=0$ and $[x,y]=1$, and the exact rational inequalities) and proved three new results strengthening and extending its coset-leader generating-function framework:

1. **Full Pivot-Fourier Strengthening & Self-Orthogonal Perfect-Square Duality:** Retaining all $2^{n-k}$ characters of $S$ in the pivot-space Fourier expansion strictly strengthens `2026-12-12-codex-new-r1-f.md`'s pivot bound by the exact stabilizer weight enumerator factor $W_S(t)$:
   $$L(z) \ge 2^{k-n}(1 + z)^{n-k}(1 + 3z)^k\,W_S(t), \qquad t = \frac{1-z}{1+3z},$$
   achieving exact equality on $S = \langle Z_1, \dots, Z_{n-k}\rangle$ (where dropping nontrivial characters loses $((1+z)/2)^{n-k}$). We also establish the exact isotropic MacWilliams perfect-square bound $W_S(b) \le 2^{k-n}\big(\frac{(1+3\sqrt{z})^2}{1+3z}\big)^n W_S(s_1)$ with $s_1 = \big(\frac{1-\sqrt{z}}{1+3\sqrt{z}}\big)^2 < t$, a finite-$n$ random-isotropic-subspace lower bound on $L(z)$ from any quantum rate-distance upper bound (in particular, Quantum Singleton gives $L(z) \ge 1 + 2^{k-n+2d-2}z^d$ and Rains's shadow bound gives $L(z) \ge 1 + 2^{k-2}z^{n/3+2}$), and an exact rational proof tightening `2026-12-12-codex-new-r1-f.md`'s general-stabilizer barrier from $\delta \le 1/8 = 0.125$ to **$\delta \le 16/125 = 0.128$** (approaching the exact $0.12855$ crossing of its two bounds).
2. **Exact CSS-GV Concatenation Barrier ($\delta \le 1/13$, down to $R_{\mathrm{CSS-GV}}(\delta) = 1 - 2H_2(\delta)$):** For any binary CSS stabilizer code $S = S_X \oplus S_Z$ ($\dim S_X = r_X$, $\dim S_Z = r_Z$, $r_X + r_Z = n - k$), the product of its $X$- and $Z$-coset-leader generating functions $L_X(z) = \sum_{C_X \in S_Z^\perp/S_X} z^{w_H(C_X)}$ and $L_Z(z) = \sum_{C_Z \in S_X^\perp/S_Z} z^{w_H(C_Z)}$ satisfies both an exact cross-paired binary Cauchy–Schwarz bound (with higher cutoff $z_{\mathrm{cut}} = 3 - 2\sqrt{2} \approx 0.17157 > 1/9$) and a full binary pivot-Fourier bound:
   $$L_X(z) L_Z(z) \ge 2^{k-n}(1+z)^{2n}\frac{W_{S_X}(t_{\mathrm{bin}}) W_{S_Z}(t_{\mathrm{bin}})}{W_{S_X}(b_{\mathrm{bin}}) W_{S_Z}(b_{\mathrm{bin}})}, \qquad L_X(z) L_Z(z) \ge 2^{k-n}(1+z)^{n+k}\,W_{S_X}(t_{\mathrm{bin}}) W_{S_Z}(t_{\mathrm{bin}}),$$
   where $t_{\mathrm{bin}} = \frac{1-z}{1+z}$ and $b_{\mathrm{bin}} = \frac{2\sqrt{z}}{1+z}$. By exact rational arithmetic, for every $0 < \delta \le 1/13$ (numerical limit $0.07856$) and all $z \in (0, 1]$,
   $$k - \log_2\big(L_X(z) L_Z(z)\big) + 2n\delta\log_2 z \le n R_{\mathrm{CSS-GV}}(\delta) = n\big(1 - 2H_2(\delta)\big).$$
3. **Random Outer CSS Code Converse with Exact Negative Correlation ($q < p^2$):** Applying Claim 2 to any direct sum of $X/Z$-symmetric (e.g., self-dual $S_X = S_Z$) inner CSS blocks of total length $N$, encoding $m$ qubits, with maximum block length $o(N)$, followed by **any** uniformly random outer CSS code $(T_X, T_Z)$ with arbitrary split $m_X + m_Z = m - K$ encoding $K$ qubits at rate $K/N \ge R_{\mathrm{CSS-GV}}(\delta) + \epsilon$ ($0 < \delta \le 1/13$): transitivity of $\mathrm{GL}(m, \mathbb{F}_2)$ gives strict pairwise negative correlation $q < p^2$ on the smaller-codimension side, proving CSS distance $\ge \lfloor \delta N \rfloor$ occurs with probability $2^{-\Omega(N)}$. Thus arbitrary sublinear symmetric inner CSS degeneracy cannot beat the CSS-GV bound (far below QGV) under uniform random outer CSS concatenation.

All identities, exact rational certifications, and finite-code checks are verified by `attempts/quantum-code-rate-distance-tradeoff/code/verify_qcode_audit_and_css.py`.

## Approach

We keep the notation of `2026-12-12-codex-new-r1-f.md`: $S \subseteq \mathbb{F}_2^{2n}$ isotropic of dimension $n-k$, $D = S^\perp$, $w(C) = \min_{x \in C}|x|$ (Pauli weight), $L(z) = \sum_{C \in D/S} z^{w(C)}$, $W_U(z) = \sum_{u \in U} z^{|u|}$, $t = \frac{1-z}{1+3z}$, $b = \frac{2\sqrt{z}+2z}{1+3z}$, and $F(z) = (k - \log_2 L(z))/n$.

For Claim 2(a), in `2026-12-12-codex-new-r1-f.md`'s pivot subspace $V \subseteq \mathbb{F}_2^{2n}$ (formed by setting $n-k$ independent pivot bits of $S$ to zero), every character $u \in S$ has a strictly nonnegative one-site Fourier weight $\phi_j(u_j)$ on $V$, with $\phi_j(u_j) / \phi_j(0) \in \{1, \frac{1-z}{1+z}, \frac{1-z}{1+3z}\} \ge t^{|u_j|}$; summing over all $u \in S$ preserves the exact factor $W_S(t)$. For Claim 2(b), noting $S \subseteq D$ implies $W_S(b) \le W_D(b) = 2^{k-n}(1+3b)^n W_S((1-b)/(1+3b))$, where $1+3b = (1+3\sqrt{z})^2/(1+3z)$ and $(1-b)/(1+3b) = ((1-\sqrt{z})/(1+3\sqrt{z}))^2$ are exact perfect squares. For Claim 2(c), if $N(\le d) = |\{C \in D/S \setminus \{0\} : w(C) \le d\}|$ were smaller than $2^{k - k' - 1}$, the first moment over a uniformly random $(k-k')$-dimensional isotropic subspace $T \subseteq D/S$ would produce an $[[n, k', d+1]]$ stabilizer code, contradicting Quantum Singleton ($k' = n - 2d + 1$) or Rains's shadow bound ($k' = 1$, $d = \lfloor n/3 \rfloor + 2$).

For Claims 3 and 4 (CSS codes), applying binary Cauchy–Schwarz separately to $S_Z^\perp / S_X$ and $S_X^\perp / S_Z$ yields two asymmetric ratios $W_{S_Z}(t_{\mathrm{bin}})/W_{S_X}(b_{\mathrm{bin}})$ and $W_{S_X}(t_{\mathrm{bin}})/W_{S_Z}(b_{\mathrm{bin}})$ whose product pairs up $S_X$ with $S_X$ and $S_Z$ with $S_Z$, collapsing cleanly on $z \le 3 - 2\sqrt{2}$ where $t_{\mathrm{bin}} \ge b_{\mathrm{bin}}$. On the outer CSS ensemble $(T_X, T_Z)$, choosing whichever side has $m_Z \le (m-K)/2$ gives hit probability $p \ge 2^{-(m-K)/2}(1 - 2^{-K})$ and exact negative correlation $q < p^2$ on $\mathrm{GL}(m, \mathbb{F}_2)$.

## Claims

1. **[proved]** (**Independent audit of `2026-12-12-codex-new-r1-f.md`**) Claims 1, 2, and 3 of `2026-12-12-codex-new-r1-f.md` are mathematically sound (with Claim 1 conditional on Rains's published shadow LP theorem, `math/0104145` Thm. 5.6). In particular, the exact $\mathrm{Sp}(2m, \mathbb{F}_2)$ conditional second-hit probabilities are $2^{K-m}$ for $[x,y]=1$ and $(2^{m+K-1} - 2^{m-K} - 1)/(2^{2m-1} - 2) < 2^{m+K-1}/(2^{2m-1} - 2)$ for $[x,y]=0$, both bounded by $p(1 + O(2^{-2K}))$.
2. **[proved]** (**Full Pivot-Fourier bound, isotropic perfect-square duality, random-subcode $L(z)$ bounds, and sharpened threshold $\delta \le 16/125$**) For every binary $[[n, k]]$ stabilizer code $S \subseteq \mathbb{F}_2^{2n}$ and every $z \in (0, 1]$:
   - **(a) Full Pivot-Fourier bound:** $L(z) \ge 2^{k-n}(1 + z)^{n-k}(1 + 3z)^k\,W_S(t)$.
   - **(b) Isotropic MacWilliams perfect-square bound:** $W_S(b) \le 2^{k-n}\!\left(\frac{(1+3\sqrt{z})^2}{1+3z}\right)^n W_S(s_1)$, where $s_1 = \left(\frac{1-\sqrt{z}}{1+3\sqrt{z}}\right)^2 < t$.
   - **(c) Finite-$n$ Quantum Singleton & Rains lower bounds on $L(z)$:** For every integer $d \ge 1$ with $n - 2d + 1 \le k$, $L(z) \ge 1 + 2^{k - n + 2d - 2} z^d$; and for every $k \ge 1$, $L(z) \ge 1 + 2^{k-2} z^{\lfloor n/3 \rfloor + 2}$.
   - **(d) Sharpened general-stabilizer QGV barrier:** For all $0 < \delta \le 16/125 = 0.128$ (strictly extending `2026-12-12-codex-new-r1-f.md`'s $1/8 = 0.125$) and all $z \in (0, 1]$, $k - \log_2 L(z) + n\delta\log_2 z \le n R_{\mathrm{QGV}}(\delta)$; consequently, Claim 3 of `2026-12-12-codex-new-r1-f.md` holds for all $0 < \delta \le 16/125$.
3. **[proved]** (**CSS coset-leader cross-pairing & full pivot-Fourier bounds**) For every binary $[[n, k]]$ CSS code $S = S_X \oplus S_Z$ ($\dim S_X = r_X$, $\dim S_Z = r_Z$, $r_X + r_Z = n - k$) and every $z \in (0, 1]$:
   $$L_X(z) L_Z(z) \ge 2^{k-n}(1 + z)^{2n}\frac{W_{S_X}(t_{\mathrm{bin}}) W_{S_Z}(t_{\mathrm{bin}})}{W_{S_X}(b_{\mathrm{bin}}) W_{S_Z}(b_{\mathrm{bin}})}, \qquad L_X(z) L_Z(z) \ge 2^{k-n}(1 + z)^{n+k}\,W_{S_X}(t_{\mathrm{bin}}) W_{S_Z}(t_{\mathrm{bin}}),$$
   with $t_{\mathrm{bin}} = \frac{1-z}{1+z}$ and $b_{\mathrm{bin}} = \frac{2\sqrt{z}}{1+z}$ satisfying $t_{\mathrm{bin}} \ge b_{\mathrm{bin}} \iff z \le 3 - 2\sqrt{2}$. Moreover, for every $0 < \delta \le 1/13$ and every $z \in (0, 1]$,
   $$k - \log_2\big(L_X(z) L_Z(z)\big) + 2n\delta\log_2 z \le n R_{\mathrm{CSS-GV}}(\delta) = n\big(1 - 2H_2(\delta)\big).$$
4. **[proved]** (**CSS-GV concatenation barrier for symmetric inner CSS codes**) Take any direct sum of $X/Z$-symmetric (i.e., $L_X \equiv L_Z$, e.g., self-dual $S_X = S_Z$) inner CSS blocks of total length $N$, encoding $m$ qubits, with maximum block length $o(N)$. Concatenate with a uniformly random outer CSS code $(T_X, T_Z)$ on the $m$ logical qubits of arbitrary split $\dim T_X = m_X$, $\dim T_Z = m_Z$ ($m_X + m_Z = m - K$, $T_X \subseteq T_Z^\perp$), encoding $K$ qubits overall. If $K/N \ge R_{\mathrm{CSS-GV}}(\delta) + \epsilon$ for fixed $\epsilon > 0$ and $0 < \delta \le 1/13$, then the probability that the concatenated CSS code has CSS distance $\min(d_X, d_Z) \ge \lfloor \delta N \rfloor$ is $2^{-\Omega(N)}$.

## Details

### 1. Proof of Claim 2

**(a) Full Pivot-Fourier bound:** Let $V \subseteq \mathbb{F}_2^{2n}$ be the coordinate subspace obtained by setting $n - k$ independent pivot bits of $S$ to zero, with $a$ double-pivot qubits, $n - k - 2a$ single-pivot qubits, and $k + a$ zero-pivot qubits. Since $D \cap V$ contains a unique representative of each coset in $D/S$,
$$L(z) \ge W_{D \cap V}(z) = 2^{k-n} \sum_{u \in S} \sum_{x \in V} (-1)^{[u, x]} z^{|x|} = 2^{k-n} \sum_{u \in S} \prod_{j=1}^n \phi_j(u_j).$$
At each qubit $j$: if $j$ has $2$ pivots, $\phi_j(u_j) = 1 \ge t^{|u_j|}$; if $j$ has $1$ pivot (one free bit $f_j$), $\phi_j(u_j) = 1 + z$ if $[u_j, f_j] = 0$ and $1 - z = (1+z)\frac{1-z}{1+z} \ge (1+z)t$ if $[u_j, f_j] = 1$ (which requires $u_j \ne 0$); if $j$ has $0$ pivots, $\phi_j(u_j) = (1 + 3z) t^{|u_j|}$. Multiplying over $j = 1, \dots, n$ and using $1 + 3z \ge (1 + z)^2$ gives
$$\prod_{j=1}^n \phi_j(u_j) \ge (1 + z)^{n - k - 2a}(1 + 3z)^{k + a} t^{|u|} \ge (1 + z)^{n-k}(1 + 3z)^k t^{|u|},$$
and summing over $u \in S$ yields Claim 2(a).

**(b) Isotropic perfect-square bound:** Because $S$ is isotropic ($S \subseteq D$), $W_S(b) \le W_D(b) = 2^{k-n}(1 + 3b)^n W_S((1-b)/(1+3b))$. Substituting $b = \frac{2\sqrt{z} + 2z}{1 + 3z}$ yields
$$1 - b = \frac{(1 - \sqrt{z})^2}{1 + 3z}, \qquad 1 + 3b = \frac{(1 + 3\sqrt{z})^2}{1 + 3z}, \qquad s_1 := \frac{1 - b}{1 + 3b} = \left(\frac{1 - \sqrt{z}}{1 + 3\sqrt{z}}\right)^2,$$
and $t - s_1 = \frac{(1-\sqrt{z})[(1+\sqrt{z})(1+3\sqrt{z})^2 - (1-\sqrt{z})(1+3z)]}{(1+3z)(1+3\sqrt{z})^2} > 0$ for all $z \in (0, 1)$.

**(c) Finite-$n$ random-isotropic-subspace $L(z)$ bounds:** Let $W_{\le d} := \{C \in D/S \setminus \{0\} : w(C) \le d\}$ and $N(\le d) := |W_{\le d}|$. For any $1 \le k' \le k$, let $T \subseteq D/S$ be a uniformly random $(k - k')$-dimensional isotropic subspace. Each $C \in W_{\le d}$ lies in $T^\perp \setminus T$ with probability $p = \frac{2^{k+k'} - 2^{k-k'}}{4^k - 1} \le 2^{k'-k+1}$. If no $[[n, k', d+1]]$ stabilizer code exists, then every $T$ must satisfy $|W_{\le d} \cap (T^\perp \setminus T)| \ge 1$, so $1 \le \mathbb{E}[|W_{\le d} \cap (T^\perp \setminus T)|] = p\,N(\le d) \le 2^{k'-k+1} N(\le d)$, giving $N(\le d) \ge 2^{k-k'-1}$ and hence $L(z) \ge 1 + N(\le d) z^d \ge 1 + 2^{k-k'-1} z^d$. Taking $k' = n - 2d + 1$ (violating the finite-$n$ Quantum Singleton bound $k' \le n - 2(d+1) + 2 = n - 2d$) gives $L(z) \ge 1 + 2^{k-n+2d-2}z^d$; taking $k' = 1$ and $d = \lfloor n/3 \rfloor + 2$ (violating Rains's shadow bound $d + 1 \le 2\lfloor(n+1)/6\rfloor + 1 \le n/3 + 4/3$) gives $L(z) \ge 1 + 2^{k-2} z^{\lfloor n/3 \rfloor + 2}$.

**(d) Exact rational proof of $\delta \le 16/125$:** Set $z_0 := 791/5000 = 0.1582$ and $\delta_1 := 16/125 = 0.128$. Using the exact integer inequalities verified in `verify_qcode_audit_and_css.py`:
1. $(3/2)^{53} > 2^{31}$ and $(1+3z_0)^{31}(1+z_0)^{22} > 2^{22}$ certify $h(z_0) < 31/53 < \log_2(3/2) = A$.
2. On $[z_0, 1]$, we verify $-dh/d(\log_2 z) > 16/125$ on three subintervals:
   - $[1/2, 1]$: $\frac{z/(1+z)}{1+B(z)} \ge \frac{1/3}{2} = \frac{1}{6} > \frac{16}{125}$;
   - $[1/3, 1/2]$: $(5/3)^4 < 2^3 \implies 1 + B(z) < 7/4$, so $\frac{z/(1+z)}{1+B(z)} \ge \frac{1/4}{7/4} = \frac{1}{7} > \frac{16}{125}$;
   - $[z_0, 1/3]$: $(3/2)^{41} < 2^{24} \implies 1 + B(z) < 65/41$ and $h(z) \ge h(1/3) = A/(1+A) > 31/84$, giving $-dh/d(\log_2 z) \ge \big(\frac{z_0}{1+z_0} + \frac{31}{84}\frac{2z_0}{(1+z_0)(1+3z_0)}\big)/\frac{65}{41} > 0.12928 > 16/125$.
3. Hence on $[1/9, 1]$, $F(z) + \delta\log_2 z \le A + \delta\log_2 z_0$. At $\delta = 16/125$, the exact rational inequality $(3/2)^{125}(3z_0)^{16} < 2^{125}(16/125)^{16}(109/125)^{109}$ proves $A + \delta_1\log_2 z_0 < R_{\mathrm{QGV}}(\delta_1)$, and $\frac{16/125}{3(109/125)} < z_0$ proves $R'_{\mathrm{QGV}}(\delta) < \log_2 z_0$ on $(0, \delta_1]$, establishing the bound for all $\delta \in (0, 16/125]$. $\square$

### 2. Proof of Claims 3 and 4 (CSS-GV Barrier)

**Claim 3 (CSS coset-leader bounds):** On $S_Z^\perp / S_X$, setting $a_x = z^{|x|}$ (Hamming weight) and applying Cauchy–Schwarz as in `2026-12-12-codex-new-r1-f.md` gives
$$W_{S_Z^\perp}(z)^2 \le L_X(z) \sum_{s \in S_X} \sum_{x \in S_Z^\perp} \sqrt{a_x a_{x+s}}.$$
Expanding $1_{S_Z^\perp}(x) = |S_Z|^{-1} \sum_{u \in S_Z} (-1)^{u \cdot x}$, the one-bit sum $\sum_{x_i \in \{0,1\}} (-1)^{u_i x_i} z^{(x_i + (x_i \oplus s_i))/2}$, divided by $1 + z$, equals: $1$ if $(s_i, u_i) = (0, 0)$; $t_{\mathrm{bin}} = \frac{1-z}{1+z}$ if $(s_i, u_i) = (0, 1)$; $b_{\mathrm{bin}} = \frac{2\sqrt{z}}{1+z}$ if $(s_i, u_i) = (1, 0)$; and $0$ if $(s_i, u_i) = (1, 1)$. Since $0 \le b_{\mathrm{bin}} t_{\mathrm{bin}}$, the inner sum is bounded by $b_{\mathrm{bin}}^{|s|} W_{S_Z^\perp}(z)$, where $W_{S_Z^\perp}(z) = 2^{-r_Z}(1+z)^n W_{S_Z}(t_{\mathrm{bin}})$. Hence
$$L_X(z) \ge 2^{-r_Z}(1+z)^n \frac{W_{S_Z}(t_{\mathrm{bin}})}{W_{S_X}(b_{\mathrm{bin}})}, \qquad L_Z(z) \ge 2^{-r_X}(1+z)^n \frac{W_{S_X}(t_{\mathrm{bin}})}{W_{S_Z}(b_{\mathrm{bin}})}.$$
Multiplying gives the first inequality of Claim 3 (noting $r_X + r_Z = n - k$). Clearly $t_{\mathrm{bin}} \ge b_{\mathrm{bin}} \iff 1 - z \ge 2\sqrt{z} \iff z \le z_{\mathrm{cut}} := 3 - 2\sqrt{2}$, so on $(0, z_{\mathrm{cut}}]$,
$$F_{\mathrm{CSS}}(z) := \frac{k - \log_2(L_X(z) L_Z(z))}{n} \le 1 - 2\log_2(1 + z),$$
and $1 - 2\log_2(1+z) + 2\delta\log_2 z \le 1 - 2H_2(\delta) = R_{\mathrm{CSS-GV}}(\delta)$ (maximized at $z = \frac{\delta}{1-\delta}$).

For the full CSS pivot-Fourier bound, setting $r_X$ pivot bits of $S_X$ to zero defines $V_X \subseteq \mathbb{F}_2^n$ of dimension $n - r_X$ such that $S_Z^\perp \cap V_X$ represents every coset of $S_Z^\perp / S_X$ uniquely. On $V_X$, every character $u \in S_Z$ has one-bit Fourier weight $1$ on pivot bits and $(1+z) t_{\mathrm{bin}}^{u_i}$ on free bits, so $L_X(z) \ge 2^{-r_Z}(1+z)^{n - r_X} W_{S_Z}(t_{\mathrm{bin}})$. Multiplying with the symmetric $L_Z(z)$ bound gives $L_X(z) L_Z(z) \ge 2^{k-n}(1+z)^{n+k} W_{S_X}(t_{\mathrm{bin}}) W_{S_Z}(t_{\mathrm{bin}})$. Since $W_{S_X}, W_{S_Z} \ge 1$ and $L_X L_Z \ge 1$, setting $r = k/n$ gives
$$F_{\mathrm{CSS}}(z) \le \min\big(r,\; 1 - (1 + r)\log_2(1 + z)\big) \le h_{\mathrm{CSS}}(z) := \frac{1 - \log_2(1 + z)}{1 + \log_2(1 + z)}.$$
On $[z_{\mathrm{cut}}, 1]$, monotonicity gives $F_{\mathrm{CSS}}(z) \le A_{\mathrm{CSS}} := 1 - 2\log_2(4 - 2\sqrt{2})$. With $z_0 := 57/250 = 0.228$, the exact integer inequalities in `verify_qcode_audit_and_css.py` verify: (i) $h_{\mathrm{CSS}}(z_0) < 19/35 < A_{\mathrm{CSS}}$ (via $(307/250)^{27} > 2^8$, $14142^2 < 2\cdot 10^8$, $(2929/2500)^{70} < 2^{16}$); (ii) $-dh_{\mathrm{CSS}}/d(\log_2 z) = \frac{2z}{(1+z)(1+\log_2(1+z))^2} > \frac{2}{13}$ on $[z_0, 1]$ (split on $[z_0, 1/3], [1/3, 1/2], [1/2, 1]$ using $(4/3)^{12} < 2^5$ and $(3/2)^{41} < 2^{24}$); and (iii) $A_{\mathrm{CSS}} + \frac{2}{13}\log_2 z_0 < 1 - 2H_2(1/13)$ (via $14143^2 > 2\cdot 10^8$ and $z_0/(5857/5000)^{13} < (1/13)(12/13)^{12}$), with slope condition $\frac{1/13}{12/13} = \frac{1}{12} < z_0$. This proves Claim 3 for all $0 < \delta \le 1/13$.

**Claim 4 (Random outer CSS converse with negative correlation):** For a direct sum of $X/Z$-symmetric inner CSS blocks ($L_X \equiv L_Z$), $L_X(z)$ factors across blocks. Choose fixed $0 < \alpha < \delta$ with $R_{\mathrm{CSS-GV}}(\alpha) < R_{\mathrm{CSS-GV}}(\delta) + \epsilon/3$, and tilt $L_X$ by $z \in (0, 1]$ so $\mathbb{E}_z[w_H(C_X)] = \alpha N$ (or $z = 1$ if the uniform mean is smaller). By sublinear block-length variance $\sum_i n_i^2 = o(N^2)$ and Claim 3, the set $E_X \subseteq \mathbb{F}_2^m \setminus \{0\}$ of nontrivial $X$-cosets of weight $< \lfloor \delta N \rfloor$ satisfies
$$|E_X| \ge 2^{\log_2 L_X(z) - \alpha N \log_2 z - o(N)} \ge 2^{(m - N R_{\mathrm{CSS-GV}}(\alpha))/2 - o(N)} \ge 2^{(m - K)/2 + \epsilon N / 4}$$
(and identically $|E_Z| = |E_X|$). For any outer CSS split $m_X + m_Z = m - K$ ($K \ge 1$), assume without loss of generality $m_Z \le m_X$, so $m_Z \le (m-K)/2$ (otherwise swap $X$ and $Z$). In a uniformly random outer CSS code $(T_X, T_Z)$ with $T_X \subseteq T_Z^\perp$, the set $T_Z^\perp \setminus T_X$ has fixed size $M := 2^{m - m_Z} - 2^{m_X} = 2^{m - m_Z}(1 - 2^{-K})$ and is $\mathrm{GL}(m, \mathbb{F}_2)$-invariant. Because every ordered pair of distinct nonzero vectors in $\mathbb{F}_2^m$ is linearly independent, $\mathrm{GL}(m, \mathbb{F}_2)$ acts transitively on ordered pairs, giving exact single-hit and double-hit probabilities
$$p = \frac{M}{2^m - 1} \ge 2^{-(m-K)/2}(1 - 2^{-K}), \qquad q = \frac{M(M-1)}{(2^m - 1)(2^m - 2)} < p^2.$$
For $Y := |E_X \cap (T_Z^\perp \setminus T_X)|$, strict negative correlation $q < p^2$ implies $\operatorname{Var}(Y) < \mathbb{E}[Y]$, so Chebyshev's inequality yields
$$\mathbb{P}(Y = 0) \le \frac{\operatorname{Var}(Y)}{(\mathbb{E}[Y])^2} < \frac{1}{p\,|E_X|} \le 2^{-\epsilon N/4 + 1} = 2^{-\Omega(N)}. \qquad \square$$

## Verification

All claims were verified via `attempts/quantum-code-rate-distance-tradeoff/code/verify_qcode_audit_and_css.py` (passes in `< 1 s`, exit code 0):
1. Verified the Full Pivot-Fourier bound ($W_S(t)$ gain up to $2.25\times$ on `[[4,2,1]]` and $1.94\times$ on `[[5,1,3]]`), `codex-new-r1-f`'s ratio bound, and the isotropic MacWilliams perfect-square bound across $z \in \{0.05, 1/9, 0.2, 0.4, 0.7\}$ on `[[4,2,1]]`, `[[4,2,2]]`, `[[5,1,3]]`, and `[[6,4,2]]`.
2. Certified all exact rational inequalities (`fractions.Fraction`) for Claim 2(d) ($\delta \le 16/125 = 0.128$) and Claim 3 ($\delta \le 1/13 \approx 0.07692$), plus CSS cross-pairing and full pivot-Fourier bounds on `[[4,2,2]]`, `[[6,4,2]]`, and `[[7,1,3]]` Steane, and strict negative correlation $q < p^2$.

## Dead ends

- **Pushing general-stabilizer Claim 2 beyond $\delta \approx 0.12855$ (and CSS beyond $\delta \approx 0.07856$):** We tested three natural routes to beat the $z \in (1/9, 0.158)$ plateau of `min(log2(3/2), h(z))`: (i) higher-order $m$-th power Hölder ($m = 3, 4$) worsens the single-site shift factor from $2\sqrt{z}$ to $z^{1/m} + z^{1-1/m} > 2\sqrt{z}$ by AM–GM; (ii) replacing $z$ inside Cauchy–Schwarz by a free parameter $y = u\sqrt{z}$ fails $t(y) \ge \max(t(u^2), b(u))$ for $z > 1/9$; (iii) combining the random-isotropic-subspace lower bound on $L(z)$ with the Ashikhmin–Litsyn first quantum LP bound $R_{\mathrm{AL1}}(\alpha) = H_2(\tau(\alpha)) + \alpha\text{-dep.} - 1$ has slope $\approx -3.2$ while $-\log_2(0.158) \approx 2.66 < 3.2$, so $\min_\alpha(R_{\mathrm{AL1}}(\alpha) - \alpha\log_2 z)$ stays at $\alpha = 0$ on $[1/9, 0.16]$. Closing the remaining interval $(0.12855, \delta_{\mathrm{QGV}} \approx 0.18929)$ for general stabilizers (and $(0.07856, \delta_{\mathrm{CSS-GV}} \approx 0.11003)$ for CSS) requires a tighter upper bound on $F(z)$ specifically in the narrow window $z \in (1/9, 0.18)$ (resp. $(3-2\sqrt{2}, 0.25)$).
- **Asymmetric inner CSS codes ($L_X \not\equiv L_Z$):** Claim 3 holds for every CSS code regardless of $X/Z$ asymmetry, but Claim 4 requires $X/Z$-symmetric inner blocks so that the single-parameter tilt $z$ produces $\mathbb{E}_z[w_H(C_X)] = \mathbb{E}_z[w_H(C_Z)] = \alpha N$; handling arbitrary asymmetric inner CSS codes with mismatched $X/Z$ densities would require decoupled tilts $(z_X, z_Z)$ whose cross-ratios $W_{S_Z}(t(z_X))/W_{S_Z}(b(z_Z))$ do not automatically cancel.

## References

- Prior attempt: `attempts/quantum-code-rate-distance-tradeoff/2026-12-12-codex-new-r1-f.md` (audited in full).
- E. M. Rains, "Quantum shadow enumerators," *IEEE Trans. Inf. Theory*, vol. 45, no. 7, pp. 2361–2366, Nov. 1999 (`quant-ph/9611001`).
- E. M. Rains, "New asymptotic bounds for self-dual codes and lattices," *IEEE Trans. Inf. Theory*, vol. 49, no. 5, pp. 1261–1274, May 2003 (`math/0104145`).
- A. Ashikhmin and S. Litsyn, "Upper bounds on the size of quantum codes," *IEEE Trans. Inf. Theory*, vol. 45, no. 4, pp. 1206–1215, May 1999.

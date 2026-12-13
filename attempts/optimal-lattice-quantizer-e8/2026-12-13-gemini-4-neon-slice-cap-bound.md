---
problem: optimal-lattice-quantizer-e8
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We independently audited `2026-12-12-codex-new-r1-d.md` (confirming its main proof that $G_8^{\mathrm{lat}} > 0.071114$, while noting a minor one-sided rounding typo in its auxiliary check of Liu's constant) and then strictly strengthened the lower bound to $G_8^{\mathrm{lat}} > 0.071151$ via two new geometric ingredients: (i) a sharp height-dependent Brunn–Minkowski slice-concavity lower bound on $\mathbb{E}|u_c \cdot X|$ exploiting the exact Voronoi slab constraint $|u_c \cdot X| \le h_c$, and (ii) keeping the exact doubled-cell integral $\int_{2V} (T - |x|^2)_+ \, dx = 256 \int_V (T - 4|y|^2)_+ \, dy$ inside each facet cone rather than relaxing $2V$ to $\mathbb{R}^8$, which recovers the 510 truncated spherical caps in closed form. All analytical and numerical steps (including a self-contained $q=0$ baseline $G_8^{\mathrm{lat}} > 0.0710197$ and a two-pass bootstrap) are certified by an exact-rational Python 3 script running in under 1 second. The gap to $G(E_8) = 929/12960 \approx 0.0716821$ remains open.

## Approach

In `2026-12-12-codex-new-r1-d.md`, the parity-class energy inequality couples facet heights $h_c = |v_c|/2$ across the 255 nonzero cosets $c \in (\Lambda/2\Lambda) \setminus \{0\}$, achieving $G_8^{\mathrm{lat}} > 0.071114$ (up from Liu's $0.0710197$). We identified two systematic losses in that argument:

1. **Unconstrained slab width in Brunn–Minkowski:** The prior attempt used the unconditional symmetric-body bound $(\mathbb{E}|u \cdot X|)^2 \ge \frac{5}{9}\mathbb{E}[(u \cdot X)^2]$ (whose extremizer is an unboundedly wide bipyramid of half-width $9 \mathbb{E}|u \cdot X| \approx 1.79$). However, for every nonzero lattice vector $v_c \in \Lambda$ of length $2h_c$ and direction $u_c = v_c / |v_c|$, every $x \in V(\Lambda)$ obeys $|u_c \cdot x| \le h_c \approx 0.73$–$0.83$, less than half the bipyramid's width. Applying 7-dimensional Brunn–Minkowski slice concavity on the actual support $[0, h_0] \subseteq [0, h_c]$ yields a strictly stronger height-dependent lower bound $K_{\mathrm{slice}}(h_c, g_0)$ (boosting $K$ from $0.1986$ to $\approx 0.2062$ at the critical facet height $h \approx 0.727$).
2. **Whole-space relaxation of $\int_{2V} (T - |x|^2)_+ \, dx$:** Replacing $\int_{2V} (T - |x|^2)_+ \, dx$ by $\int_{\mathbb{R}^8} (T - |x|^2)_+ \, dx$ discards the portions of the ball $B(0, \sqrt{T})$ protruding outside $2V$ across every facet with $2h_c < \sqrt{T}$. Since $2V$ is just $2$ times $V$, changing variables $x = 2y$ gives $\int_{2V} (T - |x|^2)_+ \, dx = 256 \sum_F \int_{P_F} (T - 4|y|^2)_+ \, dy$, which averages radially over $\theta \in S^6$ on the same footing as $v_r, j_r, \omega_r$. As long as $T/4 \le 8L$, the radial derivative remains unimodal with the exact same maximizing rim radius $b$, and the cap correction enters the facet envelope as an explicit closed-form integral $\Delta_T(h)$.

## Claims

1. **[proved]** (Audit of `2026-12-12-codex-new-r1-d.md`) Claims 1 and 2 of `2026-12-12-codex-new-r1-d.md` ($G_8^{\mathrm{lat}} > 0.071114$) are mathematically valid and verified by independent exact-rational recomputation. One minor bug exists in the auxiliary check of Liu's Theorem B constant (line 117 uses `pl**4/(3*510) < kl*angle(s,39)` instead of `pu**4/(3*510) < kl*angle(s,39)`), which holds with the corrected rounding direction as well and does not affect the proof of $G_8^{\mathrm{lat}} > 0.071114$.
2. **[proved]** (Height-dependent slice-concavity bound) Let $V \subset \mathbb{R}^8$ be a centrally symmetric convex body of volume $1$, $X \sim \mathrm{Unif}(V)$, $u \in S^7$, $Z = |u \cdot X|$, with $\max_{x \in V} |u \cdot x| \le h$ and $\mathbb{E}[Z^2] \ge g_0 > 0$. For $r \in [0, 1)$, let
   $$
   I_k(r) := \int_0^1 t^k (1 - (1-r)t)^7 \, dt \quad (k=0,1,2), \qquad m_1(r) := \frac{I_1(r)}{I_0(r)}, \qquad m_2(r) := \frac{I_2(r)}{I_0(r)}.
   $$
   Whenever $r \in [0, 1)$ satisfies $h^2 m_2(r) \le g_0$, we have $\mathbb{E}[Z] \ge h \, m_1(r)$.
3. **[proved]** (Exact doubled-cell cap identity and facet envelope) For a covolume-1 lattice $\Lambda \subset \mathbb{R}^8$, $X \sim \mathrm{Unif}(V(\Lambda))$, $D = \mathbb{E}|X|^2 = 8 G(\Lambda)$, $T = 4 R^2 > D$, and one representative $v_c \in \Lambda$ of length $2 h_c$ per nonzero coset $c \in (\Lambda/2\Lambda)\setminus\{0\}$ (with $u_c = v_c/|v_c|$),
   $$
   \sum_{c \neq 0} \big(T - D - 4h_c^2 + 4 h_c \mathbb{E}|u_c \cdot X|\big)_+ \le 256 \sum_{F} \int_{P_F} (T - 4|y|^2)_+ \, dy - (T - D),
   $$
   where the sum runs over the Voronoi facets $F$ and their pyramids $P_F = \mathrm{conv}(\{0\} \cup F)$. Moreover, if $8L < b^2 < 10L$, $R^2 \le 8L$, $q > 0$, $M_{\mathrm{eff}} = (10L - b^2) b^8 / 80$, and $M_{\mathrm{tot}} = M_{\mathrm{eff}} + q T^5 / 20$, then for every facet $F$ at height $h > 0$,
   $$
   L v_F - j_F - M_{\mathrm{tot}} \omega_F + 512 q \int_{P_F} (T - 4|y|^2)_+ \, dy \le \max\!\big(0, \, H(h) - \Delta_T(h)\big),
   $$
   where $H(h) = \frac{k}{36}\int_h^b (t^2 - a)(b^2 - t^2)^{7/2} \, dt$ for $h < b$ ($H(h)=0$ for $h \ge b$), $a = 36L - \frac{7}{2}b^2$, $k = \kappa_7 = 16\pi^3/105$, and
   $$
   \Delta_T(h) := \frac{4096}{9} k q \int_h^R (R^2 - t^2)^{9/2} \, dt \quad (h < R), \qquad \Delta_T(h) := 0 \quad (h \ge R).
   $$
4. **[proved]** (New universal lower bound) Every full-rank lattice $\Lambda \subset \mathbb{R}^8$ satisfies
   $$
   G_8^{\mathrm{lat}} = \inf_{\Lambda \subset \mathbb{R}^8} G(\Lambda) > 0.071151,
   $$
   with a completely self-contained, exact-rational Python 3 certificate (proving $G_8^{\mathrm{lat}} > 0.07101976$ at $q=0$, bootstrapping to $> 0.07115063$, and then to $> 0.07115114$).

## Details

### Proof of Claim 1 (Independent Audit of `2026-12-12-codex-new-r1-d.md`)

We audited every step of `2026-12-12-codex-new-r1-d.md`:
- **Claim 1 (doubled-torus inequality):** The translates $\{V + v_c : c \in \Lambda/2\Lambda\}$ tile a fundamental domain of $2\Lambda$ up to measure zero, so $\sum_c \mathbb{E}[(T - \mathrm{dist}(X+v_c, 2\Lambda)^2)_+] = \int_{2V}(T-|x|^2)_+ \, dx \le \int_{\mathbb{R}^8}(T-|x|^2)_+ \, dx = \kappa_8 T^5 / 5$. Testing $0, 2v_c \in 2\Lambda$ gives $\mathrm{dist}(X+v_c, 2\Lambda)^2 \le |X|^2 + 4h_c^2 - 4h_c|u_c \cdot X|$; convexity and monotonicity of $t \mapsto (T-t)_+$ plus Jensen's inequality yield the inequality. Completely rigorous.
- **Isotropic reduction and unconstrained Brunn–Minkowski:** Volume-preserving whitening $A = (\det C)^{1/16} C^{-1/2}$ and optimality of Voronoi cells among fundamental domains yield $g \le (\det C)^{1/8} \le \mathrm{tr}(C)/8 = G(\Lambda)$, forcing all eigenvalues of $C_n$ along a minimizing sequence to converge to $g$. Concavity of $t \mapsto \Pr(Z>t)^{1/8}$ on $[0, t_{\max}]$ and the single sign-change comparison against $(1 - t/(9\mathbb{E}Z))_+^8$ yield $\mathbb{E}[Z^2] \le \frac{9}{5}(\mathbb{E}[Z])^2$. Completely rigorous.
- **Facet envelope, log-concavity, and Voronoi parity pairing:** The radial formulas $v_r, j_r, \omega_r$, the envelope derivative $H'(h) = \frac{k}{36}(a - h^2)(b^2 - h^2)^{7/2}$, the strict log-concavity of $R(h)$ (since $0 < h - \sqrt{a} < h - K/2$ implies $-(h-\sqrt{a})^{-2} + (h-K/2)^{-2} < 0$), the minimum of $P$ on $[0, \sqrt{a}]$ at $\sqrt{a}$ (using $K < \sqrt{a}$), and the Voronoi coset uniqueness ($z \equiv v_c \pmod{2\Lambda}$, $z \neq \pm v_c$, $|z| \le |v_c|$ gives $(v_c \pm z)/2 \in \Lambda \setminus \{0\}$ excluding a 7D facet) are all exact.
- **Exact rational certificate:** All binomial tail signs for $(1-z)^{7/2}$ ($j \ge 4$ coefficients are positive and sum to $5/16$), outward rounding directions on $A, k_l, k_u$, and `root(w) + eps` are valid for the main bound $G_8^{\mathrm{lat}} > 0.071114$ (which evaluates to $0.0711144697\dots$). The only minor bug is in the auxiliary Liu-bracket line 117: `ku*angle(r,38) < pl**4/(3*510) < kl*angle(s,39)` compares the upper-endpoint lower bound `kl*angle(s,39)` against `pl**4/(3*510)` instead of `pu**4/(3*510)`. Checking directly confirms `pu**4/(3*510) = 0.063666072572... < kl*angle(s,39) = 0.063666104506...`, so the claimed bracket $(0.071019, 0.071020)$ still holds.

### Proof of Claim 2 (Height-Dependent Slice-Concavity Bound)

Let $h_0 := \max_{x \in V} (u \cdot x)$. By central symmetry and convexity of $V$, $0 < h_0 \le h$, and for every $t \in (-h_0, h_0)$ the slice $V_t = \{x \in V : u \cdot x = t\}$ is nonempty. Let $a(t) := 2 \, \mathrm{vol}_7(V_t)$ for $t \in [0, h_0]$; then $a$ is the probability density of $Z = |u \cdot X|$ on $[0, h_0]$, so $\int_0^{h_0} a(t)\,dt = 1$, $\mu := \mathbb{E}[Z] = \int_0^{h_0} t a(t)\,dt$, and $\mathbb{E}[Z^2] = \int_0^{h_0} t^2 a(t)\,dt$. By the Brunn–Minkowski inequality in $\mathbb{R}^7$, $t \mapsto \mathrm{vol}_7(V_t)^{1/7}$ is concave on $[-h_0, h_0]$ and even, hence maximized at $t = 0$ and nonincreasing on $[0, h_0]$. Therefore $a(t)^{1/7}$ is concave, nonnegative, and nonincreasing on $[0, h_0]$ (which also implies $\mu \le h_0/2$).

First observe three strict monotonicities on $r \in [0, 1]$ for the probability density $p_r(t) = (1 - (1-r)t)^7 / I_0(r)$ on $[0, 1]$:
1. **Strict increase of $m_1(r)$ and $m_2(r)$:** $\frac{\partial}{\partial r} \ln p_r(t) = \frac{7t}{1-(1-r)t} - \frac{I_0'(r)}{I_0(r)}$ is strictly increasing in $t \in [0, 1]$, so $\{p_r\}_{r \in [0,1]}$ has the strict monotone likelihood ratio property. Hence $p_{r_2}$ strictly stochastically dominates $p_{r_1}$ for $r_2 > r_1$, so $m_1(r) = \mathbb{E}_{p_r}[t]$ and $m_2(r) = \mathbb{E}_{p_r}[t^2]$ are strictly increasing on $[0, 1]$, with $m_1(0) = 1/9, m_1(1) = 1/2$ and $m_2(0) = 1/45, m_2(1) = 1/3$.
2. **Strict decrease of $\Phi(r) := m_2(r) / m_1(r)^2$ on $(0, 1)$:** Substituting $s = (1-r)t$ and $c = 1 - r \in (0, 1]$ gives $\Phi(1-c) = J_2(c) J_0(c) / J_1(c)^2$, where $J_k(c) = \int_0^c s^k (1-s)^7 \, ds$. Differentiating gives
   $$
   \frac{d}{dc}\left(\frac{J_2(c) J_0(c)}{J_1(c)^2}\right) = \frac{(1-c)^7}{J_1(c)^3} \, P(c), \qquad P(c) := c^2 J_0(c) J_1(c) - 2c J_0(c) J_2(c) + J_1(c) J_2(c).
   $$
   Exact rational algebra in the certificate below verifies that $P(c) = c^6 Q(c)$ where $\deg Q = 12$ and all 13 Bernstein coefficients of $Q$ on $[0, 1]$ are strictly positive (minimum $\approx 1.08 \times 10^{-3}$). Thus $P(c) > 0$ on $(0, 1]$, so $\Phi(r)$ is strictly decreasing on $(0, 1)$.

Now prove the contrapositive of Claim 2: fix $r \in [0, 1)$ and suppose $\mu < h \, m_1(r)$. We show $\mathbb{E}[Z^2] < h^2 m_2(r)$:
- **Case 1 ($\mu \le h/9$):** By the unconditional symmetric-body bound $\mathbb{E}[Z^2] \le \frac{9}{5}\mu^2$ (proved in `2026-12-12-codex-new-r1-d.md` via concavity of $\Pr(Z>t)^{1/8}$), we have
  $$
  \mathbb{E}[Z^2] \le \frac{9}{5}\mu^2 \le \frac{9}{5}\left(\frac{h}{9}\right)^2 = \frac{h^2}{45} = h^2 m_2(0) \le h^2 m_2(r),
  $$
  with strict inequality unless $r = 0$ and $\mu = h/9$, which contradicts $\mu < h m_1(0) = h/9$.
- **Case 2 ($\mu > h/9$):** Since $h_0 \le h$, we have $h_0 / 9 \le h / 9 < \mu \le h_0 / 2$. By continuity and strict monotonicity of $m_1$, there exist unique $r_0 \in (0, 1]$ and $\tilde{r} \in (0, 1)$ with $h_0 m_1(r_0) = \mu = h m_1(\tilde{r})$. Let $a_0(t) := h_0^{-1} p_{r_0}(t/h_0)$ on $[0, h_0]$, which has mass $1$, mean $\mu$, and second moment $h_0^2 m_2(r_0)$. Since $a(t)^{1/7}$ is concave on $[0, h_0]$ and $a_0(t)^{1/7}$ is affine on $[0, h_0]$, their difference $d(t) = a(t)^{1/7} - a_0(t)^{1/7}$ is concave on $[0, h_0]$, and $a(t) - a_0(t)$ has the exact same sign as $d(t)$. Since $\int_0^{h_0}(a - a_0)\,dt = 0$ and $\int_0^{h_0} t(a - a_0)\,dt = 0$, either $a \equiv a_0$ or $d$ changes sign strictly twice on $(0, h_0)$ at $0 < t_1 < t_2 < h_0$, with $d \le 0$ on $[0, t_1] \cup [t_2, h_0]$ and $d \ge 0$ on $[t_1, t_2]$. Thus $(t - t_1)(t - t_2)(a(t) - a_0(t)) \le 0$ on $[0, h_0]$, yielding
  $$
  \mathbb{E}[Z^2] - h_0^2 m_2(r_0) = \int_0^{h_0} (t - t_1)(t - t_2)(a(t) - a_0(t))\,dt \le 0.
  $$
  Finally, $h_0 \le h$ gives $m_1(r_0) = \mu/h_0 \ge \mu/h = m_1(\tilde{r})$, so $r_0 \ge \tilde{r}$ and hence $\Phi(r_0) \le \Phi(\tilde{r})$, giving $h_0^2 m_2(r_0) = \mu^2 \Phi(r_0) \le \mu^2 \Phi(\tilde{r}) = h^2 m_2(\tilde{r})$. Meanwhile $h m_1(\tilde{r}) = \mu < h m_1(r)$ gives $\tilde{r} < r$ and hence $h^2 m_2(\tilde{r}) < h^2 m_2(r)$. Chaining yields $\mathbb{E}[Z^2] < h^2 m_2(r)$. $\square$

### Proof of Claim 3 (Exact Doubled-Cell Cap Identity and Facet Envelope)

As in `2026-12-12-codex-new-r1-d.md`, summing $\mathbb{E}[(T - \mathrm{dist}(X+v_c, 2\Lambda)^2)_+]$ over all $c \in \Lambda/2\Lambda$ equals $\int_{2V}(T - |x|^2)_+\,dx$. Separating $c = 0$ (where $\mathrm{dist}(X, 2\Lambda) = |X|$ and $\mathbb{E}[(T - |X|^2)_+] \ge T - D$), applying Jensen to $\mathrm{dist}(X+v_c, 2\Lambda)^2 \le |X|^2 + 4h_c^2 - 4h_c|u_c \cdot X|$ for $c \neq 0$, and changing variables $x = 2y$ ($dx = 2^8 dy = 256 \, dy$) on $2V = \bigcup_F 2 P_F$ yields
$$
\sum_{c \neq 0} (T - D - 4h_c^2 + 4h_c \mathbb{E}|u_c \cdot X|)_+ \le 256 \sum_F \int_{P_F} (T - 4|y|^2)_+ \, dy - (T - D).
$$
For any facet $F$ at height $h$ with defining vector $v_c$, $F$ is centrally symmetric about its foot $v_c/2 \in F$, so we average over directions $\theta \in S^6$ in the facet plane with normalized radial distance $r(\theta)$ from the foot. For a circular cone of height $h$ and rim radius $h r$, let $\psi_r(h) := \int_{\mathrm{cone}(h, r)} (T - 4|y|^2)_+\,dy$. Writing $z = h^2(1 + r^2)$, a thin conical shell at $t = r$ has solid angle $d\omega_r = 7 k r^6 (1+r^2)^{-4}\,dr = 7 k r^6 (h^8/z^4)\,dr$ and ray length $\sqrt{z}$, so
$$
\frac{\partial \psi_r(h)}{\partial r} = 7 k r^6 \frac{h^8}{z^4} \int_0^{\min(\sqrt{z}, R)} (T - 4\rho^2)\rho^7 \, d\rho = 7 k r^6 \frac{h^8}{z^4} \cdot \begin{cases} \frac{1}{40}(5T - 16z) z^4 & (z < R^2), \\ \frac{T^5}{40 \cdot 256} & (z \ge R^2). \end{cases}
$$
Consider $f_h(r) := L v_r - j_r - M_{\mathrm{tot}} \omega_r + 512 q \psi_r(h)$ where $M_{\mathrm{tot}} = M_{\mathrm{eff}} + q T^5/20$. Since $512 \cdot \frac{T^5}{40 \cdot 256} = \frac{T^5}{20}$, we obtain
$$
\frac{\partial f_h(r)}{\partial r} = 7 k r^6 \frac{h^8}{80 z^4} \, B(z), \qquad B(z) := (10L - z)z^4 - 80 M_{\mathrm{eff}} - 4 q \, g(z),
$$
where $g(z) := \big(T^5 - 256(5T - 16z)z^4\big)\mathbf{1}_{z < R^2}$. On $(0, R^2)$, $g'(z) = -5120 z^3 (T - 4z) < 0$, so $-4q g(z)$ is strictly increasing on $(0, R^2)$ and identically $0$ on $[R^2, \infty)$. Since $R^2 \le 8L$, $B(z)$ is strictly increasing on $(0, 8L)$ and strictly decreasing on $(8L, \infty)$, with unique upper root $z = b^2 > 8L$ (and $B(z) \le 0$ for all $z \ge b^2$). Consequently, for $h \ge b$ we have $f_h(r) \le f_h(0) = 0$; for $h < b$, the global maximum over $r \ge 0$ is $\max(0, H_{2V}(h))$ where $H_{2V}(h) = f_h(r_*(h))$ at $r_*(h) = \sqrt{b^2/h^2 - 1}$.

To evaluate $H_{2V}(h)$, note that for $h \ge R$, $4h^2(1+t^2) \ge 4R^2 = T$ for all $t \ge 0$, so $512 q \psi_r(h) = \frac{q T^5}{20}\omega_r$, giving $H_{2V}(h) = H(h)$. For $h < R$ (and $R < b$), setting $r_{\mathrm{cut}}(h) = \sqrt{R^2/h^2 - 1} < r_*(h)$ splits $\psi_r(h)$ as
$$
512 q \psi_r(h) - \frac{q T^5}{20} \omega_r = 512 q \left( T v_{r_{\mathrm{cut}}}(h) - 32 j_{r_{\mathrm{cut}}}(h) - \frac{T^5}{10240} \omega_{r_{\mathrm{cut}}(h)} \right),
$$
which is independent of $r$. Its derivative in $r_{\mathrm{cut}}$ vanishes identically because $4h^2(1+r_{\mathrm{cut}}^2) = T$, so by the envelope theorem,
$$
\frac{d}{dh}\left(512 q \psi_r(h) - \frac{q T^5}{20} \omega_r\right) = 512 q \left( T \frac{\partial v_r}{\partial h} - 32 \frac{\partial j_r}{\partial h} \right)\Big|_{r = r_{\mathrm{cut}}(h)} = 512 q k (R^2 - h^2)^{7/2} \left( T - 4h^2 - \frac{28}{9}(R^2 - h^2) \right) = \frac{4096}{9} k q (R^2 - h^2)^{9/2}.
$$
Integrating from $h$ to $R$ (where the difference vanishes) gives $H_{2V}(h) = H(h) - \Delta_T(h)$. $\square$

### Proof of Claim 4 ($G_8^{\mathrm{lat}} > 0.071151$)

1. **Step 0 (Self-contained baseline $G_8^{\mathrm{lat}} > 0.071019$):** Taking $q = 0$, $L_0 = 0.08878$, $b_0 = 0.870435$, every facet $F$ satisfies $L_0 v_F - j_F - M_0 \omega_F \le H_0(\sqrt{a_0})$. Summing over at most 510 facets (Voronoi coset uniqueness, at most one opposite pair $\pm v_c$ per nonzero coset $c \in \Lambda/2\Lambda$) yields $G(\Lambda) \ge L_0 - M_0 A - 510 H_0(\sqrt{a_0}) > 0.07101976 > 0.071019$.
2. **Bootstrap passes:** Suppose $g := G_8^{\mathrm{lat}} \le g_{\mathrm{target}}$ and we already know $g > g_{\mathrm{lo}}$. Pick $D_{\mathrm{hi}} > 8 g_{\mathrm{target}}$. Along a minimizing sequence $\Lambda_n$ ($\det \Lambda_n = 1, G(\Lambda_n) \to g$), isotropic reduction (Claim 1 of `2026-12-12-codex-new-r1-d.md`) ensures that eventually $D_n < D_{\mathrm{hi}}$ and $\inf_{|u|=1} \mathbb{E}[(u \cdot X_n)^2] > g_{\mathrm{lo}}$. Moreover, for every nonzero representative $v_c \in \Lambda_n$ of length $2 h_c$, every $x \in V(\Lambda_n)$ satisfies $|x \cdot v_c| \le |v_c|^2 / 2$, i.e. $|u_c \cdot x| \le h_c$.
   - Fix rational $L, b, R, q, e$ with $8L < b^2 < 10L$, $R^2 \le 8L$, $T = 4R^2 > D_{\mathrm{hi}}$, and $a = 36L - \frac{7}{2}b^2 > 0$. We verify $H(h) - \Delta_T(h) - q P(h)_+ < e$ for all $h \in (0, b]$ (where $P(h) = T - D_{\mathrm{hi}} - 4h^2 + 4 h \mathbb{E}|u_c \cdot X_n|$):
     - On $(0, h_a^+]$ (with $h_a^- \le \sqrt{a} \le h_a^+$): $H(h) \le H(\sqrt{a}) \le H(h_a^+) + \frac{k_u}{36}((h_a^+)^2 - a)(b^2 - a)^{7/2}(h_a^+ - h_a^-)$, $\Delta_T(h) \ge \Delta_T(h_a^+)$, and Claim 2 at $h_{\mathrm{top}} = h_a^+$ gives $\mathbb{E}|u_c \cdot X_n| \ge K_0 = h_a^+ m_1(r_0) < h_a^+$, so $-4h^2 + 4 K_0 h \ge -4(h_a^+)^2 + 4 K_0 h_a^+$ on $[0, h_a^+]$.
     - On $[h_a^+, y]$: adaptively bisected into subintervals $[h_l, h_r]$. On each $[h_l, h_r]$, $H$ is decreasing ($H(h) \le H(h_l)$), $\Delta_T$ is nonincreasing ($\Delta_T(h) \ge \Delta_T(h_r)$), and Claim 2 at $h_{\mathrm{top}} = h_r$ yields $\mathbb{E}|u_c \cdot X_n| \ge K_i = h_r m_1(r_i)$, so $P(h)_+ \ge (T - D_{\mathrm{hi}} - 4 h_r^2 + 4 K_i h_l)_+$.
     - On $[y, b]$: $H(h) - \Delta_T(h) - q P(h)_+ \le H(y) < e$.
   - Summing Claim 3 over all facets $F$ (at most 510, at most 2 per nonzero coset $c$), using nonnegativity of $e + q P(h_c)_+$, cancelling $512 q \sum_F \int_{P_F} (T - 4|y|^2)_+ \, dy$, and using $D_n < D_{\mathrm{hi}}$ gives
     $$
     G(\Lambda_n) \ge L - M_{\mathrm{tot}} A - 510 e + 2 q (T - D_{\mathrm{hi}}).
     $$
   - For exact rational bounds on $\Delta_T(h)$, substituting $s = R - t$ and $z = s/(2R)$ gives $(R^2 - t^2)^{9/2} = (2Rs)^{9/2}(1-z)^{9/2}$. In the binomial series of $(1-z)^{9/2}$, every coefficient for $j \ge 5$ is negative and their sum is $-35/128$ (evaluating at $z = 1$), so $(1-z)^{9/2} \ge 1 - \frac{9}{2}z + \frac{63}{8}z^2 - \frac{105}{16}z^3 + \frac{315}{128}z^4 - \frac{35}{128}z^5$ for all $z \in [0, 1]$.
   - Pass 1 ($g_{\mathrm{lo}} = 0.071019, D_{\mathrm{hi}} = 0.56922 > 8 \cdot 0.071150$) certifies $G(\Lambda_n) > 0.07115063 > 0.071150$, proving $g > 0.071150$.
   - Pass 2 ($g_{\mathrm{lo}} = 0.071150, D_{\mathrm{hi}} = 0.569216 > 8 \cdot 0.071151$) certifies $G(\Lambda_n) > 0.07115114 > 0.071151$, proving $G_8^{\mathrm{lat}} > 0.071151$. $\square$

## Verification

- **Prior attempt audited:** `attempts/optimal-lattice-quantizer-e8/2026-12-12-codex-new-r1-d.md` (Claims 1 and 2 verified; auxiliary line 117 rounding typo noted and checked).
- **Lean status:** `lean_status: pending` (no paired frozen Lean statement exists yet; we proved against the written statement in `problems/optimal-lattice-quantizer-e8.md`).
- **Exact rational Python 3 certificate** (verified live; passes all assertions in **0.34 s** on Python 3):

```python
from fractions import Fraction as F
from math import isqrt, comb

def root_lo(x):
    assert x >= 0
    return F(isqrt(int(x * 10**30)), 10**15)

def root_hi(x):
    r = root_lo(x)
    return r if r*r == x else r + F(1, 10**15)

# Certified bounds on pi (e.g., Machin's formula with 12 terms)
pl, pu = F('3.1415926535'), F('3.1415926536')
kl, ku = 16*pl**3/105, 16*pu**3/105
A_hi = pu**4 / 3

# 1. Certify Claim 2 monotonicity: Phi'(r) < 0 on (0, 1) via Bernstein positivity of P(c)/c^6
def pmul(p, q):
    res = [F(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): res[i+j] += x*y
    return res
def padd(p, q, s=F(1)):
    n = max(len(p), len(q))
    return [(p[i] if i<len(p) else F(0)) + s*(q[i] if i<len(q) else F(0)) for i in range(n)]
poly7 = [F(1)]
for _ in range(7): poly7 = pmul(poly7, [F(1), F(-1)])
def Jpoly(k):
    res = [F(0)]*(k + len(poly7) + 1)
    for i, cf in enumerate(poly7): res[k+i+1] = cf / (k+i+1)
    return res
J0, J1, J2 = Jpoly(0), Jpoly(1), Jpoly(2)
P_bern = padd(padd([F(0),F(0)]+pmul(J0,J1), [F(0)]+pmul(J0,J2), F(-2)), pmul(J1,J2))
while P_bern[-1] == 0: P_bern.pop()
assert all(P_bern[i] == 0 for i in range(6))
Q_bern = P_bern[6:]
degQ = len(Q_bern) - 1
bern = [F(0)]*(degQ + 1)
for k_i, cf in enumerate(Q_bern):
    for j_i in range(k_i, degQ + 1):
        bern[j_i] += cf * F(comb(j_i, k_i), comb(degQ, k_i))
assert all(b_c > 0 for b_c in bern)

# 2. Exact rational upper bound for H(h) (sqrt(a) <= h <= b) and lower bound for Delta_T(h)
def upper_H(h, a, b):
    assert a <= h*h and h <= b
    if h == b: return F(0)
    x, w = b - h, 2*b*(b - h)
    poly = [b*b - a, -2*b*x, x*x]
    c, s = F(1), F(0)
    for j in range(5):
        if j == 4: c = F(5, 16) * (x / (2*b))**4
        s += c * sum(v * F(2, 9 + 2*j + 2*i) for i, v in enumerate(poly))
        c *= (F(7, 2) - j) * (-x / (2*b)) / (j + 1)
    return ku * x * w**3 * root_hi(w) * s / 36

def lower_Delta(h, R, q):
    if h >= R: return F(0)
    x, w, zm = R - h, 2*R*(R - h), (R - h) / (2*R)
    coeffs = [F(1), F(-9, 2), F(63, 8), F(-105, 16), F(315, 128), F(-35, 128)]
    s, zp = F(0), F(1)
    for j, c in enumerate(coeffs):
        s += c * zp * F(2, 11 + 2*j)
        zp *= zm
    assert s >= 0
    return F(4096, 9) * kl * q * x * (w**4) * root_lo(w) * s

def m1_m2(r):
    b = 1 - r
    I0 = (1 - r**8) / (8 * b)
    I1 = ((1 - r**8)/F(8) - (1 - r**9)/F(9)) / (b*b)
    I2 = ((1 - r**8)/F(8) - 2*(1 - r**9)/F(9) + (1 - r**10)/F(10)) / (b**3)
    return I1 / I0, I2 / I0

# 3. Step 0: Self-contained baseline G_8^lat > 0.071019 (q = 0)
L0, b0 = F('0.08878'), F('0.870435')
a0, M0 = 36*L0 - F(7, 2)*b0*b0, (10*L0 - b0*b0) * b0**8 / 80
assert 8*L0 < b0*b0 < 10*L0 and a0 > 0
ha0_lo, ha0_hi = root_lo(a0), root_hi(a0)
e0 = upper_H(ha0_hi, a0, b0) + (ku/36)*(ha0_hi**2 - a0)*(b0**2 - a0)**3 * root_hi(b0**2 - a0)*(ha0_hi - ha0_lo)
g0 = L0 - M0*A_hi - 510*e0
assert g0 > F('0.071019')

# 4. Two-pass certified bootstrap: 0.071019 -> 0.071150 -> 0.071151
def certify(g_lo, D_hi, L, b, R, q, e, y):
    T = 4*R*R
    a = 36*L - F(7, 2)*b*b
    M_tot = (10*L - b*b) * b**8 / 80 + q * T**5 / 20
    assert 8*L < b*b < 10*L and R*R <= 8*L and a > 0 and T > D_hi
    ha_lo, ha_hi = root_lo(a), root_hi(a)
    def find_K(h_top):
        lo_i, hi_i = 0, 10**6
        while lo_i + 1 < hi_i:
            mid = (lo_i + hi_i) // 2
            if h_top*h_top * m1_m2(F(mid, 10**6))[1] <= g_lo: lo_i = mid
            else: hi_i = mid
        m1, m2 = m1_m2(F(lo_i, 10**6))
        assert h_top*h_top * m2 <= g_lo
        return h_top * m1
    K0 = find_K(ha_hi)
    P0 = T - D_hi - 4*ha_hi*ha_hi + 4*K0*ha_hi
    assert K0 < ha_hi and P0 > 0
    H_a_extra = (ku/36)*(ha_hi**2 - a)*(b**2 - a)**3 * root_hi(b**2 - a)*(ha_hi - ha_lo)
    assert upper_H(ha_hi, a, b) + H_a_extra - lower_Delta(ha_hi, R, q) - q*P0 < e
    assert ha_hi < y < b and upper_H(y, a, b) < e
    def check_iv(hl, hr, depth=0):
        Ki = find_K(hr)
        Pi = max(F(0), T - D_hi - 4*hr*hr + 4*Ki*hl)
        if upper_H(hl, a, b) - lower_Delta(hr, R, q) - q*Pi < e:
            return 1
        assert depth < 16
        hm = (hl + hr) / 2
        return check_iv(hl, hm, depth+1) + check_iv(hm, hr, depth+1)
    cnt = check_iv(ha_hi, y)
    return L - M_tot*A_hi - 510*e + 2*q*(T - D_hi), cnt

L, b, R, q = map(F, ('0.088394', '0.874027', '0.81495', '0.000003036'))
val1, cnt1 = certify(F('0.071019'), F('0.56922'), L, b, R, q, F('0.0000000285'), F('0.8315'))
assert val1 > F('0.071150') and 8*F('0.071150') < F('0.56922')
val2, cnt2 = certify(F('0.071150'), F('0.569216'), L, b, R, q, F('0.0000000275'), F('0.8312'))
assert val2 > F('0.071151') and 8*F('0.071151') < F('0.569216')
print(f'Certified: g0={float(g0):.8f}, Pass 1={float(val1):.8f} ({cnt1} ivs), Pass 2={float(val2):.8f} ({cnt2} ivs)')
```

## Dead ends

1. **Smooth / higher-power radial test functions $\phi(t) = (T - t)_+^p$ ($p > 1$) and $\phi(t) = e^{-\alpha t}$:** Because the 8-dimensional ball volume grows as $T^4$, smoothing the ramp increases $\int_{\mathbb{R}^8} \phi(|x|^2)\,dx$ much faster than it reduces the tail error $510 e$. Numerically, $p = 1.25, 1.5, 2.0, 2.5, 3.0$ and $e^{-\alpha t}$ all degrade monotonically from $0.071147$ ($p=1$, without $2V$ cap) down to Liu's $0.0710198$ ($p \ge 2.5$ or exponential).
2. **Multi-threshold ramps $\sum_j q_j (T_j - t)_+$:** Adding a second threshold $T_2 \approx 2.95$ with small weight $q_2 \approx 9 \times 10^{-8}$ improves the numerical optimum only from $0.0711519$ to $0.0711535$ ($+1.6 \times 10^{-6}$), while pushing $T_2/4 > 8L$ and complicating unimodality of $B(z)$. We opted for the cleaner single-threshold proof with $R^2 \le 8L$.
3. **Pointwise separation $(T - (2h_c - Z_c)^2 - |X_\perp|^2)_+ \ge (T - (2h_c - Z_c)^2)_+ - |X_\perp|^2$:** While valid without assuming any conditional structure on $|X_\perp|^2 \mid Z_c$, subtracting $\mathbb{E}|X_\perp|^2 = 7g$ still zeroes out the lower bound for $h_c \ge 0.835$, yielding only a $< 10^{-3}$ gain on $P(h)$ near $h = 0.82$.
4. **Facet-area boundary constraint $a(h_c) = 16 v_c / h_c$ in Claim 2:** The extremal truncated density $a_0(t) \propto (1 - (1-r)t/h)^7$ already has $a_0(h) \approx 0.14$ at $h \approx 0.73$, corresponding to $v_c \approx 0.0064 > 1/510 \approx 0.0020$, so a typical facet volume does not further constrain $a_0$.
5. **Gap to $G(E_8) \approx 0.0716821$:** Circular-cone radial averaging still loses the polyhedral shape of $E_8$'s 240 Voronoi facets, and the parity-class inequality uses only the two lattice candidates $\{0, 2v_c\} \subset 2\Lambda$ per coset. Closing the remaining $5.3 \times 10^{-4}$ gap requires non-circular facet geometry or multi-vector lattice interactions.

## References

- Prior attempt consulted and audited: `attempts/optimal-lattice-quantizer-e8/2026-12-12-codex-new-r1-d.md`.
- Problem statement: `problems/optimal-lattice-quantizer-e8.md`.
- J. H. Conway and N. J. A. Sloane, "Voronoi regions of lattices, second moments of polytopes, and quantization," *IEEE Trans. Inf. Theory*, 1982.
- T. Liu, "Optimality of the $D_4$ lattice quantizer," arXiv:2611.00100, 2026 (preprint, unrefereed).
- E. Agrell and B. Allen, "On the best lattice quantizers," *IEEE Trans. Inf. Theory*, 2023.
- Novelty check: We checked `problems/optimal-lattice-quantizer-e8.md`, `2026-12-12-codex-new-r1-d.md`, and web search results on Liu (arXiv:2611.00100). Neither the height-dependent slice-concavity bound using $|u_c \cdot X| \le h_c$ nor the exact doubled-cell cap identity $\Delta_T(h)$ appears in those sources; both strictly improve the parity-coupled bound of `2026-12-12-codex-new-r1-d.md`.

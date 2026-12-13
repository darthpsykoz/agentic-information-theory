---
problem: sphere-packing-density-exponent
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

I conduct a complete line-by-line audit of `2026-12-12-codex-new-r1-c.md`, verifying that all inequalities, edge cases, and limit transfers in Claims 1–3 are mathematically sound for all $n \ge 2$ and $0 < s < 1/\sqrt{2}$ (and in fact $0 < s < 1$). I then prove a strictly sharper finite-$n$ reverse comparison replacing the full circumscribed cap ball with the exact half-ball / spherical-cap volume (eliminating the $2^{1/n}$ shift inside $F$), optimizing the radial cutoff $t$ directly, and sharpening the latitude-projection loss from $4(1+4n)$ to $\min\bigl(4(1 + \frac{4q n}{\sqrt{2\pi}}),\, O(1/s)\bigr)$, while proving that the asymptotic function $F(d,s)$ is **invariant** under optimizing the absorption weight $\alpha \in (0,1)$ and is the **exact asymptotic limit** of any single-sphere cutoff eviction-cap argument. Finally, I analyze the comparison at both endpoints ($d = 1/2$ Minkowski and $d = d_{\mathrm{KL}}, d_{\mathrm{CE}}$), showing that Claim 3's fixed-angle Minkowski criterion is vacuous for all $\theta \ge 51.075^\circ$ (including the kissing angle $\theta = 60^\circ$), that any Euclidean upper bound $c_+ \le c_0 < c_{\mathrm{KL}}$ automatically beats the Kabatiansky–Levenshtein spherical-code bound for small angles $0 < \theta < \theta_{\mathrm{crit}}(c_0)$, and clarifying why the reverse bound applies to periodic/general packings ($\Delta_n^{\mathrm{per}} = \Delta_n$) but not directly to lattice packings ($\Delta_n^{\mathrm{lat}}$).

## Approach

Audit every step of the projection-plus-torus-eviction argument in `2026-12-12-codex-new-r1-c.md`, then examine every slack point in the geometry: (i) the $S^n$ marginal normalization $Z_n$, (ii) single equatorial band vs. periodic latitude bands, (iii) half-ball, elementary spherical-cap, and exact lune volumes for $|B(x_i, 2a) \setminus B_R|$, (iv) optimization over the absorption fraction $\alpha \in (0,1)$ / radial cutoff $t \in [0,1)$, and (v) the transfer between Euclidean packing density and spherical-code rate at both known bounds.

## Claims

Keep the notation of `2026-12-12-codex-new-r1-c.md`: $s = \sin(\theta/2) \in (0, 1/\sqrt{2})$, $M(n+1,\theta)$ the maximum size of a spherical code on $S^n \subset \mathbb{R}^{n+1}$ with chord distances $\ge 2s$, $D_n = \Delta_n^{1/n}$, $B_n(s) = s M(n+1,\theta)^{1/n}$, $q = \sqrt{1 - 1/n}$, $a = qs$, and
$$
F(d, s) = d\sqrt{1 + 4s^2 + 4s\sqrt{1 - (2d)^{-2}}} \qquad (d \ge 1/2).
$$
Let $Z_n = \int_{-1}^1 (1 - h^2)^{(n-2)/2}\,dh = \sqrt{\pi}\,\Gamma(n/2)/\Gamma((n+1)/2)$, $v_n = \mathrm{vol}(B_1^n)$, and $\kappa_n(t) = |\{z \in B_1^n : u \cdot z > t\}|/v_n = \frac{1}{2} I_{1-t^2}(\frac{n+1}{2}, \frac{1}{2})$ be the normalized spherical-cap volume fraction for $t \in [0, 1)$.

1. **[proved]** **Audit of `2026-12-12-codex-new-r1-c.md`.** Every inequality and edge case ($n = 2$, $h \to 1^-$, $x = 0$, torus wraparound $L > 2 + 4a$, maximum vs. maximal torus packing, limit order, and $s_n \to 0$ uniformity) in Claims 1, 2, and 3 of `2026-12-12-codex-new-r1-c.md` is valid without correction.
2. **[proved]** **Sharpened finite-$n$ reverse comparison.** For all $n \ge 2$ and $0 < s < 1/\sqrt{2}$, define the retention probability
   $$
   p_n(s) := \max\!\left(\frac{1}{4\bigl(1 + \frac{4q n}{\sqrt{2\pi}}\bigr)},\; \frac{2s}{Z_n\sqrt{n}}\left(1 - \frac{s^2}{n}\right)^{(n-2)/2}\right),
   $$
   and the elementary cap bound $\tilde\kappa_n(t) := \min\!\left(\frac{1}{2},\; \frac{v_{n-1}}{v_n}\frac{\sqrt{1-t^2}}{(n+1)t}\right)(1 - t^2)^{n/2}$ (with $\tilde\kappa_n(0) = \frac{1}{2}$). Then $\kappa_n(t) \le \tilde\kappa_n(t) \le \frac{1}{2}(1-t^2)^{n/2}$, and
   $$
   B_n(s) \le \frac{p_n(s)^{-1/n}}{q} \inf_{\substack{t \in [0,1) \\ 2^n \Delta_n \kappa_n(t) < 1}} \frac{D_n \sqrt{1 + 4a^2 + 4at}}{\bigl(1 - 2^n \Delta_n \kappa_n(t)\bigr)^{1/n}}
   \le \frac{p_n(s)^{-1/n}}{q} \cdot 2^{1/n} F(D_n, qs).
   $$
   The same chain holds with $\tilde\kappa_n(t)$ in place of $\kappa_n(t)$, and every bound in this chain is strictly smaller than the bound $[4(1+4n)]^{1/n} q^{-1} F(2^{1/n}D_n, s)$ of `2026-12-12-codex-new-r1-c.md` Claim 1 for all $n \ge 2$ and $0 < s < 1/\sqrt{2}$. Moreover, for fixed $s$, $p_n(s)^{-1/n} = 1 + O_s(1/n)$ (removing the $(\log n)/n$ penalty), while remaining uniform as $s \downarrow 0$ with $p_n(s)^{-1/n} \le [4(1 + 4n/\sqrt{2\pi})]^{1/n}$.
3. **[proved]** **Asymptotic invariance and optimality of $F(d, s)$ for single-sphere eviction-cap bounds.** Replacing the fixed absorption weight $1/2$ by an optimized $\alpha \in (0,1)$, or replacing the circumscribed ball by the exact spherical cap $K(t)$ or the exact lune $E(u, R) = \{z \in B_1^n : |u + 2az| > R\}$, leaves the asymptotic reverse comparison function $F(d, s)$ unchanged as $n \to \infty$: any bound of the form $m v_n a^n \le \Delta_n(v_n R^n + m |B(u, 2a) \setminus B_R|)$ yields $\liminf_{n \to \infty} m^{1/n} a \le F(D_n, a)$ at best.
4. **[proved]** **Two-end quantitative transfer (Minkowski end & KL/Cohn–Elkies end) and lattice vs. periodic scope.**
   - *(a) Vacuity window at the Minkowski end:* Let $c_{\mathrm{KL}} = -0.59905577\ldots$ ($d_{\mathrm{KL}} = 2^{c_{\mathrm{KL}}} \approx 0.660186$) be the Kabatiansky–Levenshtein packing exponent. By the Kabatiansky–Levenshtein / Cohn–Zhao slice-monotonicity bound $B_+(s) \le d_{\mathrm{KL}}$ for all $0 < s \le \sin(\theta^*/2)$ ($\theta^* \approx 62.997^\circ$), the Claim 3 Minkowski-beating criterion $R_{\mathrm{sph}}^-(\theta) > \frac{1}{2}\log_2(1 + \frac{1}{4\sin^2(\theta/2)})$ cannot be satisfied for any $\theta \ge \theta_{\mathrm{vac}} := 2\arcsin\!\sqrt{(2^{2(1+c_{\mathrm{KL}})} - 1)/4} \approx 51.0745^\circ$ (in particular, it is vacuous at the kissing angle $\theta = 60^\circ$, where it demands $R_{\mathrm{sph}}^-(\pi/3) > 0.5$ whereas $R_{\mathrm{KL}}(\pi/3) \approx 0.40141$).
   - *(b) Reverse transfer at the KL / Cohn–Elkies end:* Any Euclidean sphere-packing upper bound $c_+ \le c_0 < c_{\mathrm{KL}}$ (i.e., $D_+ \le d_0 < d_{\mathrm{KL}}$) automatically yields a strictly stronger spherical-code upper bound $R_{\mathrm{sph}}^+(\theta) \le \log_2(F(d_0, s)/s) < -\log_2 s + c_{\mathrm{KL}}$ for all $0 < \theta < \theta_{\mathrm{crit}}(d_0)$, where $F(d_0, \sin(\theta_{\mathrm{crit}}/2)) = d_{\mathrm{KL}}$. For the reported asymptotic Cohn–Elkies LP bound $d_{\mathrm{CE}} = \sqrt{e/(2\pi)}$ ($c_{\mathrm{CE}} \approx -0.604401$), $\theta_{\mathrm{crit}}(d_{\mathrm{CE}}) \approx 0.3265^\circ$.
   - *(c) Periodic vs. lattice scope:* The torus-eviction inequality holds directly with $\Delta_n^{\mathrm{per}}$ (and hence $\Delta_n = \Delta_n^{\mathrm{per}}$), giving $D_n^{\mathrm{lat}} \le D_n^{\mathrm{per}} = D_n \le B_n(s) \le (1 + o(1)) F(D_n^{\mathrm{per}}, s)$, but does **not** directly yield a reverse inequality with $D_n^{\mathrm{lat}}$, because evicting and inserting a non-lattice cluster breaks additive subgroup closure.

## Details

### Claim 1 (Line-by-line audit of `2026-12-12-codex-new-r1-c.md`)

1. **Forward lift ($D_n \le B_n(s)$):** Scaling a packing of upper density $\delta$ to ball radius $s$, along radii $L_k \to \infty$ realizing the $\limsup$, at least $(\delta - o(1))(L_k/s)^n$ centers lie in $B_{L_k + s}$. For $y \sim \mathrm{Unif}(B_{L_k+s+1})$, each such center $c$ satisfies $B(c,1) \subset B_{L_k+s+1}$, so $\mathbb{E}[|C \cap B(y,1)|] \ge (\delta - o(1))s^{-n} (L_k/(L_k+s+1))^n = (\delta - o(1))s^{-n}$. Recentering gives points $x_i$ with $|x_i| < 1$ and $|x_i - x_j| \ge 2s$; the lift $x \mapsto (x, \sqrt{1 - |x|^2}) \in S^n$ does not decrease Euclidean distances. Valid for all $n \ge 1$ and $0 < s < 1$.
2. **Surface-measure normalization on $S^n$:** The marginal density of $h = x_{n+1}$ on $[-1, 1]$ is $(1 - h^2)^{(n-2)/2}/Z_n$. For $n \ge 2$, $(n-2)/2 \ge 0$, so $(1 - h^2)^{(n-2)/2}$ is nonincreasing in $|h|$ and $\le 1$. Restricting to $[-1/\sqrt{n}, 1/\sqrt{n}]$ gives $Z_n \ge \frac{2}{\sqrt{n}}(1 - 1/n)^{(n-2)/2}$. Using $\ln(1 - x) \ge -x/(1-x)$ at $x = 1/n$ gives $\frac{n-2}{2}\ln(1 - 1/n) \ge -\frac{n-2}{2(n-1)} > -1/2$, so $2(1 - 1/n)^{(n-2)/2} > 2e^{-1/2} \approx 1.213 > 1$ for all $n \ge 2$ (including $n = 2$, where $Z_2 = 2 > 1/\sqrt{2}$). Thus $\Pr(0 \le h < 1/(4\sqrt{n})) \le \frac{1/(4\sqrt{n})}{Z_n} \le \frac{1}{4}$, hence $\Pr(h \ge 1/(4\sqrt{n})) \ge \frac{1}{2} - \frac{1}{4} = \frac{1}{4}$.
3. **Periodic latitude bands and projection:** With width $w = 2s/\sqrt{n}$ and gap $g = 8s\sqrt{n}$, the period is $P = w + g = \frac{2s}{\sqrt{n}}(1 + 4n)$. For an independent uniform phase $\phi \in [0, P)$, $\Pr_\phi(h \in I_\phi) = w/P = 1/(1 + 4n)$ holds identically even when $P > 1$. Combining with the independent uniform rotation yields expected retained count $\ge M(n+1,\theta)/[4(1+4n)]$. Within one interval, $|h_1 - h_2| \le 2s/\sqrt{n}$ gives $|x_1 - x_2|^2 \ge 4s^2(1 - 1/n) = 4a^2$. Across distinct intervals with $1/(4\sqrt{n}) \le h_1 < h_2 \le 1$, $h_2 - h_1 \ge 8s\sqrt{n}$; since $g(h) = \sqrt{1 - h^2}$ is continuous on $[h_1, h_2]$ and differentiable on $(h_1, h_2)$ with $|g'(\xi)| = \xi/\sqrt{1-\xi^2} > \xi > 1/(4\sqrt{n})$ (the endpoint $h_2 = 1$ causes no issue by the Mean Value Theorem), $|x_1| - |x_2| \ge \frac{1}{4\sqrt{n}} \cdot 8s\sqrt{n} = 2s > 2a$.
4. **Torus eviction and wraparound:** Let $U = \bigcup_{i=1}^m B(x_i, 2a)$ with $x_i \in \overline{B}_1$. For any $u_1, u_2 \in U$, $|u_1 - u_2| < 2 + 4a < L$, so the torus quotient map $\pi : \mathbb{R}^n \to \mathbb{T}_L = (\mathbb{R}/L\mathbb{Z})^n$ is injective on $U$ (hence $\mathrm{vol}_{\mathbb{T}_L}(\pi(U)) = |U|$) and preserves the separation $\ge 2a$ within the cluster (for $k \ne 0$, $|x_i - x_j + Lk| \ge L - 2 > 4a > 2a$). Because the number of disjoint radius-$a$ balls in $\mathbb{T}_L$ is bounded by $L^n/(v_n a^n)$, a maximum-size packing $P_{\mathrm{old}}$ of size $N$ exists, satisfies $N v_n a^n / L^n \le \Delta_n^{\mathrm{per}} \le \Delta_n$, and by maximality its open $2a$-balls cover $\mathbb{T}_L$ (giving $\Delta_n \ge 2^{-n}$). Any surviving center $p \in P_{\mathrm{old}} \setminus \pi(t + U)$ has torus distance $\ge 2a$ from every $\pi(t + x_i)$, so replacing $P_{\mathrm{old}} \cap \pi(t + U)$ with $\pi(t + C)$ is a valid packing; optimality gives $|P_{\mathrm{old}} \cap \pi(t + U)| \ge m$ for all $t \in \mathbb{T}_L$, and averaging over $t$ gives $m v_n a^n \le \Delta_n |U|$.
5. **Outer cap bound and Claim 1–3 algebra:** With $t = \sqrt{1 - (2^{n+1}\Delta_n)^{-2/n}} \in (0, 1)$ (well-defined since $2^{n+1}\Delta_n \ge 2$) and $R^2 = 1 + 4a^2 + 4at$, $|x + 2az| > R$ with $|x| \le 1, |z| < 1$ implies $x \cdot z > t$ (impossible for $x = 0$). For $x \ne 0$, letting $u = x/|x|$, $u \cdot z \ge x \cdot z > t$, so $|z - tu|^2 = |z|^2 - 2t(u \cdot z) + t^2 < 1 - t^2$. Hence $|U| \le v_n R^n + m v_n (2a)^n (1-t^2)^{n/2}$, and substituting $(1-t^2)^{n/2} = (2^{n+1}\Delta_n)^{-1}$ absorbs exactly $\frac{1}{2} m v_n a^n$, yielding Claim 1. In Claim 2, $D_n \in [1/2, 1]$ lies in a compact interval where $F(\cdot, s)$ is uniformly continuous and strictly increasing, justifying separate $\limsup/\liminf$ limits and the uniform bound $1 \le \sqrt{1 + 4s_n^2 + 4s_n t_n} \le 1 + 2s_n$ for $s_n \to 0$. In Claim 3, boundedness of $B_n(s)$ ensures $\frac{1}{n+1}\log_2 M(n+1,\theta)$ has the same $\liminf/\limsup$ as $\frac{1}{n}\log_2 M(n+1,\theta)$. All steps pass audit cleanly.

### Claim 2 (Sharpened finite-$n$ reverse comparison)

1. **Improved surface-measure normalization:** By Wendel's inequality $\Gamma(x + \frac{1}{2})/\Gamma(x) \le \sqrt{x}$ at $x = n/2$,
   $$
   Z_n = \frac{\sqrt{\pi}\,\Gamma(n/2)}{\Gamma((n+1)/2)} \ge \sqrt{\frac{2\pi}{n}} \qquad \forall n \ge 2.
   $$
   (For the upper bound needed in the single-band estimate, Gautschi's inequality gives $Z_n \le \sqrt{2\pi/(n-1)}$.)
2. **Optimized periodic latitude bands vs. single equatorial band:**
   - *Periodic bands:* Retain heights $h \ge h_0 = c_0/\sqrt{n}$ in periodic intervals of width $w = 2s/\sqrt{n}$ separated by gaps $g = 2qs\sqrt{n}/c_0$ (sufficient for across-interval separation $\ge 2a = 2qs$, since $|g'(\xi)| > \xi \ge h_0$). Then $\Pr(h \ge h_0) \ge \frac{1}{2} - \frac{h_0}{Z_n} \ge \frac{1}{2} - \frac{c_0}{\sqrt{2\pi}}$, and the periodic fraction is $(1 + qn/c_0)^{-1}$. Maximizing $c_0(\frac{1}{2} - \frac{c_0}{\sqrt{2\pi}})$ gives $c_0 = \frac{\sqrt{2\pi}}{4}$, yielding retention probability $\ge \frac{1}{4}(1 + \frac{4qn}{\sqrt{2\pi}})^{-1}$ (reducing the denominator from $16n + 4$ to $\approx 6.383\,qn + 4$). Note that varying the width parameter $w = 2s\delta/\sqrt{n}$ minimizes $\frac{(n/\delta)^{1/n}}{\sqrt{1-\delta^2/n}} = \exp\bigl(\frac{\ln n - \ln\delta + \delta^2/2}{n} + O(n^{-2})\bigr)$ at $\delta = 1$, so $q = \sqrt{1 - 1/n}$ is already asymptotically optimal.
   - *Single equatorial band:* Alternatively, keep only $h \in [-s/\sqrt{n}, s/\sqrt{n}]$ (valid since $s/\sqrt{n} < 1$). All pairs have $|h_1 - h_2| \le 2s/\sqrt{n}$, hence $|x_1 - x_2| \ge 2qs$, with retention probability
     $$
     \Pr(|h| \le s/\sqrt{n}) = \frac{2}{Z_n}\int_0^{s/\sqrt{n}} (1 - h^2)^{(n-2)/2}\,dh \ge \frac{2s}{Z_n\sqrt{n}}\left(1 - \frac{s^2}{n}\right)^{(n-2)/2} = \Omega(s).
     $$
   Taking the better of the two yields $m \ge p_n(s) M(n+1,\theta)$.
3. **Half-ball and exact spherical-cap outer volume:** For $x \in \overline{B}_1 \setminus \{0\}$, $u = x/|x|$, and $t \in [0, 1)$, if $|z| < 1$ and $|x + 2az| > R = \sqrt{1 + 4a^2 + 4at}$, then $u \cdot z > t$, so $z$ lies in the spherical cap $K(u, t) = \{z \in B_1^n : u \cdot z > t\}$. Notice $K(u, t)$ is contained in the **upper half-ball** $\{z \in B(tu, \sqrt{1 - t^2}) : u \cdot z > t\}$ of volume $\frac{1}{2}v_n(1 - t^2)^{n/2}$, and for $t > 0$ satisfies the one-line elementary bound
   $$
   |K(u, t)| = v_{n-1}\int_t^1 (1 - y^2)^{(n-1)/2}\,dy \le \frac{v_{n-1}}{t}\int_t^1 y(1 - y^2)^{(n-1)/2}\,dy = v_{n-1}\frac{(1 - t^2)^{(n+1)/2}}{(n+1)t}.
   $$
   Therefore $|K(u, t)|/v_n = \kappa_n(t) \le \tilde\kappa_n(t) \le \frac{1}{2}(1-t^2)^{n/2}$. Plugging $|U| \le v_n R^n + m (2a)^n v_n \kappa_n(t)$ into $m v_n a^n \le \Delta_n |U|$ yields, for every $t \in [0, 1)$ with $2^n \Delta_n \kappa_n(t) < 1$,
   $$
   \bigl(1 - 2^n \Delta_n \kappa_n(t)\bigr) m a^n \le \Delta_n (1 + 4a^2 + 4at)^{n/2}.
   $$
   Taking $n$-th roots and substituting $m \ge p_n(s) M(n+1, \theta)$ gives the infimum bound in Claim 2. Using the half-ball upper bound $\kappa_n(t) \le \frac{1}{2}(1 - t^2)^{n/2}$ at $t = \sqrt{1 - (2D_n)^{-2}}$ (so $2^n \Delta_n \cdot \frac{1}{2}(1 - t^2)^{n/2} = \frac{1}{2}$, valid since $2D_n \ge 1$) gives $m a^n \le 2\Delta_n (1 + 4a^2 + 4a\sqrt{1 - (2D_n)^{-2}})^{n/2}$, hence $B_n(s) \le p_n(s)^{-1/n} q^{-1} 2^{1/n} F(D_n, qs)$. Since $2^{1/n} F(D_n, qs) < 2^{1/n} F(D_n, s) < F(2^{1/n} D_n, s)$ and $p_n(s)^{-1} < 4(1 + 4n)$, this strictly improves `codex` Claim 1 for every $n \ge 2$ and $0 < s < 1/\sqrt{2}$.

### Claim 3 (Asymptotic invariance and optimality of $F(d,s)$)

1. **Invariance under absorption weight $\alpha \in (0,1)$:** In the half-ball bound, setting $\frac{1}{2}(1-t^2)^{n/2} = \alpha/(2^n \Delta_n)$ yields $m^{1/n} a \le (1-\alpha)^{-1/n} D_n \sqrt{1 + 4a^2 + 4a\sqrt{1 - (2\alpha^{-1/n}D_n)^{-2}}}$. If $\alpha_n^{1/n} \to \beta \in (0,1)$, the inner square root strictly increases; if $(1-\alpha_n)^{1/n} \to \beta \in (0,1)$, the outer factor strictly increases by $1/\beta > 1$. Only sequences with $\alpha_n^{1/n} \to 1$ and $(1-\alpha_n)^{1/n} \to 1$ achieve the minimum, which equals $F(D_n, a)$.
2. **Exact lune / cap exponential rate:** For $|x| = 1$, $E(u, R) = \{z \in B_1^n : u \cdot z > t + a(1 - |z|^2)\}$ is strictly smaller than $K(u, t)$, with normalized volume
   $$
   \lambda_n(a, t) := \frac{|E(u, R)|}{v_n} = \frac{v_{n-1}}{v_n}\int_t^1 \!\left[(1 - y^2)^{(n-1)/2} - \max\!\left(0,\, 1 - y^2 - \frac{y-t}{a}\right)^{(n-1)/2}\right]dy.
   $$
   For fixed $t \in (0, 1)$ and $a > 0$, setting $y = t + \tau/n$ gives $1 - y^2 = (1-t^2)(1 - \frac{2t\tau}{n(1-t^2)} + O(n^{-2}))$ and $1 - \bigl(1 - \frac{\tau}{na(1-t^2)}\bigr)^{(n-1)/2} \to 1 - e^{-\tau/(2a(1-t^2))}$, so $\lambda_n(a, t) = \Theta_{a,t}(n^{-1/2}) (1 - t^2)^{n/2}$ has the **exact same exponential rate** $(1 - t^2)^{n/2}$ as $\kappa_n(t)$ and the half-ball. Consequently, the absorption constraint $2^n \Delta_n \lambda_n(a, t) < 1$ forces $\sqrt{1 - t^2} \le (2D_n)^{-1} + o(1)$, i.e., $t \ge \sqrt{1 - (2D_n)^{-2}} - o(1)$, so $R \ge \sqrt{1 + 4a^2 + 4a\sqrt{1 - (2D_n)^{-2}}} - o(1)$. Thus $F(d,s)$ cannot be improved asymptotically by refining the cap/lune volume estimate alone.

### Claim 4 (Two-end analysis and lattice vs. periodic scope)

- **(a) Minkowski end:** By the Kabatiansky–Levenshtein (1978) / Cohn–Zhao (2014, Prop. 2.1) latitude-slice bound, $B_+(s)$ is nondecreasing on $(0, 1/\sqrt{2}]$, so for all $0 < \theta \le \theta^* \approx 62.9970^\circ$ ($s \le \sin(\theta^*/2)$), $R_{\mathrm{sph}}^+(\theta) \le R_{\mathrm{KL2}}(\theta) := -\log_2 s + c_{\mathrm{KL}}$ with $c_{\mathrm{KL}} \approx -0.59905577$. Claim 3's Minkowski-beating threshold $\frac{1}{2}\log_2(1 + \frac{1}{4s^2}) = -\log_2 s + \frac{1}{2}\log_2(1 + 4s^2) - 1$ exceeds $R_{\mathrm{KL2}}(\theta)$ whenever $\frac{1}{2}\log_2(1 + 4s^2) - 1 \ge c_{\mathrm{KL}}$, i.e., $s \ge \frac{1}{2}\sqrt{2^{2(1+c_{\mathrm{KL}})} - 1} \approx 0.431098$ ($\theta \ge 51.0745^\circ$). Above $\theta^*$, $R_{\mathrm{KL}}(\theta)$ is even smaller, so Claim 3 is unattainable for all $\theta \in [51.0745^\circ, 90^\circ)$ — in particular at $\theta = 60^\circ$.
- **(b) KL / Cohn–Elkies end:** The raw Kabatiansky–Levenshtein LP bound satisfies $s \cdot 2^{R_{\mathrm{KL}}(\theta)} \to e/4 \approx 0.67957$ as $\theta \downarrow 0$, whereas the slice-monotonicity bound KL2 already sharpens this to $d_{\mathrm{KL}} \approx 0.66019$ for all $\theta \le 62.997^\circ$. Because $F(d_0, s) \to d_0$ as $s \downarrow 0$, any Euclidean upper bound $D_+ \le d_0 < d_{\mathrm{KL}}$ transfers via Claim 2 ($B_+(s) \le F(D_+, s)$) to give $B_+(s) \le F(d_0, s) < d_{\mathrm{KL}}$ for all $0 < s < s_{\mathrm{crit}}(d_0)$, beating KL2 on spherical codes. Numerically, at $d_{\mathrm{CE}} = \sqrt{e/(2\pi)} \approx 0.657745$, $s_{\mathrm{crit}} \approx 0.002849$ ($\theta_{\mathrm{crit}} \approx 0.3265^\circ$).
- **(c) Periodic vs. lattice:** The periodic lift of a maximum torus packing of radius $a$ has density $N v_n a^n / L^n \le \Delta_n^{\mathrm{per}} \le \Delta_n$, so Claim 2 bounds $B_n(s)$ in terms of $D_n^{\mathrm{per}} = (\Delta_n^{\mathrm{per}})^{1/n}$. Since evicting $P_{\mathrm{old}} \cap \pi(t + U)$ and inserting $\pi(t + C)$ destroys lattice additivity, the proof does not yield $B_n(s) \le (1 + o(1)) F(D_n^{\mathrm{lat}}, s)$. (Indeed, a two-sided equivalence with $D_n^{\mathrm{lat}}$ would immediately settle the open question $c_\pm^{\mathrm{lat}} = c_\pm$.)

## Verification

All inequalities, cap/lune comparisons, finite-$n$ numerical improvements, and crossover angles are independently verified by [`code/verify_audit_and_extensions.py`](code/verify_audit_and_extensions.py), which exits with code 0 and zero warnings. Sample finite-$n$ comparisons of $B_n(s)$ upper bounds:

| Case | $s$ | $D_n$ | `codex` Claim 1 | Claim 2 (half-ball) | Claim 2 (opt-elem) | Claim 2 (opt-cap) | Asymp. $F(D_n, s)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $n=2$ (hexagonal) | $0.25$ | $0.9523$ | $16.86719$ | $5.95276$ | $4.33180$ | $4.33176$ | $1.38039$ |
| $n=8$ ($E_8$) | $0.50$ | $0.8424$ | $3.46758$ | $2.05783$ | $1.91081$ | $1.90971$ | $1.60054$ |
| $n=24$ (Leech) | $0.25$ | $0.7707$ | $1.47879$ | $1.22290$ | $1.19066$ | $1.19047$ | $1.09295$ |
| $n=100$ (KL-like) | $0.10$ | $0.6600$ | $0.82100$ | $0.78094$ | $0.77554$ | $0.77553$ | $0.75283$ |
| $n=100$ (tiny $s$) | $10^{-4}$ | $0.6600$ | $0.71919$ | $0.71260$ | $0.70769$ | $0.70769$ | $0.66009$ |

## Dead ends

1. **Direct spherical-cap projection without latitude slicing:** Projecting a spherical cap $C_\phi \subset S^n$ of angular radius $\phi$ directly onto $\mathbb{R}^n$ preserves pairwise distances up to $\cos\phi$ (since $|h_1 - h_2| \le |p_1 - p_2|\sin\phi$), yielding $B_+(s) \le \frac{1}{\cos\phi} F(D_+, s\cot\phi)$. However, $\frac{1}{\cos^2\phi} > 1$ and $\frac{4s^2}{\sin^2\phi} > 4s^2$ simultaneously, so this is strictly worse than $F(D_+, s)$ for every $\phi \in (0, \pi/2)$.
2. **Nesting clusters inside an optimal radius-$(1+a)$ packing:** Placing a copy of an $m$-ball cluster inside each ball of a density-$\Delta_n$ packing of radius $1+a$ yields density $\Delta_n \cdot m a^n/(1+a)^n \le \Delta_n$, cancelling $\Delta_n$ and recovering only the trivial volume bound $m a^n \le (1+a)^n$.
3. **Evicting from a smaller-radius torus packing ($b < a$):** Inserting the radius-$a$ cluster into an optimal radius-$b$ packing ($b < a$) requires evicting only radius-$2b$ balls, giving $m^{1/n} \le (1+o(1)) F(D_n, b)/b$. Since $F(d, b)/b$ is strictly decreasing in $b$, this is strictly weaker than $b = a$.
4. **Beating $F(d, s)$ asymptotically via radial-shell/exact-lune estimates:** Subtracting the empty inner ball $B_{1-2a}$ removes only an exponentially negligible fraction $((1-2a)/R)^n$, and as proved in Claim 3, even the exact lune $E(u, R)$ has the same exponential decay $(1 - t^2)^{n/2}$ as the half-ball. Improving $F(d, s)$ asymptotically (e.g., closing the $\frac{3s^2}{2\ln 2}$ small-$s$ gap to Chabauty–Shannon–Wyner at $d = 1/2$) would require accounting for *multi-ball overlaps* among $B(x_i, 2a) \setminus B_R$, not sharper single-cap bounds.

## References

- Prior attempt audited: `attempts/sphere-packing-density-exponent/2026-12-12-codex-new-r1-c.md`.
- G. A. Kabatiansky and V. I. Levenshtein, "Bounds for packings on a sphere and in space," *Probl. Peredachi Inf.*, 14(1):3–25, 1978.
- H. Cohn and Y. Zhao, "Sphere packing bounds via spherical codes," *Duke Math. J.*, 163(10):1965–2002, 2014 (arXiv:1212.5966).
- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Ch. 1 (reported asymptotic Cohn–Elkies bound $c_+ \le -\frac{1}{2}\log_2(2\pi/e)$ used only as a benchmark input $d_{\mathrm{CE}}$ in Claim 4b; not independently verified here).
- N. Gargava, M. Gröbner, and M. Simkin, "A cyclotomic gluing construction for lattice sphere packings," arXiv:2610.12619, 2026 (verified via web search: gives $\Delta_n^{\mathrm{lat}} \gg n^2 \log\log n \cdot 2^{-n}$ for all large $n$, leaving $c_-^{\mathrm{lat}} \ge -1$ unchanged).

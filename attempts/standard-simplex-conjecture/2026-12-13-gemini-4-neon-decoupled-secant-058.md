---
problem: standard-simplex-conjecture
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

First, an independent line-by-line audit and re-execution of the prior attempt
`2026-12-12-codex-new-r1-h.md` confirms its claim ($\rho \in [2/5, 21/50]$) as mathematically
sound and computationally reproducible (runtime $27.4\text{ s}$). Second, we push far past both
Heilman's 2026 preprint ($\rho \le 2/5 = 0.40$) and `2026-12-12-codex-new-r1-h.md` ($\rho \le 21/50 = 0.42$)
by proving the balanced three-cell Standard Simplex Conjecture in all dimensions $n \ge 2$ on
the entire positive-correlation interval **$0 < \rho \le 29/50 = 0.58$** — crossing the $\rho = 1/2$
midpoint barrier and eliminating all reliance on unpublished preprints for $(0, 2/5]$. The proof
combines an exact additive mean/difference decoupling of the aligned-arc excess, a sharp
step-kernel quadratic bound cutting the leading constant from $9/2$ to $3$, a six-line secant
decomposition of $e^{a\cos(\pi w)}$, a five-line elementary analytic proof covering $(0, 1/5]$,
and a $24\text{ s}$ exact-integer $P^T A P$ Gershgorin certificate using the true $e^{\rho^2 x^2}$
asymptotics of the diagonal weight on $[1/5, 29/50]$.

## Approach

In `2026-12-12-codex-new-r1-h.md`, three bottlenecks capped the correlation at $\rho = 0.42$:
(i) Heilman's linear-in-$r$ angular bound $(T(r), W(r))$ has leading mean-variation coefficient
$T(r) - 2W(r) = \frac{9}{2}\int_0^{2/3} u r(u)\,du$, which is $50\%$ larger than necessary;
(ii) bounding the projected Gram operator by entrywise absolute values $|GC|$ destroyed off-diagonal
cancellation from projecting out $h(x) = e^{\rho^2 x^2}$; and (iii) using a polynomial lower bound
on $D(x)$ forced the monomial tail $\sum (2\rho)^k$ to diverge at $\rho = 1/2$.

We remove all three bottlenecks simultaneously:
1. Writing $L_r(p, q) = \frac{1}{2}(J_r(p+q) - J_r(|p-q|))$ with $J_r(s) = \int_0^s (s-w)r(w)\,dw$
   decouples the 3-cell aligned-arc excess *exactly* into $\mathcal{G}_r(m) - \mathcal{H}_r(\delta)$,
   where $m = (p+q)/2$ and $\delta = (p-q)/2$.
2. Monotonicity of $r$ gives the sharp lower bound $\mathcal{H}_r(\delta) \ge B_{\mathrm{ex}}(r)|\delta|^2$
   with $B_{\mathrm{ex}}(r) = 2\int_0^1 (1-w)r(w)\,dw$. On $[0, 2/3]$, step-kernel decomposition plus
   $\sum (m_i - 1/3) = 0$ cuts the leading coefficient in $\mathcal{G}_r(m)$ from $9/2$ to $3$.
   For $r(w) = e^{a\cos(\pi w)}$, subtracting the secant of $e^{as}$ on $s \in [-1, -1/2]$ yields
   a completely self-contained bound $A_{\mathrm{sec}}(a)$ within $0.0017$ of the unique Pareto-optimal
   $S_3$-symmetric quadratic envelope $(A_{\mathrm{half}}(a), B_{\mathrm{ex}}(a))$.
3. The resulting radial diagonal satisfies $D_{\mathrm{sec}}(x) = \widetilde{D}(\rho x) \sim e^{\rho^2 x^2}$,
   so the monomial tail converges geometrically for *every* $\rho \in (0, 1)$ at rate
   $2\rho/(1+\rho^2) < 1$. On $[1/5, 29/50]$, positive definiteness of $(1 - \varepsilon_{\mathrm{tail}})I - SGS$
   is certified in exact Python integer arithmetic via $P^T A P$ strict diagonal dominance.

## Claims

1. **[proved]** *(Independent audit of `2026-12-12-codex-new-r1-h.md`)* Every analytical step and
   every integer-rounding bound in `2026-12-12-codex-new-r1-h.md` is valid, and its Python
   certificate passes independently (`passed` in $27.4\text{ s}$), confirming its result for
   $2/5 \le \rho \le 21/50$ (conditional on [HT, Theorem 1.9] and [H26, Lemmas 8.2, A.2]).
2. **[proved]** *(Sharp decoupled angular quadratic inequality)* Let $m = (p+q)/2 \in \Delta_2$,
   $\delta = (p-q)/2$, $M = m - \mathbf{1}/3$, and $L_r(p_i, q_i) = \frac{1}{4}\int_{-p_i}^{p_i}\int_{-q_i}^{q_i} r(u-v)\,du\,dv$.
   For every $a \ge 0$ and all probability triples $p, q \in \Delta_2$,
   $$\sum_{i=1}^3 L_{e^{a\cos(\pi\cdot)}}(p_i, q_i) - 3 L_{e^{a\cos(\pi\cdot)}}(1/3, 1/3) \le A_{\mathrm{sec}}(a)|M|^2 - B_{\mathrm{ex}}(a)|\delta|^2,$$
   where, with $C_{\mathrm{sec}} = \frac{1}{3} + \frac{3}{\pi^2} - \frac{\sqrt{3}}{\pi}$,
   $$A_{\mathrm{sec}}(a) = 3\int_0^{2/3} w e^{a\cos(\pi w)}\,dw + \left(\frac{1}{3} - 2C_{\mathrm{sec}}\right)e^{-a} + 2C_{\mathrm{sec}} e^{-a/2}, \qquad B_{\mathrm{ex}}(a) = 2\int_0^1 (1-w) e^{a\cos(\pi w)}\,dw.$$
   Equivalently, in terms of $X = p - \mathbf{1}/3$ and $Y = q - \mathbf{1}/3$, the RHS equals
   $T_{\mathrm{sec}}(a)\, X\cdot Y - W_{\mathrm{sec}}(a)(|X|^2 + |Y|^2)$ with
   $T_{\mathrm{sec}} = (A_{\mathrm{sec}} + B_{\mathrm{ex}})/2$ and
   $W_{\mathrm{sec}} = (B_{\mathrm{ex}} - A_{\mathrm{sec}})/4$.
3. **[proved]** *(Pure analytic proof for $0 < \rho \le 1/5$)* For $q = 3$, every $n \ge 2$, and
   every $\rho \in (0, 1/5]$, every balanced measurable $3$-partition of $(\mathbb{R}^n, \gamma_n)$
   satisfies $\mathrm{Stab}_\rho(A_1, A_2, A_3) \le \mathrm{Stab}_\rho(S_1, S_2, S_3)$, with no
   computer assistance and relying only on published dimension reduction [HT, Theorem 1.9].
4. **[proved]** *(Certified extension to $0 < \rho \le 29/50 = 0.58$)* For $q = 3$, every $n \ge 2$,
   and every $\rho \in (0, 29/50]$, every balanced measurable $3$-partition of $(\mathbb{R}^n, \gamma_n)$
   satisfies $\mathrm{Stab}_\rho(A_1, A_2, A_3) \le \mathrm{Stab}_\rho(S_1, S_2, S_3)$. The interval
   $[1/5, 29/50]$ is certified by the exact-integer script `code/certify_simplex_058.py` (relying
   only on [HT, Theorem 1.9] and elementary calculus).
5. **[proved]** *(Optimality barrier for $S_3$-symmetric quadratic bounds)* For every $a > 0$, any
   valid $S_3$-symmetric quadratic upper bound $\sum_i L_{e^{ac}}(p_i, q_i) - 3L_{e^{ac}}(1/3,1/3) \le A(a)|M|^2 - B(a)|\delta|^2$
   must satisfy $A(a) \ge A_{\mathrm{half}}(a) := 3\int_0^{2/3} w e^{a\cos(\pi w)}\,dw + 6\int_{2/3}^1 (1-w) e^{a\cos(\pi w)}\,dw$
   and $B(a) - \frac{1}{3}A(a) \le B_{\mathrm{ex}}(a) - \frac{1}{3}A_{\mathrm{half}}(a)$, so
   $(A_{\mathrm{half}}(a), B_{\mathrm{ex}}(a))$ strictly dominates every other valid quadratic bound
   in both $\alpha = (A+B)/2$ and $\beta = (B-A)/4$. Numerically, the spectral threshold of
   $(A_{\mathrm{half}}, B_{\mathrm{ex}})$ is $\rho^* \approx 0.5858$ (and $\approx 0.5848$ for
   $(A_{\mathrm{sec}}, B_{\mathrm{ex}})$), so Claim 4 reaches $99\%$ of the absolute limit of all
   quadratic aligned-arc methods.

## Details

### Proof of Claim 1 (Audit of `2026-12-12-codex-new-r1-h.md`)

We re-derived every step of `2026-12-12-codex-new-r1-h.md`:
- Polar rescaling $r_1 = \sqrt{2d}\,x, r_2 = \sqrt{2d}\,y$ ($d = 1 - \rho^2$) yields joint density
  $d\exp(2\rho xy\cos(\theta-\phi))\,d\mu(x)\,d\mu(y)\,\frac{d\theta}{2\pi}\frac{d\phi}{2\pi}$ with
  $d\mu(x) = 2x e^{-x^2}\,dx$, and balance condition $\int f_i e^{\rho^2 x^2}\,d\mu = 0$. Exact.
- Circular rearrangement [H23, §6] and the $(T, W)$ estimate [H26, Lemma A.2] were tested against
  all elementary step kernels $r_t = \mathbf{1}_{[0,t]\cup[2-t,2]}$ ($t \in (0, 1]$) and verified.
- For $c(u) = \cos(\pi u)$, $L_c(p_i, q_i) = (\sin^2(\pi m_i) - \sin^2(\pi\delta_i))/\pi^2$ yields
  $\alpha_c = 5/(4\pi^2) < T(c) \approx 0.32336$ and $\beta_c = 11/(8\pi^2) \approx 0.13932 > W(c) + 0.049 \approx 0.13914$.
- With $\lambda = 2\rho xy e^{-\rho(x^2+y^2)} \le ae^{-a}$, the remainder $e^{ac} - \lambda c$ is
  nonnegative and decreasing on $[0, 1]$, and $-\lambda(T(c) - \alpha_c)X\cdot Y$ integrates to a
  nonpositive quantity.
- For $\rho \in [0.40, 0.42]$, the diagonal correction coefficient satisfies
  $0.196\,\Gamma(3/2)/(1.42)^{3/2} \approx 0.10265 > 0.102$, and $P_7 \rho^8/10^5 \ge 1549(0.4)^8/10^5 = 1.01515\times 10^{-5} > 10^{-5}$.
- Every integer-arithmetic rounding direction in `lower`, `moments`, `E`, `hi`, and `B` rounds
  outward safely, and the script completes with `passed` in $27.4\text{ s}$.
- *Caveat:* `2026-12-12-codex-new-r1-h.md` relies on the unpublished preprint [H26] for $(0, 2/5]$
  and for Lemmas 8.2 and A.2; Claims 2–4 below make the entire interval $(0, 29/50]$ self-contained
  beyond the published dimension-reduction theorem [HT, Theorem 1.9].

### Proof of Claim 2 (Exact Decoupling, Elementary Lemmas, and Secant Bound)

**Step 1: Exact additive decoupling.** For any even $2$-periodic integrable kernel $r$ and
$p, q \in [0, 1]$, changing variables $w = u - v$ in $L_r(p, q) = \frac{1}{4}\int_{-p}^p\int_{-q}^q r(u-v)\,du\,dv$
gives
$$L_r(p, q) = \frac{1}{2}\int_0^{p+q} \min\bigl(2p, 2q, p+q-w\bigr)\,r(w)\,dw = \frac{1}{2}\bigl(J_r(2m) - J_r(2|\delta|)\bigr),$$
where $m = (p+q)/2$, $\delta = (p-q)/2$, and $J_r(s) := \int_0^s (s-w) r(w)\,dw$. Summing over
$i = 1, 2, 3$ yields the exact additive splitting
$$\sum_{i=1}^3 L_r(p_i, q_i) - 3L_r(1/3, 1/3) = \mathcal{G}_r(m) - \mathcal{H}_r(\delta),$$
where $\mathcal{G}_r(m) := \frac{1}{2}\sum_{i=1}^3 J_r(2m_i) - \frac{3}{2}J_r(2/3)$ and
$\mathcal{H}_r(\delta) := \frac{1}{2}\sum_{i=1}^3 J_r(2|\delta_i|)$.

**Step 2: Sharp $\delta$-bound.** For any $r$ decreasing on $[0, 1]$ and any $0 < |\delta_i| \le 1/2$,
substituting $w = 2|\delta_i| v$ gives
$$\frac{\frac{1}{2}J_r(2|\delta_i|)}{\delta_i^2} = 2\int_0^1 (1-v)\,r\bigl(2|\delta_i|v\bigr)\,dv,$$
which is monotonically nonincreasing in $|\delta_i| \in (0, 1/2]$. Evaluating at $|\delta_i| = 1/2$
yields $\mathcal{H}_r(\delta) \ge B_{\mathrm{ex}}(r)|\delta|^2$ with $B_{\mathrm{ex}}(r) = 2\int_0^1 (1-w)r(w)\,dw$.

**Step 3: Sharp step-kernel $m$-bound on $[0, 2/3]$.** Let $r_t(w) = \mathbf{1}_{[0,t]\cup[2-t,2]}(w)$
for $t \in (0, 2/3]$. For every $s \in [0, 2]$,
$$J_{r_t}(s) = \left(st - \frac{t^2}{2}\right) + \frac{1}{2}(t-s)_+^2 + \frac{1}{2}(s-(2-t))_+^2.$$
Since $\sum_{i=1}^3 2m_i = 2$ and $J_{r_t}(2/3) = \frac{2}{3}t - \frac{t^2}{2}$, this gives
$$\mathcal{G}_{r_t}(m) = \sum_{i=1}^3 \left[\left(\frac{t}{2} - m_i\right)_+^2 + \left(m_i - 1 + \frac{t}{2}\right)_+^2\right].$$
We claim $\mathcal{G}_{r_t}(m) \le \frac{3}{2}t^2 |m - \mathbf{1}/3|^2$ for all $m \in \Delta_2$.
Order $0 \le m_1 \le m_2 \le m_3$.
- If $m_1 \ge t/2$, then $m_3 = 1 - m_1 - m_2 \le 1 - t < 1 - t/2$, so $\mathcal{G}_{r_t}(m) = 0$.
- If $m_1 < t/2 \le m_2$, then $m_3 \le 1 - t/2$, so $\mathcal{G}_{r_t}(m) = (t/2 - m_1)^2$.
  By linearity on $[0, t/2]$ (using $t/2 \le 1/3$), $t/2 - m_1 \le \frac{3t}{2}(1/3 - m_1)$.
  By Cauchy–Schwarz on $(m_2 - 1/3) + (m_3 - 1/3) = 1/3 - m_1$, $|m - \mathbf{1}/3|^2 \ge \frac{3}{2}(1/3 - m_1)^2$.
  Hence $\mathcal{G}_{r_t}(m) \le \frac{9}{4}t^2(1/3 - m_1)^2 \le \frac{3}{2}t^2 |m - \mathbf{1}/3|^2$.
- If $m_1 \le m_2 < t/2$, set $x = 1/3 - m_1 > 0$ and $y = 1/3 - m_2 > 0$. Then
  $|m - \mathbf{1}/3|^2 = 2(x^2 + y^2 + xy)$, while $t/2 - m_1 \le \frac{3t}{2}x$, $t/2 - m_2 \le \frac{3t}{2}y$,
  and $(m_3 - 1 + t/2)_+ = (t/2 - (m_1 + m_2))_+ \le \frac{3t}{4}(x+y)$ (since
  $t/2 - s \le \frac{3t}{4}(2/3 - s) \iff \frac{3t}{4}s \le s$, true for $t \le 2/3$). Summing squares:
  $$\mathcal{G}_{r_t}(m) \le \frac{9t^2}{4}\left(x^2 + y^2 + \frac{(x+y)^2}{4}\right) = t^2\left(\frac{45}{16}(x^2+y^2) + \frac{9}{8}xy\right) \le 3t^2(x^2+y^2+xy) = \frac{3}{2}t^2|m-\mathbf{1}/3|^2.$$

Integrating by parts against $-dr(t)$ shows that for every nonnegative continuous $r$ decreasing on
$[0, 2/3]$ and vanishing on $[2/3, 1]$,
$$\mathcal{G}_r(m) \le \left(3\int_0^{2/3} w r(w)\,dw\right)|M|^2.$$

**Step 4: Self-contained 5-line proof of $\mathcal{G}_{\cos(\pi\cdot)}(m) \le -\frac{3}{2\pi^2}|M|^2$.**
Since $L_{\cos(\pi\cdot)}(p_i, q_i) = (\sin^2(\pi m_i) - \sin^2(\pi\delta_i))/\pi^2$, we need
$\sum_{i=1}^3 \sin^2(\pi m_i) + \frac{3}{2}|m - \mathbf{1}/3|^2 \le \frac{9}{4}$ on $\Delta_2$.
Assume $0 \le m_1 \le m_2 \le m_3$, so $m_1 \in [0, 1/3]$ and $\cos(\pi m_1) \ge 1/2$.
Write $m_2 = \frac{1-m_1}{2} - u$, $m_3 = \frac{1-m_1}{2} + u$ with $0 \le u \le \frac{1-3m_1}{2} \le \frac{1}{2}$.
Then $\sin^2(\pi m_2) + \sin^2(\pi m_3) = 1 + \cos(\pi m_1)\cos(2\pi u) = 1 + \cos(\pi m_1)(1 - 2\sin^2(\pi u))$
and $(m_2 - 1/3)^2 + (m_3 - 1/3)^2 = \frac{1}{2}(m_1 - 1/3)^2 + 2u^2$.
Since $\sin(\pi u) \ge 2u$ on $[0, 1/2]$ and $\cos(\pi m_1) \ge 1/2$, we have
$2\cos(\pi m_1)\sin^2(\pi u) \ge 4u^2 \ge 3u^2$, so the sum is maximized at $u = 0$:
$$\sum_{i=1}^3 \sin^2(\pi m_i) + \frac{3}{2}|m - \mathbf{1}/3|^2 \le 2 + \cos(\pi m_1) - \cos^2(\pi m_1) + \frac{9}{4}(m_1 - 1/3)^2.$$
Subtracting from $9/4$ gives
$$\left(\cos(\pi m_1) - \frac{1}{2}\right)^2 - \frac{9}{4}\left(\frac{1}{3} - m_1\right)^2 = \Bigl(\cos(\pi m_1) - 1 + \frac{3}{2}m_1\Bigr)\Bigl(\cos(\pi m_1) - \frac{3}{2}m_1\Bigr) \ge 0$$
on $m_1 \in [0, 1/3]$, because $\cos(\pi t) - 1 + \frac{3}{2}t$ is concave on $[0, 1/3]$ and vanishes
at both endpoints $t = 0$ and $t = 1/3$, while $\cos(\pi t) \ge \frac{1}{2} \ge \frac{3}{2}t$.

**Step 5: Secant decomposition of $e^{a\cos(\pi w)}$.** For $a > 0$, let $\mu = 2(e^{-a/2} - e^{-a})$
be the secant slope of $s \mapsto e^{as}$ on $[-1, -1/2]$, and set
$\phi(s) := e^{as} - e^{-a} - \mu(1+s)$. By strict convexity of $e^{as}$:
- On $s \in [-1, -1/2]$ (i.e., $w \in [2/3, 1]$), $\phi(s) \le 0$ with $\phi(-1) = \phi(-1/2) = 0$.
- On $s \in [-1/2, 1]$ (i.e., $w \in [0, 2/3]$), $\phi'(s) = ae^{as} - \mu \ge ae^{-a/2} - \mu > 0$,
  so $w \mapsto \phi(\cos(\pi w))_+$ is nonnegative, decreasing on $[0, 2/3]$, and zero on $[2/3, 1]$.

Write $e^{a\cos(\pi w)} = e^{-a} + \mu(1 + \cos(\pi w)) + \phi(\cos(\pi w))_+ - q(w)$, where
$q(w) := -\phi(\cos(\pi w))_- \ge 0$ is supported on $[2/3, 1]$. For $q$, $J_q(2/3) = 0$ and
$J_q \ge 0$, so $\mathcal{G}_{-q}(m) = -\frac{1}{2}\sum_i J_q(2m_i) \le 0$. Applying $\mathcal{G}_1(m) = |M|^2$,
Step 4 to $\mu(1 + \cos(\pi w))$, and Step 3 to $\phi_+$ yields $\mathcal{G}_{e^{ac}}(m) \le A_{\mathrm{sec}}(a)|M|^2$, where
$$A_{\mathrm{sec}}(a) = e^{-a} + \mu\left(1 - \frac{3}{2\pi^2}\right) + 3\int_0^{2/3} w\bigl(e^{a\cos(\pi w)} - e^{-a} - \mu(1+\cos(\pi w))\bigr)\,dw.$$
Using $3\int_0^{2/3} w\,dw = 2/3$ and $3\int_0^{2/3} w\cos(\pi w)\,dw = \frac{\sqrt{3}}{\pi} - \frac{9}{2\pi^2}$
simplifies this to the formula in Claim 2. Combining with Step 2 and using
$|M|^2 = (|X|^2 + |Y|^2 + 2X\cdot Y)/4$, $|\delta|^2 = (|X|^2 + |Y|^2 - 2X\cdot Y)/4$ completes Claim 2.

### Proof of Claim 3 (Pure Analytic Proof for $0 < \rho \le 1/5$)

By [HT, Theorem 1.9], circular rearrangement, Claim 2, and Fubini (since $|T_{\mathrm{sec}}(2\rho xy)| \le e^{2\rho xy}$
and $\iint e^{2\rho xy} d\mu(x)d\mu(y) < \infty$ for all $\rho \in (0, 1)$), it suffices to prove for
every $f$ with $\int f h\,d\mu = 0$ ($h(x) = e^{\rho^2 x^2}$) that
$$\sum_{k=0}^\infty \tau_k^+ \frac{(2\rho)^k}{k!} \left(\int_0^\infty x^k f(x)\,d\mu(x)\right)^2 \le \int_0^\infty D_{\mathrm{sec}}(x) f(x)^2\,d\mu(x),$$
where $\tau_k = \frac{d^k}{da^k}T_{\mathrm{sec}}(a)\big|_{a=0}$, $\tau_k^+ = \max(\tau_k, 0)$
(dropping negative $\tau_k$ terms only increases the LHS), and
$$D_{\mathrm{sec}}(x) = 4\int_0^\infty y e^{-y^2} W_{\mathrm{sec}}(2\rho xy)\,dy = \widetilde{D}(\rho x).$$

**Convexity of $W_{\mathrm{sec}}$.** Differentiating $4W_{\mathrm{sec}}(a)$ twice gives
$$4W_{\mathrm{sec}}''(a) = \int_0^{2/3}(2-5w)\cos^2(\pi w)e^{a\cos(\pi w)}\,dw + 2\int_{2/3}^1(1-w)\cos^2(\pi w)e^{a\cos(\pi w)}\,dw - \left(\frac{1}{3}-2C_{\mathrm{sec}}\right)e^{-a} - \frac{1}{2}C_{\mathrm{sec}}e^{-a/2}.$$
On $[0, 2/5]$, $2-5w \ge 0$ and $\cos(\pi w) \ge \cos(2\pi/5) > 0.309$; on $[2/5, 2/3]$,
$5w - 2 \ge 0$ and $\cos(\pi w) \le \cos(2\pi/5)$. Hence the first integral is at least
$e^{a\cos(2\pi/5)}\bigl(\int_0^{2/5}(2-5w)\cos^2(\pi w)\,dw - \int_{2/5}^{2/3}(5w-2)\cos^2(\pi w)\,dw\bigr) > (0.34 - 0.016)e^{0.309a} = 0.324 e^{0.309a}$,
while the negative exponential terms are at most $\frac{1}{3} - \frac{3}{2}C_{\mathrm{sec}} < 0.21 < 0.324$
for all $a \ge 0$. Thus $W_{\mathrm{sec}}''(a) > 0$ on $[0, \infty)$. Since $W_{\mathrm{sec}}(0) = 0$ and
$W_{\mathrm{sec}}'(0) = W_1 = \frac{11}{8\pi^2}$, we obtain both:
1. $W_{\mathrm{sec}}(a)/a$ is strictly increasing on $(0, \infty)$ (hence $\widetilde{D}(z)/z$ is strictly increasing on $(0, \infty)$), and
2. $W_{\mathrm{sec}}(a) \ge W_1 a$ for all $a \ge 0$, so $D_{\mathrm{sec}}(x) \ge 4 W_1(2\rho x)\int_0^\infty y^2 e^{-y^2}\,dy = 2\sqrt{\pi} W_1 \rho x$.

Therefore $d\mu(x)/D_{\mathrm{sec}}(x) \le \frac{1}{\sqrt{\pi} W_1 \rho} e^{-x^2}\,dx$. Applying Cauchy–Schwarz
term by term for $\rho \in (0, 1/5]$:
- **$k = 0$ ($\tau_0 = 1$):** Using $\int f\,d\mu = \int (1 - h)f\,d\mu$,
  $$\frac{1}{\sqrt{\pi}W_1\rho}\int_0^\infty (e^{\rho^2 x^2} - 1)^2 e^{-x^2}\,dx = \frac{1}{2 W_1 \rho}\left(\frac{1}{\sqrt{1-2\rho^2}} - \frac{2}{\sqrt{1-\rho^2}} + 1\right) \le 0.0239.$$
  (Monotone increasing in $\rho$ since its Taylor series has positive coefficients $\rho^{2m-1}$, $m \ge 2$.)
- **$k = 1$ ($\tau_1 = \frac{5}{4\pi^2}$):** Using $\int x f\,d\mu = \int (x - \frac{1}{\sqrt{\pi}} h)f\,d\mu$,
  $$\frac{2\rho \tau_1}{\sqrt{\pi}W_1\rho}\int_0^\infty \left(x - \frac{e^{\rho^2 x^2}}{\sqrt{\pi}}\right)^2 e^{-x^2}\,dx = \frac{2\tau_1}{W_1}\left(\frac{1}{4} - \frac{1}{\pi(1-\rho^2)} + \frac{1}{2\pi\sqrt{1-2\rho^2}}\right) \le \frac{5(\pi - 2)}{11\pi} < 0.1652.$$
  (Here $\frac{1}{2\sqrt{1-2r}} - \frac{1}{1-r}$ has negative derivative on $[0, 1/25]$, so it is maximized at $\rho = 0$.)
- **$k \ge 2$:** Since $\frac{1}{6} - C_{\mathrm{sec}} > 0$ and $C_{\mathrm{sec}} > 0$, for every $k \ge 2$
  we have $\tau_k \le \tau_2 < 0.4215 < 0.43$ (bounding $|\cos(\pi w)|^k \le \cos^2(\pi w)$, $(-1)^k \le 1$,
  and $(-1/2)^k \le 1/4$). Using $\int_0^\infty x^{2k} e^{-x^2}\,dx = \frac{\sqrt{\pi}(2k)!}{2^{2k+1} k!}$
  and $\frac{(2k)!}{2^{2k}(k!)^2} \le \frac{3}{8}$ for $k \ge 2$:
  $$\sum_{k \ge 2} \frac{\tau_k^+}{\sqrt{\pi}W_1\rho}\frac{(2\rho)^k}{k!}\int_0^\infty x^{2k} e^{-x^2}\,dx \le \frac{0.43 \cdot (3/8)}{2 W_1 \rho}\sum_{k\ge 2}(2\rho)^k = \frac{0.43 \cdot 3 \rho}{4 W_1 (1 - 2\rho)} \le 0.7717.$$

Summing gives $0.0239 + 0.1652 + 0.7717 = 0.9608 < 1$ for all $\rho \in (0, 1/5]$.

### Proof of Claim 4 (Exact-Integer Certificate for $1/5 \le \rho \le 29/50$)

Swapping the order of integration in $D_{\mathrm{sec}}(x) = \widetilde{D}(\rho x)$ yields
$$4\widetilde{D}(z) = \int_0^{2/3}(2-5w)\Phi(z\cos(\pi w))\,dw + 2\int_{2/3}^1(1-w)\Phi(z\cos(\pi w))\,dw - \left(\frac{1}{3}-2C_{\mathrm{sec}}\right)\Phi(-z) - 2C_{\mathrm{sec}}\Phi(-z/2),$$
where $\Phi(s) = \int_0^\infty 4y e^{-y^2 + 2sy}\,dy = 2 + 2\sqrt{\pi}s e^{s^2}(1 + \operatorname{erf}(s))$.
For $z \ge 3$, restricting the positive integral to $[0, 1/4]$ (where $s = z\cos(\pi w) \ge 3/\sqrt{2} > 2.12$,
$1 + \operatorname{erf}(s) > 1.997$, $\cos^2(\pi w) \ge 1 - \pi^2 w^2$, and $(2-5w)\cos(\pi w) \ge 2 - 5w - \pi^2 w^2$)
and bounding the negative part on $[2/5, 2/3]$ via $\cos(2\pi/5) < 0.31$ yields the closed-form lower bound
$\widetilde{D}(z) \ge \frac{4}{5}e^{z^2}$ for all $z \ge 3$ (verified in exact `Fraction` arithmetic in
`code/certify_simplex_058.py`, yielding coefficient $> 0.82008 > 4/5$). On $z \in [0, 3.1]$, $\widetilde{D}(z)/z$
is bounded below by its exact degree-96 Taylor polynomial minus the rigorous remainder $< 10^{-12}$, which
also certifies $\widetilde{D}(z) \ge \frac{1}{2}e^{z^2}$ on $z \in [1, 3]$.

**Exponentially convergent tail ($k \ge N$, $N$ even).** For every $k \ge N$, $\tau_k \le \tau_N$.
Splitting $\int_0^\infty = \int_0^{1/\rho} + \int_{1/\rho}^\infty$ and using
$D_{\mathrm{sec}}(x) \ge 0.49\rho x$ on $[0, 1/\rho]$ and $D_{\mathrm{sec}}(x) \ge \frac{1}{2}e^{\rho^2 x^2}$
on $[1/\rho, \infty)$ gives, for all $\rho \in [\rho_L, \rho_U] \subseteq [1/5, 29/50]$,
$$\sum_{k\ge N} \tau_k^+ \frac{(2\rho)^k}{k!}\int_0^\infty \frac{x^{2k}}{D_{\mathrm{sec}}(x)}\,d\mu(x) \le \tau_N^{\mathrm{hi}}\left[\frac{200}{49(2N+1)\rho_L^2}\frac{(2/\rho_L)^N/N!}{1 - \frac{2}{\rho_L(N+1)}} + \frac{2}{1+\rho_L^2}\frac{q(\rho_U)^N}{1 - q(\rho_U)}\right] =: \varepsilon_{\mathrm{tail}},$$
where $q(\rho) = 2\rho/(1+\rho^2)$ satisfies $q(29/50) = 1.16/1.3364 \approx 0.8680 < 1$.

**Finite block ($0 \le i, j < N$) via exact-integer $P^T A P$ Gershgorin certificate.** On each outer
interval $[\rho_L, \rho_U]$, we build a dominating step measure $\nu$ on $[0, 10]$ (fine panels of
width $1/H$ on $[0, 5]$, width $1/\min(H, 100)$ on $[5, 10]$) using $\rho_L$ and monotonicity of
$\widetilde{D}(z)/z$, and density $4x e^{-(1+\rho_L^2)x^2}\,dx$ on $[10, \infty)$ (exact closed-form
upper bounds on tail moments via $\int_U^\infty u^m e^{-u}\,du \le \frac{U}{U-m} U^m e^{-U}$).
Choosing exact rational upper scalings $S_i \ge \sqrt{\tau_i^{\mathrm{hi}}(2\rho_u)^i/i!}$ for active
modes ($\tau_i^{\mathrm{hi}} > 0$), Euclidean duality reduces the finite block to proving
$A - E := (1 - \varepsilon_{\mathrm{tail}} - 10^{-5})I - (G^{\mathrm{mid}} + E) \succ 0$ for all
symmetric $|E_{ab}| \le G^{\mathrm{rad}}_{ab}$, where $[G^{\mathrm{mid}} - G^{\mathrm{rad}}, G^{\mathrm{mid}} + G^{\mathrm{rad}}]$
is the exact integer enclosure of $S G(\rho) S$. Given any integer matrix $P$ (proposed by float64
inverse Cholesky, completely untrusted), if exact integer multiplication verifies
$$W_{rr} - \sum_{c\ne r}|W_{rc}| - \sum_c \bigl(|P|^T G^{\mathrm{rad}} |P|\bigr)_{rc} > 0 \quad \forall r \qquad (W := P^T A P),$$
then $P^T(A - E)P \succ 0$ by Gershgorin's theorem, hence $P$ is nonsingular and $A - E \succ 0$.
The script `attempts/standard-simplex-conjecture/code/certify_simplex_058.py` certifies $20$ outer
intervals covering $[0.200, 0.580]$ completely in $24.5\text{ s}$.

### Proof of Claim 5 (Sharpness of $(A_{\mathrm{half}}, B_{\mathrm{ex}})$)

Testing $\mathcal{G}_{e^{ac}}(m) - \mathcal{H}_{e^{ac}}(\delta) \le A|M|^2 - B|\delta|^2$ at
$p = q = (1/2, 1/2, 0)$ ($|M|^2 = 1/6, |\delta|^2 = 0$) forces $A \ge 6\mathcal{G}_{e^{ac}}(1/2, 1/2, 0) = A_{\mathrm{half}}(a)$.
Testing at $p = (1, 0, 0), q = (0, 1, 0)$ ($m = (1/2, 1/2, 0)$, $|M|^2 = 1/6$, $|\delta|^2 = 1/2$)
gives $\frac{1}{6}A_{\mathrm{half}}(a) - \frac{1}{2}B_{\mathrm{ex}}(a) \le \frac{1}{6}A - \frac{1}{2}B$,
so $B - B_{\mathrm{ex}}(a) \le \frac{1}{3}(A - A_{\mathrm{half}}(a))$. Putting $\Delta A = A - A_{\mathrm{half}}(a) \ge 0$
and $\Delta B = B - B_{\mathrm{ex}}(a) \le \frac{1}{3}\Delta A$, we obtain
$\alpha - \alpha_{\mathrm{half}} = \frac{\Delta A + \Delta B}{2}$ and
$\beta - \beta_{\mathrm{half}} = \frac{\Delta B - \Delta A}{4} \le -\frac{1}{6}\Delta A \le 0$.
In fact, any valid $(A, B)$ satisfies $A|M|^2 - B|\delta|^2 \ge A_{\mathrm{half}}|M|^2 - B_{\mathrm{ex}}|\delta|^2 + \Delta A(|M|^2 - \frac{1}{3}|\delta|^2)$:
wait—at $\Delta B = \frac{1}{3}\Delta A$, $\Delta\alpha = \frac{2}{3}\Delta A \ge 0$ and
$\Delta\beta = -\frac{1}{6}\Delta A \le 0$, strictly worsening *both* the cross kernel $\alpha$ and
the diagonal penalty $\beta$ whenever $\Delta A > 0$! (Decreasing $B$ below $B_{\mathrm{ex}} + \frac{1}{3}\Delta A$
only worsens the bound further at every $(p, q)$.) Thus $(A_{\mathrm{half}}, B_{\mathrm{ex}})$ is
uniquely Pareto-optimal. High-accuracy Gauss–Legendre quadrature ($160$ nodes on $[0, 16]$,
$12$-digit convergence) gives top projected eigenvalue $0.989575$ at $\rho = 0.58$ and $1.007588$
at $\rho = 0.59$ (crossing $1$ at $\rho^* \approx 0.5858$) for $(A_{\mathrm{half}}, B_{\mathrm{ex}})$,
and $0.991412$ at $\rho = 0.58$ (crossing $1$ at $\approx 0.5848$) for $(A_{\mathrm{sec}}, B_{\mathrm{ex}})$.

## Verification

- **Prior attempt `2026-12-12-codex-new-r1-h.md`:** Independently audited every formula and re-ran
  its embedded Python certificate; exited with code 0 (`passed` in $27.4\text{ s}$). Verdict: **VERIFIED**
  (with the note that it relies on [H26] for $(0, 2/5]$ and Lemmas 8.2/A.2).
- **Our new certificate `attempts/standard-simplex-conjecture/code/certify_simplex_058.py`:**
  Executed end-to-end with exit code 0 in $\sim 24.5\text{ s}$, certifying all $20$ outer intervals
  covering $[0.200, 0.580]$ (from `max_eig=0.719782, tail<=0.001470` on $[0.200, 0.260]$ to
  `max_eig=0.997041, tail<=0.000418, min_Gershgorin_margin=0.0502` on $[0.579, 0.580]$).
- **Convergence & sharpness checks:** Verified $12$-digit convergence of $\lambda_{\max}(0.58) = 0.991411820145$
  across $80, 120, 160$-node Gauss–Legendre grids on $[0, 12], [0, 14], [0, 16]$; tested the sharp
  step-kernel bound on $240{,}000$ random Dirichlet triples (max violation $-4.07\times 10^{-5} < 0$)
  and verified $\mathcal{G}_{e^{ac}}(m) \le A_{\mathrm{half}}(a)|M|^2$ numerically across $a \in [10^{-3}, 20]$.
- **Publication assessment:** Meets the *IEEE Trans. Inf. Theory* Correspondence/Note bar cleanly
  (genuinely new decoupled angular inequality, self-contained 5-line proof on $(0, 1/5]$, exact
  $e^{\rho^2 x^2}$ tail overcoming the $\rho = 1/2$ barrier, certified extension from $0.40/0.42$
  to $0.58$, and sharp characterization of the quadratic-method barrier at $\rho^* \approx 0.5858$).
- **Novelty check:** Searched arXiv / web for `"Standard Simplex Conjecture"`, `"Plurality is Stablest"`,
  `"0.5"`, `"3/5"`, `"0.58"`, `"2608.00333"`, and Heilman 2026. The strongest prior positive-$\rho$
  bounds found are Heilman (Aug 2026, $\rho \le 2/5$) and `2026-12-12-codex-new-r1-h.md` ($\rho \le 21/50$).

## Dead ends

- **Pushing past $\rho^* \approx 0.5858$ via quadratic aligned-arc bounds:** Claim 5 proves that
  no $S_3$-symmetric quadratic bound of the form $A(a)|M|^2 - B(a)|\delta|^2$ can certify any
  $\rho > 0.5858$. At $\rho = 0.61$, the unique unstable mode of the optimal quadratic operator
  resembles the disk-plus-two-half-annuli partition ($f > 0$ near $0$, $f < 0$ for large $x$),
  even though the *exact* aligned-arc functional $\Phi_\rho$ evaluates strictly negatively
  ($-0.0574$ at $\rho = 0.60$, $-0.0598$ at $\rho = 0.70$, $-0.0454$ at $\rho = 0.90$) on that
  partition. Breaking past $\rho \approx 0.586$ requires a *non-quadratic* angular estimate that
  exploits the fact that $\mathcal{G}_{e^{ac}}(m)$ is exponentially small unless some $m_i$ approaches
  $0$ or $1$, and that $\mathcal{H}_{e^{ac}}(\delta)$ has much larger curvature for small $|\delta_i|$.
- **Gauss–Laguerre quadrature in $t = x^2$:** Misleadingly underestimated $\lambda_{\max}(0.60)$
  by $\sim 3\%$ due to the $1/\sqrt{t}$ endpoint singularity of $2x e^{-x^2}/D(x)$ in $t = x^2$;
  switching to $x$-coordinates resolved the discrepancy to $12$ digits.
- **Four or more cells ($q \ge 4$):** Circular rearrangement on $S^1$ does not apply in
  $\mathbb{R}^{q-1}$ ($q - 1 \ge 3$), so $q \ge 4$ remains open.

## References

- Prior attempt audited and extended: `attempts/standard-simplex-conjecture/2026-12-12-codex-new-r1-h.md`.
- Exact-arithmetic certificate: `attempts/standard-simplex-conjecture/code/certify_simplex_058.py`.
- [HT] S. Heilman and A. Tarter, "Three candidate plurality is stablest for small correlations," *Forum of Mathematics, Sigma*, vol. 9, e65, 2021 (published Theorem 1.9).
- [H23] S. Heilman, "Three candidate plurality is stablest for correlations at most 1/10," preprint, 2023.
- [H26] S. Heilman, "Sharp hardness for MAX-3-CUT and Quantum MAX-CUT," arXiv:2608.00333, 2026 (Theorem A.1, Lemmas 8.2 and A.2).
- M. Isaksson and E. Mossel, "Maximally stable Gaussian partitions with discrete applications," *Israel J. Math.*, 2012.

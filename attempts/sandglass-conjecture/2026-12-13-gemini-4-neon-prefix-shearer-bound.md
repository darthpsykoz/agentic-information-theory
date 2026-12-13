---
problem: sandglass-conjecture
date: 2026-12-13
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We independently audited `2026-12-12-codex-new-r1-h.md` (verifying its entire proof of $|\mathcal{A}||\mathcal{B}| \le 2.2368^n$, including deriving Costa's Theorem 3.6 and Fang–Huang's $(9/4)^n$ cancellative-pair bound from first principles) and then proved a strictly stronger, completely self-contained bound: every recovering pair $(\mathcal{A}, \mathcal{B})$ on $[n]$ satisfies $|\mathcal{A}||\mathcal{B}| \le 2.2265^n$ directly from a single-parameter elementary entropy inequality (with no minimal-counterexample pruning), and $|\mathcal{A}||\mathcal{B}| \le 2.2257^n$ via a 3-parameter convex combination with majority pruning. Our key discovery is a 10-line coordinate-reordering Prefix-Shearer inequality that allows the conditioning weight $g_i \in [0, 1]$ at each coordinate $i$ to be chosen pointwise optimally as a function of both marginals $(x_i, y_i)$ rather than as a fixed monotone function of $x_i$ alone; this beats Costa (Oct 2026, $2.23949^n$) by $0.0138$ and `2026-12-12-codex-new-r1-h.md` ($2.2368^n$) by $0.0111$, without using Fang–Huang or Sinkhorn couplings at all. The conjectured base $2$ remains open.

## Approach

While auditing Costa's Theorem 3.6 in `2026-12-12-codex-new-r1-h.md`, we reconstructed its underlying mechanism: for independent uniform $X \in \mathcal{A}, Y \in \mathcal{B}$ and any prefix $S_k = \{1, \dots, k\}$ of $[n]$,
$$
H(X) + \sum_{i = k+1}^n x_i H(Y_i \mid Y_{<i}) \le H(X \setminus Y \mid Y_{S_k}) \le \sum_{i=1}^k (1 - y_i) h(x_i) + \sum_{i = k+1}^n h(x_i(1 - y_i)).
$$
Costa implicitly ordered coordinates by $x_1 \ge \dots \ge x_n$ and averaged over prefixes using a piecewise-linear weight $G(x) = \frac{1 + t - \max(l, x)}{1 + t - l}$. However, **any** permutation of $[n]$ is valid in the chain rule for $H(Y)$! Given any target weights $g_1, \dots, g_n \in [0, 1]$ (which may depend arbitrarily on both $x_i$ and $y_i$), simply sorting coordinates so that $g_1 \le g_2 \le \dots \le g_n$ lets us realize $(g_1, \dots, g_n)$ as a convex combination of prefix indicators $\mathbf{1}_{i > k}$. Therefore, for every $\tau \ge 0$, we can choose $g_i \in [0, 1]$ to achieve the **exact pointwise minimum** at every coordinate $(x_i, y_i)$:
$$
(1 + \tau) w_\tau^*(x, y) := \min_{g \in [0, 1]} \Big[ g \, h(x(1-y)) + (1 - g)(1 - y) h(x) + (\tau - x g)_+ h(y) \Big],
$$
whose minimum is attained at $g \in \{0, 1, \tau/x\}$ (when $x \ge \tau$). Using $g = \tau/x$ for $x > \tau$ eliminates the wasted weight on $h(x(1-y))$ in Costa's linear profile and drops the upper bound directly from $2.23949^n$ to $2.2265^n$ (single $\tau = 0.293$, no pruning) and $2.2257^n$ (3 values of $\tau$ + majority pruning).

## Claims

1. **[proved]** (Audit of `2026-12-12-codex-new-r1-h.md`) Claims 1 and 2 of `2026-12-12-codex-new-r1-h.md` ($|\mathcal{A}||\mathcal{B}| \le 2.2368^n$) are mathematically valid and verified by independent line-by-line audit (including first-principles proofs of both Fang–Huang's $(9/4)^n$ cancellative-pair bound as the $s = 2/3$ specialization of its $F_i$ bound and Costa's Theorem 3.6 as a special case of Claim 2 below) and independent execution of its rational certificate (6233 boxes).
2. **[proved]** (Pointwise-Optimal Prefix-Shearer Inequality) Let $(\mathcal{A}, \mathcal{B})$ be a nonempty recovering pair on $[n]$, let $X \sim \mathrm{Unif}(\mathcal{A})$ and $Y \sim \mathrm{Unif}(\mathcal{B})$ be independent with coordinate marginals $x_i = \Pr(i \in X)$ and $y_i = \Pr(i \in Y)$, and let $h(z) = -z \ln z - (1-z)\ln(1-z)$ be binary entropy in nats. Then for every $\tau \ge 0$,
   $$
   H(X) + \tau H(Y) \le \sum_{i=1}^n (1 + \tau) w_\tau^*(x_i, y_i),
   $$
   and hence, by symmetrizing,
   $$
   \ln(|\mathcal{A}||\mathcal{B}|) = H(X) + H(Y) \le \sum_{i=1}^n \big( w_\tau^*(x_i, y_i) + w_\tau^*(y_i, x_i) \big),
   $$
   where
   $$
   (1 + \tau) w_\tau^*(x, y) := \min_{g \in [0, 1]} \Big[ g \, h(x(1-y)) + (1 - g)(1 - y) h(x) + (\tau - x g)_+ h(y) \Big].
   $$
   Moreover, the asymmetric bound $H(X) + \tau H(Y) \le \sum_i (1+\tau) w_\tau^*(x_i, y_i)$ uses only the first recovering implication $A \setminus B = A' \setminus B' \implies A = A'$.
3. **[proved]** (Unconditional single-parameter bound) Every recovering pair $(\mathcal{A}, \mathcal{B})$ on $[n]$ satisfies
   $$
   |\mathcal{A}||\mathcal{B}| \le 2.2265^n,
   $$
   proved directly from Claim 2 at $\tau = 0.293$ over all $(x, y) \in [0, 1]^2$ without minimal-counterexample pruning (certified in 298 boxes).
4. **[proved]** (Sharpened multi-$\tau$ bound) Every recovering pair $(\mathcal{A}, \mathcal{B})$ on $[n]$ satisfies
   $$
   |\mathcal{A}||\mathcal{B}| \le 2.2257^n,
   $$
   proved by a convex combination of Claim 2 at $\tau \in \{0.274, 0.314, 0.340\}$ with weights $(0.545, 0.291, 0.164)$ combined with majority-coordinate pruning on a minimal counterexample (certified in 518 boxes).

## Details

### Proof of Claim 1 (Independent Audit of `2026-12-12-codex-new-r1-h.md`)

We verified every component of `2026-12-12-codex-new-r1-h.md`:
- **Sinkhorn coupling & mutual information bound:** Strict concavity of $H(X, Y) - K \mathbb{E}|U|$ on the compact coupling polytope gives a unique maximizer $\pi^*$; mixing in $\epsilon$ of the independent law yields $\epsilon \ln(1/\epsilon)$ gain at any zero entry, forcing full positivity and KKT product form $\pi^*(A, B) = r_A t_B (1-s)^{|A \cup B|}$. Comparison with independence gives $I(X; Y) \le K \sum_i [d_i - (1-x_i)(1-y_i)]$.
- **Projection bound $P_i$:** Fixing $Z = X \setminus Y = S$ determines $X = C$ and fixes $B \cap C = C \setminus S$ for all $B \in \mathcal{D}$. Restricting $\mathcal{A}$ to its largest fiber $\mathcal{A}_T$ on $S$ has size $|\mathcal{A}_T| \ge |\mathcal{A}| \exp(-\sum_{i \in S} h(x_i))$, and deleting $C$ injects both $\mathcal{A}_T$ and $\mathcal{D}$ into $2^{[n] \setminus C}$ as a cancellative pair (in fact, first-recovering and second-cancellative).
- **Noisy-union bound $F_i$ and self-contained Fang–Huang:** Enlarging $U$ to $M$ via independent $0 \to 1$ flips of probability $1-s$ cancels $(1-s)^{|A \cup B|}$ identically, making $X \perp Y \mid M$. Cancellation gives $H(Y \mid M, X) = H(U \mid M, X)$ and symmetrically, yielding $R = \sum_{T \in \{X, Y\}} [H(M) - H(M \mid T) + H(U \mid M, T)]$. Chain rule and fresh noise at coordinate $i$ give $h(sd_i) + \mathbb{E}[h(r) + r h(s) - 2 h(sr)] \le h(sd_i) + c d_i$, maximized at $r_* = (2s-1)/s^2$. Setting $s = 2/3$ gives $c = -\frac{2}{3}\ln 2$ and $\max_{d \in [0,1]} 2[h(\frac{2}{3}d) - \frac{2}{3}d\ln 2] = 2 \ln(3/2) = \ln(9/4)$, providing a completely self-contained proof of Fang–Huang's $(9/4)^n$ cancellative-pair bound used in $P_i$.
- **Costa's Theorem 3.6 ($W_i$):** For $0 \le l \le t \le 1$, choosing $G(x) = \frac{1 + t - \max(l, x)}{1 + t - l} \in [0, 1]$ and $\tau = \frac{t}{1 + t - l}$ in our Claim 2 below gives
  $$
  (1 + t - l) (\tau - x G(x))_+ = \big(t - x(1 + t - \max(l, x))\big)_+ = (l - x)_+ + (1 - x)(t - \max(l, x))_+,
  $$
  recovering Costa's $(1 + 2t - l) w(x, y)$ identically!
- **Rational certificate:** Re-verified the $\mathrm{lo}(x)$ error bound ($< 3 \times 10^{-20} + 7 \cdot 10^{-17} < 10^{-16}$ on $[0.01, 3]$), every rounding direction (including $2K_{\mathrm{true}} d \le 2 K d$ for all $d \ge 0$ and Gibbs' tangent inequality $-p \ln v - (1-p)\ln(1-v) \le -p\,\mathrm{lo}(v) - (1-p)\,\mathrm{lo}(1-v)$), and re-ran the inline script to confirm 6233 accepted boxes.

### Proof of Claim 2 (Pointwise-Optimal Prefix-Shearer Inequality)

Fix $\tau \ge 0$. For each $i \in [n]$, choose $g_i \in [0, 1]$ minimizing
$$
g \, h(x_i(1 - y_i)) + (1 - g)(1 - y_i) h(x_i) + (\tau - x_i g)_+ h(y_i).
$$
Relabel the coordinates of $[n]$ (by a permutation depending on the tuple $(g_1, \dots, g_n)$) so that
$$
0 \le g_1 \le g_2 \le \dots \le g_n \le 1.
$$
For each $k \in \{0, 1, \dots, n\}$, let $S_k := \{1, \dots, k\}$ (with $S_0 = \varnothing$). We establish the prefix inequality
$$
H(X) + \sum_{i = k+1}^n x_i H(Y_i \mid Y_{<i}) \le \sum_{i=1}^k (1 - y_i) h(x_i) + \sum_{i = k+1}^n h(x_i(1 - y_i)).
\tag{$\star$}
$$
Indeed, since $X \setminus Y$ uniquely determines $X$ (by the first recovering implication) and $X$ is independent of $Y$:
1. **Lower bound on $H(X \setminus Y \mid Y_{S_k})$:**
   $$
   H(X \setminus Y \mid Y_{S_k}) = H(X, X \setminus Y \mid Y_{S_k}) = H(X \mid Y_{S_k}) + H(X \setminus Y \mid X, Y_{S_k}) = H(X) + \mathbb{E}_{A \sim X}\!\big[H(A \setminus Y \mid Y_{S_k})\big].
   $$
   For a fixed $A \subseteq [n]$ and given $Y_{S_k}$, the bits of $A \setminus Y$ outside $A \setminus S_k$ are completely determined (zero outside $A$, equal to $1 - Y_i$ on $A \cap S_k$), while on $A \setminus S_k$ they are in bijection with $Y_{A \setminus S_k}$. Listing $A \setminus S_k = \{i_1 < \dots < i_m\} \subseteq \{k+1, \dots, n\}$, the chain rule gives
   $$
   H(Y_{A \setminus S_k} \mid Y_{S_k}) = \sum_{j=1}^m H\big(Y_{i_j} \mid Y_{S_k \cup \{i_1, \dots, i_{j-1}\}}\big) \ge \sum_{j=1}^m H(Y_{i_j} \mid Y_{< i_j}) = \sum_{i = k+1}^n \mathbf{1}_{i \in A} H(Y_i \mid Y_{<i}),
   $$
   because $S_k \cup \{i_1, \dots, i_{j-1}\} \subseteq \{1, \dots, i_j - 1\}$ and conditioning reduces entropy. Taking expectation over $A \sim X$ yields $H(X \setminus Y \mid Y_{S_k}) \ge H(X) + \sum_{i=k+1}^n x_i H(Y_i \mid Y_{<i})$.
2. **Upper bound on $H(X \setminus Y \mid Y_{S_k})$:** By subadditivity and dropping conditioning,
   $$
   H(X \setminus Y \mid Y_{S_k}) \le \sum_{i=1}^k H\big((X \setminus Y)_i \mid Y_i\big) + \sum_{i = k+1}^n H\big((X \setminus Y)_i\big) = \sum_{i=1}^k (1 - y_i) h(x_i) + \sum_{i = k+1}^n h(x_i(1 - y_i)),
   $$
   using independence of $X_i$ and $Y_i$ (so $(X \setminus Y)_i \mid Y_i = 0$ is $X_i$ with entropy $h(x_i)$, $(X \setminus Y)_i \mid Y_i = 1$ is $0$, and $(X \setminus Y)_i \sim \mathrm{Bern}(x_i(1-y_i))$). Combining (1) and (2) proves $(\star)$.

Now define nonnegative weights $\lambda_0 := g_1$, $\lambda_k := g_{k+1} - g_k$ ($1 \le k \le n-1$), and $\lambda_n := 1 - g_n$. Then $\sum_{k=0}^n \lambda_k = 1$, $\sum_{k=0}^{i-1} \lambda_k = g_i$, and $\sum_{k=i}^n \lambda_k = 1 - g_i$ for every $i \in [n]$. Averaging $(\star)$ with weights $\lambda_k$ gives
$$
H(X) + \sum_{i=1}^n x_i g_i H(Y_i \mid Y_{<i}) \le \sum_{i=1}^n \Big[ (1 - g_i)(1 - y_i) h(x_i) + g_i h(x_i(1 - y_i)) \Big].
$$
Since $H(Y_i \mid Y_{<i}) \le H(Y_i) = h(y_i)$ and $\tau \le x_i g_i + (\tau - x_i g_i)_+$, we have
$$
\tau H(Y) = \sum_{i=1}^n \tau H(Y_i \mid Y_{<i}) \le \sum_{i=1}^n x_i g_i H(Y_i \mid Y_{<i}) + \sum_{i=1}^n (\tau - x_i g_i)_+ h(y_i).
$$
Adding this to the preceding inequality yields $H(X) + \tau H(Y) \le \sum_{i=1}^n (1+\tau) w_\tau^*(x_i, y_i)$. Repeating with $X$ and $Y$ swapped (using a separate optimal permutation of $[n]$ for the swapped marginals) and summing proves $\ln(|\mathcal{A}||\mathcal{B}|) \le \sum_{i=1}^n (w_\tau^*(x_i, y_i) + w_\tau^*(y_i, x_i))$. $\square$

### Proof of Claims 3 and 4 (Exact Rational Certification)

- **Claim 3 ($\rho_1 = 2.2265$, $\tau = 0.293$, no pruning):** For empty families or $n = 0$ the bound is trivial. Otherwise Claim 2 gives $\ln(|\mathcal{A}||\mathcal{B}|) \le \sum_{i=1}^n (w_\tau^*(x_i, y_i) + w_\tau^*(y_i, x_i))$. The exact rational script below certifies $w_\tau^*(x, y) + w_\tau^*(y, x) < \ln(2.2265)$ for all $(x, y) \in [0, 1]^2$ (by symmetry, $a \le g$), proving $|\mathcal{A}||\mathcal{B}| \le 2.2265^n$ directly.
- **Claim 4 ($\rho_2 = 2.2257$):** Suppose a counterexample exists and take one with minimal $n \ge 1$. Fixing any coordinate $i$ to the majority bits of $\mathcal{A}$ and $\mathcal{B}$ preserves the recovering property on $n-1$ coordinates, forcing $\rho_2 \max(x_i, 1-x_i) \max(y_i, 1-y_i) < 1$ at every $i \in [n]$; in particular $\max(x_i, 1-x_i) < 2 / 2.2257 < 0.9$, so $x_i, y_i \in (0.1, 0.9)$. Averaging Claim 2 over $\tau \in \{0.274, 0.314, 0.340\}$ with weights $(0.545, 0.291, 0.164)$ yields $\ln(|\mathcal{A}||\mathcal{B}|) \le \sum_{i=1}^n \sum_r \alpha_r (w_{\tau_r}^*(x_i, y_i) + w_{\tau_r}^*(y_i, x_i))$. The exact rational script certifies that this weighted sum is strictly less than $\ln(2.2257)$ on the entire allowed region, contradicting $|\mathcal{A}||\mathcal{B}| > 2.2257^n$.

**How the quadratic-error exact rational certificate works:**
- For $x \in [10^{-4}, 3]$, `lo(x)` doubles $x$ at most $m \le 14$ times into $[1, 3]$ and sums 36 floored terms of $2\operatorname{atanh}((z-1)/(z+1))$ at scale $S = 10^{22}$, then subtracts $m(\mathrm{lo}(2) + 10^{-17})$, giving $\mathrm{lo}(x) \le \ln x$ strictly with error $< 2 \times 10^{-16}$. For $z \in (0, 10^{-4})$, $-(1-z)\ln(1-z) \le z$ (equivalent to $\ln(1/u) \le 1/u - 1$ for $u = 1-z$) gives $h(z) \le z(1 - \ln z) \le 10^{-4}(1 - \mathrm{lo}(10^{-4}))$ since $z(1 - \ln z)$ is strictly increasing on $(0, 1)$.
- On any interior box $[a, b] \times [f, g]$ with center $(x_m, y_m)$ and half-widths $(h_x, h_y)$, Gibbs' inequality gives $h(z) \le -z\,\mathrm{lo}(v) - (1-z)\,\mathrm{lo}(1-v) = l_0 + l_1(z - v)$ (nonnegative on $[0, 1]$) at $v \in \{x_m, y_m, x_m(1-y_m)\}$. Because $w_\tau^*(x, y)$ is the minimum over all $g \in [0, 1]$, any choice $g(x) \in [0, 1]$ gives a valid upper bound:
  - $g = 0$, $g = 1$, and (when $a \ge \tau$) the secant choice $g(x) = \tau \frac{a + b - x}{a b} = \frac{\tau x_m}{a b} - \frac{\tau}{a b} dx$.
  - On $[a, b]$ with $a \ge \tau$, we have $\frac{\tau}{b} \le g(x) \le \frac{\tau}{a} \le 1$ and $x g(x) - \tau = \tau \frac{(x-a)(b-x)}{ab} \ge 0$, so $(\tau - x g(x))_+ = 0$ identically!
  - Expanding each candidate in $(dx, dy) = (x - x_m, y - y_m)$ yields an exact affine part $c_0 + c_x dx + c_y dy$ plus degree-$\ge 2$ terms bounded by $\mathrm{err} = O(h_x^2 + h_x h_y)$. Summing the affine parts across $(x, y)$, $(y, x)$, and all $\tau_r$ before bounding $|c_x| h_x + |c_y| h_y$ cancels opposing linear gradients and gives $O(h^2)$ convergence.

## Verification

- **Prior attempt audited:** `attempts/sandglass-conjecture/2026-12-12-codex-new-r1-h.md` (Claims 1 and 2 verified; inline certificate reproduced at 6233 boxes).
- **Sanity tests on Claim 2 and `w_aff`:** (i) Tested Claim 2 on 193 random maximal recovering pairs on $n = 5$ across 7 values of $\tau \in [0, 1]$: 0 violations, with tight equality ($\mathrm{LHS}/\mathrm{RHS} = 1.000000$) on product pairs $\mathcal{A} = 2^S, \mathcal{B} = 2^{[n]\setminus S}$. (ii) Stress-tested `w_aff` against exact $w_\tau^*(x, y)$ on 50,000 random points across 500 random boxes: 0 violations (minimum slack $+9.0 \times 10^{-8}$).
- **Lean status:** `lean_status: pending` (no paired frozen Lean statement exists yet; we proved directly from the recovering-pair definition in `problems/sandglass-conjecture.md`).
- **Exact rational Python 3 certificate** (verified live; certifies Claim 3 in **0.08 s / 298 boxes** and Claim 4 in **0.38 s / 518 boxes**):

```python
from fractions import Fraction as D
from functools import lru_cache

@lru_cache(None)
def lo(x):
    assert D('1e-4') <= x <= 3
    m = 0
    while x < 1:
        x *= 2
        m += 1
    S = 10**22
    v = int(S * ((x - 1) / (x + 1)))
    a, b = v, 0
    for j in range(36):
        b += a // (2*j + 1)
        a = a * v * v // (S * S)
    return D(2*b, S) - m*(lo(D(2)) + D('1e-17')) if m else D(2*b, S)

@lru_cache(None)
def H(z):
    if z == 0 or z == 1: return D(0)
    z = min(z, 1 - z)
    if z < D('1e-4'):
        return D('1e-4') * (1 - lo(D('1e-4')))
    return -z * lo(z) - (1 - z) * lo(1 - z)

def top(a, b):
    return H(max(a, min(b, D('0.5'))))

def tang(v):
    return -lo(1 - v), lo(1 - v) - lo(v)

def w_aff(a, b, f, g, tau):
    xm, ym = (a + b) / 2, (f + g) / 2
    hx, hy = (b - a) / 2, (g - f) / 2
    if xm < D('1e-3') or xm > 1 - D('1e-3') or ym < D('1e-3') or ym > 1 - D('1e-3') or xm*(1 - ym) < D('1e-3'):
        A, B = top(a, b), top(f, g)
        Hxy = top(a*(1 - g), b*(1 - f))
        best = min((1 - f)*A + tau*B, Hxy + max(D(0), tau - a)*B)
        if a >= tau and a > 0:
            g0 = tau / a
            best = min(best, g0*Hxy + (1 - g0)*(1 - f)*A)
        return (best / (1 + tau), D(0), D(0), D(0))

    ax0, ax1 = tang(xm); lx0, lx1 = ax0 + ax1*xm, ax1
    ay0, ay1 = tang(ym); ly0, ly1 = ay0 + ay1*ym, ay1
    zm = xm * (1 - ym)
    az0, az1 = tang(zm); lz0, lz1 = az0 + az1*zm, az1

    cands = [((1-ym)*lx0 + tau*ly0, (1-ym)*lx1, -lx0 + tau*ly1, abs(lx1)*hx*hy)]
    if b <= tau:
        cands.append((lz0 + (tau-xm)*ly0, lz1*(1-ym) - ly0, -lz1*xm + (tau-xm)*ly1, abs(lz1 + ly1)*hx*hy))
    elif a >= tau:
        cands.append((lz0, lz1*(1-ym), -lz1*xm, abs(lz1)*hx*hy))
    else:
        ta = tau - a
        cands.append((lz0 + ta*ly0, lz1*(1-ym), -lz1*xm + ta*ly1, abs(lz1)*hx*hy))

    if a >= tau:
        gm, gs = tau * xm / (a * b), tau / (a * b)
        c0 = gm*lz0 + (1-gm)*(1-ym)*lx0
        cx = gm*lz1*(1-ym) - gs*lz0 + (1-gm)*(1-ym)*lx1 + gs*(1-ym)*lx0
        cy = -gm*lz1*xm - (1-gm)*lx0
        c_xx = gs*(1-ym)*(lx1 - lz1)
        c_xy = gs*(lz1*xm - lx0) - gm*lz1 - (1-gm)*lx1
        c_xxy = gs*(lz1 - lx1)
        err = abs(c_xx)*hx*hx + abs(c_xy)*hx*hy + abs(c_xxy)*hx*hx*hy
        cands.append((c0, cx, cy, err))

    best = min(cands, key=lambda c: c[0] + c[3])
    inv = D(1) / (1 + tau)
    return tuple(v * inv for v in best)

def swap_aff(c):
    return (c[0], c[2], c[1], c[3])

# Certificate 1: Single tau = 0.293, NO majority prune, ALL [0, 1]^2 -> |A||B| <= 2.2265^n
rho1, bound1, tau1 = D('2.2265'), lo(D('2.2265')), D('0.293')
def check1(a, b, f, g):
    if a > g: return 0
    hx, hy = (b - a) / 2, (g - f) / 2
    c1, c2 = w_aff(a, b, f, g, tau1), swap_aff(w_aff(f, g, a, b, tau1))
    if (c1[0]+c2[0]) + abs(c1[1]+c2[1])*hx + abs(c1[2]+c2[2])*hy + (c1[3]+c2[3]) < bound1:
        return 1
    assert b - a > D('1e-6')
    m, n = (a + b) / 2, (f + g) / 2
    return sum(check1(x, y, r, s) for x, y in [(a, m), (m, b)] for r, s in [(f, n), (n, g)])

cnt1 = check1(D(0), D(1), D(0), D(1))
print(f'Claim 3 certified: |A||B| <= 2.2265^n ({cnt1} boxes)')

# Certificate 2: 3-tau convex combination + majority prune -> |A||B| <= 2.2257^n
rho2, bound2 = D('2.2257'), lo(D('2.2257'))
weights = [(D('0.274'), D('0.545')), (D('0.314'), D('0.291')), (D('0.340'), D('0.164'))]
assert sum(w for _, w in weights) == 1 and 2 / rho2 < D('0.9')
def check2(a, b, f, g):
    if a > g or rho2 * max(a, 1 - b, D('0.5')) * max(f, 1 - g, D('0.5')) > 1:
        return 0
    hx, hy = (b - a) / 2, (g - f) / 2
    c0 = cx = cy = err = D(0)
    for tau, w in weights:
        ta, tb = w_aff(a, b, f, g, tau), swap_aff(w_aff(f, g, a, b, tau))
        c0 += w*(ta[0] + tb[0]); cx += w*(ta[1] + tb[1])
        cy += w*(ta[2] + tb[2]); err += w*(ta[3] + tb[3])
    if c0 + abs(cx)*hx + abs(cy)*hy + err < bound2:
        return 1
    assert b - a > D('1e-6')
    m, n = (a + b) / 2, (f + g) / 2
    return sum(check2(x, y, r, s) for x, y in [(a, m), (m, b)] for r, s in [(f, n), (n, g)])

cnt2 = check2(D('0.1'), D('0.9'), D('0.1'), D('0.9'))
print(f'Claim 4 certified: |A||B| <= 2.2257^n ({cnt2} boxes)')
```

## Dead ends

1. **Combining Claim 2 with Sinkhorn-coupled bounds ($P_i(s), F_i(s)$, coupled Holzman–Körner $Q_i(s)$, zero-$I$-penalty $S_i = h(p_i) + h(q_i)$, and ternary $H_3(p_i, q_i, 1-p_i-q_i)$):** We solved joint LPs combining all of these bounds with $W_\tau^*$ over $s \in [0.64, 0.68]$. At the binding worst-case point $(x, y) \approx (0.348, 0.348)$ of $W_\tau^*$, every coupled bound has $\max_d$ strictly above $\ln(2.235)$ (and $\min_\lambda \max_d (\lambda S_i + (1-\lambda) F_i) \ge \ln(2.25)$ at $s = 2/3$), so the LP assigned zero weight to all coupled bounds.
2. **Unified $(\alpha, \tau)$ Prefix-Projection interpolation:** Combining $\alpha \in [0, 1]$ times the projection identity $H(X) + H(Y) - \mathbb{E}_A[H(Y_A)] \le \sum_i [L(1-x_i) + x_i(1-y_i) h(x_i)]$ with prefix weights $g_i \in [\alpha, 1]$ yields a valid two-parameter family $U_{\alpha, \tau}^*(x, y)$ unifying $W_\tau^*$ ($\alpha = 0$) and $P_i^{\mathrm{indep}}$ ($\alpha = 1, \tau = 0$). However, LP optimization over the full $(\alpha, \tau)$ grid puts 100% weight on $\alpha = 0$, because $P_i^{\mathrm{indep}}(0.348, 0.348) \approx \ln(2.2414) > \ln(2.2257)$.
3. **Half-recovering, half-cancellative improvement over $(9/4)^n$:** While the projected pair $(\mathcal{A}', \mathcal{D}')$ in Mond–Souza–Versteegen satisfies the full first recovering condition (so Claim 2's asymmetric bound $H(X') + \tau H(Y') \le \sum_i (1+\tau) w_\tau^*(x_i, y_i)$ applies) together with $H(Y') \le \sum_i (1-x_i) h(y_i)$, combining those independent-pair bounds alone yields only $2.2698^n > 2.25^n$.
4. **Extending Claim 2 directly to correlated couplings $\pi^*$:** Under a correlated coupling $(X, Y) \sim \pi^*$, $\mathbb{E}_{A \sim X}[H(Y_i \mid X=A, Y_{<i})] = \Pr(X_i=1) H(Y_i \mid X_i=1, X_{-i}, Y_{<i})$ does not equal $x_i H(Y_i \mid X, Y_{<i})$ because $Y_i$ correlates with $X_i$.
5. **Remaining barrier at $\approx 2.22567$:** Any coordinate-marginal bound built solely from Claim 2 hits a hard floor of $\approx 2.22567$ near $(x, y) \approx (0.348, 0.348)$ (where $g = \tau/x$ is active on both sides). Pushing substantially closer to $2$ appears to require exploiting multi-coordinate or global set-family structure beyond single-coordinate marginals.

## References

- Prior attempt consulted and audited: `attempts/sandglass-conjecture/2026-12-12-codex-new-r1-h.md`.
- Problem statement: `problems/sandglass-conjecture.md`.
- R. Ahlswede and G. Simonyi, "Note on the optimal size of recovering pairs," *Discrete Math.*, 1994.
- R. Holzman and J. Körner, "Cancellative pairs of families of sets," *European J. Combin.*, 1995.
- B. Mond, V. Souza, and L. Versteegen, "The sandglass conjecture beyond cancellative pairs," arXiv:2508.21819, 2025.
- Y. Fang and H. Huang, "On cancellative pairs of families of subsets," arXiv:2609.01483, 2026.
- S. Costa, "An improved upper bound for recovering pairs," arXiv:2610.03851, 2026.
- Novelty check: Checked `problems/sandglass-conjecture.md`, `2026-12-12-codex-new-r1-h.md`, and web search summaries of Fang–Huang (arXiv:2609.01483) and Costa (arXiv:2610.03851). Costa's Theorem 3.6 uses a fixed $x$-ordered piecewise-linear prefix profile (yielding $2.23949^n$, with Remark 4.4 noting a barrier at $2.2394$ for combinations of his marginal estimates), and `2026-12-12-codex-new-r1-h.md` achieved $2.2368^n$ via Sinkhorn coupling. Arbitrary coordinate reordering to realize pointwise-optimal $g_i(x_i, y_i) \in \{0, 1, \tau/x_i\}$ does not appear in those sources and improves the base to $2.2257$ (and $2.2265$ without pruning).

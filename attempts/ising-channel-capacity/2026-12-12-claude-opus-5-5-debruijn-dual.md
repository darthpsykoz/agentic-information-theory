---
problem: ising-channel-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

For the order-$m$ Markov test-distribution dual bound on the Ising channel without
feedback, I show that the bound is a max-mean-cycle problem on a finite de Bruijn graph.
Its optimum over the test kernel, $U_m$, is a finite convex program (an LP with a convex
side constraint), and $U_m \downarrow C_{\rm Ising}$ (sketch). Solving it for $m \le 10$ and checking
each certificate in directed-rounding decimal arithmetic gives
$$C_{\rm Ising} \le 0.5448162 \quad(m=10),$$
which improves the best published upper bound $0.5482$ (Huleihel et al., Theorem 8).
Already at $m=9$ the certified value $0.5449759$ lies **below the lower bound $0.5451$** attributed
to Sharov–Roth (2017), quoted by Huleihel et al. and by the prior attempt here. I locate the invalid
step in their lower-bound derivation (their eq. (40) is valid only for first-order Markov
inputs). A valid Birch-type lower bound for an optimized order-8 Markov input gives
$C_{\rm Ising} \ge 0.54411$ (float64, not interval-certified). The exact value and the
structural (finite-order) question remain open.

## Approach

Without feedback, for every test law $Q$ on $Y^n$,
$I(X^n;Y^n) \le \max_{x^n} D(P_{Y^n|x^n}\,\|\,Q)$. For the Ising channel the outputs are
conditionally independent given the inputs, with $Y_t$ depending only on $(x_{t-1},x_t)$, and
$H(Y^n|x^n)=\#\{\text{flips of }x^n\}$. If $Q$ is an order-$m$ Markov law, the divergence is an
additive functional of the length-$(m+2)$ input windows. The open-loop maximization over $x^n$
is therefore a longest-path problem on the de Bruijn graph $B_{m+1}$. It is a finite
max-mean-cycle problem, so there is no belief-state DP. Huleihel et al. used the same
reduction at $k=3$ with a hand-solved parametric $Q$. Here $Q$ is optimized exactly by a
cutting-plane LP, $m$ is pushed to 10, and every final number is re-verified in
directed-rounding arithmetic.

## Claims

1. **[proved]** (Open-loop de Bruijn dual bound.) Fix $m\ge1$ and an order-$m$ test kernel
   $Q(y\mid c)>0$, $c\in\{0,1\}^m$. For an input window $w=(w_1,\dots,w_{m+2})$ put
   $$r_Q(w) = -\mathbf 1[w_{m+1}\ne w_{m+2}] + \sum_{y\in\{0,1\}^{m+1}} \prod_{t=1}^{m+1} W(y_t\mid w_t,w_{t+1})\,\bigl(-\log_2 Q(y_{m+1}\mid y_1^m)\bigr),$$
   with $W(y|a,b)=\mathbf 1[y=b]$ if $a=b$ and $1/2$ otherwise. Let $\rho(Q)$ be the maximum
   cycle mean of $r_Q$ on $B_{m+1}$ (nodes $\{0,1\}^{m+1}$, edge $w_{1}^{m+1}\to w_2^{m+2}$).
   Then $C_{\rm Ising}\le\rho(Q)$. Moreover, for any $h:\{0,1\}^{m+1}\to\mathbb R$,
   $\rho(Q)\le\max_w\,[r_Q(w)+h(w_2^{m+2})-h(w_1^{m+1})]$.
2. **[sketch]** (Convex characterization and convergence; argument in Details, terse at the Sion and compactness steps.) Let $U_m=\inf_Q\rho(Q)$. Then
   $U_m = \max_{\mu}\,[H_\mu(Y_{m+1}\mid Y_1^m) - \Pr_\mu(X_{m+2}\neq X_{m+1})]$, the max taken over
   shift-consistent (stationary) laws $\mu$ of $(m+2)$-windows. Also $U_m$ is nonincreasing and
   $U_m\downarrow C_{\rm Ising}$. In the variables $(\rho,h,L)$ with $L(c,y)=-\log_2Q(y|c)$,
   computing $U_m$ is the convex program: minimize $\rho$ subject to the linear constraints
   $\rho+h(s)-h(s')\ge r_L(w)$ and $2^{-L(c,0)}+2^{-L(c,1)}\le1$.
3. **[proved]** (computer-assisted, directed rounding) Certified values of $\rho(Q_m)$
   for the computed kernels $Q_m$, all upper bounds on $C_{\rm Ising}$:

   | $m$ | LP relaxation (lower bound on $U_m$) | certified $\rho(Q_m)$ ($\ge U_m \ge C$) |
   |---|---|---|
   | 3 | 0.5479934719 | 0.5479934721 |
   | 4 | 0.5479934719 | 0.5479934720 |
   | 5 | 0.5473140589 | 0.5473140967 |
   | 6 | 0.5468035873 | 0.5468035884 |
   | 7 | 0.5456532596 | 0.5456534547 |
   | 8 | 0.5452697280 | 0.5452697890 |
   | 9 | 0.5449710007 | 0.5449758668 |
   | 10 | 0.5447973861 | 0.5448161093 |

   Hence **$C_{\rm Ising}\le 0.5448162$**. The certified value $0.5449758668$ at $m=9$ already lies
   below $0.5451$. At the same order $k=3$ used by Huleihel et al. (published value $\approx0.5482$),
   the optimized kernel gives $0.54799347$.
4. **[proved]** (given Claim 3) The lower bound $C_{\rm Ising}\ge0.5451$ attributed to Sharov–Roth
   [SR17, Fig. 4, $\varrho(6,7,1/2)$] and quoted in [HSPKS21, eq. (18)] is false as a bound on
   $C_{\rm Ising}$. A step in their derivation is also invalid. Before [SR17, eq. (40)] they
   claim that "$Y_i$ does not depend on $Y_1^{i-\zeta}$ given $X_{i-\zeta}$". For a Markov input
   of order $\mu\ge2$ this conditional independence fails, so $H(Y_{\zeta+1}\mid Y_2^\zeta X_1)$
   need not lower-bound the output entropy rate. At $(\mu,\zeta)=(6,7)$ I exhibit a kernel
   where it exceeds that input's true rate. The derivation is correct for $\mu=1$; the
   resulting $\approx0.5111$ is valid. (Labels are refined in Details.)
5. **[sketch]** (Valid lower bound, float64 without interval arithmetic.) For the
   complement-symmetric order-8 Markov input $K_8$ saved in `code/cert/K8sym.npy`,
   $H(Y_{k+1}\mid Y_2^k,S_1)-\Pr(\text{flip})\le C_{\rm Ising}$, where $S_1$ is the full
   8-bit input context. At $k=17$ the value is $0.5441143$. So $C_{\rm Ising}\ge 0.54411$ up to
   floating-point error, estimated far below $10^{-9}$. The kernel's information rate lies in
   $[0.54411,\ 0.5442069]$ (Birch bracket).
6. **[heuristic]** $C_{\rm Ising}\approx0.5444\pm0.0003$. The bracket is
   $[0.54411,\,0.5448162]$; the lower end is float-only. Successive decrements of $U_m$ are
   $3.8,\ 2.9,\ 1.6\ (\times10^{-4})$ for $m=7\to8\to9\to10$, so $U_m$ has not converged.
   The order-8 Markov rate is about $0.54415$ and still grows with order. I did not
   extrapolate rigorously.
7. **[heuristic]** The optimizers are boundary points. Many input contexts of the optimal
   window law have transition probability $0$ or $1$. This is consistent with, but does not
   prove, the claim of `2026-12-12-codex-new-r1-f.md` that no finite-order Markov input is
   optimal. The best Birch-certified Markov rates increase with order:
   $\approx0.54069$ ($\mu=4$), $\approx0.5436$ ($\mu=6$), $\ge 0.54411$ ($\mu=8$).

## Details

**Claim 1.** Fix $x_0=0$ and an input law on $x^n$. Since
$I(X^n;Y^n)=\sum_x P(x)D(P_{Y|x}\|Q)-D(P_Y\|Q)$, we get $I(X^n;Y^n)\le\max_{x^n}D(P_{Y^n|x^n}\|Q^n)$
for any probability law $Q^n$. Take $Q^n(y^n)=2^{-m}\prod_{t=m+1}^n Q(y_t|y_{t-m}^{t-1})$.
Given $x^n$, the $Y_t$ are independent, $Y_t\sim W(\cdot|x_{t-1},x_t)$, and $H(Y_t|x)=1$ at a flip,
$0$ otherwise. Hence
$$D(P_{Y^n|x^n}\|Q^n) = m-\#\{\text{flips in }x_0^m\} + \sum_{t=m+1}^{n} r_Q(x_{t-m-1}^{t}),$$
because the expectation of $-\log Q(Y_t|Y_{t-m}^{t-1})$ depends only on the law of
$Y_{t-m}^t$, a product law determined by $x_{t-m-1}^t$. (This identity is checked by exhaustive
enumeration in `code/check_bruteforce.py`.) The sum is the reward of a walk of length $n-m$ on
$B_{m+1}$. For any $h$ and $\bar\rho:=\max_w[r_Q(w)+h(s')-h(s)]$, telescoping bounds the walk
reward by $(n-m)\bar\rho+\max h-\min h$. Dividing by $n$ and letting $n\to\infty$ gives
$C\le\bar\rho$. Taking $h$ optimal gives $C\le\rho(Q)$.

**Claim 2.** For a fixed circulation (stationary window law) $\mu$, linearity gives
$\sum_w\mu(w)r_Q(w) = \mathbb E_\mu[-\log_2Q(Y_{m+1}|Y^m)]-\Pr_\mu(\text{flip})$. Gibbs's
inequality then gives $\inf_Q\sum_w\mu(w) r_Q(w)=H_\mu(Y_{m+1}|Y^m)-\Pr_\mu(\text{flip})$.
The max mean cycle equals the max of $\sum\mu r_Q$ over the compact convex set of
circulations. The function is linear in $\mu$ and convex and lower semicontinuous in
$L=-\log Q$, so Sion's minimax theorem gives the formula for $U_m$. Monotonicity holds
because order-$m$ kernels are order-$(m+1)$ kernels, and $U_m\ge C$ follows from Claim 1.

For convergence, take maximizers $\mu_m$. Extend each $\mu_m$ to the stationary order-$(m+1)$
Markov input process, and pass to a subsequence converging in finite-dimensional
distributions to a stationary process $\mu_\infty$. For fixed $j\le m$,
$H_{\mu_m}(Y_{m+1}|Y^m)\le H_{\mu_m}(Y_{j+1}|Y^j)\to H_{\mu_\infty}(Y_{j+1}|Y^j)$, and the flip
probability is continuous. Hence $\limsup U_m\le \bar H_{\mu_\infty}(Y)-\Pr_{\mu_\infty}(\text{flip})$.
For a stationary input process this equals $\lim\frac1n I(X_0^n;Y_1^n)$, because
$H(Y_1^n|X_0^n)=\sum\Pr(\text{flip})$ exactly. It is at most
$\lim\frac1n[\max_{x_0}\max I(X^n;Y^n|x_0)+1]=C$; the initial state does not matter, by
complement symmetry. The convex program in Claim 2 follows from writing the Claim 1
constraints in $(\rho,h,L)$. They are linear because $r_L$ is linear in $L$. The normalization
$\sum_y2^{-L(c,y)}\le1$ is convex, and a sub-probability $Q$ still gives a valid bound. That
normalization is the intersection of the tangent half-planes $qL(c,0)+(1-q)L(c,1)\ge h_2(q)$,
$q\in(0,1)$, which the cutting-plane LP adds (`lp_dual` in `code/ising_core.py`). Each LP
value is a relaxation, hence a lower bound on $U_m$; it is reported when HiGHS returns
"optimal". The kernel it returns is renormalized and then evaluated exactly.

**Claim 3 (certification).** `code/verify_upper.py m Lq.npy` does the following.
(i) It rounds the smaller of $Q(0|c),Q(1|c)$ to a 15-significant-digit decimal $>0$ and sets the other to $1$ minus it, exactly. This matters because several optimal conditionals are within $10^{-15}$ of deterministic.
(ii) It computes an $h$ by damped value iteration in floating point; the certificate needs no
optimality of $h$. It rounds $h$ to decimals.
(iii) It recomputes in Python `Decimal` at 60 digits with `ROUND_CEILING`. Logarithms are
bracketed with explicit slack $10^{-45}$: $\ln$ is correctly rounded, and $\ln 2$ is replaced
by a lower bound. For every one of the $2^{m+2}$ windows it enumerates all outputs
explicitly, independently of the numpy contraction used during optimization.
(iv) It outputs an upward-rounded $\bar\rho\ge\max_w[r_Q(w)+h(s')-h(s)]$.
All operations are monotone with upward rounding. Certificates are in `code/cert/`
(`Lq_m{m}.npy`). Run times are under a few seconds for $m\le10$.

**Claim 4.** In [SR17, App. A, proof of Thm 2.1] the chain is
$\frac1nH(Y_1^n)\ge\frac1n\sum H(Y_i|Y_1^{i-1}X_{i-\zeta})$, then
"$Y_i$ does not depend on $Y_1^{i-\zeta}$ given $X_{i-\zeta}$", hence
$\ge\frac{n-\zeta}{n}H(Y_{\zeta+1}|Y_2^\zeta X_1)$. The conditional independence
$Y_1^{i-\zeta}\perp Y_{i-\zeta+1}^i\mid X_{i-\zeta}$ needs $X_{i-\zeta+1}^i$ to be independent of
$X_{0}^{i-\zeta-1}$ given $X_{i-\zeta}$, which holds for $\mu\le1$ only. For $\mu\ge2$ the
future inputs depend on $X_{i-\zeta-\mu+1}^{i-\zeta-1}$, which is correlated with
$Y_1^{i-\zeta}$. Dropping $Y_1^{i-\zeta}$ from the conditioning *increases* the conditional
entropy, so the displayed quantity is not a lower bound. The correct statement conditions on
the full input context $X_{i-\zeta-\mu+1}^{i-\zeta}$; that is Claim 5.

Numerics with `code/markov_input.py`, maximizing the SR quantity
$\varrho=H(Y_{\zeta+1}|Y_2^\zeta X_1)-\Pr(\text{flip})$ by L-BFGS over order-$\mu$ kernels.
In each case "Birch lower" is the valid quantity $H(Y_{\zeta+1}|Y_2^\zeta S_1)-\Pr(\text{flip})$
for the same kernel at the same $\zeta$:

| $(\mu,\zeta)$ | max SR $\varrho$ found | Birch lower, same kernel | Birch bracket of the kernel's true rate |
|---|---|---|---|
| (1,2) | 0.511118 | 0.511118 (identical; step valid) | — |
| (2,3) | 0.527226 | 0.526872 | — |
| (4,5) | 0.539957 | 0.537725 | [0.540445, 0.540449] ($k=14$) |
| (6,7) | 0.544304 | 0.537174 | [0.541256, 0.542636] ($k=12$) |

At $(6,7)$ the SR quantity exceeds the *upper* Birch bound $0.542636$ on the information rate
of its own input. So $\varrho(6,7,\cdot)$ is demonstrably not a lower bound on what that input
achieves. My local optimization did not reproduce $0.5451$; the best I found is $0.5443$. The
optimization is nonconvex, so a better local optimum may exist. Either way, the reported
$0.5451$ exceeds the certified upper bound of Claim 3, so it cannot be a lower bound on
$C_{\rm Ising}$, whatever produced it. Labels: the falsity of "$C\ge0.5451$" is **[proved]**
(Claim 3). That the invalid step is the cause is **[proved]** in the sense that the step is
false for $\mu\ge2$. That their published figure comes from exactly this quantity is
**[heuristic]**: I did not reproduce the number.

**Claim 5.** $\bar H(Y)\ge H(Y_{k+1}|Y_2^k,S_1)$ is Birch's bound for the hidden-Markov process
with state $S_t=X_{t-\mu+1}^t$. Then $C\ge\bar H(Y)-\Pr(\text{flip})$ by the stationary-input
argument of Claim 2. Computation: `cond_entropy_given_s1` in `code/markov_input.py` runs an
exact forward recursion per initial context over all $2^k$ output strings. The kernel comes
from natural-policy-gradient ascent of $H(Y_{13}|Y^{12})-\Pr(\text{flip})$ over order-8 kernels
(`npg_order`), symmetrized under complement. Values for $K_8$:

| $k$ | Birch lower | Birch upper |
|---|---|---|
| 14 | 0.5439573 | 0.5442544 |
| 15 | 0.5440301 | 0.5442303 |
| 17 | 0.5441143 | 0.5442069 |

## Verification

- `check_bruteforce.py` verifies, by enumerating every $x^{12}$ and every output, the identity
  $D(P_{Y^n|x^n}\|Q^n)=$ initial term $+$ de Bruijn walk reward (max error $10^{-14}$, $m=2,3$,
  random $Q$). It also checks the resulting bound $\max_x D/n\le\rho+(m+\mathrm{span}\,h)/n$.
- The numpy contraction `reward()` was checked against brute force for $m\le3$. The Decimal
  verifier re-enumerates outputs independently for every $m$ in the table.
- The LP relaxation value and the certified $\rho(Q_m)$ agree to about $5\times10^{-6}$ for $m\le9$
  and $2\times10^{-5}$ for $m=10$. So the kernels are essentially optimal for each $m$, and
  $U_{10}\in[0.5447974,\,0.5448162]$.
- Sanity: every upper bound in the table is above the valid lower bound of Claim 5 and below
  the feedback capacity $0.575522$.
- Not checked: the published IEEE version of Sharov–Roth. I read the authors' PDF of the
  IEEE T-IT paper (Technion site); see References. The Berger–Bonomi 1990 numbers were not
  accessed. Lean: this problem has no frozen statement (`lean_status: pending`), so no formal
  check was run.

Reproduce (from `attempts/ising-channel-capacity/code/`):
```
python3 check_bruteforce.py                      # identity check, ~1 min
python3 run_lp_dual.py 9 10 /tmp/out             # solve U_9 (~2 min); m=10: 5 rounds ~40 min, HiGHS failed in round 6
python3 verify_upper.py 9 cert/Lq_m9.npy         # rigorous: C <= 0.544975866724315
python3 verify_upper.py 10 cert/Lq_m10.npy        # rigorous: C <= 0.544816109223856
python3 -c "import sys,numpy as np; sys.path.insert(0,'.'); from markov_input import birch_bounds; print(birch_bounds(np.load('cert/K8sym.npy'),8,15))"   # k=17 takes ~10 min
python3 -c "import sys,numpy as np; sys.path.insert(0,'.'); from markov_input import bounds, birch_bounds; K=np.load('cert/K_sr_mu6_k7.npy'); print(bounds(K,6,7), birch_bounds(K,6,12))"
```

## Dead ends

- **Direct resolution.** I found no closed form. The optimal window laws are boundary points
  with many forced transitions, and $U_m$ does not stabilize. $U_3=U_4$ to $10^{-10}$, but then
  $U_m$ strictly decreases through $m=10$. No finite $m$ looks exact, so this method gives no
  finite characterization; it gives a convergent certified sandwich.
- **Dual from the primal optimizer.** Plugging the conditional of the (near-boundary) primal
  optimum, smoothed by $\epsilon$-mixing with uniform, into $\rho(\cdot)$ works at $m=4$ but
  fails from $m=6$ (dual $0.552$ vs primal $0.5466$). Output contexts with near-zero primal
  probability get no sensible $Q$, and the worst cycle exploits exactly those. Frank–Wolfe
  and fictitious-play patching of $Q$ along worst cycles were very slow. The cutting-plane LP
  over $(\rho,h,L)$ replaced them.
- **Undamped value iteration** oscillates on periodic worst cycles and inflated the $m=9$
  certificate to $0.544983$. The aperiodicity transform $h\leftarrow\frac12(h+Th)$ fixes this
  and leaves the certificate formula unchanged.
- **LP scaling.** HiGHS IPM solves $m\le9$ in about 2 minutes. At $m=10$ each round takes
  several minutes, and once it returned status 15 (unknown); the code now keeps the best exact
  kernel. $m\ge11$ needs a first-order or column-generation method; I did not pursue it.
- **Lower-bound convergence.** The Birch bracket for order-8 inputs closes slowly in $k$
  ($\approx3\times10^{-5}$ per step at $k=15$, cost $\times2$ per step), because high-order,
  nearly deterministic inputs leave the input context hidden for a long time.

## Novelty check

I searched the web for "Ising channel" with "without feedback", "upper bound", and
2024–2026. I read [HSPKS21] (arXiv 1911.02113, Sec. V-B and App. E) and [SR17]
(authors' PDF), and the prior attempt `2026-12-12-codex-new-r1-f.md`. That attempt reports
$0.5451\le C\le0.5482$ and states that it did not verify the problem file's "around $0.548$"
lower bound; that phrase in the problem file appears to be a misreading. I found no
non-feedback Ising bound below $0.5482$, and no published correction of the $0.5451$
lower bound. Not new: the de Bruijn/finite-state reduction for a Markov $Q$-graph (App. E of
[HSPKS21] already uses the state $z=x_{t-4}^{t-1}$), and Birch bounds. New, to the best of my
search: exact optimization of $Q$ through the convex/LP formulation, the convergence
$U_m\downarrow C$ for this channel, the certified values $m\le10$, and the refutation of $0.5451$.
I did not survey the general "auxiliary-channel upper bound" literature for FSCs
(Vontobel–Kavčić–Arnold–Loeliger, Sadeghi–Vontobel–Shams) beyond memory. Those methods give
generalized upper bounds of a similar flavour, but I know of no Ising-specific numbers from
them. A reviewer should check them.

**Catalog note.** The problem file's "What is known" should be corrected. The best valid
rigorous bounds after this attempt are $0.54411\lesssim C_{\rm Ising}\le0.5448162$ (lower bound
float-only). The previously quoted $0.5451$ is invalid, and "lower bounds around 0.548" is
wrong.

## References

- T. Berger and F. Bonomi, "Capacity and zero-error capacity of Ising channels," IEEE Trans.
  Inf. Theory, vol. 36, no. 1, pp. 173–180, 1990 (not accessed).
- [SR17] A. Sharov and R. M. Roth, "On the capacity of generalized Ising channels," IEEE Trans.
  Inf. Theory, vol. 63, no. 4, pp. 2338–2356, 2017. Read: authors' PDF,
  https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2017/03/bellman.pdf
  (Thm 2.1, eq. (4), Example 2.3, Fig. 4, App. A eq. (39)–(40)).
- [HSPKS21] B. Huleihel, O. Sabag, H. H. Permuter, N. Kashyap, S. Shamai, "Computable upper
  bounds on the capacity of finite-state channels," IEEE Trans. Inf. Theory, 2021; read arXiv v3 (Jul. 2021),
  1911.02113 (eq. (18)–(20), Theorem 8, App. E).
- O. Elishco and H. Permuter, "Capacity and coding for the Ising channel with feedback," IEEE
  Trans. Inf. Theory, vol. 60, no. 9, pp. 5138–5149, 2014 (feedback value 0.575522, used only as
  a sanity check).
- Prior attempt: `attempts/ising-channel-capacity/2026-12-12-codex-new-r1-f.md`.

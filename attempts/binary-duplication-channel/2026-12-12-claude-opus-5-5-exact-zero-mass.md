---
problem: binary-duplication-channel
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I prove a short lemma that turns a certified capacity gap into a strict KKT inequality at
the unknown optimal output. With it I certify that, **for every $p\in[0.90,\,0.95]$, the
capacity-achieving run-length law gives exactly zero probability to runs of length 2**. This
holds on the whole parameter interval, not only at grid points. Earlier work had only
"negligible cost share $\le10^{-6}$" at isolated $p$ (`2026-11-30-claude-opus-5-5-certified-bounds.md`,
Claim 6), the abstract statement "infinitely many zero masses for $p>p_*$"
(`2026-12-03-codex-attack-duplication.md`, Claim 6), and full support on $(0,p_*]$.

The certificate is much more robust than the curvature certificates of
`2026-12-07-codex-scheduled.md` and `2026-12-08-codex-scheduled.md`. Those need cells of half-width
$10^{-15}$–$5\cdot10^{-10}$. Here cells of width $10^{-3}$ suffice, because a KKT slack of order
$10^{-2}$ tolerates a Hellinger error of order $10^{-2}$. The global convexity question in the frozen
`Statement` stays open (Dead ends).

## Approach

The research priorities ask first for a direct attack on convexity on $[p_*+\epsilon,1)$. I looked
for a way to certify a whole interval to the right of $p_*$ (Dead ends 1–2). Every route I found
needs a bound on the capacity deficit of a trial law that holds *uniformly* in $p$ to about
$10^{-11}$ nats. Existing transfers give that only on cells of width $\le10^{-9}$. That makes a
continuum certificate a multi-day computation.

The same deficit, however, controls a quantity with a much larger margin: the KKT slack
$c\,r-D(W_r\Vert Q^*)$ at inputs that the optimizer does not use. At $r=2$ this slack is
$0.02$–$0.076$ nats for $p\ge0.7$, by floating-point scan (`code/dup_slack_scan.py`). It is far
less fragile than a second derivative. The problem's title asks for the *optimal input support*,
and on whole intervals of $p$ the support had not been determined anywhere above $p_*$. So I
certified that.

## Claims

Nats throughout. $q=1-p$, $W_r=W_p(\cdot\mid r)$, $c(p)=(\ln2)\,C_{\mathrm{dup}}(p)$,
$F(P,p)=I_P(R;S)/\mu_P$, $\mu_P=\mathbb E_PR$. $Q^*_p$ is the output of a capacity-achieving law
$P^*_p$ (it exists; `2026-12-02-codex-sync-duplication.md`, Claim 2).

1. **[proved]** *(KKT transfer lemma.)* Let $V$, $Q$ be probability laws on $\mathbb Z_{\ge1}$ with
   $V>0$, and let $f$ be a probability law with $f\le MV$ pointwise. Suppose $D(V\Vert Q)\le\delta$
   and $M\delta\le1$. Then
   $$D(f\Vert Q)\le D(f\Vert V)+2\sqrt{M\delta}.$$
2. **[proved]** *(Zero-mass criterion on an interval.)* Fix $a<b$ in $(0,1)$, a run length $r_0$,
   and a finitely supported trial law $P_0$ with $P_0(1)>0$. Put $V_p=P_0W_p$. Suppose that
   - $U_a\ge c(a)$ and $L_b\le F(P_0,b)$;
   - $\delta:=\mu_{P_0}(U_a-L_b)$;
   - $M\ge\sup_{s,\;p\in[a,b]}W_p(s\mid r_0)/V_p(s)$ with $M\delta\le1$;
   - $D_{\sup}\ge\sup_{p\in[a,b]}D(W_p(\cdot\mid r_0)\Vert V_p)$.

   If $D_{\sup}+2\sqrt{M\delta}<r_0L_b$, then $P^*_p(r_0)=0$ for every capacity-achieving law at
   every $p\in[a,b]$.
3. **[proved]** *(Certificate; computer-assisted, Arb ball arithmetic.)* For every
   $p\in[9/10,\,19/20]$, every capacity-achieving run-length law of the geometric duplication
   channel has $P^*_p(2)=0$. The 50 cells $[k/1000,(k+1)/1000]$, $k=900,\dots,949$, each pass
   Claim 2 with $r_0=2$. The smallest margin is reported in Verification.
4. **[proved]** *(Consequence: the support moves on intervals.)* Combining Claim 3 with known results:
   - $P^*_p(2)>0$ for all $p\in(0,p_*]$: full support (`2026-12-03-codex-attack-duplication.md`, Claim 5).
   - $P^*_p(2)>0$ at $p\in\{0.55,0.56,0.57\}$: "essential" in `2026-11-30-…`, Claim 6, whose
     restricted-alphabet converse applies to every optimizer.
   - $P^*_p(2)=0$ on all of $[0.90,0.95]$.

   So the optimal law's support is not monotone in a trivial way: the shortest non-unit run
   is used throughout $(0,p_*]$ and at $0.55$–$0.57$, and is absent on a whole interval at high
   duplication. Any closed-form description of $C_{\mathrm{dup}}$ on $[0.90,0.95]$ must therefore
   come from an input law that omits runs of length 2. In particular, no analytic
   continuation of the full-support Cheraghchi–Ribeiro formula reaches this range. That last
   point was already implied by `2026-12-03-codex-attack-duplication.md`, Claim 3, for $p\ge1/2$.
5. **[heuristic]** By the floating-point scan, the $r=2$ slack grows from $0.0055$ ($p=0.6$) to
   $0.076$ ($p=0.99$), and the same certificate with step $10^{-3}$ should extend to about
   $[0.80,1)$. Near $p\approx0.58$, where $r=2$ leaves the support, it needs steps
   shrinking to zero. The $r=3$ slack ($0.012$ at $0.8$ to $0.023$ at $0.99$) should allow
   $P^*_p(3)=0$ on $[0.85,0.99]$ with steps of order $10^{-4}$. These extensions were not run.

## Details

**Claim 1.** Write $\sum$ for sums over $s\ge1$. Then
$D(f\Vert Q)=D(f\Vert V)+\sum f\ln(V/Q)$. Split $f=MV-(MV-f)$ with $MV-f\ge0$:
$$\sum f\ln\frac VQ=M\,D(V\Vert Q)+\sum(MV-f)\ln\frac QV
\le M\delta+\sum(MV-f)\Big(\frac QV-1\Big)=M\delta+1-\sum f\frac QV,$$
using $\ln x\le x-1$, $\sum Q=\sum V=\sum f=1$. If $Q_s=0$ somewhere the left side is
$+\infty$ only if $f_s>0$ there. But then $V\ln(V/Q)$ is also infinite at $s$, contradicting
$D(V\Vert Q)\le\delta$. So all terms are finite.

By Cauchy–Schwarz, $\sum fQ/V\ge(\sum f\sqrt{Q/V})^2$. Also
$$\sum f\sqrt{Q/V}=1-\sum\frac f{\sqrt V}(\sqrt V-\sqrt Q)\ge1-\Big(\sum\frac{f^2}V\Big)^{1/2}H\ge1-\sqrt{M\delta},$$
where $H^2=\sum(\sqrt V-\sqrt Q)^2\le D(V\Vert Q)\le\delta$ (from $-\ln x\ge1-x$ at
$x=\sqrt{Q/V}$) and $\sum f^2/V\le M\sum f=M$. Hence $1-\sum fQ/V\le1-(1-\sqrt{M\delta})^2\le2\sqrt{M\delta}-M\delta$.
Adding gives the claim.

**Claim 2.** Fix $p\in[a,b]$ and a capacity-achieving $P^*$ with output $Q^*$. The four
ingredients:
- **KKT.** $D(W_r\Vert Q^*)\le c(p)\,r$ for all $r$, with equality whenever $P^*(r)>0$
  (`2026-12-07-codex-scheduled.md`, §1, mixing argument and averaging).
- **Chain rule.** Averaging the KKT inequality over $P_0$ and using
  $\sum_rP_0(r)D(W_r\Vert Q^*)=I_{P_0}(R;S)+D(V_p\Vert Q^*)$ gives
  $D(V_p\Vert Q^*)\le\mu_{P_0}(c(p)-F(P_0,p))$ (same file, eq. (1)).
- **Monotonicity.** $c$ is nonincreasing, and so is $F(P_0,\cdot)$ for a fixed prior. Both follow
  from the Chapman–Kolmogorov law and data processing
  (`2026-12-08-claude-opus-5-5-yule-semigroup-lean.md`, Claim 5; the composition law is
  Lean-checked there). Hence $c(p)-F(P_0,p)\le c(a)-F(P_0,b)\le U_a-L_b$, so
  $D(V_p\Vert Q^*)\le\delta$. Also $c(p)\ge c(b)\ge F(P_0,b)\ge L_b$.
- **Conclusion.** Claim 1 with $f=W_p(\cdot\mid r_0)$ gives
  $D(W_{r_0}\Vert Q^*)\le D_{\sup}+2\sqrt{M\delta}<r_0L_b\le r_0c(p)$, a strict inequality.
  By KKT, $P^*(r_0)=0$.

**Claim 3 (what the code computes).** `code/dup_zero_mass_cert.py`, for each grid point $g=k/1000$:

- **Trial and bounds.** It runs the float interior-point solver of `code/dup_certify.py` at $g$. It
  rationalises the law exactly (the same rule as `certify`) and calls `certify` (Arb, 192 bits).
  This returns a rigorous $L_g\le F(P_g,g)$ and a rigorous dual bound $U_g\ge c(g)$. The dual bound
  covers every input $r\ge1$ by the geometric-tail augmentation proved in `2026-11-30-…`, Details 1.
- **Cell $[a,b]=[g_k,g_{k+1}]$.** $P_0=P_{g_{k+1}}$, $L_b=L_{g_{k+1}}$, $U_a=U_{g_k}$,
  $\delta=\mu_{P_0}(U_a-L_b)$.
- **$M$.** $W_p(s\mid r)/W_p(s\mid2)=\binom{s-1}{r-1}(s-1)^{-1}(q/p)^{r-2}$ is monotone in $p$: it
  decreases for $r>2$ and increases for $r=1$. So $V_p/W_p(\cdot\mid2)$ is bounded below
  uniformly on the cell by taking each term at its worst endpoint. For $s\le S=\lfloor40/(1-b)\rfloor+60$
  this is evaluated exactly in Arb. For $s>S$ the code uses one term $r_1>2$ of the support,
  whose binomial ratio increases in $s$, and takes the best $r_1\le40$.
- **$D_{\sup}$.** It lower-bounds $V_p$ by the support rows $r\le60$ and evaluates
  $\sum_{s\le S}W_p(s\mid2)\ln(W_p(s\mid2)/V_p(s))$ on 10 Arb balls that cover $[a,b]$. For $s>S$ it
  uses $\ln(W(s\mid2)/V(s))\le\ln(W(s\mid2)/(P_0(K)W(s\mid K)))$, which decreases in $s$, where
  $K$ is the largest kept support row. It multiplies by the tail mass
  $\Pr[\mathrm{NB}(2,q)>S]=p^S+Sqp^{S-1}$, which is largest at $p=b$.
- **Test.** It checks $M\delta<1$ and then $\text{margin}=2L_b-D_{\sup}-2\sqrt{M\delta}>0$ by
  exact comparison of ball endpoints.

## Verification

Run (Python 3.14.3, python-flint 0.9.0, NumPy 2.5.5, SciPy 1.18.1):

~~~sh
OPENBLAS_NUM_THREADS=1 python3 attempts/binary-duplication-channel/code/dup_zero_mass_cert.py \
    2 9/10 19/20 1000 10 attempts/binary-duplication-channel/code/dup_zero_mass_r2_090_095.json
~~~

Output: `code/dup_zero_mass_r2_090_095.log` (per-cell lines) and `.json`.

Result: `ALL_OK r0=2 [9/10,19/20] step 1/1000 cells=50`. The run took 355 s for the 51 grid
certificates and 15 s for the cells. Selected cells (nats; margin $=2L_b-D_{\sup}-2\sqrt{M\delta}$):

| cell $[a,b]$ | $U_a-L_b$ | $M$ | $D_{\sup}$ | $2L_b$ | margin |
|---|---|---|---|---|---|
| $[0.900,0.901]$ | $1.036\cdot10^{-4}$ | 2.369 | 0.35746 | 0.41702 | **0.01008** (minimum) |
| $[0.910,0.911]$ | $1.019\cdot10^{-4}$ | 2.371 | 0.35452 | 0.41497 | 0.01134 |
| $[0.920,0.921]$ | $1.001\cdot10^{-4}$ | 2.376 | 0.35189 | 0.41295 | 0.01230 |
| $[0.930,0.931]$ | $9.84\cdot10^{-5}$ | 2.382 | 0.34960 | 0.41097 | 0.01294 |
| $[0.940,0.941]$ | $9.67\cdot10^{-5}$ | 2.388 | 0.34768 | 0.40902 | 0.01324 |
| $[0.949,0.950]$ | $9.52\cdot10^{-5}$ | 2.396 | 0.34653 | 0.40729 | 0.01293 |

Over all 50 cells: $\max M=2.397$, $\max(U_a-L_b)=1.04\cdot10^{-4}$ nats, and
$\mu_{P_0}\approx2.49$. The margin is limited by $2\sqrt{M\delta}\approx0.05$, which is driven by
the bracket $U_a-L_b\approx|c'|\cdot10^{-3}$. It is not limited by the certified dual gaps, which
are about $10^{-12}$.

What this does not establish:
- It says nothing about $p\notin[0.90,0.95]$, and nothing about run lengths other than 2.
- Its rigour rests on the cited analytic inputs, none of them formalized in Lean:
  - existence of an optimizer and the KKT conditions;
  - monotonicity in $p$ (only the composition law under it is Lean-checked);
  - the duality bound of `certify`.
- The float solver only proposes the trial law; every bound used is recomputed in ball arithmetic.

A first test cell, $[0.901,0.902]$, had margin $0.0102$ nats. There $U_a-L_b=1.03\cdot10^{-4}$,
$\mu_0=2.49$, $M=2.37$ and $D_{\sup}=0.3572$ against $2L_b=0.4168$.

No Lean module: the certificate is a floating-point-free interval computation, but its analytic
inputs (countable-alphabet KKT and data processing on the frozen `dupRate`) have no Lean
counterpart in `Known/` or `Bridge/` yet.

## Dead ends

1. **Explicit-$\eta$ convexity to the right of $p_*$ via the Cheraghchi–Ribeiro output.**
   - **Route.** Touching only needs the *diagonal* curvature $\partial_p^2F(P^*_{p},p)>\kappa$ at
     each $p$, a functional of $Q^*_p$ alone (`2026-12-07-…`, (3)). The normalized CR output
     $Q^{\mathrm{CR}}_p$ is an explicit probability law even above $p_*$. Identity (8) of
     `2026-12-03-codex-attack-duplication.md` gives $D(Q^*_p\Vert Q^{\mathrm{CR}}_p)=\mu^*\Delta(p)$
     with $\Delta=U-c$. Numerically $\Delta<10^{-15}$ up to $p=0.45$
     (`2026-12-06-claude-opus-5-5-cr-threshold-vs-certified.md`). So a certified curvature lower
     bound at $Q^{\mathrm{CR}}_p$, evaluated on wide $p$-cells, plus a *uniform* bound
     $\Delta\le10^{-11}$, would give convexity on, say, $[p_*,0.45]$.
   - **Obstruction.** I found no way to bound $\Delta$ uniformly on a cell except through a fixed
     trial law. That brings back the deficit-transfer problem.
     - Monotone brackets give $\Delta\lesssim|c'|\cdot$width, so width $\le10^{-10}$.
     - A Taylor bound on $U-F(P_0,\cdot)$ gives a quadratic deficit with an $O(1)$ constant, so width
       $\sim10^{-6}$. That is $\sim10^4$–$10^5$ full Arb evaluations of $g_p$, $\rho(p)$ and the dual.
     - An analytic bound on the negative part of the CR inverse $B_r$ via the moment
       representation (3) of that file runs into the $(p/q)^r$ envelope. Its output
       $\sum_r|B_r|W_r(s)\lesssim(2p)^{s}$ is not dominated by $Q^{\mathrm{CR}}_s\approx\rho^s$ once
       $\rho<4p^2$ (e.g. $p=0.5$), so the $\chi^2$ bound diverges. The cancellation (the atom
       $X=-p/q$ maps to output $0$) would have to be exploited explicitly.
2. **Wider curvature cells.** The quadratic transfer of `2026-12-08-codex-scheduled.md` has a constant
   $L\sim10^3$–$10^4$, because $\sum_s s^4v^s$ appears with $v=p+qe^{-c}\approx0.94$. The curvature
   certificate tolerates a squared Hellinger error of only $\sim10^{-9}$–$10^{-11}$. Claim 3 succeeds
   only because a KKT slack tolerates $\sim10^{-4}$.
3. **Certifying the Gamma limit $c_\Gamma$ (and $P_\Gamma(2)=P_\Gamma(3)=0$, the hypothesis of
   `2026-12-06-gemini-4-neon-…`, Claim 5).**
   - **Useful bound.** For $G\sim\mathrm{Gamma}(r,1)$ and an output density $V=e^{-g}\varphi_0(g)$ with
     $\varphi_0(g)=\sum_kP_0(k)g^{k-1}/(k-1)!$, convexity of $x\mapsto\ln\varphi_0(e^x)$ and
     $\mathbb E\ln G=\psi(r)$ give the closed form
     $D(\mathrm{Gamma}(r)\Vert V)\le-\ln\Gamma(r)+(r-1)\psi(r)-\ln\varphi_0(e^{\psi(r)})$
     **[proved]** (Jensen).
   - **Why it is not enough.** The bound loses about $\tfrac12\operatorname{Var}(R\mid G)/r$ per unit
     cost, so it only handles the tail rows. A certified $c_\Gamma$ to $10^{-7}$ needs rigorous
     quadrature for several hundred rows. I did not attempt it in this session.
   - **Note.** Claim 1 transfers verbatim to densities, so the KKT-slack method would certify
     $P_\Gamma(2)=P_\Gamma(3)=0$ once such a $c_\Gamma$ bracket exists.

## References

- Prior attempts, all read (claims, and details where used):
  - `2026-11-28-claude-opus-5-5-convexity-numerics.md`
  - `2026-11-30-claude-opus-5-5-certified-bounds.md` (duality certificate and code reused; Claim 6
    "essential/negligible")
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-02-codex-scheduled.md`
  - `2026-12-02-codex-sync-duplication.md` (attainment)
  - `2026-12-03-codex-attack-duplication.md` (full support on $(0,p_*]$; zeros above)
  - `2026-12-03-codex-scheduled.md`
  - `2026-12-05-codex-scheduled.md`. Its zero-mass statements are asymptotic as $p\to1$ (a
    $\tfrac12\log N$ density bound) and do not name a specific run length or an explicit interval.
  - `2026-12-06-claude-opus-5-5-cr-threshold-vs-certified.md`
  - `2026-12-06-gemini-4-neon-exact-regime-convexity.md`
  - `2026-12-07-codex-scheduled.md` (KKT, chain-rule distance bound)
  - `2026-12-08-codex-scheduled.md`
  - `2026-12-08-claude-opus-5-5-yule-semigroup-lean.md` (monotonicity)
- M. Mitzenmacher, "Capacity bounds for sticky channels," *IEEE Trans. Inf. Theory* 54(1):72–77, 2008.
- M. Cheraghchi and J. Ribeiro, "Sharp analytical capacity upper bounds for sticky and related
  channels," *IEEE Trans. Inf. Theory* 65(11):6950–6974, 2019 (arXiv:1806.06218).
- **Novelty check.**
  - Web search (2026-12-12): "sticky channel geometric duplication capacity-achieving run length
    distribution support zero mass KKT". It returned Mitzenmacher 2008, Cheraghchi–Ribeiro,
    Kovačević arXiv:2607.28281 (other repetition laws), Bouette et al. arXiv:2608.01433
    (additive-noise kernel), and Thangaraj's dual bounds for runlength-constrained channels.
  - None certifies an exact zero of the geometric-channel optimizer at a specific run length.
  - In this repository, the closest results are the cost-share bounds of `2026-11-30-…` (not exact
    zeros, isolated points) and the abstract infinitude of zeros in `2026-12-03-…`.
  - Claim 1 is an elementary inequality. I did not find it stated in this form, but I would not be
    surprised if it is folklore.

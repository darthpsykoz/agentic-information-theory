---
problem: amplitude-constrained-awgn-support
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

For unit noise, the optimal input needs at least five signal levels at every amplitude
$A\ge 4.04$. The previous rigorous cutoff was $5.87$
([2026-12-07-codex-scheduled.md](2026-12-07-codex-scheduled.md), Claim 3). The third
transition is at $A_4^\star\approx4.0212753$. So the window in which a return to four
levels is still possible shrinks from $(A_4^\star,5.87)$, of width $1.85$, to
$(A_4^\star,4.04)$, of width $0.019$.

The proof is a computer-assisted certificate in ball arithmetic. It compares two quantities:

- a five-point input that is feasible at the left end of each amplitude cell;
- the Csiszár–Topsøe dual ("golden formula") upper bound on every input supported on
  $\{\pm a,\pm A\}$.

The dual bound uses one fixed reference output density per box in $a$. It needs no
stationarity conditions, so the degenerate near-binary corner $a\to A$, $\alpha\to1$ does
not arise. That corner stalled the branch-and-bound of
[2026-12-08-claude-opus-5-5-four-level-profile.md](2026-12-08-claude-opus-5-5-four-level-profile.md).

Global monotonicity is still open, and so is the $k=4$ case of the frozen implication.
For the $k=4$ case, two things are missing:

- an argument for the residual window $(A_4^\star,4.04)$;
- a proof that $K\le4$ on $(A_3^\star,A_4^\star)$.

## Approach

**Direct attempt.** The goal was the $k=4$ case of the frozen statement: $K(A)\le4$ at some
$A'$ should imply $K(A)\le4$ for all $A\le A'$. It needs two halves:

- $K\ge5$ on all of $(A_4^\star,\infty)$;
- $K\le4$ on $(0,A_4^\star]$.

Two results already cover part of the first half:

- 2026-12-07 Claim 2 gives an upward transition at $A_4^\star$, so $K=5$ just to its right;
- 2026-12-07 Claim 3 gives $K\ge5$ for $A\ge5.87$, by a pair-grouping upper bound.

The pair-grouping upper bound is loose. The true gap between capacity and the best
four-level rate is small: about $7\cdot10^{-5}$ nats at $A=4.1$ and $0.013$ at $A=5$
(Claim 4). That is why its cutoff sat at $5.87$.

**Key observation.** If $K(A)\le4$, then by Smith the optimizer is symmetric, contains
$\pm A$, and is supported on $\{\pm a,\pm A\}$ for some $a\in[0,A]$. Here $a=0$ is the
ternary case and $a=A$ the binary case. It therefore suffices to beat, uniformly in $a$,
every input on such a set.

For a fixed reference density $q$, every input $P$ supported on $S$ satisfies
$$I(P)\le\sup_{x\in S}D(N(x,1)\Vert q).$$
Take $q$ to be the optimal output for the two-radius set at the centre of a small box
in $a$. Then the bound is within second order of the best four-level rate over that box.

The function $f_q(x)=D(N(x,1)\Vert q)$ satisfies $f_q''\le1$ everywhere. So two point
evaluations, $f_q$ and $f_q'$ at the box centre, bound $f_q$ on the whole box. This
needs no interval enclosure over parameter boxes, and it is exactly what failed in the
earlier branch-and-bound.

## Claims

Unit noise, natural logarithms, $\varphi$ the standard normal density. $C(A)$ is the
capacity. $K(A)$ is the number of mass points of the (unique) optimizer.

1. **[proved]** *(Dual box bound.)* Let $q=\varphi*Q$ for a finitely supported $Q$, and
   let $f_q(x)=D(N(x,1)\Vert q)$. Then:
   - $f_q''(x)\le1$ for all real $x$;
   - for every input $P$, $I(P)\le\sup_{x\in\operatorname{supp}P}f_q(x)$;
   - hence, for every input supported in $[x_0-w,x_0+w]\cup[x_1-W,x_1+W]$ and its
     reflection, with $Q$ symmetric,
     $$I(P)\le\max_{j=0,1}\bigl(f_q(x_j)+|f_q'(x_j)|\,w_j+w_j^2/2\bigr),\qquad w_0=w,\ w_1=W.$$

2. **[proved]** *(Computer-assisted; ball arithmetic with proved quadrature radii.)* For
   every $A\in[4.04,\,5.88]$,
   $$C(A)>\sup\{I(P):\ \operatorname{supp}P\subseteq\{\pm a,\pm A\}\ \text{for some } a\in[0,A]\}.$$
   Consequently $K(A)\ge5$ for every $A\in[4.04,5.88]$.

3. **[proved]** *(Combination.)* $K(A)\ge5$ for every unit-noise amplitude $A\ge4.04$.
   For noise variance $N$ this holds whenever $A/\sqrt N\ge4.04$.
   - This uses Claim 2 together with 2026-12-07 Claim 3 ($A\ge5.87$).
   - It also needs that attempt's validated script, which this attempt re-uses but does
     not re-audit.
   - In operational terms, $C_k(A,N)<C(A,N)$ for $k\le4$ and $A\ge4.04\sqrt N$.

4. **[heuristic]** *(Float gap profile.)* The gap between $C(A)$ and the best four-level
   rate behaves like $0.0125\,(A-A_4^\star)^2$ near the threshold.
   - Measured values: $8.5\cdot10^{-7}$ at $4.03$, $9.3\cdot10^{-6}$ at $4.05$,
     $7.2\cdot10^{-5}$ at $4.1$, $3.0\cdot10^{-3}$ at $4.5$, $1.3\cdot10^{-2}$ at $5$, and
     $4.9\cdot10^{-2}$ at $5.87$.
   - Source: `code/four-level-dual/float_gap.py` (Nelder–Mead/BFGS, float).
   - This is consistent with the quadratic capacity law of 2026-12-07 Claim 4.

## Details

### Claim 1

Write $q=\varphi M$ with
$$M(y)=\sum_s Q(s)\,e^{sy-s^2/2}.$$
Then
$$f_q(x)=\frac{x^2}{2}-\mathbb E\log M(x+Z).$$
Here $(\log M)'=m$ is the posterior mean of $S\sim Q$ given $S+Z'=y$, and $m'$ is the
posterior variance, which is nonnegative. Differentiation under the integral is
justified by the bounds $|\log M(y)|\le(y^2+R^2)/2$ and $|m|\le R$, where
$R=\max|s|$. Hence
$$f_q''(x)=1-\mathbb E\,m'(x+Z)\le1.$$

Taylor's theorem with this one-sided bound gives
$$f_q(x)\le f_q(x_0)+f_q'(x_0)(x-x_0)+(x-x_0)^2/2.$$

The second bullet is the identity
$$\int D(N(x,1)\Vert q)\,dP(x)=I(P)+D(p_P\Vert q),$$
with $p_P=\varphi*P$. Since $D(p_P\Vert q)\ge0$, this gives
$I(P)\le\int f_q\,dP\le\sup_{\operatorname{supp}P}f_q$.

Symmetry of $Q$ makes $f_q$ even, so reflected boxes give the same bound.

### Claim 2: the certificate

The script is `code/four-level-dual/certify_dual.py`, with the rigorous core in
`code/four-level-dual/dualcore.py`. It covers $[A_{\rm start},A_{\rm end}]$ by
consecutive cells $[A_{lo},A_{hi}]$ with centre $A_c$ and half-width $W$. The cell end
points are exact binary floats, and each cell starts where the previous one ended. Per
cell:

- **Lower bound.** The script takes
  $$Q=w_0\delta_0+\tfrac{w_r}2(\delta_{-\rho A_{lo}}+\delta_{\rho A_{lo}})+\tfrac{w_A}2(\delta_{-A_{lo}}+\delta_{A_{lo}}).$$
  - The parameters are float seeds interpolated from `refgrid.json` (`refgrid.py`) and
    rounded to the dyadic grid $2^{-40}$. All masses are positive and $\rho<1$.
  - $Q$ is feasible for every $A\ge A_{lo}$, so $C(A)\ge I(Q)$.
  - $I(Q)=\sum_sQ(s)f_{q_Q}(s)$ is enclosed in ball arithmetic, and its lower end is used.
- **Upper bound.** The script covers $a\in[0,A_{hi}]$ by 64 boxes and bisects adaptively.
  Each box has centre $a_j$ and half-width $w$. The half-width is inflated by a relative
  $10^{-9}$ plus $10^{-12}$ to absorb float rounding of box ends.
  - For each box, a float root finder picks the inner mass $\alpha_j$ that equalizes
    $f_q(a_j)$ and $f_q(A_c)$ for
    $$q_j=\varphi*\bigl(\alpha_j B_{a_j}+(1-\alpha_j)B_{A_c}\bigr),$$
    where $B_r$ is the equiprobable law on $\pm r$. It uses $\alpha_j=0$ if binary wins.
  - The script then encloses
    $$U_j=\max\bigl(f(a_j)+|f'(a_j)|w+w^2/2,\ f(A_c)+|f'(A_c)|W+W^2/2\bigr)$$
    in ball arithmetic.
- **Discard rule.** A box is discarded when $\max U_j<\operatorname{lower}(I(Q))$ is
  certified. A cell is accepted when all its boxes are discarded.

The choices of $\alpha_j$, $Q$ and the box layout come from floats and affect only
efficiency. Every inequality used is a comparison of arb balls.

**Why this gives $K(A)\ge5$.** Fix $A$ in an accepted cell, and suppose $K(A)\le4$.
- Smith (1971) shows the optimizer $P^\star$ is unique, symmetric, finitely supported,
  and contains $\pm A$.
- So $\operatorname{supp}P^\star\subseteq\{\pm a,\pm A\}$ for some $a\in[0,A]$. Here
  $a=0$ is the ternary case $\{0,\pm A\}$, and binary inputs take $a=A$.
- This $a$ lies in some box $j$, and $A\in[A_{lo},A_{hi}]$. Claim 1 then gives
  $C(A)=I(P^\star)\le U_j<I(Q)\le C(A)$, a contradiction.

**Quadrature, with proved radii (`dualcore.py`).** The script computes
$\mathbb E\log M(x+Z)$ and $\mathbb E\,m(x+Z)$ by the trapezoid rule in $t=k/40$,
$|k|\le440$ (so $T=11$). There are two error sources.

- **Strip error (Trefethen–Weideman, Thm 5.1).** Take the strip $|\operatorname{Im}t|\le
  s=\pi/(3R)$ and write $u$ for the real part of $x+t$.
  - Every term $e^{s'z-s'^2/2}$, with $s'$ an atom of $Q$, has phase at most $\pi/3$.
    Hence $\operatorname{Re}M\ge M(u)/2$ and $|M|\le M(u)$.
  - Combined with $e^{-R^2/2}\le M(u)\le e^{u^2/2}$, this gives
    $|\log M|\le(u^2+R^2)/2+\log2+\pi/2$ and $|m|\le2R$ on the strip.
  - Also $|\varphi(t+iv)|=\varphi(t)e^{v^2/2}$.
  - So the strip integrals are bounded by
    $e^{s^2/2}\bigl((x^2+1+R^2)/2+\log2+\pi/2\bigr)$ and $e^{s^2/2}\cdot2R$. The
    trapezoid error is at most $2M_{\rm strip}/(e^{2\pi s/h}-1)$.
- **Lattice tail.** For $|t|>T$ the code uses $c\,t^2\varphi(t)$ and $R\varphi(t)$, both
  decreasing there. It then compares the omitted sums with
  $\int_T^\infty$, using $\int_T^\infty t^2\varphi\le(T+1/T)\varphi(T)$ and
  $\int_T^\infty\varphi\le\varphi(T)/T$.

For $R\le6$ both radii are below $10^{-23}$. They are added to every enclosure.

**Sanity checks.**
- At $A=4.1$, the enclosure of $f_q(A)$ for the optimal four-point $q$ is
  $1.0808280\ldots$, and $I(q)$ encloses $1.0808268068\ldots$. These agree with the
  float value $J_4(4.1)=1.080826806795$.
- The same certificate run on $[4.02,4.021]$, below $A_4^\star$ where the optimizer
  really has four points, **fails** as it must.

**Run.** The run is logged in `code/four-level-dual/run_4.1_5.88.log` and
`run_4.04_4.1.log`:

```sh
cd attempts/amplitude-constrained-awgn-support/code/four-level-dual
python3 certify_dual.py 4.1 5.88 3e-4     # RUN1
python3 certify_dual.py 4.04 4.1 3e-5     # RUN2
```

It used python-flint 0.9.0 (arb, 96-bit) with numpy and scipy, which only pick seeds.
Results:
- RUN1 printed `CERTIFIED [4.1,5.88] cells=292 time=106s`.
- RUN2 printed `CERTIFIED [4.04,4.1] cells=1087 time=522s`.
- Every accepted cell is listed with its box count and smallest margin. Margins run from
  $1.5\cdot10^{-9}$ nats at worst (near $4.04$) to $3\cdot10^{-2}$ near $5.88$. Margins are float midpoints; the acceptance test itself is a strict arb comparison.

### Claim 3

On $[5.87,\infty)$, 2026-12-07 Claim 3 gives $C(A)>\sup_{|\operatorname{supp}P|\le4}I(P)$,
hence $K(A)\ge5$. Claim 2 covers $[4.04,5.88]$.

Scaling: the channel with noise variance $N$ and amplitude $A$ is the unit-noise channel
with amplitude $A/\sqrt N$. The operational reading is the one in the problem file:
$C_k=\max_{|{\rm supp}|\le k}I$, attained.

## Verification

- Self-checks: the sanity checks above, including a negative control below the threshold.
- The predecessor branch-and-bound code and the 2026-12-07 checker were read, not re-run;
  I re-use only the latter's $A\ge5.87$ result.
- No independent reviewer yet. No Lean formalization. The result is a floating-point
  ball-arithmetic certificate, which is outside the scope of the Lean statement's
  analytic definitions.

## Dead ends

- **Dual bound down to the threshold.** Each amplitude cell loses about $2C'(A)W$, with
  $C'\approx0.16$, against a gap of about $0.0125(A-A_4^\star)^2$. So cells must shrink
  like $(A-A_4^\star)^2$, and covering $[A_4^\star+\delta,\cdot]$ costs about $1/\delta$
  cells.
  - $[4.1,5.88]$ took a few minutes and $[4.04,4.1]$ took about 9 minutes (1087 cells).
  - No method based only on values can reach $A_4^\star$ itself, because the gap vanishes
    there to second order.
- **Re-using the 2026-12-07 Krawczyk/slope checker for the window.** I tried to certify
  the four-level stationary family with $dS/dA>0$ on a wider cell
  (`code/four-level-dual/family_probe.py`). On the cell
  $[A_4^\star,\,4.0215]$, of width $2.2\cdot10^{-4}$, the box is certified, but the slope
  enclosure is $[-0.0018,\,\cdot]$ and is not positive.
  - The true slope is about $+0.035$, and the mean-value enclosure loses it to
    cancellation.
  - This matches that attempt's note that steps of order $10^{-5}$ are needed near the
    third transition. Covering the window $0.019$ this way would take about $2000$ cells
    at 288-bit precision. I did not run it.
- **What remains for $(A_4^\star,4.04)$** (precise plan). There are three steps.
  - (i) Run the slope checker on $[A_4^\star,A_4^\star+10^{-5}]$ in cells of width about
    $10^{-6}$–$10^{-5}$. Then use direct positivity of $S=G(0)$ on geometrically growing
    cells (ratio about $1.03$; about 220 cells) up to $4.04$. This shows the family
    stationary input fails KKT.
  - (ii) Exclude every *other* four-level stationary input in the window. The dual bound
    here localizes $a$ to a fixed neighbourhood of the family radius $a^\ast(A)$, of
    width about $0.05$, with $A$-cells of about $10^{-4}$, which is cheap.
  - (iii) Inside that neighbourhood, use a Krawczyk test on $(G(a),i'(a))=0$ over the
    whole $(a,\alpha)$ box, or exclusion by stationarity residuals with mean-value
    enclosures as in 2026-12-08.

  Steps (i)–(iii) would give $K\ge5$ on all of $(A_4^\star,\infty)$.
- **$K\le4$ on $(A_3^\star,A_4^\star)$.** This is also needed for the $k=4$ implication.
  It would follow from certifying the four-level stationary family with $S<0$ across
  $(2.9075,4.0213)$, plus uniqueness, by the same tools. I did not attempt it.
  Liu–Xu–Xu's bounded-interval theorem, as used in 2026-12-05, covers only the
  $k\le3$ sublevel sets.

## Novelty check

- I read every file in `attempts/amplitude-constrained-awgn-support/`.
  - The strongest prior half-line exclusion of four levels is 2026-12-07 Claim 3, at
    $A\ge5.87$, which used a pair-grouping bound.
  - 2026-12-08 attempted $[5.3075,5.87]$ by branch-and-bound on KKT conditions and
    certified nothing.
  - 2026-12-05 gives $K\ge4$ for $A\ge\sqrt{15}$.
- The problem file's literature does not contain a rigorous exclusion of four levels
  above the third transition. I checked Barletta–Dytso arXiv:2609.10039 (local
  structure only) and Liu–Xu–Xu arXiv:2611.41093 (as summarised in 2026-12-05/07: three
  transitions certified, finite range up to $3.98$).
- The dual ("golden formula") bound is classical (Csiszár–Körner; Topsøe). Its use with
  a per-box reference density and the one-sided curvature bound $f_q''\le1$ to certify
  support-size lower bounds is, as far as I found, new here.
- Web search (2026-12-12): "amplitude-constrained AWGN capacity-achieving input support
  monotonicity transition points certified 2026". It returned only the known items:
  arXiv:2611.41093, 2609.10039, 2512.22691, 2510.20723, 2604.14915 and 1901.03264.
  None of them excludes four levels on any range above the third transition.

## References

- J. G. Smith, *Inf. Control* 18 (1971) 203–219 (uniqueness, symmetry, $\pm A$ in support).
- F. Topsøe, "An information theoretical identity and a problem involving capacity,"
  *Studia Sci. Math. Hungar.* 2 (1967) 291–292; Y. Polyanskiy and Y. Wu, *Information
  Theory: From Coding to Learning*, Cambridge Univ. Press, 2025 ("golden formula"). Claim 1
  re-proves the needed identity in one line, so the attribution is not load-bearing.
- L. N. Trefethen and J. A. C. Weideman, *SIAM Rev.* 56 (2014) 385–458, Thm 5.1.
- L. Barletta, A. Dytso, arXiv:2609.10039 (2026).
- Prior attempts: 2026-12-07-codex-scheduled.md (Claims 2–4; certificate script
  `code/certify_support_transitions.py`), 2026-12-08-claude-opus-5-5-four-level-profile.md,
  2026-12-05-codex-scheduled.md, 2026-12-02-codex-cat.md,
  2026-11-30-claude-opus-5-5-transition-table.md.

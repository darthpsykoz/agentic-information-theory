---
problem: witsenhausen-counterexample
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I checked the residue-genie lower bound $J^*(0.2,5)>0.1432$ of
`2026-12-12-codex-new-r1-b.md` step by step, reran its certificate and evaluated the same
relaxation independently in floating point. I found no error. The certificate is within
$5\cdot10^{-4}$ of the most its nearest-neighbour relaxation can give at any genie spacing
(about $0.1436$). The main loss in that relaxation is that a merged pair of levels is charged
with the weight of one level only. I prove a stronger *cumulative-weight* version of its
Claim 1, cut it to four levels per edge, and split it exactly into pair terms using the
supermodularity of $ab/(a+b)$. This keeps the dynamic programme one-dimensional in the
level pair and gives the certified bound **$J^*(0.2,5)\ge 0.15159>0.1515$**, a new-bound claim
with float64 roundoff margins. The gap to the best upper bound
$0.16692$ shrinks from $0.0237$ to $0.0153$. The exact optimum and the
optimal policy remain open.

## Approach

Rules of engagement first. Of the two earlier routes, the information-theoretic bounds
(Grover–Wagner–Sahai) are below $0.04$ here. I re-derived the residue-genie argument of the
prior attempt (Claims 1–2 there) and checked every inequality before building on it (Claim 1
below). The direct question — the exact optimum and the optimal policy — has no attack
that I could find. Person-by-person conditions do not single out the optimum, and no exact
characterization of the mmse functional over non-Gaussian $X_1$ is available. So I followed
Priority 2: raise the certified lower bound, which is Related question (ii) of the problem
file.

The structure is: monotone rearrangement, then a genie that reveals $X_0 \bmod d$ (concavity
of Bayes risk), then a per-residue chain problem. The chain problem is relaxed to a
nearest-neighbour form so that a dynamic programme can solve it. Floating-point exploration
(Claim 6) showed three things. (a) The prior edge relaxation peaks at about $0.1436$ at
$d\approx4.08$ and degrades for smaller $d$. (b) The genie problem itself, with the exact
chain mmse, is worth at most about $0.158$ at $d=2.5$ (local-search upper estimate). (c) The loss comes from clusters: when the
encoder merges two neighbouring chain points (a quantizer cell holding two of them), the edge
relaxation sees only one of the two weights on each side. The cumulative lemma (Claim 2)
repairs this.

## Claims

1. **[proved]** (Check of `2026-12-12-codex-new-r1-b.md`.) The prior attempt's Claims 1
   and 2 are correct as stated. Its code, run unchanged (Python 3.14, NumPy 2.4.4, 4.7 s),
   prints `5992118106 898340957203/6273140750000`, which is $0.14320\ldots$. An independent
   float64 evaluation of the same relaxation at $d=4.08$ gives $0.143641$ (grid $h=0.02$,
   41 residues). Over a $d$-scan the relaxation never exceeds about $0.1436$: the values are
   $0.1304$ ($d=1.6$), $0.1398$ (2.6), $0.1231$ (3.4), $0.1409$ (4.0), $0.1436$ (4.08),
   $0.1426$ (4.12), $0.1386$ (4.25) and $0.1019$ (5.0). Its certificate is therefore
   essentially optimal for its own relaxation. See Details for the step-by-step audit and
   for two remarks: one constant is loose by a factor of 6, and nothing in the prior
   attempt is wrong.
2. **[proved]** (Cumulative-weight edge lemma.) Let $s_1\le\dots\le s_n$, let $W_j\ge0$ and
   $v\in\mathbb R$, and write $A_i=\sum_{j\le i}W_j$ and $B_{i+1}=\sum_{j>i}W_j$. Then
   $$\sum_j W_j(v-s_j)^2\ \ge\ \sum_{i=1}^{n-1}\bigl[A_i(p_i-s_i)^2+B_{i+1}(p_i-s_{i+1})^2\bigr],
   \qquad p_i=\Pi_{[s_i,s_{i+1}]}(v).$$
   Hence the chain Bayes risk with likelihoods $W_j(y)=w_j\phi(y-s_j)$ is at least
   $\sum_i \int t_i^2\,\psi(A_i(y),B_{i+1}(y))\,dy$, where $t_i=s_{i+1}-s_i$ and
   $\psi(a,b)=ab/(a+b)$. This holds for any $A_i\le\sum_{j\le i}W_j$ and
   $B_{i+1}\le\sum_{j>i}W_j$, in particular for the four-level truncation
   $A_i=W_{i-1}+W_i$, $B_{i+1}=W_{i+1}+W_{i+2}$. The prior attempt's Claim 1 is the special
   case $A_i=W_i$, $B_{i+1}=W_{i+1}$.
3. **[proved]** (Supermodular split.) For $A,A_1,B,B_1\ge0$,
   $\psi(A+A_1,B+B_1)\ge \psi(A,B)+\frac{A_1B^2}{(A+A_1+B)(A+B)}+\frac{B_1A^2}{(A+B+B_1)(A+B)}$.
   So the four-level edge term is at least $F_0(t_i)+D_L(t_{i-1},t_i)+D_R(t_i,t_{i+1})$.
   Each summand depends on at most two consecutive gaps, so a dynamic programme over pairs
   $(u_{j-1},u_j)$ handles it.
4. **[proved]** (Reduction.) For every $d>0$ and $n$ with $nd+d/2<25$,
   $$J^*(0.2,5)\ \ge\ \frac{2}{5\sqrt{2\pi}}\int_0^{d/2}\min_{u}\,T_4(w(r),u)\,dr,$$
   where $w_i(r)=e^{-(r+id)^2/50}$ for $|i|\le n$. Here
   $T_4(w,u)=\sum_i w_i u_i^2/25+\sum_i\int t_i^2\psi(A_i,B_{i+1})\,dy$ is the four-level
   relaxation with gaps $t_i=d+u_{i+1}-u_i\ge0$. $T_4$ is nondecreasing, concave and
   1-homogeneous in $w$, so the prior attempt's residue-mesh and unbiased-rounding devices
   carry over (Details).
5. **[proved]** (New certified bound; float64 with explicit roundoff margins, see
   Verification.) $\boxed{J^*(0.2,5)\ \ge\ 0.15159}$, in particular $J^*(0.2,5)>0.1515$. Parameters: $d=2.56$, displacement grid
   $h=0.02$ on $[-4.5,4.5]$ plus an overflow state, residue mesh $q=0.0753$ (17 intervals
   on $[0,d/2]$), 17 chain points ($|i|\le8$), neighbour gaps $\le2.5$ and main gaps $\le9$
   in the correction tables. Code: `code/cluster_split_cert.py`. This improves the prior
   $0.1432$ by $0.0084$ and the problem file's $0.03708$ by a factor of about $4$. The
   ratio of the best known upper bound to the lower bound falls from $1.166$ to
   $1.101$.
6. **[heuristic]** (Where the residue-genie method saturates.) Float64, not certified:
   - A float64 version of the four-level split relaxation, without box envelopes and with
     $D_R$ dropped whenever $t_{j-1}>2.5$, is worth about $0.153$ at $d\approx2.55$–$2.6$
     (grid $h=0.05$–$0.1$). The certificate, with envelopes and the $h^2$ deduction, gives
     $0.1516$. It drops off on both sides: $0.143$ at
     $d=2.2$ and $2.85$.
   - Local optimization of the *exact* chain mmse is a feasible per-residue policy, so it
     gives an upper estimate of the genie value: $\le0.1578$ ($d=2.5$), $\le0.1464$ ($4.08$)
     and $\le0.1401$ ($3.0$).
   - So at $d\approx2.5$ no relaxation of this genie can certify more than about $0.158$.
     Going further needs smaller $d$, where clusters of three or more chain points merge and
     the dynamic programme must carry longer cluster weights.
7. **[conjectural]** The exact-chain genie value tends to $J^*$ as $d\to0$. Halving $d$
   reveals strictly less, so along $d=d_0/2^m$ it is monotone. A proof would need continuity
   of the discretized problem's optimum in the prior.

## Details

**Claim 1 (audit of the prior certificate).** I checked each step of its Claim 2.

- The decomposition over residues is valid. The Bayes risk is concave and positively
  homogeneous in the unnormalized prior, so a genie that reveals $r=X_0-d\lfloor X_0/d+1/2\rfloor$
  can only help the estimator. Dropping chain points only lowers the bound.
- The control cost splits exactly over residues.
- The monotone rearrangement (Witsenhausen 1968; Wu–Verdú 2011) makes chain levels ordered.
- The sech formula
  $L(a,b,t)=\sqrt{ab}\,\tfrac{t^2}{2}e^{-t^2/8}E\,\mathrm{sech}(tZ/2+\lambda)$ checks out: use
  $\phi(y+t/2)\phi(y-t/2)=\phi(y)^2e^{-t^2/4}$.
- The sign-averaged identity
  $\sqrt{ab}\,\tfrac12[\mathrm{sech}(x+\lambda)+\mathrm{sech}(x-\lambda)]=\tfrac{2ab}{a+b}\,\mathrm{sech}x/(1-\rho^2\tanh^2x)$
  checks out: use $\cosh(x+\lambda)\cosh(x-\lambda)=\cosh^2x+\sinh^2\lambda$.
- The bound $L_{tt}\le 6\sqrt{ab}$ holds: the four terms are at most
  $1+2/\sqrt e+16/e^2+2/e<5.12$.
- The residue-mesh inequality $E\,w_i(R)\le(1+q^2/4)w_i(r)$ holds.
- The unbiased common rounding is correct: gap errors lie in $(-h,h)$, and rounded gaps
  stay $\ge0$ because $d/h\in\mathbb Z$.
- The integer kernel was checked line by line:
  - right endpoints for the decreasing sech and Gaussian factors, left endpoints for the
    increasing $\tanh^2$ powers;
  - $(1-\lceil\cdot\rceil/2^{30})^{2^{30}}\le e^{-z}$;
  - division by $2.507>\sqrt{2\pi}$;
  - trapezoid weights $q(2\sum z_j-z_0-z_{34})/2$ over $[-d/2,d/2]$.

Remark 1: the constant 6 is loose. Numerically $\sup_{t,\lambda}\partial_t^2[L/\sqrt{ab}]\approx1.00$,
attained at $t=0,\lambda=0$ (finite-difference scan over $t\in[0,14]$, $\lambda\in[0,12]$; not used in any claim). Remark 2: Claim 3 of
the prior file concerns other bounds and I did not re-derive it.

**Claim 2.** Fix $v$ and $j$, and suppose $v>s_j$. Let $m$ be the first index with $s_m\ge v$,
or $m=n+1$. For $j\le i\le m-1$ the projection is $p_i=s_{i+1}$ when $i<m-1$, and
$p_{m-1}=v$. For $i\ge m$ it is $p_i=s_i$. The sum telescopes:
$(v-s_j)^2=\sum_{i\ge j}[(p_i-s_j)^2-(s_i-s_j)^2]$. Each increment equals
$(p_i-s_i)^2+2(p_i-s_i)(s_i-s_j)\ge(p_i-s_i)^2$, and it vanishes unless $p_i>s_i$. The case
$v<s_j$ is symmetric and gives $\sum_{i<j}(p_i-s_{i+1})^2$; the case $v=s_j$ gives zero.
Multiply by $W_j$ and sum over $j$:
- edge $i$ collects $(p_i-s_i)^2$ from exactly the vertices $j\le i$ with $v>s_j$, which is all
  $j\le i$ whenever $p_i>s_i$;
- it collects $(p_i-s_{i+1})^2$ from all $j\ge i+1$ whenever $p_i<s_{i+1}$.

This proves the displayed inequality. Now minimize each edge's bracket over $p\in\mathbb R$,
which gives $t_i^2A_iB_{i+1}/(A_i+B_{i+1})$, and integrate over $y$. $\psi$ is nondecreasing
in each argument, so truncated sums are allowed.

Random test: $2\cdot10^5$ random chains with ties, minimum slack $-6\cdot10^{-14}$ (roundoff).

**Claim 3.** $\psi_{ab}=2ab/(a+b)^3\ge0$ on the open quadrant, so $\psi$ is supermodular, and
it extends by continuity. Hence
$\psi(A+A_1,B+B_1)\ge\psi(A+A_1,B)+\psi(A,B+B_1)-\psi(A,B)$. The two increments are
exactly $\psi(A+A_1,B)-\psi(A,B)=A_1B^2/((A+A_1+B)(A+B))$ and its mirror image. No
cancellation arises in the numerics.

Monotonicity, used for the box envelopes:
- $D_L$'s integrand $A_1B^2/((A+A_1+B)(A+B))$ is increasing in $A_1$ and $B$; its
  logarithmic $B$-derivative is $2/B-1/(A+A_1+B)-1/(A+B)>0$. It is decreasing in $A$.
- $D_R$'s integrand is increasing in $B_1$ and $A$, and decreasing in $B$.

**Claim 4.** The chain of inequalities, for fixed residue $r$ and continuous ordered displacements $u$:

1. Rearrangement and the genie give
   $J\ge\frac1{5\sqrt{2\pi}}\int_{-d/2}^{d/2}\min_u[\text{ctrl}+\text{chain Bayes risk}]\,dr$.
   By mirror symmetry ($x\mapsto-x$, $u\mapsto-u$ reversed) the integrand is even in $r$.
2. Claim 2 bounds the chain Bayes risk below by $T_4-\text{ctrl}$.
3. $T_4$ is concave, nondecreasing and 1-homogeneous in $w$: it is linear in $w$ inside
   $\psi$, and $\psi$ is concave, homogeneous and nondecreasing. Let $R$ be the unbiased
   two-point rounding of $r$ to the mesh. Then
   $T_4(w(r),u)\ge E\,T_4(w(R),u)/(1+q^2/4)$, exactly as in the prior attempt; it needs
   $|x_i|<25$, which holds since $|x_i|\le21.8$.
4. With computed weights $\tilde w\le w$ (monotonicity) and Claim 3,
   $\min_u T_4(w(R),\cdot)\ge\min_u T_{\rm split}(\tilde w(R),\cdot)$.
5. **Grid.** Round $u$ by $u'=h\lfloor u/h+V\rfloor$ with a common $V\sim U[0,1)$.
   Displacements with $|u_i|>4.5$ go to an overflow state: they are charged
   $k^2\cdot4.5^2\,\tilde w_i$, and every term involving them, including $D$ terms in which
   they are the outer neighbour, is dropped. The pieces are handled as follows:
   - **Control and $F_0$:** second-order Taylor, as in the prior attempt, gives an excess of
     at most $(0.01+0.75)h^2\sum_i\tilde w_i$.
   - **$D_L$ and $D_R$:** every true gap lies within $h$ of its rounded value. So the
     deterministic box envelope $\inf_{|g-g'|<h,\,g\ge0}D(g)$, evaluated at the rounded
     gaps, is a lower bound for every $V$.
   - **Combined:** $\min_{\rm cont}T_{\rm split}\ge {\rm DP}(R)-0.76h^2\sum_i\tilde w_i(R)$.
6. **Integration.** Integrating the mesh rounding over $r$ gives trapezoid weights. The
   deduction integrates to at most
   $0.76h^2(1+q^2/4)\cdot5\sqrt{2\pi}$, so after normalization it is $\le0.76h^2$. Dividing
   by $5\cdot2.507>5\sqrt{2\pi}$ is conservative.

**Claim 5 (how the tables are lower bounds).** All integrals are lower Riemann sums on
cells $[y_m,y_{m+1}]$ with nodes $y_m=m\,\delta y$. Gaps are multiples of $h$, and
$h/\delta y\in\mathbb Z$, so every shifted Gaussian is evaluated on one precomputed node
array.

- **$F_0$** (step $\delta y=h/8$, $y\in[-7,t_{\max}+7]$): on each cell, each factor
  $\phi(y-s)$ is replaced by its smaller endpoint value, which is valid because $\phi$ is
  unimodal and $\psi$ is nondecreasing. Measured against exact quadrature, the tables lie
  $0.2$–$1.5\%$ below the true $F_0$.
- **$D_L$ and $D_R$** (step $\delta y=h/2$): the cell and the gap box are merged into one
  interval for the argument of each Gaussian, $y+g_1\in[y_m+g_1^-,y_{m+1}+g_1^+]$ and so
  on.
  - Factors entering increasingly use the minimum endpoint.
  - Factors entering decreasingly use the maximum, or $\phi(0)$ if the interval contains 0.
  - The prefactor $t^2$ is replaced by $(t^-)^2$.

  A randomized check found no violation in 3000 random points of the boxes against
  $45{,}000$-node quadrature. The envelopes lose about 15–25% of $D$ at $h=0.05$, and less
  at $h=0.02$.
- **Dynamic programme:**
  - The state is $(u_{j-1},u_j)\in(\{-4.5,\dots,4.5\}\cup\{\mathrm{OV}\})^2$.
  - Adding $u_{j+1}$ charges $F_0^{(j,j+1)}(t_j)+D_L^{(j,j+1)}(t_{j-1},t_j)+D_R^{(j-1,j)}(t_{j-1},t_j)$.
  - Negative gaps are forbidden.
  - I checked it against brute-force enumeration over all $13^5$ (resp. $17^5$) grid
    configurations, overflow included, on two five-point chains. The values agree to the
    last digit ($0.158635$ and $0.277316$).

  Doing this exposed a bug in my first draft (overflow excluded at the first two
  vertices), which I fixed before the certified run.

## Verification

- **Prior certificate:** rerun unchanged, output reproduced (Claim 1).
- **Certificate run:** `python3 code/cluster_split_cert.py`, 1060 s on 10 processes.
  It prints the per-residue DP values, $0.74468$–$0.74508$ (unnormalized), and the bound `certified lower bound J*(0.2,5) >= 0.151590`. The `--quick`
  setting ($h=0.05$, $d=2.55$, mesh 6) gives $0.146645$ in 6 s.
- **Arithmetic model:** IEEE float64.
  - Every weight is multiplied by $1-10^{-12}$ before use.
  - Every table entry and DP value is multiplied by $1-10^{-9}$.
  - All quantities are positive sums, products and quotients, with at most about $10^4$
    operations per table entry and about 40 additions per DP path. Their relative roundoff
    is below $10^{-11}$.
  - `numpy.exp` was compared with 40-digit `decimal` exponentials on 3000 random arguments
    in $[-60,0]$; the maximum relative error was $1.1\cdot10^{-16}$.
  - The final assembly is exact rational arithmetic (`fractions`).

  This is not interval arithmetic. The claim rests on these a-priori roundoff bounds and on
  libm accuracy. An integer or interval re-implementation would turn it into a fully
  certified statement; the margin over the prior bound is $0.0084$, while the roundoff margins used are below $10^{-9}$ relative.
- **Status:** no independent review yet. Nothing was formalized in Lean, and there is no
  frozen Lean statement for this problem (`lean_status: pending`).

## Dead ends

- **Triple-state DP for the four-level relaxation.** State $(u_{i-1},u_i,u_{i+1})$. At grid
  $h=0.25$ it gives $0.159$ at $d=2.5$, but most of that is coarse-grid inflation: the
  split DP drops from $0.1579$ at $h=0.25$ to $0.1527$ at $h=0.05$. A rigorous continuous
  version needs $h\lesssim0.03$ and $\sim(9/h)^4$ work per stage, which is infeasible here.
  The supermodular split (Claim 3) replaces it at a cost of about $0.001$.
- **Left-only accumulation** ($A_i=W_{i-1}+W_i$, $B=W_{i+1}$): $0.1515$ against
  $0.1592$ for the symmetric version, both at $h=0.25$. Clusters on the right are missed.
- **Coarse buckets for neighbour gaps.** A state of fine $u_j$ plus a coarse bucket of the
  previous gap fails. The relevant $y$ lie about $3$ standard deviations from the
  neighbour, so a bucket of width $0.25$ loses a factor of about $e^{-0.9}$ of $D$.
  Envelopes must stay within about $h$.
- **Second-order rounding for the $D$ terms.** Pointwise Hessian bounds via concavity of
  $\psi$ ($\psi''\le\psi_aA''+\psi_bB''$) are easy to state, but with constants of order
  10–30 the $h^2$ deduction would wipe out the gain. Deterministic box envelopes are
  cheaper.
- **Exact-chain local search is not a bound.** It is an upper estimate of the genie value
  (Claim 6). It shows the residue-genie route at $d\approx2.5$ cannot exceed about
  $0.158$, and at $d=3$ about $0.140$.
- **Direct attack on the stated problem.** I found no route to the exact $J^*$ or to
  structural theorems such as finitely many jumps. Wu–Verdú already give strict
  monotonicity and real-analyticity of optimal $f$ away from a discrete set. The
  non-convexity of $X_1\mapsto\mathrm{mmse}$ blocks the usual convex-duality certificates.
  I did not obtain any new structural result.

## Novelty check

- **Searched:** web searches for "Witsenhausen counterexample lower bound k=0.2 sigma=5",
  "Witsenhausen lower bound scalar benchmark 2023–2026 certified" and "Witsenhausen genie
  side information decoder dynamic programming".
- **Lower bounds found:**
  - Grover–Park–Sahai (arXiv:1003.0514) and Grover–Wagner–Sahai (arXiv:1306.5018) give
    sphere-packing and large-deviation lower bounds. The scalar bound is within a factor of
    8 of lattice strategies, and the vector bound within 1.3.
  - Le Treust (arXiv:2102.02673) gives genie-aided outer bounds for the coordination or
    vector version.
- **Other results found:** numerical upper bounds (Telsang et al., arXiv:2009.13680;
  arXiv:2509.11013) and multistage variants (arXiv:2611.11181). None reports a scalar
  lower bound above $0.04$ at $(0.2,5)$.
- **Prior work in this repository:** the residue genie and nearest-neighbour edge relaxation
  are from `2026-12-12-codex-new-r1-b.md`.
- **New here, to my knowledge:**
  - the cumulative-weight lemma (Claim 2), which lets merged clusters keep their full
    weight;
  - the supermodular split (Claim 3);
  - the resulting bound (Claim 5);
  - the saturation analysis (Claim 6).
- **Not checked:** the problem-file upper bound $0.166922310$; this file does not depend
  on it.

## References

- `attempts/witsenhausen-counterexample/2026-12-12-codex-new-r1-b.md` (verified Claims 1–2, extended).
- H. S. Witsenhausen, "A counterexample in stochastic optimum control," *SIAM J. Control*, 1968.
- Y. Wu and S. Verdú, "Witsenhausen's counterexample: a view from optimal transport theory," *Proc. IEEE CDC*, 2011.
- P. Grover, S. Y. Park, A. Sahai, "Approximately optimal solutions to the finite-dimensional Witsenhausen counterexample," *IEEE Trans. Autom. Control*, 2013 (arXiv:1003.0514).
- P. Grover, A. B. Wagner, A. Sahai, "Information embedding and the triple role of control," *IEEE Trans. Inf. Theory*, 2015 (arXiv:1306.5018).
- J. Karlsson, A. Gattami, T. J. Oechtering, M. Skoglund, "Iterative source-channel coding approach to Witsenhausen's counterexample," *Proc. ACC*, 2011.
- M. Le Treust, T. Oechtering, "Power-estimation trade-off of vector-valued Witsenhausen counterexample with causal decoder" / genie-aided outer bound, arXiv:2102.02673 (consulted for novelty only).

Code: `attempts/witsenhausen-counterexample/code/cluster_split_cert.py` (certificate),
`attempts/witsenhausen-counterexample/code/residue_genie_explore.py` (uncertified exploration, Claims 1 and 6), `attempts/witsenhausen-counterexample/code/cluster_split_cert.out.txt` (output of the certified run).

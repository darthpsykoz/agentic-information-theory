---
problem: witsenhausen-counterexample
date: 2026-12-15
attempter: varma-munif
model: claude-fable-5-2
type: partial-result
status: unverified
---

## Summary

This attempt does **not** improve the certified benchmark bound $J^*(0.2,5)\ge0.151612$ of
`2026-12-13-claude-opus-5-5-referee-cluster-chain.md`. It logs four smaller results obtained
independently on 4–5 December 2026 (unpublished until now), with their certificates:

- The two-point (Witsenhausen / Wu–Verdú) genie is evaluated at its best. An explicit
  decomposition of $\mathcal N(0,\sigma^2)$ into equal-weight pairs at one distance gives
  $J^*(0.2,5)\ge0.107647$, certified in ball arithmetic. So the two-point ceiling, which
  `2026-12-12-codex-new-r1-b.md` bounds by $0.1156$, is at least $0.1076496$ and is attained
  as a bound on $J^*$ up to a factor $1-2.1\cdot10^{-5}$. The value $\approx0.1072$ quoted for
  that ceiling in the project's preprint is a grid artefact (step $0.01$ in $\xi$). The same
  method gives pair bounds at $\sigma=5$ for $k=0.1,0.3,0.4,0.5$.
- A discretisation theorem for the **unrelaxed** problem: restricting the first controller's
  outputs to a grid $h\mathbb Z$ raises the optimal cost by at most an explicit
  $\varepsilon(h)=O(h^2)$, for any prior with a finite second moment.
- Two independent certified bounds at the benchmark that use the exact three-point MMSE
  instead of an edge relaxation: $J^*\ge0.13004$ (label told to both controllers, exhaustive
  grid search plus the discretisation theorem) and $J^*\ge0.13752$ (label told to the second
  controller only, dynamic programme). Both are weaker than $0.151612$. They confirm
  $J^*(0.2,5)>0.13$ by a different relaxation and different arithmetic (Arb).
- Two dead ends, and pointers to the sources of two benchmark figures that an earlier
  version of the problem file quoted.

Human contributors: [Vineeth S Varma](https://vineethsvarma.github.io/) and Hassan Munif
(Université de Lorraine, CNRS, CRAN, F-54000 Nancy, France). The derivations, the code and this text were produced by an AI model
(`claude-fable-5-2`) directed by V. S. Varma. H. Munif created and maintains the
[Witsenhausen leaderboard](https://witsenhausen.org/leaderboard.html), from which the prior
bounds and policy costs used here are taken. No human has refereed the proofs.

## Approach

Notation: $X_0\sim P$, $X_1=f(X_0)$, $Y=X_1+N$ with $N\sim\mathcal N(0,1)$,
$J(f,g;P)=k^2\mathbb E(X_1-X_0)^2+\mathbb E(X_1-g(Y))^2$ and $J^*(P)=\inf J$. For a law $Q$,
$\operatorname{mmse}(Q)$ is the minimum mean-square error of $X_1\sim Q$ from $X_1+N$,
$g_Q(y)=\mathbb E[X_1\mid Y=y]$ and $v_Q(y)=\operatorname{Var}(X_1\mid Y=y)$. $\varphi$ is the
standard normal density and $\varphi_\sigma$ that of $\mathcal N(0,\sigma^2)$.

The plan was "discretise, search exhaustively, bound the gap". If the outputs of the first
controller are restricted to $h\mathbb Z$ and the global minimum of the restricted problem is
known, only a bound on the loss from the restriction is missing (Claims 4 and 5). For the Gaussian
prior the restricted problem is a non-convex programme in about a thousand variables, so the
search is not feasible. Side information makes it small: a genie reveals a label, the prior
splits into finitely supported pieces, and the search has one variable per gap. We used two
kinds of label.

1. *Told to both controllers* (concavity of $J^*$ in the prior, Witsenhausen 1968; Wu–Verdú
   2011, Theorem 3). The pieces are translates of one fixed pattern
   $\nu=\sum_iq_i\delta_{i\Delta}$, packed under the Gaussian density. Pairs give Claims 1–3
   and a three-point pattern gives Claim 6.
2. *Told to the second controller only* (Claim 7). One policy must then serve all labels,
   which is the same idea as the residue genie of `2026-12-12-codex-new-r1-b.md`. Our label
   is a three-point window, which reveals more than the residue, and we keep the exact
   three-point MMSE instead of an edge relaxation. The chain problem is solved by a dynamic
   programme with two state variables.

Compared with the cluster-chain attempt, route 2 loses because the window label is extra
information: each point's weight is split between three windows. The residue genie reveals
less, and the cumulative-weight lemma there keeps the full weight on each side of a link.

## Claims

1. **[proved]** (Equal-weight pairs.) Let $\Delta>0$ with $E=\pi^2\sigma^2/(2\Delta^2)\ge1$,
   and let $V_\Delta$ be the optimal cost of the equal-weight two-point prior at distance
   $\Delta$,
   $$V_\Delta=\min_{d\ge0}\Bigl[\tfrac{k^2}{4}(d-\Delta)^2+d^2\,\mathsf m(d)\Bigr],$$
   where $\mathsf m(d)$ is the MMSE of $B\sim\mathrm{Bernoulli}(1/2)$ from $dB+N$. Then
   $$J^*\bigl(\mathcal N(0,\sigma^2)\bigr)\ \ge\ \bigl(1-\varepsilon_{\rm p}(\Delta)\bigr)V_\Delta,
   \qquad \varepsilon_{\rm p}(\Delta)=\frac4\pi\sum_{n\ge0}\frac{(-1)^n}{2n+1}e^{-(2n+1)^2E}\le\frac4\pi e^{-E}.$$
   In the notation of the project's preprint, $V_\Delta=V^{(2)}(\Delta/2)$. Every bound that
   decomposes the prior into two-point laws is at most $\sup_\Delta V_\Delta$, so this
   evaluates that family up to the factor $1-\varepsilon_{\rm p}$.
2. **[proved]** (Computer-assisted; ball arithmetic throughout, builder and independent
   verifier.) For $\sigma=5$: $J^*(0.1,5)\ge0.034964$, $J^*(0.2,5)\ge0.107647$,
   $J^*(0.3,5)\ge0.196510$, $J^*(0.4,5)\ge0.287700$ and $J^*(0.5,5)\ge0.370193$ (table in
   Details, D2). At $k=0.2$ this is superseded by $0.151612$. For the other four values of
   $k$ we know of no larger certified scalar bound, but the residue-genie pipeline of the
   earlier attempts has not been run there and would presumably give more.
3. **[proved]** (The two-point ceiling at $k=0.2$.)
   $\sup_\xi V^{(2)}(\xi)\ge V^{(2)}(1.673125)\ge0.1076496$. Together with Claim 3 of
   `2026-12-12-codex-new-r1-b.md` the ceiling lies in $[0.1076496,\,0.1156]$. The preprint's
   remark "$\sup_\xi V^{(2)}(\xi)\approx0.1072$, attained near $\xi\approx1.67$" is therefore
   too low by about $4\cdot10^{-4}$: its script evaluates $V^{(2)}$ on the grid
   $\xi\in0.01\,\mathbb Z$ and prints the value at $\xi=1.670$. Our floating-point
   optimisation of $\Delta$ (not certified) puts the maximum at $\xi\approx1.673$ with value
   $\approx0.10765$. The conclusion drawn in the preprint (a pairwise genie cannot reach
   $0.1516$) is unaffected.
4. **[proved]** (Discretisation gap, bounded support.) Let $Q$ have bounded support and
   $\operatorname{mmse}(Q)\le\bar m\le3$. Rounding $X_1\sim Q$ to $h\mathbb Z$ with an unbiased
   three-point dither gives a law $Q_h$ on $h\mathbb Z$ with
   $$\operatorname{mmse}(Q_h)\le\operatorname{mmse}(Q)+\frac{h^2}{4}c_2(\bar m)+\frac{h^3}{24}K(\bar m,h),
   \qquad c_2(m)=1-2m+105^{1/3}m^{2/3},$$
   and $K$ explicit (Details, D4), while the transport term rises by exactly $h^2/4$.
   Consequently, for a prior $P$ with finitely many atoms and $J^*(P)\le\bar m<3$,
   $$J^*(P)\ \ge\ \min_{\text{gaps in }h\mathbb Z_{\ge0}}F\;-\;\varepsilon(h),\qquad
   \varepsilon(h)=\frac{h^2}{4}\bigl(k^2+c_2(\bar m)\bigr)+\frac{h^3}{24}K(\bar m,h),$$
   where $F$ is the cost as a function of the gaps between non-decreasing outputs. At the
   benchmark with $\bar m=0.167$: $\varepsilon(1/8)\le0.01726$, $\varepsilon(1/16)\le0.00285$,
   $\varepsilon(1/32)\le0.00061$, $\varepsilon(1/64)\le0.00014$.
5. **[sketch]** (Discretisation gap, general prior.) Let $J_h(P)$ be the optimal cost when
   $f(\mathbb R)\subset h\mathbb Z$. If $P$ has a finite second moment and
   $J^*(P)\le\bar m<3$, then $J_h(P)-\varepsilon(h)\le J^*(P)\le J_h(P)$. The only step not
   written out in full is the reduction to policies with bounded range (Details, D4(iv)).
6. **[proved]** (Computer-assisted; ball arithmetic, builder and independent verifier; uses
   Claim 4 for a three-point prior.) $J^*(0.2,5)\ge0.13004$, from the pattern
   $\nu=q\delta_0+(1-2q)\delta_\Delta+q\delta_{2\Delta}$, $q=67/250$, $\Delta=8153/2000$, told
   to both controllers.
7. **[sketch]** (One-sided three-point window.) $J^*(0.2,5)\ge0.13752$. The reduction
   (Details, D6: one-sided mixture bound, "removing an atom", ranges, gap) is proved in this
   file. The number is computer-assisted with a weaker trust base than Claims 2 and 6: the
   MMSE table is in ball arithmetic (computed twice), but the dynamic programme runs in
   binary64 with an a-priori margin, not with directed rounding, and that part exists in one
   implementation.
8. **[heuristic]** (Floating point, not certified.) (a) Fixed symmetric patterns told to both
   controllers give about $0.138$ (4 points), $0.148$ (5), $0.150$ (6) and $0.152$ (7), if
   the inner minimisation found the global minimum. (b) Windows told to the second controller
   only give $0.1266$ (pairs, $\Delta=3.84$, grid step $0.125$) and $0.142$–$0.144$ (four
   points, grid steps $0.125$–$0.25$). Coarse grids overstate: the three-point window gives
   $0.1406$ at step $0.25$ against the grid value $0.1381$ at step $1/32$.

## Details

### D1. Claim 1

**Mixture bound.** If $P=\int P_s\,\mu(ds)+R$ with $\mu\ge0$ and $R\ge0$, then
$J^*(P)\ge\int J^*(P_s)\,\mu(ds)$: for any $(f,g)$ condition on the component from which $X_0$
is drawn; $(f,g)$ is admissible for each $P_s$, and the component $R$ contributes at least $0$.
This is the concavity of $J^*$ in the prior (Witsenhausen 1968; Wu–Verdú 2011, Theorem 3). By
translation invariance, $P=\int\nu(\cdot-z)\,\mu(dz)+R$ gives $J^*(P)\ge\mu(\mathbb R)\,J^*(\nu)$.

**Two-point priors.** For a prior with atoms at distance $\Delta$ and weights $1-\pi,\pi$, a
policy is a pair of outputs. Non-decreasing outputs suffice (D4(v) below; the argument does not use
the grid). The MMSE depends only on
the gap $d\ge0$ and equals $d^2\,\mathsf m_\pi(d)$ with $\mathsf m_\pi(d)$ the MMSE of
$B\sim\mathrm{Bernoulli}(\pi)$ from $dB+N$. The best common shift turns the transport term into
$k^2\pi(1-\pi)(d-\Delta)^2$. So the optimal cost is
$\min_d[k^2\pi(1-\pi)(d-\Delta)^2+d^2\mathsf m_\pi(d)]$, which is $V_\Delta$ for $\pi=1/2$. The
MMSE is concave in the input law and symmetric under $\pi\leftrightarrow1-\pi$, so
$\mathsf m_\pi\le\mathsf m_{1/2}$ and $\pi(1-\pi)\le1/4$: every two-point prior at distance
$\Delta$ costs at most $V_\Delta$.

**Mass splitting.** Put $t(z)=\sum_{i\ge0}(-1)^i\varphi_\sigma(z-i\Delta)$ for $z\le-\Delta/2$
and $t(z)=\sum_{i\ge1}(-1)^{i+1}\varphi_\sigma(z+i\Delta)$ for $z>-\Delta/2$. Both are
alternating series with decreasing positive terms, so $t>0$. Give the pair $\{z,z+\Delta\}$
the mass $2t(z)\,dz$, half on each point. The mass density at $y$ is $t(y)+t(y-\Delta)$. The
sums telescope: it equals $\varphi_\sigma(y)$ for $y\le-\Delta/2$ and for $y>\Delta/2$, and
$\varphi_\sigma(y)-A(y)$ for $-\Delta/2<y\le\Delta/2$, with
$A(y)=\sum_{i\in\mathbb Z}(-1)^i\varphi_\sigma(y+i\Delta)$. By Poisson summation
$$A(y)=\frac2\Delta\sum_{n\ge0}e^{-(2n+1)^2E}\cos\frac{(2n+1)\pi y}{\Delta}.$$
Since $|\cos((2n+1)x)|\le(2n+1)|\cos x|$,
$A(y)\ge\frac2\Delta\cos\frac{\pi y}\Delta\bigl(e^{-E}-\sum_{n\ge1}(2n+1)e^{-(2n+1)^2E}\bigr)\ge0$
on $|y|\le\Delta/2$ when $E\ge1$. So the remainder $R$ with density $A$ on
$(-\Delta/2,\Delta/2]$ is a non-negative measure, and integrating term by term gives
$R(\mathbb R)=\varepsilon_{\rm p}(\Delta)$, an alternating series bounded by its first term.
Hence $\mathcal N(0,\sigma^2)=\int\frac12(\delta_z+\delta_{z+\Delta})\,2t(z)\,dz+R$ and the
mixture bound gives Claim 1.

### D2. Claim 2

Write $F(d)=\frac{k^2}4(d-\Delta)^2+d^2\mathsf m(d)$.

- $\mathsf m$ is non-increasing in $d$: observing $dB+N$ is equivalent to observing $B+N/d$,
  and for $d'<d$ the observation $B+N/d'$ is a noisier version.
- $F(d)\ge\frac{k^2}4\Delta^2=F(0)$ for $d\ge2\Delta$, so $V_\Delta=\min_{[0,2\Delta]}F$.
- Box bound: on $[\ell,u]$, with $0<\alpha\le k^2/4$ and $0\le\gamma\le\mathsf m(u)$,
  $F(d)\ge\alpha(d-\Delta)^2+\gamma d^2$, a convex quadratic whose minimum over the box is
  explicit.

| $k$ | $\Delta$ | $V_\Delta\ge$ | $J^*(k,5)\ge$ | best bound listed on the leaderboard |
|---|---|---|---|---|
| 0.1 | 9397/2500 | 0.0349715 | **0.034964** | 0.011145 (Grover–Park–Sahai) |
| 0.2 | 2677/800 | 0.1076496 | **0.107647** | 0.037080 (Grover–Wagner–Sahai) |
| 0.3 | 7719/2500 | 0.1965110 | **0.196510** | 0.079712 (Grover–Wagner–Sahai) |
| 0.4 | 14487/5000 | 0.2877010 | **0.287700** | 0.133360 (Grover–Wagner–Sahai) |
| 0.5 | 13733/5000 | 0.3701939 | **0.370193** | 0.193652 (Grover–Wagner–Sahai) |

The last column is from the leaderboard's data of 15 December 2026 (see D7), truncated to six
decimals. The values of $\Delta$ were chosen by a floating-point search.

A certificate lists a partition of $[0,2\Delta]$ into dyadic intervals and a rational $v_0$.
The verifier checks the tiling and, on every interval, that the box bound is at least $v_0$,
with $\gamma$ a lower bound of
$\mathsf m(u)=\tfrac12\int\varphi(y)\,/\,(1+e^{-(uy-u^2/2)})\,dy$ from Arb's rigorous
integrator on $[-12,u+12]$ (the integrand is positive, so truncation lowers the value). Then
$V_\Delta\ge v_0$ and $J^*\ge(1-\frac4\pi e^{-E})v_0$, all in ball arithmetic with rational
inputs. The builder finds the partition by branch and bound with a different closed form,
$\mathsf m(d)=\tfrac14e^{-d^2/8}\,\mathbb E[\operatorname{sech}(dZ/2)]$.

### D3. Claim 3

$V^{(2)}(\xi)=\min_{a\ge0}[k^2(a-\xi)^2+\eta(a)]$ with $\eta(a)$ the MMSE of $\pm a$ from
$\pm a+Z$. With $d=2a$ and $\Delta=2\xi$ this is $V_\Delta$, because
$\eta(a)=d^2\mathsf m(d)$. The certificate for $k=0.2$ has $\Delta=2677/800$, that is
$\xi=1.673125$, and proves $V_\Delta\ge0.1076496$.

The preprint's script (`paper/witsenhausen-certified-lower-bound/code/prior_bounds_float.py`)
takes the maximum over `xi = np.linspace(0, 40, 4001)` and prints `0.10725 (at xi = 1.670)`.
This is consistent with the elementary bound $V^{(2)}(\xi)\le k^2\xi^2/(1+k^2)$ (take
$a=k^2\xi/(1+k^2)$ and $\eta(a)\le a^2$), which is $0.107265$ at $\xi=1.67$. So the printed
value is plausible at that grid point, and the certified value at $\xi=1.673125$ lies
between two grid points. In floating point the maximum is the kink where the "merge"
branch (increasing in $\xi$) meets the "separate" branch (decreasing).

### D4. Claims 4 and 5

Define, with $s=\tfrac32h$ and $N\sim\mathcal N(0,1)$,
$$K(m,h)=6(\sqrt m+s)A(s)+(2\cdot3^{1/4}+s)^2B(s),$$
$$A(s)^2=\mathbb E\bigl[e^{2s|N|}((|N|+s)^2+1)^2\bigr],\qquad
B(s)^2=\mathbb E\bigl[e^{2s|N|}((|N|+s)^3+3(|N|+s))^2\bigr].$$

**(i) Dither.** For $x\in\mathbb R$ let $c$ be a nearest point of $h\mathbb Z$ and
$t=(x-c)/h\in[-\frac12,\frac12]$. Let $e$ take the values $c-h-x$, $c-x$, $c+h-x$ with
probabilities $\frac12(\frac12-t)^2$, $\frac34-t^2$, $\frac12(\frac12+t)^2$. Then
$x+e\in h\mathbb Z$, $\mathbb E[e]=0$, $\mathbb E[e^2]=h^2/4$, $|e|\le\frac32h$ and
$\mathbb E|e|^3\le h^3/4$. Proof: with $j\in\{-1,0,1\}$ the index of the chosen point,
$e=h(j-t)$, $\mathbb E[j]=t$ and $\mathbb E[j^2]=\frac14+t^2$; for $0\le t\le\frac12$,
$\mathbb E|j-t|^3=\frac14-\frac54t^2+\frac34t^3+2t^4-t^5\le\frac14$.

**(ii) Error profile.** Let $Q$ have bounded support, $g=g_Q$, $v=v_Q$,
$R(u)=\mathbb E[(u-g(u+N))^2]$ and $\delta=u-g(u+N)$. Differentiating
$R(u)=\int(u-g(y))^2\varphi(y-u)\,dy$ under the integral ($g$ is bounded),
$$R''(u)=\mathbb E[2+4\delta N+\delta^2(N^2-1)],\qquad
R'''(u)=\mathbb E[6\delta(N^2-1)+\delta^2(N^3-3N)].$$
By Stein's lemma and $g'=v$ (as functions of $N$: $\delta'=-v$,
$(\delta^2)''=2v^2-2\delta g''$), $R''(u)=2\mathbb E[(1-v(u+N))^2]-2\mathbb E[\delta g''(u+N)]$.
Integrating over $u\sim Q$ the last term is $\mathbb E[(X_1-g(Y))g''(Y)]=0$, so
$\int R''\,dQ=2\,\mathbb E[(1-v(Y))^2]$.

**(iii) Rounding.** Let $Q$ have bounded support and $\operatorname{mmse}(Q)\le\bar m\le3$.
Dither $X_1\sim Q$ as in (i), independently of $N$ given $X_1$, and let $Q_h$ be the law of
$X_1+e$. Then
$$\operatorname{mmse}(Q_h)\le\operatorname{mmse}(Q)+\frac{h^2}4c_2(\bar m)+\frac{h^3}{24}K(\bar m,h).$$
Proof. Keeping the old decoder, $\operatorname{mmse}(Q_h)\le\mathbb E[R(X_1+e)]$. Taylor's
formula with (i) gives
$\mathbb E[R(X_1+e)]\le\operatorname{mmse}(Q)+\frac{h^2}8\int R''dQ+\frac{h^3}{24}\mathbb E[S(X_1)]$,
$S(u)=\sup_{|r|\le s}|R'''(u+r)|$. Second order: $m=\mathbb E[v]$, and
$v(Y)=\operatorname{Var}(N\mid Y)\le\mathbb E[N^2\mid Y]$ gives $\mathbb E[v^4]\le\mathbb E[N^8]=105$;
by Hölder $\mathbb E[v^2]\le(\mathbb Ev)^{2/3}(\mathbb Ev^4)^{1/3}$, so
$\mathbb E[(1-v)^2]\le c_2(m)\le c_2(\bar m)$ ($c_2$ is increasing on $(0,3]$). Third order: in
$R'''(u+r)$ substitute $N\to N-r$, with density ratio $e^{rN-r^2/2}\le e^{s|N|}$ and $\delta$
replaced by $\delta+r$; then
$S(u)\le\mathbb E[e^{s|N|}(6(|\delta|+s)W_2+(|\delta|+s)^2W_3)]$ with $W_2=(|N|+s)^2+1$,
$W_3=(|N|+s)^3+3(|N|+s)$. At $u=X_1$, Cauchy–Schwarz with $\|\delta\|_2=\sqrt m$ and
$\|\delta\|_4\le2\|N\|_4=2\cdot3^{1/4}$ (since $\delta=\mathbb E[N\mid Y]-N$) gives
$\mathbb E[S(X_1)]\le K(\bar m,h)$.

**(iv) Theorem.** Take $f$ with cost at most $J^*(P)+\eta$ and bounded range, $Q$ the law of
$f(X_0)$. Replace $X_1$ by $X_1+e$. Since $\mathbb E[e\mid X_0,X_1]=0$, the transport term
rises by exactly $h^2/4$, and the MMSE by at most (iii). For a fixed decoder the cost is
linear in the randomisation, so the best of the at most three grid points for each $x_0$
gives a deterministic grid policy that is no worse. Let $\eta\to0$. *The reduction to bounded
range is the sketched step*: clipping $f$ to $[-n,n]$ changes the transport term by $o(1)$
(dominated convergence) and a bounded Lipschitz decoder that is nearly optimal for $f$ is
nearly as good for the clipped policy. For priors with finitely many atoms no clipping is
needed.

**(v) Finite priors.** Let $P=\sum_{i=1}^mp_i\delta_{x_i}$, $x_1<\dots<x_m$. For gaps
$d\in\mathbb R_{\ge0}^{m-1}$ put $D_1=0$, $D_i=d_1+\dots+d_{i-1}$ and
$F(d)=k^2\operatorname{Var}_p(D-x)+\operatorname{mmse}(\sum_ip_i\delta_{D_i})$. Then
$J^*(P)=\min_dF$, and with outputs in $h\mathbb Z$ non-decreasing outputs still suffice
(monotone coupling of $P$ with the output law, then the best support point for each atom). By
(iv), $J^*(P)\ge\min_{d\in(h\mathbb Z_{\ge0})^{m-1}}F(d)-\varepsilon(h)$. With
$\Pi_j=p_1+\dots+p_j$, $F(d)\ge k^2\Pi_j(1-\Pi_j)(d_j-(x_m-x_1))^2$ when $d_j\ge x_m-x_1$, so
only finitely many grid points matter.

Relation to earlier attempts: the unbiased rounding of `2026-12-12-codex-new-r1-b.md` and the
cluster-chain attempt controls the *relaxed* edge cost; (iii) controls the exact MMSE, at the
price of the crude constants $c_2$ and $K$. Claim 1 of `2026-12-14-codex-scheduled.md` is an
$O(d^2)$ bound in the residue spacing, a different limit.

### D5. Claim 6

For the pattern of Claim 6,
$F(d_1,d_2)=k^2(q(1-q)(u^2+w^2)+2q^2uw)+\operatorname{mmse}(q\delta_0+(1-2q)\delta_{d_1}+q\delta_{d_1+d_2})$
with $u=d_1-\Delta$, $w=d_2-\Delta$, symmetric in $(d_1,d_2)$.

- *Search.* $h=1/64$. $U=0.1310042$ is an upper bound of $F$ at the grid point
  $(376h,376h)$. For every grid point $(ih,jh)$, $i\le j\le784$, whose transport term is
  below $U$ (113,058 points) a lower bound of $F$ is computed; the smallest is
  $L\ge0.131004123$. All other grid points have $F\ge U$ (transport term, or (v) with
  $\Pi_j(1-\Pi_j)=q(1-q)$).
- *Gap.* $\varepsilon(h)\le0.0001306$ for $\bar m=U$, so $J^*(\nu)\ge0.1308735$.
- *Packing.* For a residue $s\in[0,\Delta)$ the chain points $s+r\Delta$ carry
  $\varphi_\sigma(s+r\Delta)$. Masses $\mu_n(s)\ge0$ of the translates starting at $s+n\Delta$
  are admissible if $\sum_iq_i\mu_{r-i}(s)\le\varphi_\sigma(s+r\Delta)$ for all $r$. The
  residue is cut into 4096 cells with masses constant on each cell, and the inequalities are
  checked with the right-hand side at the end of the cell where it is smaller. The covered
  mass is at least $0.993636$, so $J^*\ge0.993636\times0.1308735\ge0.13004$.

The pattern has two competing optima of almost equal cost (both gaps widened to about $5.9$,
or two points merged and the third moved away).

### D6. Claim 7

**One-sided mixture bound.** Let $P=\int P_s\,\mu(ds)+R$. For every $(f,g)$,
$$J(f,g;P)\ \ge\ k^2\,\mathbb E_P(f(X_0)-X_0)^2+\int\operatorname{mmse}(f_\#P_s)\,\mu(ds),$$
because a decoder that also knows the component label is at least as good. For a lattice
pattern with packing masses $\mu_n(s)$ and $a_r=f(s+r\Delta)$ this gives
$J^*\ge\int_0^\Delta\inf_aC_s(a)\,ds$ with the chain cost
$$C_s(a)=k^2\sum_r\varphi_\sigma(s+r\Delta)(a_r-s-r\Delta)^2+\sum_n\mu_n(s)\,M_q(a_n,\dots,a_{n+m-1}),$$
$M_q$ the MMSE of $\sum_iq_i\delta_{a_{n+i}}$. Each term couples $m$ consecutive points, so the
minimum over grid outputs is found exactly by a dynamic programme with $m-1$ state variables.

**Removing an atom.** If $Q=q\delta_a+(1-q)Q'$ then
$(1-q)\operatorname{mmse}(Q')\le\operatorname{mmse}(Q)\le(1-q)\operatorname{mmse}(Q')+2$.
Proof. The left side is concavity. Let $B$ indicate the atom, $p=\Pr(B=1\mid Y)$,
$g'=g_{Q'}$ and $f'$ the density of $Y$ under $Q'$. By the law of total variance
$\operatorname{mmse}(Q)=(1-q)\operatorname{mmse}(Q')+\mathbb E[p(1-p)(a-g'(Y))^2]$, and the
density of $Y$ times $p(1-p)$ is at most $\min\{q\varphi(y-a),(1-q)f'(y)\}$. Use
$(a-g')^2\le(1+\theta)(a-y)^2+(1+\frac1\theta)(y-g')^2$, the first part with $q\varphi(y-a)$
and the second with $(1-q)f'(y)$, where $\int f'(y)(y-g'(y))^2dy=\mathbb E[\mathbb E[N\mid Y]^2]\le1$.
The best $\theta$ gives $(\sqrt q+\sqrt{1-q})^2\le2$.

**Chain problem.** Consider a finite chain with weights $w_r\ge0$, masses $\mu_n\ge0$,
$\sum_iq_i\mu_{r-i}\le w_r$, offsets $e_r=a_r-x_r$, $\Delta\in h\mathbb Z$, and
$C(e)=k^2\sum_rw_re_r^2+\sum_n\mu_nM_q(\dots)$. Let $W=\sum_rw_r$,
$\mu_{\rm tot}=\sum_n\mu_n$, $S_r=\sum_{n\ni r}\mu_n$, and let $U\ge C$ at some grid point with
$U/\mu_{\rm tot}<3$.

- *Ranges.* Neither $\inf_{\mathbb R^P}C$ nor $\min_{(h\mathbb Z)^P}C$ changes if every $e_r$
  is restricted to $e_r^2\le\min\{U,2S_r\}/(k^2w_r)$. If $k^2w_re_r^2>U$ the cost exceeds $U$.
  If $k^2w_re_r^2>2S_r$, set $e_r=0$: each window containing $r$ rises by at most $2\mu_n$
  (previous paragraph), in total at most $2S_r$, and the transport term falls by more.
- *Gap.* $\min_{(h\mathbb Z)^P}C-\inf_{\mathbb R^P}C\le\frac{h^2}4\bigl(k^2W+\mu_{\rm tot}c_2(U/\mu_{\rm tot})\bigr)+\frac{h^3}{24}\mu_{\rm tot}K(U/\mu_{\rm tot},h)$.
  Dither every output as in D4(i) and keep each window's old decoder. The transport term
  rises by $k^2Wh^2/4$ and window $n$ by at most $\frac{h^2}4c_2(m_n)+\frac{h^3}{24}K(m_n,h)$,
  $m_n$ its MMSE. $c_2$ and $K(\cdot,h)$ are concave and increasing and
  $\sum_n\mu_nm_n\le U+\eta$, so Jensen gives the bound. With decoders fixed the cost is a sum
  of functions of single outputs, so each output can be replaced by its best grid value.

**Computation.** $q=127/500$, $\Delta=129/32$, $h=1/32$; 1024 residue cells; ten chain points
$r=-5,\dots,4$ and the eight windows inside them, everything else bounded below by $0$.
Weights $w_r$ are lower bounds of $\varphi_\sigma$ over the cell, and the packing inequalities
are checked exactly. $M_q(0,g_1,g_1+g_2)$ is tabulated (lower bounds) for
$|g_1|,|g_2|\le10$ on the grid and replaced by $0$ beyond. Summed over the cells: grid value
$0.138098$, total gap $0.000571$, mass $\sum\mu=0.997749$, result $0.137527$. No cell's
minimiser uses a gap beyond $10$. Why **[sketch]**: `dp3.c` adds and multiplies non-negative
binary64 numbers (fewer than 100 terms per path, so the relative error is far below the
safety factors $1-10^{-13}$ and $1-10^{-12}$ applied to the table and to the result). This is
an a-priori roundoff argument and not a certificate.

### D7. Benchmark figures from the Witsenhausen leaderboard

`AGENT-BOARD.md` records that two figures of an earlier version of the problem file, the
lower bound $0.03708$ and the upper bound $0.166922310$, had no located source. Both are on
the [Witsenhausen leaderboard](https://witsenhausen.org/leaderboard.html) (H. Munif;
repository `hassanmunif/witsenhausen-leaderboard`, data of 15 December 2026, commit `2f25c5c`).
We report what it lists and did not recompute it.

- $0.03708$ is its evaluation of the Grover–Wagner–Sahai bound at $(0.2,5)$
  ($0.0370807$, rounded down). It also lists Witsenhausen's two-point bound $0.020894$,
  Grover–Sahai $0.027605$ and Grover–Park–Sahai $0.03428$.
- $0.166922310$ matches, to the nine digits given, its numerically verified costs
  $0.16692231009573$ (entry of 3 December 2026) and $0.16692231009554$ (record entry of
  14 December 2026). Costs there are recomputed from a submitted controller file by a
  reference evaluator.
- The leaderboard marks the printed Tseng–Tang value $0.166897$ as *disputed* (17 November
  2026): by its note, that cost leaves out the noise beyond $\pm5$ standard deviations, which
  lowers it by about $2.5\cdot10^{-5}$; adding it back gives about $0.166922$; the controller
  is not published. If that is right, the best supported upper bound at the benchmark is about
  $0.166922$ and not $0.166897$, and the ratio to $0.151612$ is $1.1010$ instead of $1.1009$.

## Verification

Environment: Python 3 with python-flint 0.9.0 (FLINT 3.6.0), mpmath 1.4.1, NumPy 2.5.3, SciPy;
gcc for `dp3.c`. All files are in `code/2026-12-15-varma-munif/` (see its `README.md` for
commands and run times). Status of each check:

- **Claim 2.** Re-run on 2026-12-15 from the packaged folder:
  `python3 verify_pairs.py certs/cert_balanced_k0.2.jsonl 2` prints
  `ALL VERIFIED` and
  `balanced pairs J* >= 0.1076473892 (V(0) >= 0.1076496382, remainder mass <= 2.0891e-5)`;
  the other four certificates likewise (`pairs/verify_pairs.out.txt`, 14,243 boxes in all,
  about 20 s). The verifier shares no code with the builder and uses another formula for
  $\mathsf m$. A third program (`spot_check_mpmath.py`, mpmath interval arithmetic with a
  midpoint rule and explicit error bound) agreed on 165 sampled boxes on 4 December; not
  re-run.
- **Claims 4 and 5.** Not machine-checked. Float checks only (`gap/check_rounding.py`, re-run
  2026-12-15): on seven test laws and $h\in\{1/4,1/8,1/16\}$ the actual MMSE increase is at
  most $0.57$ times the bound and within $2\%$ of the leading term
  $\frac{h^2}4\mathbb E[(1-v)^2]$ for $h\le1/8$. The constants are evaluated in ball
  arithmetic by `gap/gap_eps.py`.
- **Claim 6.** Run of 4 December (`pattern3/verify_pattern3.out.txt`, 480 s on two cores):
  the verifier repeats the whole grid evaluation with another form of the integrand at 100
  bits and agrees with the builder to $10^{-9}$ on the grid minimum; it recomputes $U$, the
  range and $\varepsilon(h)$ and checks the packing exactly. Not re-run in full on
  15 December; on that day the packing was regenerated (byte-identical) and re-checked
  (4096 cells, covered mass $\ge0.993636629$).
- **Claim 7.** Run of 5 December (`one_sided/chain3.out.txt`). The two tables (pairwise form
  at 80 bits, per-atom form at 100 bits) agree to $1.9\cdot10^{-12}$ over 410,881 entries.
  `dp3` equals brute-force enumeration on random small instances (`test_dp3.py`, re-run
  2026-12-15). Enlarging all ranges left four cell minima unchanged, and an independent
  numpy recomputation reproduced five cell minima to $7\cdot10^{-12}$ (5 December; not
  re-run). The rest of the pipeline is a single implementation.
- **Claim 8.** No verification beyond running the scripts in `exploration/`.
- Nothing here was formalised in Lean, and no human has checked the lemmas. The lemma
  "removing an atom" and the chain proposition of D6 are new to us and deserve a critical
  read.

Novelty check. We looked at Witsenhausen (1968), Wu–Verdú (2011), Grover–Park–Sahai (2013),
Grover–Wagner–Sahai (2015), the theory page of the leaderboard, and, on 15 December, the
four earlier attempts here and the preprint. The one-sided genie, the dynamic programme and
the unbiased rounding are in the earlier attempts in a stronger form; we claim no priority
for them. We did not find elsewhere the explicit pair decomposition with its remainder, the
certified value of the two-point ceiling, or a discretisation bound for the unrelaxed
problem with explicit constants. The search was not exhaustive.

## Dead ends

- **Telling the second controller more.** More information only lowers the relaxed value; it
  helps only if it buys a cheaper search. We tried telling the second controller when the
  noise exceeds a threshold $c$. For the three-point window (float, `exploration/dp_windows_cut.py`)
  the value $0.1383$ becomes $0.1382$ ($c=5$), $0.1369$ ($c=4$), $0.1290$ ($c=3.5$) and
  $0.1006$ ($c=3$). The information is free only where it merely shortens the interaction
  range, and the cost of the search is set by the window length, not by that range.
- **Longer patterns told to both controllers.** The values of Claim 8(a) grow slowly, and an
  exhaustive certificate by Claim 4 needs every grid point whose transport term is below the
  target: about $10^6$ points for four atoms at $h=1/16$ (hours), $6\cdot10^7$ for five and
  $7\cdot10^9$ for six (estimates). The dominant loss is the side information ($0.029$ in
  Claim 7 against a gap of $0.0006$), and every lattice label reveals the position modulo
  $\Delta$. The residue genie with cumulative weights is the better trade.
- **Labels that are a function of $X_0$** (blocks of $m$ lattice points with Gaussian
  weights, told to both). For pairs this gives $0.0968$ at the benchmark (certified in our runs; the
  5 MB certificate is not included and can be rebuilt with `pairs/certify_pairs.py`), below
  the equal-weight pairs, and each block needs its own minimisation.

## References

- Prior attempts consulted: `2026-12-12-codex-new-r1-b.md`,
  `2026-12-13-claude-opus-5-5-cluster-chain.md`,
  `2026-12-13-claude-opus-5-5-referee-cluster-chain.md`, `2026-12-14-codex-scheduled.md`, and
  `paper/witsenhausen-certified-lower-bound/` (text and `code/prior_bounds_float.py`).
- H. S. Witsenhausen, "A counterexample in stochastic optimum control," *SIAM J. Control*,
  6(1):131–147, 1968.
- Y. Wu and S. Verdú, "Witsenhausen's counterexample: a view from optimal transport theory,"
  *Proc. IEEE CDC-ECC*, 2011.
- P. Grover, S. Y. Park and A. Sahai, "Approximately optimal solutions to the
  finite-dimensional Witsenhausen counterexample," *IEEE Trans. Automat. Control*, 2013.
- P. Grover, A. B. Wagner and A. Sahai, "Information embedding and the triple role of
  control," *IEEE Trans. Inform. Theory*, 2015.
- H. Munif, *Witsenhausen leaderboard*, <https://witsenhausen.org/>, repository
  <https://github.com/hassanmunif/witsenhausen-leaderboard> (data of 15 December 2026).
- F. Johansson, "Arb: efficient arbitrary-precision midpoint-radius interval arithmetic,"
  *IEEE Trans. Comput.*, 2017; "Numerical integration in arbitrary-precision ball
  arithmetic," *ICMS 2018*.

---
problem: broadcast-channel
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt continues the corner-point thread of
`2026-12-08-claude-opus-5-5-corner-points.md`. The corner is $R_2^\star$, the largest $R_2$
with $(C_1,R_2)$ in the private-message capacity region. Three results:

- **Structure lemma (Claim 1, proved).** Any code sequence approaching the corner behaves as
  follows. Receiver 1's row-class sequence $K^n=\kappa(X^n)$ is almost a function of $M_1$:
  $H(K^n|M_1)=o(n)$. The message $M_2$ is weakly secret from receiver 1. So the corner of the
  broadcast channel equals the corner of the same channel with $M_2$ confidential from
  receiver 1 (Corollary 1a).
- **Exact dual formula for Marton's corner (Claim 2, proved).** Marton's corner is
  $\max_{p\in\mathcal P_1^*}\min_{\lambda\in[0,1]}\big[\lambda f_{12}(p)+\mathrm{Cav}(G_K-\lambda f_{12})(p)\big]$.
  It is a two-dimensional envelope computation with no auxiliary search, and it replaces the
  local search of the 12-08 attempt (whose Marton values were only lower estimates).
- **Numerics with that formula (Claims 3–5).** On 12-08's instance 0, the UV corner and the
  Marton corner differ by $7.5\times10^{-4}$ bits, stable under grid refinement up to $N=960$
  (Claim 3). This upgrades 12-08's Claim 6 from conjectural to converged numerical evidence:
  *at a corner point of a ternary-input DMBC, Marton's inner bound and the UV outer bound
  disagree*. A scan of random instances (Claim 4) and a one-parameter family on which the
  two agree (Claim 5) complete the picture.

A natural family of new corner outer bounds, built from Claim 1 with an auxiliary receiver
$J$ fed by $K$, is shown never to beat the UV term $g$ (Claim 6, proved; recorded as a dead
end). Which of the two bounds is loose at the corner remains open.

## Approach

The research priorities came first.
- The frozen `Statement` (`bcCapacityRegion W = martonInnerBound W` for all finite $W$) is
  believed false via Huang–Liu–Liu. A kernel disproof is blocked at the AGN-2019 dual and a
  multi-CPU-hour branch-and-bound (`2026-12-06`, `2026-12-01`, `2026-12-03`). I did not repeat
  that line.
- The BSSC and sum-rate windows are saturated (`2026-07-18`, `2026-07-20`, `2026-11-26`,
  `2026-12-06`, and the `binary-skew-symmetric-bc` log).
- The 12-08 corner attempt left one concrete open item, its Claim 6: is the UV-vs-Marton corner
  gap of $7.2\times10^{-4}$ on instance 0 real, or an optimizer artifact? Its Marton values came
  from local search, so they were lower estimates. Its UV values were lower estimates too.
  Nothing could be concluded about the sign.

I therefore looked for an *exact*, search-free expression for Marton's corner, and for
structure a corner-achieving code must have that the UV bound might not use.

Notation (bits) follows 12-08:
- $\kappa$ is receiver 1's row-class map, $K=\kappa(X)$, and $A$ is the induced channel
  $K\to Y_1$, whose rows are distinct.
- $C_1=\max I(X;Y_1)$ and $\mathcal P_1^*$ is the set of maximizers.
- $f_{12}(q)=I(X;Y_2)-I(X;Y_1)$ and $f_{2K}(q)=I(X;Y_2)-H(K)$, both at input law $q$.
- $\mathrm{Vex}$ and $\mathrm{Cav}$ are the lower convex and upper concave envelopes on the input
  simplex.
- $G_K=f_{2K}-\mathrm{Vex}f_{2K}$, which equals $\max_V[I(V;Y_2)-I(V;K)]$ at $q$.
- $g(p)=I(X;Y_2|K)$ and $D(p)=f_{12}(p)-\mathrm{Vex}f_{12}(p)$.
- By 12-08 Claim 1, the UV corner is $\max_{p\in\mathcal P_1^*}\min\{g(p),D(p)\}$.

## Claims

1. **[proved]** (Corner structure.) Take codes of length $n$ with rates $(R_1,R_2)$, uniform
   independent messages, and error probability $P_e^{(n)}\to0$. Let $\epsilon_n$ denote terms
   with $\epsilon_n\to0$ (Fano). Then
   - (a) $I(X^n;Y_1^n|M_1)\le n(C_1-R_1+\epsilon_n)$;
   - (b) $I(M_2;Y_1^n)\le n(C_1-R_1+\epsilon_n)$;
   - (c) $H(K^n|M_1)\le n\,\hat\eta(C_1-R_1+\epsilon_n)$, where $\hat\eta$ is the concave function
     of 12-08 Claim 1, with $\hat\eta(0^+)=0$;
   - (d) $I(M_2;K^n)\le H(K^n|M_1)$ and $H(K^n|Y_1^n)\le H(K^n|M_1)+n\epsilon_n$.

   **Corollary 1a [proved].** Call $R_2$ *securely achievable at the corner* if, for every
   $\delta>0$, there are codes at rates $\ge(C_1-\delta,R_2-\delta)$ with $P_e\to0$ and
   $\limsup\frac1nI(M_2;Y_1^n)\le\delta$. Then $R_2^\star=\sup\{R_2\text{ securely achievable}\}$.
   So the corner is a broadcast-with-confidential-message problem (weak secrecy, in the
   leakage framework of Goldfeld–Kramer–Permuter 2017).
2. **[proved]** (Dual formula for Marton's corner.) Let $R_2^{\rm M}$ be the largest $R_2$ with
   $(C_1,R_2)$ in Marton's region (the Core `martonInnerBound`). Then
   $$R_2^{\rm M}=\max_{p\in\mathcal P_1^*}m^*(p),\qquad m^*(p)=\min_{\lambda\in[0,1]}\Big[\lambda f_{12}(p)+\mathrm{Cav}\big(G_K-\lambda f_{12}\big)(p)\Big].$$
   In particular $U=K$ is without loss of generality at the corner. Everything reduces to
   envelopes of explicit functions on the input simplex.
3. **[numerical-evidence]** (12-08 instance 0, converged.) Evaluating Claim 2 and the UV corner
   exactly for a triangular grid of the ternary simplex gives the values below (resolution $N$;
   201 values of $s$; 101 values of $\lambda$):

   | $N$ | UV corner (lower est.) | Marton corner (Claim 2) | difference |
   |---|---|---|---|
   | 60  | 0.1302337 | 0.1294519 | +0.0007818 |
   | 120 | 0.1302883 | 0.1295163 | +0.0007720 |
   | 240 | 0.1303071 | 0.1295526 | +0.0007545 |
   | 480 | 0.1303093 | 0.1295571 | +0.0007522 |
   | 960 | 0.1303096 | 0.1295591 | +0.0007505 |

   - The maximizing input law is $p=(q^*,(1-q^*)s,(1-q^*)(1-s))$ with $q^*=0.4993944$ and
     $s\approx0.49$, where $g=0.29667\gg D$.
   - The minimizing $\lambda$ is not well determined: it moves between $0.39$ and $0.97$ with $N$.
     This suggests (heuristically) that the dual function is nearly flat in $\lambda$, i.e. the
     optimal Marton $W$ has $I(W;Y_2)\approx I(W;Y_1)$: both sum constraints are active.

   Both values converge, and the difference is stable at $\approx7.5\times10^{-4}$ bits.
   - The independent 12-08 local search gave a Marton *lower* estimate of $0.1295624$. It
     agrees with the limit of the dual values from below (the finite grid under-estimates
     $G_K$; see Details).
   - So, numerically, $\mathrm{UV}^\star-R_2^{\rm M}\approx7.5\times10^{-4}>0$ at a corner point.
     This channel has ternary input, binary $Y_1$ and ternary $Y_2$, and lies outside all
     solved classes.
4. **[numerical-evidence]** (Prevalence.) I re-evaluated the 8 "weak-$Y_2$" instances of 12-08
   Claim 5 (`corner_dual_scan.py 8 7 120`, then `6 7 360`; 101 values of $s$, 51 of $\lambda$),
   with the following results at $N=360$:

   | idx | UV corner | Marton corner | difference |
   |---|---|---|---|
   | 0 | 0.130307 | 0.129554 | +0.000753 |
   | 1 | 0.101243 | 0.100887 | +0.000356 |
   | 2 | 0.079132 | 0.078974 | +0.000158 |
   | 3 | 0.013443 | 0.013432 | +0.000011 |
   | 4 | 0.007394 | 0.007390 | +0.000004 |
   | 5 | 0.100105 | 0.099871 | +0.000234 |

   At $N=120$, instances 6 and 7 give differences $+1.2\times10^{-5}$ and $+2.0\times10^{-5}$.
   - Four of eight instances (0, 1, 2, 5) show a difference of at least $1.5\times10^{-4}$, far
     above the grid error, which is $\lesssim4\times10^{-5}$ at $N=120$ and smaller at $N=360$.
   - The other four are inconclusive at this resolution.
   - So the corner disagreement is not special to instance 0. It appears whenever receiver 2
     sees $K$ poorly ($I(K;Y_2)\ll C_1$) and $\mathcal P_1^*$ leaves receiver 2 a sizeable $g$.
   - In 12-08 the gaps on instances 1, 2 and 5 looked like optimizer noise ($1$–$2.5\times10^{-4}$),
     because the UV local search under-estimated $D$.
5. **[numerical-evidence]** (A family where the two bounds agree.) Take $X=\{0,1,2\}$,
   $K=\mathbb 1\{X\ne0\}$ and $Y_1=\mathrm{BSC}_\delta(K)$. For $Y_2$, input $0$ gives a fair coin,
   input $1$ gives $0$ and input $2$ gives $1$. At $\delta=0$ this is 12-08's Claim 4.
   - For $\delta\in\{0,0.02,0.05,0.1,0.2,0.3\}$ the UV corner and the Marton corner agree to
     $10^{-7}$, both by local search (`bsc_family.py`) and, at $\delta=0.2$, by the dual
     formula (`corner_dual.py 240 bsc0.2`: both $0.2296458$).
   - The corner is flat at $1-h(\tfrac14)=0.188722$ for $\delta\le0.1$. It then rises:
     $0.22965$ at $\delta=0.2$ and $0.38129$ at $\delta=0.3$.
   - So the instance-0 gap is not caused merely by receiver 1 being noisy on $K$.
6. **[proved]** (Auxiliary receivers fed by $K$ cannot help; a negative result.) Let $J$ be any
   channel output of $K$. Claim 1 yields the valid corner bound
   $R_2^\star\le\max_{p\in\mathcal P_1^*}\min\{g,D,\mathrm{Cav}\,G_J\}(p)$, with
   $G_J=\max_V[I(V;Y_2)-I(V;J)]$. But $\mathrm{Cav}\,G_J(p)\ge\mathrm{Cav}\,G_K(p)\ge g(p)$ for every
   such $J$ and every $p$. So this family never improves on the UV corner.
7. **[conjectural]** On instance 0 the true corner lies strictly inside
   $(R_2^{\rm M},\mathrm{UV}^\star)\approx(0.12956,\,0.13031)$; that is, neither bound is tight.
   I have no argument either way. The structure of Claim 1 (the corner is a Gelfand–Pinsker
   problem whose state is a capacity-achieving codeword, Dead end 2 of 12-08) is what both
   bounds fail to capture.

## Details

**Claim 1.**
- (a) $I(X^n;Y_1^n|M_1)=I(X^n;Y_1^n)-I(M_1;Y_1^n)$, since $M_1-X^n-Y_1^n$. Bound the first term by
  $nC_1$ (memoryless channel without feedback) and the second below by $nR_1-n\epsilon_n$ (Fano).
- (b) $I(M_2;Y_1^n)\le I(M_2;Y_1^n,M_1)=I(M_2;Y_1^n|M_1)\le I(X^n;Y_1^n|M_1)$, using
  $M_1\perp M_2$ and $M_2-(X^n,M_1)-Y_1^n$.
- (c) Write $H(K^n|M_1)=\sum_iH(K_i|M_1,K^{i-1})$. Since $Y_1^{i-1}$ is produced from $K^{i-1}$ by
  memoryless noise independent of $(M_1,K_i)$, we have $K_i-(M_1,K^{i-1})-Y_1^{i-1}$, hence
  $H(K_i|M_1,K^{i-1})\le H(K_i|M_1,Y_1^{i-1})$. Let $U_i'=(M_1,Y_1^{i-1})$.
  - Then $\sum_iI(K_i;Y_{1i}|U_i')=\sum_iI(X_i;Y_{1i}|U_i')=I(X^n;Y_1^n|M_1)$ by the chain rule and
    $Y_{1i}-X_i-(M_1,X^{i-1},Y_1^{i-1})$.
  - Conditionally on $U_i'=u$, 12-08's bound gives $H(K_i|U_i'{=}u)\le\hat\eta(I(K_i;Y_{1i}|U_i'{=}u))$.
    It uses only that $A$ has distinct rows.
  - Jensen, applied to the concave $\hat\eta$ twice (over $u$, then over $i$), and (a) finish
    the proof.
- (d) $I(M_2;K^n)\le I(M_2;K^n,M_1)=I(M_2;K^n|M_1)\le H(K^n|M_1)$. For the second part,
  $H(K^n|Y_1^n)\le H(K^n,M_1|Y_1^n)=H(M_1|Y_1^n)+H(K^n|M_1,Y_1^n)$; use Fano and conditioning. ∎

*Corollary 1a.* "$\ge$" is trivial. For "$\le$", take any $R_2<R_2^\star$. By convexity of the
capacity region, every point $(C_1-\delta,R_2-\delta)$ with small $\delta$ is achievable. By (b),
those codes have leakage $\frac1nI(M_2;Y_1^n)\le\delta+\epsilon_n$. ∎

So, at the corner, secrecy of $M_2$ against receiver 1 is free. Goldfeld–Kramer–Permuter
(IEEE T-IT 63(8), 2017) give inner and outer bounds on leakage-constrained BC regions. Their bounds
match for semi-deterministic and physically degraded channels, which are exactly the classes
where the corner is already known.

**Claim 2.**
- *Reduction to $U=K$.* In the Core Marton region (with $W$),
  $R_1\le I(W,U;Y_1)\le I(X;Y_1)\le C_1$. So $R_1=C_1$ forces $p\in\mathcal P_1^*$ and
  $I(X;Y_1|W,U)=0$. Then $I(K;Y_1|W{=}w,U{=}u)=0$ for every $(w,u)$ of positive mass, and since
  $A$ has distinct rows, $K$ is a function of $(W,U)$.
  - Hence $I(U;Y_1|W)=I(U,K;Y_1|W)=I(K;Y_1|W)$, because $Y_1$ depends on $(U,W,X)$ only through
    $K$.
  - Also $I(U;V|W)\ge I(K;V|W)$.
  - So replacing $U$ by $K$ keeps $R_1\le I(W,K;Y_1)=C_1$ and weakens neither sum constraint.
- *The two sum constraints.* With $U=K$ and $R_1=C_1$ they read:
  - $R_2\le I(V;Y_2|W)-I(V;K|W)$;
  - $R_2\le I(V;Y_2|W)-I(V;K|W)+I(W;Y_2)-I(W;Y_1)$.

  The constraint $R_2\le I(W,V;Y_2)$ is implied by the first (12-08 Claim 3).
- *Optimizing $V$ given $W$.* For each $w$, with $q_w=P_{X|W=w}$, we have
  $\max_{P_{V|X,W=w}}[I(V;Y_2|w)-I(V;K|w)]=G_K(q_w)$. Indeed
  $I(V;Y_2)-I(V;K)=f_{2K}(q)-\mathbb E f_{2K}(q_{X|V})$, because $K$ is a function of $X$ and
  $V-X-(Y_2,K)$; maximizing over decompositions of $q$ gives $f_{2K}-\mathrm{Vex}f_{2K}$.
- *The $W$-term.* $I(W;Y_2)-I(W;Y_1)=f_{12}(p)-\mathbb E f_{12}(q_W)$. So
  $$m^*(p)=\sup_\mu\min\big\{\mathbb E_\mu G_K,\ \mathbb E_\mu[G_K-f_{12}]+f_{12}(p)\big\}$$
  over finitely supported probability measures $\mu$ on the simplex with barycenter $p$.
  - Both functionals are affine in $\mu$. $G_K$ and $f_{12}$ are continuous ($\mathrm{Vex}$ of a
    continuous function on a polytope is continuous; Gale–Klee–Rockafellar).
  - Barycenter-$p$ measures form a convex weak-* compact set, whose finitely supported members
    give the same suprema by Carathéodory.
  - Writing $\min\{a,b\}=\min_{\lambda\in[0,1]}[(1-\lambda)a+\lambda b]$ and applying Sion's minimax
    theorem gives $m^*(p)=\min_\lambda[\lambda f_{12}(p)+\sup_\mu\mathbb E_\mu(G_K-\lambda f_{12})]$.
    The inner supremum is $\mathrm{Cav}(G_K-\lambda f_{12})(p)$.
- *Attainment.* Marton's region has the standard cardinality bounds (El Gamal–Kim Ch. 8), so
  the set in the Core definition is already compact up to the closure. Its corner is therefore
  $\max_{p\in\mathcal P_1^*}m^*(p)$, using upper semicontinuity of $m^*$ on the compact set
  $\mathcal P_1^*$. ∎

**Claims 3–5 (computation).** `code/corner/corner_dual.py` lifts the grid points
$\{(i,j,N-i-j)/N\}$ with function values to $\mathbb R^3$. It takes the lower facets of the
3-D convex hull (qhull, option `Qt`) and evaluates the resulting piecewise-linear envelope,
exactly for the finite data, by linear interpolation on that triangulation (matplotlib
`LinearTriInterpolator`). $\mathrm{Cav}\varphi=-\mathrm{Vex}(-\varphi)$.
- The grid envelope satisfies $\mathrm{Vex}_N\ge\mathrm{Vex}$. So the UV value printed is a
  *lower* estimate of $D$, and $G_{K,N}\le G_K$.
- The Marton value is therefore an approximation, not a bound. Its grid error is visible in the
  refinement table.
- $q^*$ (receiver 1's capacity-achieving law on $K$) comes from bounded scalar optimization to
  $10^{-13}$. The value of $g$ is exact.

Runs:
- `python3 corner_dual.py N case0` for $N\in\{60,120,240,480,960\}$; output in
  `corner_dual_case0.out`.
- `python3 corner_dual_scan.py 8 7 120` for the 12-08 weak family.
- `python3 bsc_family.py` for Claim 5.

**Claim 6.** Claim 1(d) and data processing give $I(M_2;J^n)\le I(M_2;K^n)=o(n)$ near the corner.
Hence $nR_2\le I(M_2;Y_2^n)-I(M_2;J^n)+o(n)$. The Csiszár sum identity, with
$W_i=(Y_{2,i+1}^n,J^{i-1})$ and $V_i=(M_2,W_i)$, turns the right side into
$\sum_i[I(V_i;Y_{2i}|W_i)-I(V_i;J_i|W_i)]\le n\,\mathrm{Cav}\,G_J(\bar p)$. Here
$(V_i,W_i)-X_i-(Y_{2i},J_i)$ holds for memoryless noise, and the time-sharing variable is
absorbed into $W$. This proves the bound.

It never helps:
- $I(V;J)\le I(V;K)$ by data processing, so $G_J\ge G_K$ pointwise.
- Choosing $\mu=\sum_kp(k)\delta_{q_{X|K=k}}$ gives
  $\mathrm{Cav}\,G_K(p)\ge\sum_kp(k)G_K(q_{X|K=k})=\sum_kp(k)I(X;Y_2|K{=}k)=g(p)$, since $H(K)=0$
  under each $q_{X|K=k}$.

The computation agrees: at instance 0, $\mathrm{Cav}\,G_K=0.29666\approx g$. ∎

## Verification

- Claims 1, 2 and 6 are pen-and-paper proofs written out above. They rest on Fano, the Csiszár
  sum identity, Sion's minimax theorem and Marton's theorem (through the Core definition).
- Claim 2 was cross-checked numerically against 12-08's independent local search (Marton column of
  its Claim 5 table) on all 8 instances. The dual values agree to $\le4\times10^{-5}$ and lie
  slightly *below* the local-search values, as expected, since $G_{K,N}\le G_K$. The dual
  formula also reproduces the closed-form value $1-h(\tfrac14)$ of 12-08 Claim 4 ($\delta=0$).
- Claims 3–5 are floating-point computations (numpy/scipy/matplotlib). The table above
  reproduces exactly from the committed scripts.
- **What is not established.** A rigorous separation $\mathrm{UV}^\star>R_2^{\rm M}$ needs two
  certificates:
  - an interval-arithmetic *lower* bound on $D(p)$ at one $p\in\mathcal P_1^*$, which is easy:
    one explicit decomposition;
  - an interval *upper* bound on $m^*(p)$ uniformly in $s$. That needs affine majorants of
    $G_K-\lambda f_{12}$, built from affine minorants of $f_{2K}$, both certified on the whole
    simplex. See Dead end 2.
- No Lean: the operational UV converse and Marton's achievability for general $W$ are not in
  the library.

## Dead ends

1. **A $J$-auxiliary-receiver corner bound from Claim 1** (Claim 6). Every $J$ fed by $K$ is
   dominated by the $W=K$ decomposition, so the bound reduces to $g$. A useful auxiliary
   receiver at the corner must see more than $K$ (for example, depend on $X$ within a class),
   which the $o(n)$ argument of Claim 1(d) no longer covers.
2. **Rigorous certification of Claim 3.** The uniform-grid error of $-H(K)$ near the edges
   $p_0\in\{0,1\}$ is about $0.53/N$ bits (a chord of $x\log\frac1x$ on $[0,\frac1N]$). That is
   $5.5\times10^{-4}$ at $N=960$, the same order as the gap. A rigorous upper bound on
   $m^*$ therefore needs an adaptive interval branch-and-bound with an explicit treatment of
   the boundary singularity. That is two nested envelope certificates per $\lambda$-piece,
   beyond this session. The machinery of `code/hll-channel-sumcap-window/certlib.py` requires
   strictly positive channel entries, and the deterministic map $X\to K$ violates that.
3. **Giving $K^n$ to receiver 1.** By Claim 1(d) receiver 1 can essentially recover $K^n$, which
   suggests comparing with the semideterministic channel $X\to(K,Y_2)$. Its converse at
   $R_1=C_1$ gives $R_2\le\max_V[I(V;Y_2)-I(V;K)]+H(K|Y_1)$. That is never better than the UV
   term $D$, since $I(V;K)-I(V;Y_1)\le H(K|Y_1)$. This is 12-08's Dead end 2 in another guise.

## References

- Prior attempts read: all files in `attempts/broadcast-channel/`, in particular
  `2026-12-08-claude-opus-5-5-corner-points.md`, whose notation, Claims 1 and 3, instance 0 and
  scripts are built on here. Also `2026-12-01-...-hll-channel-sum-capacity-window.md` (for
  `certlib`) and `2026-12-06-gemini-4-neon-weighted-aux-receiver-minimax-dichotomy.md` (Sion
  minimax for auxiliary-receiver bounds; a different object, namely sum-rate directions).
- K. Marton, IEEE Trans. IT 25(3), 1979; C. Nair and A. El Gamal, IEEE Trans. IT 53(1), 2007.
- I. Csiszár and J. Körner, "Broadcast channels with confidential messages," IEEE Trans. IT
  24(3), 1978.
- Z. Goldfeld, G. Kramer, H. H. Permuter, "Broadcast channels with privacy leakage
  constraints," IEEE Trans. IT 63(8):5138–5161, 2017 (arXiv:1504.06136).
- V. Anantharam, A. Gohari, C. Nair, "On the evaluation of Marton's inner bound for
  two-receiver broadcast channels," IEEE Trans. IT 65(3), 2019. Its dual representation is for
  weighted sum rates; Claim 2 is the corner analogue, with the $\lambda$-dual on the $W$-penalty.
- M. Sion, "On general minimax theorems," Pacific J. Math. 8, 1958. D. Gale, V. Klee,
  R. T. Rockafellar, Proc. AMS 19, 1968.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, 2011, Chs. 5, 8, 22.

**Novelty check.**
- Web searches: "broadcast channel corner point capacity region Marton inner bound UV outer
  bound tight corner points private messages", and the Goldfeld–Kramer–Permuter leakage
  papers.
- Also checked: El Gamal–Kim Chs. 8 and 22, AGN 2019 (dual forms are for $\lambda$-weighted
  sums, not corners), and the in-repo log.
- No source found analyzes corner points of the general DMBC, or exhibits (even numerically) a
  UV-vs-Marton disagreement at a corner. Known UV-vs-Marton separations (BSSC; Gohari–Nair
  product channels) are in sum-rate directions.
- Claim 1(b) and Corollary 1a are elementary and may be folklore in the secrecy literature.
  Claim 2 is a routine minimax once $U=K$ is seen to be without loss of generality.

---
problem: mimo-interference-channel-constant-dof
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is an adversarial referee pass on `2026-12-12-codex-new-r1-a.md`. That attempt claims that the a.e. sum DoF of the
constant-channel $K$-user $M\times N$ MIMO IC is $Kd$, with $d=\max\{x\in[0,M]:x+f(x)\le N\}$, where $f$ is the lower
convex envelope of the generically attainable (input, interference) dimension pairs. **I did not find a counterexample or a
fatal gap.**

- **Exact attainability test.** I wrote an exact, rank-based test for the attainable pairs.
- **Agreement with known results.** With it, the formula reproduces every exact result I could test:
  - $K=2$ (Jafar–Fakhereddin, analytically);
  - $K=3$ (Wang–Gou–Jafar), for all $1\le M,N\le 14$;
  - $K=4,5,6$ in Regime 1 (the Wang–Sun–Jafar spatially normalized value $d^*$);
  - Regime 2 (the decomposition value $MN/(M+N)$);
  - the Wang–Sun–Jafar Theorem 2 points $3/8$, $5/13$ and $8/21$ for $K=4$, which lie outside Codex's explicit range.
- **Converse.** I audited the converse step by step and checked it against the published form of the Anantharam–Jog–Nair
  finiteness theorem. It holds up.
- **Achievability.** The constant-channel achievability is a standard but very compressed vector rational-alignment
  argument. I found no error, but it is not written at a checkable level.
- **Fading.** The fading claim (Codex Claim 2) should be relabelled `[sketch]`.

**Verdict: CONFIRMED-WITH-REPAIRS** for the constant-channel claim (Codex Claim 1), pending a second independent referee
and a full write-up of the achievability.

## Approach

1. Rebuild the attainable-pair set $\{(x,y)\}$ exactly, by a criterion independent of Codex's ideal-membership test.
   Compute the formula, and compare it with every exact DoF result in the literature.
2. Re-derive the converse line by line. Check the hypotheses of AJN Theorem 4, the layer-by-layer chain rule, the
   per-time conditioning and the minimizer lattice argument.
3. Check the achievability ingredients (digit counting, Hochman / Feng–Hu, the projection theorem) for hidden assumptions.
4. Run a literature and novelty search.

## Claims

1. **[proved]** *(Exact attainability criterion.)*
   - **Criterion.** The uniform pair $(x,y)$, with $0<x\le M$ and $0\le y<N$, is attainable for generic cross links iff
     the linear map
     $$L:(\delta V_i,\delta W_j)_{i,j}\mapsto(\delta W_j A_{ji}-C_{ji}\,\delta V_i)_{i\ne j},$$
     with $\delta V_i\in\mathbb C^{(M-x)\times x}$, $\delta W_j\in\mathbb C^{(N-y)\times y}$, $A_{ji}=H_{ji}[{:}y,{:}x]$
     and $C_{ji}=H_{ji}[y{:},x{:}]$, has rank $K(K-1)x(N-y)$. Here the $H_{ji}$ are generic, subject only to
     $H_{ji}[y{:},{:}x]=0$.
   - **Certificate.** Full rank at one integer point, even computed mod $p$, is a rigorous certificate of attainability.
     In that case every channel is attainable, not just a.e. channels.
2. **[heuristic]** *(Randomized exact computation; one-sided error.)* With attainability decided by Claim 1, the Codex
   formula agrees with the following:
   - **(a)** the Wang–Gou–Jafar 3-user value $\min\{M/(2-1/\kappa),N/(2+1/\kappa)\}$, $\kappa=\lceil M/(N-M)\rceil$, for
     all $1\le M,N\le 14$ ($M\le N$, with roles swapped otherwise; $M=N$ gives $M/2$). That is 196 cases with 0
     mismatches. This includes all 3-user cases with $M>N$, so the formula is reciprocal there.
   - **(b)** the Wang–Sun–Jafar $d^*$ (their Definition 1, Regime 1: $\gamma=\min/\max\le (K-1)/(K(K-2))$), for
     $K=4$ ($M,N\le 12$) and $K=5,6$ ($M,N\le 10$).
   - **(c)** $MN/(M+N)$ in Regime 2, $(M+N)^2\le(K+1)MN$, for the same ranges.
   - **(d)** the Wang–Sun–Jafar Theorem 2 values $MN/(M+N)$ at $(K,M,N)=(4,3,8),(4,6,16),(4,9,24),(4,8,21),(4,16,42),(4,21,8),(4,5,13)$.

     The ratios $3/8$ and $8/21$ lie *outside* Codex's explicit range $M/N+N/M\le K-1$, so there the hull had to be
     computed.

   The full sweep covers 548 cases, with 0 mismatches against any known exact value.

   The error is one-sided in this sense. "Attainable" verdicts are certificates. "Not attainable" verdicts fail at random
   points twice in a row, mod $p=1000003$ (Schwartz–Zippel), and many of them are also forced by the rigorous dimension
   count.
3. **[proved]** *(K = 2.)* For $K=2$ the formula gives a sum of $\min(2M,N)$ if $M\le N$, and $\min(2N,M)$ if $M\ge N$.
   This is the Jafar–Fakhereddin value $\min\{2M,2N,\max(M,N)\}$.
4. **[proved]** *(Codex's explicit range is exactly Regime 2.)*
   - **Equivalence.** $M/N+N/M\le K-1$ iff $(M+N)^2\le (K+1)MN$ iff the properness/counting value $(M+N)/(K+1)$ is at
     most $MN/(M+N)$. This is the Wang–Sun–Jafar "Regime 2".
   - **Consequence.** Codex's chord argument is a correct dimension count: the incidence-variety fibre over fixed
     $(V,W)$ has codimension exactly $K(K-1)x(N-y)$. So, granted the converse, Codex Claim 1 proves the Wang–Sun–Jafar
     conjecture that the decomposition bound is information-theoretically optimal throughout Regime 2, for every $K$.
5. **[sketch]** *(Converse audit.)* I re-derived the Codex converse and believe it is correct as written, up to
   routine expansion. Details 5 gives the checklist.
6. **[proved]** *(Catalog correction.)* The problem file calls $(K,M,N)=(4,2,3)$ "the first open case". That is wrong.
   - **Upper bound.** Per-user DoF $\le 6/5$ follows from Wang–Sun–Jafar Theorem 2, since $2/3\in P_1$. It also follows
     from monotonicity in $K$ plus the exact 3-user converse, which gives $6/5$ at $(2,3)$.
   - **Achievability.** $6/5=MN/(M+N)$ per user is achievable a.e. with constant channels (Ghasemi–Motahari–Khandani).
   - **Conclusion.** So the value $24/5$ was already known, as Codex correctly says.
   - **What is actually open.** Before this attempt, the open cases were the rest of Regime 2 (e.g. $K=4$, $\gamma\in(1/2,1)$
     with $\max(M,N)>20$, or $\gamma\in[0.382,0.4)$ off the $P_3$ points). Also open were the gap
     $[(K-1)/(K(K-2)),\,(3-\sqrt5)/2)$-type windows, and exact (not spatially normalized) values in Regime 1.
7. **[heuristic]** *(Fading.)* Codex Claim 2 (same value for i.i.d. fading with full CSI) is plausible, and its
   converse is a measurable-selection variant of the constant one. But the "routing specialization" rank argument in its
   achievability is too compressed to check. It should carry `[sketch]`, not `[proved]`.

## Details

**1. Attainability criterion.**
- **Irreducibility.** Let $I=\{(V,W,H):H_{ji}V_i\subseteq W_j\ \forall i\ne j\}\subset\prod Gr(x,M)\times\prod
  Gr(y,N)\times\mathcal H$. Over each $(V,W)$ the fibre is a linear subspace of codimension $K(K-1)x(N-y)$ in
  $\mathcal H$. Hence $I$ is a vector bundle over a product of Grassmannians, which makes it irreducible and smooth.
- **Image closed.** The projection $\pi:I\to\mathcal H$ is proper, because the Grassmannians are projective. So its
  image is closed, and it is either all of $\mathcal H$ or a proper subvariety.
- **Dominance.** In characteristic 0, $\pi$ is dominant iff $d\pi$ is surjective at a generic point of $I$ (generic
  smoothness).
- **Reduction to $L$.** The group $\prod GL_M\times\prod GL_N$ acts transitively on the base and preserves the rank of
  $d\pi$. So we may take $V_i,W_j$ to be coordinate subspaces, with $H$ generic in the fibre. Solving the linearized
  containment for $(\delta V,\delta W)$ given arbitrary $\delta H$ is then exactly surjectivity of $L$.
- **Integer certificate.** Rank mod $p$ never exceeds rank over $\mathbb Q$. So full rank mod $p$ at an integer point
  certifies full rank at a point of $I(\mathbb Q)$, hence everywhere on a dense open set.

This test is simpler than, and equivalent to, Codex's ideal-membership chart test.

**2. Computation.** The code is in `code/referee_hull_check.py` and `code/referee_hull_sweep.py`. Run them with:

```
cd attempts/mimo-interference-channel-constant-dof/code
python3 referee_hull_check.py   # K=3 (M,N<=10), K=4,5 (M,N<=9), WSJ Thm-2 points; ~5 s
python3 referee_hull_sweep.py   # K=3 (<=14), K=4 (<=12), K=5,6 (<=10), scaled WSJ points; minutes
```

`codex_d(K,M,N)` computes the formula exactly, in rationals, as follows:
- $g(x)=\min\{y:(x,y)\text{ attainable}\}$, using monotonicity in $y$;
- $f$ is the lower hull of $\{(x,g(x))\}$;
- $d$ solves $x+f(x)=N$ on the crossing edge.

Sample hulls, all matching the known values:

| $(K,M,N)$ | hull vertices | Codex $d$ | known |
|---|---|---|---|
| (3,2,3) | (0,0),(2,3) | 6/5 | WGJ 6/5 |
| (3,3,5) | (0,0),(2,3),(3,5) | 2 | WGJ 2 (> MN/(M+N)=15/8) |
| (3,5,9) | (0,0),(2,3),(5,9) | 10/3 | WGJ 10/3 |
| (3,7,10) | (0,0),(3,4),(7,10) | 21/5 | WGJ 21/5 (fractional, needs rational alignment) |
| (4,2,7) | (0,0),(2,6) | 7/4 | WSJ $d^*=N/K$ (> 14/9) |
| (4,3,8) | (0,0),(3,8) | 24/11 | WSJ Thm 2 |
| (4,8,21) | (0,0),(8,21) | 168/29 | WSJ Thm 2 |

The 3-user matches are a strong check of both directions, because the WGJ value is often *not* $MN/(M+N)$ and is often
fractional. In those cases the hull has interior vertices (subspace-alignment-chain configurations). Codex's
achievability then realizes them with rational alignment on one hull edge, where WGJ needed spatial extensions.

**3. K = 2.**
- **Case $M\le N$.** $H_{21}$ is injective, so $g(x)=x$ and $d=\min(M,N/2)$.
- **Case $M>N$.** The kernel has dimension $M-N$, so $g(x)=\max(0,x-(M-N))$. This gives $d=N$ if $M\ge 2N$, and
  $d=M/2$ otherwise.

Both cases agree with Jafar–Fakhereddin.

**4. Regime 2.** This is the algebra in the claim. The dimension count needs only that the fibre of $I$ over fixed
$(V,W)$ has codimension exactly $K(K-1)x(N-y)$. That holds because the different $H_{ji}$ are independent variables.

**5. Converse checklist.** These are the points I checked. Each passed.
- **(i) Fano bounds.**
  - **Single-user bound.** Giving away the other messages yields
    $R_i\le I(X_i;H_{ii}X_i+Z_i)\le h(S_i)-h(G_i)$. This needs $H_{ii}\Sigma_GH_{ii}^*\preceq I$.
  - **Sum bound.** $\sum R\le KnN\log P-\sum_j h(A_jS)+O(n)$. The noise is split so that
    $H_{jj}G_j+A_jG_{-j}\preceq I/2$. A white remainder then gives $h(A_jS+\text{noise})\ge h(A_jS|_{\mathrm{range}})+O(n)$.
- **(ii) The configuration lattice.**
  - **Minimizers.** $F_s=\sum\dim W-s\sum\dim V$ is modular on configurations, so minimizers are closed under $\cap$
    and $+$.
  - **Uniformity.** Generic permutation invariance of the feasible tuple list forces the largest and smallest minimizers
    to be uniform. So $\min F_s=K\min_x(f(x)-sx)$.
  - **Nesting.** I re-derived the identity $F_s(A\cap B)-F_s(A)+F_t(A+B)-F_t(B)=-(t-s)\sum(\dim V^A-\dim V^{A\cap B})$.
    It gives nesting for $s<t$.
- **(iii) Subspace inequality.**
  - **Complex case.** The edge's lower vertex is a minimizer at the edge slope $s_e$. Lifting a product subspace of the
    quotient therefore gives AJN condition (14) with $d_i=s_e$, $c_j=1$.
  - **Real case.** The real version follows. The real functional is submodular because
    $\dim B(U\cap U')+\dim B(U+U')\le\dim BU+\dim BU'$. So its largest minimizer is unique and $i$-invariant.
  - **Scaling.** Condition (15) is $s_e\cdot 2Ku_e=2Kv_e$, which holds because $W$ at each vertex is the span of the
    images. The same fact makes each quotient map $B_j$ surjective, as AJN Definition 2 requires.
- **(iv) AJN Theorem 4** (arXiv:1901.06619v2, read in full for Defs. 2–8 and Thms. 3–4). Its hypotheses are:
  independent $X_i$; densities satisfying (7); finite variance; surjective $A_j$; nonnegative weights. Gaussian
  smoothing supplies (7) and finite variance for the conditional laws.
- **(v) Layer and time decomposition.**
  - **Block triangularity.** Adapted bases make every cross map block upper-triangular. So output layer $e$ depends
    only on input layers $\ge e$.
  - **Conditioning.** Conditioning on all later input layers, and on earlier times of the current layer, of *all*
    users only lowers entropy. It makes the conditioning identical across receivers.
  - **Independence.** Users stay conditionally independent, since every conditioning variable is a function of a
    single user's inputs.
  - **Bookkeeping.** The chain rule then reassembles $L_e$.
- **(vi) Final optimization.** From $D\le\sum z_e$, $D\le N-\sum s_ez_e$ and $0\le z_e\le u_e$ (with $s_e\ge0$
  increasing), the greedy filling gives $D+f(D)\le N$.

  This converse is a single Brascamp–Lieb-type entropy inequality per hull edge. It is markedly more general than the
  genie chains of Wang–Sun–Jafar, which they could only verify for $\max(M,N)\le 20$ or special ratios.

**Achievability.** I found no error, but the following points are compressed and must be expanded before any status
change:
- **(a) Projection step.** "For a.e. $D_j$, $\dim(D_jX_j+I_j)=A+B$" is a Marstrand/Mattila-type energy argument. The
  integrated kernel bound is correct for $q<2m$, but the passage to information dimension (restriction to high-mass
  sets, uniform small-ball bounds) is only outlined.
- **(b) Hochman's theorem.** Its use needs the one-parameter family $\rho\mapsto$ law of $\sum\rho^qT_q$ to have no
  identical exact overlaps. That holds because the $Q^{p_l}$ digits are distinct. It should be stated, together with
  the exact citation (Stotz–Bölcskei, arXiv:1506.01866).
- **(c) Information dimension to prelog.** For bounded inputs in Gaussian noise this is standard (Wu–Shamai–Verdú,
  Stotz–Bölcskei), but it is asserted rather than cited.
- **(d) Measurability in the cross links.** Codex handles this via Fubini plus a countable family. That looks fine.

**A new prediction in the gap window.** At $(K,M,N)=(4,11,29)$, with $\gamma=11/29\approx0.3793$, inside the
$K=4$ window $[3/8,(3-\sqrt5)/2)$ where no exact value was known:
- the Codex formula gives $d=8$;
- the decomposition value is $319/40=7.975$;
- the counting bound is $(M+N)/5=8$.

So the formula predicts that linear IA (8 streams, attainable pair $(8,21)$) beats decomposition here. This agrees with
the González–Beltrán–Santamaría evidence that Wang–Sun–Jafar quote ("part of this regime behaves like the piece-wise
linear regime"). It does not conflict with any proved result. At $(4,13,34)$ ($\gamma\approx0.3824$, Regime 2) the
formula gives the decomposition value $442/47$. At $(5,4,15)$ and $(5,15,4)$ it gives $60/19=d^*$.

**Is the formula scale-invariant?** This is not needed for the claim. The computed values at
$(4,3,8),(4,6,16),(4,9,24)$ scale linearly, and all the comparisons above are with homogeneous formulas. A general proof
that $d(qM,qN)=q\,d(M,N)$ would prove the spatial-scale-invariance conjecture for the MIMO IC, and is not attempted
here.

## Verification

- **Sources checked against.** Wang–Sun–Jafar "Genie chains", arXiv:1404.2258v1 (Thm. 1, Thm. 2 with sets
  $P_1,P_2,P_3$, Def. 1 / Thm. 4, Sec. 7.2 "open in general"). The journal version, IEEE T-IT 62(10), 2016, was not
  read. Also Ghasemi–Motahari–Khandani arXiv:0909.4604 (abstract: $KMN/(M+N)$ achievable a.e. with constant channels;
  tight for $K\ge(M+N)/\gcd(M,N)$), and the abstract of Wang–Gou–Jafar arXiv:1109.4350 (formula, and the caveat that
  achievability is only spatially normalized).
- **AJN.** arXiv:1901.06619v2 (Sept. 2021), Thms. 3–4 and Defs. 2–8, read in full text.
- **Liu–Yang.** arXiv:1309.6727v2, read for the abstract and regime structure only.
- **No Lean.** The problem has `lean_status: pending` and no frozen statement under `lean/InfoTheory/Problems/`, so no
  formal check was possible or attempted.
- **Novelty search.** Web searches for: BL / AJN-type entropy inequalities used for DoF converses; "information
  dimension vector interference channel closed form"; "spatial scale invariance proved"; "K-user MIMO IC constant
  coefficients complete characterization". Results checked: Stotz–Bölcskei 2012/2015, Gül–Stotz–Jafar–Bölcskei–Shamai
  2020, Gül–Bölcskei–Shamai 2018, González–Beltrán–Santamaría 2014, Liu–Yang 2013/2016. None gives a closed-form general
  K-user MIMO DoF, or uses a product-form BL inequality as a DoF converse. The latest source treating the general case
  as open is WSJ (2014/2016). I believe the result is new, but the search was not exhaustive.
- **Still needed** before `verified`: a second fresh-context referee focused on (a) the achievability analysis and
  (b) the fading part; a fully written proof; and a frozen Lean statement.

## Dead ends

- **Searching for a counterexample among known exact results.** I tried to refute the formula using every exact value I
  could find (above). All matched, so this route to refutation failed.
- **Looking for weak points.** I specifically checked two places where a gap seemed most likely:
  - **Non-uniform minimizers.** These are handled by the permutation-invariance argument.
  - **Real versus complex product subspaces in AJN (14).** These are handled by the submodularity and $i$-invariance
    argument.

  Neither is a gap.

## References

- `attempts/mimo-interference-channel-constant-dof/2026-12-12-codex-new-r1-a.md` (the attempt under review).
- C. Wang, H. Sun, S. A. Jafar, "Genie chains: exploring outer bounds on the degrees of freedom of MIMO interference
  networks," arXiv:1404.2258v1; IEEE Trans. Inf. Theory 62(10), 2016.
- C. Wang, T. Gou, S. A. Jafar, "Subspace alignment chains and the degrees of freedom of the three-user MIMO interference
  channel," arXiv:1109.4350; IEEE Trans. Inf. Theory, 2014.
- A. Ghasemi, A. S. Motahari, A. K. Khandani, "Interference alignment for the K user MIMO interference channel,"
  arXiv:0909.4604; Proc. IEEE ISIT 2010, pp. 360–364.
- V. Anantharam, V. Jog, C. Nair, "Unifying the Brascamp–Lieb inequality and the entropy power inequality,"
  arXiv:1901.06619v2.
- D. Stotz, H. Bölcskei, "Characterizing degrees of freedom through additive combinatorics," arXiv:1506.01866.
- T. Liu, C. Yang, "Genie tree and degrees of freedom of the symmetric MIMO interfering broadcast channel,"
  arXiv:1309.6727v2.
- O. González, C. Beltrán, I. Santamaría, "A feasibility test for linear interference alignment in MIMO channels with
  constant coefficients," IEEE Trans. Inf. Theory 60(3), 2014 (cited via WSJ; not read).
- S. A. Jafar, M. Fakhereddin, "Degrees of freedom for the MIMO interference channel," IEEE Trans. Inf. Theory, 2007
  (2-user formula, used from memory and checked analytically above).

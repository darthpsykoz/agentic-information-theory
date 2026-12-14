---
problem: talagrand-convolution-conjecture
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent adversarial referee report on
[2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) (the "target").
I re-derived every step of both of its claims and tested them numerically. I found
**no mathematical error**. The catalog's Boolean conjecture is settled in the
literature by two unrefereed 2026 arXiv preprints. The target's own Claim 1 gives a
third self-contained route to it (R3 below). The target's new content is the
statement that, for each fixed irreducible finite chain, $C(t)\asymp t^{-1/2}$. That
statement is correct. Its explicit leading-coefficient bounds are valid but loose:
by a factor of about 2 on the cube, and by an unbounded factor across chains.

| Target item | Verdict | Reason |
|---|---|---|
| Summary: the catalog's Boolean bound follows from Lu–Guo–Fang Thm 1.1 or Shaposhnikov Thm 3.3 | **CONFIRMED** | Both theorem statements were read at the cited arXiv versions, and the reduction to the catalog normalization is elementary. Both sources are unrefereed preprints, and Lu–Guo–Fang's constant includes an unspecified universal factor. |
| Claim 1 (edge-routed comparison for a positive finite channel) | **CONFIRMED** | Re-derived line by line (Details R2). No violation found in exhaustive LPs, the independent martingale re-implementation, or large-$n$ symmetric tests. |
| Claim 2, upper bound $\limsup\sqrt t\,C(t)\le D_*/(2\sqrt2)$ | **CONFIRMED** | The limit $\sqrt t\,D_{K_t}\to D_*$ was re-derived and checked numerically on 5 chains, including nonreversible and sparse ones. |
| Claim 2, lower bound (point mass at $z^n$, $n=\lfloor 1/(2t\lambda_z)\rfloor$) | **CONFIRMED** | Re-derived; the choice $c=1/2$ is the optimum of $\sqrt c\,e^{-c}$. Numerics converge to the predicted limit to 4–5 digits. |
| The $\log(e+s)$ variant | **CONFIRMED** | Upper bound as argued; the lower bound holds because $\log(e+s)\ge\log s$. |
| "explicit bounds on the leading coefficient" | **CONFIRMED, but loose (GAP on sharpness, which is not claimed)** | Cube: upper 1, against a true value of about 0.505. Two-state chain with rates $(a,1)$: the upper/lower ratio is about $\sqrt e/(2a\sqrt{\log(1/a)})\to\infty$. |
| Prior-art paragraph on Marsh | **CONFIRMED-WITH-REPAIRS** | Marsh's Lemma 4 bound hides an unspecified $\pi$-dependent constant ($\lesssim_\pi$). Marsh's Remark 3 already covers any strictly positive kernel, so nonreversibility as such is not new; only the time exponent is. For the cube the order $t^{-1/2}$ was already known (Shaposhnikov plus the point-mass example). |
| Target's verification script | **CONFIRMED (output), narrow scope** | It reproduces "324 conditional variance checks, 86 stopped tail checks". It tests a discrete two-step kernel on a 3-cycle and replaces $D_K$ by $2\max b$. It does not test the Pinsker/entropy-budget step, the final bound, or anything in Claim 2. |

## Approach

1. I read `AGENTS.md`, the problem file, both earlier attempts, and the
   primary sources at the versions listed under References. Song's preprint was
   inaccessible (HTTP 403).
2. I re-derived Claim 1 from scratch: the stopped prefix martingale, the flow
   routing, the edge comparison, the conditional variance, Pinsker and the
   overshoot. I then re-derived Claim 2 (short-time kernel asymptotics,
   convergence of the diameters, and the point-mass lower bound).
3. I wrote an independent script,
   `attempts/talagrand-convolution-conjecture/code/referee_numerics.py`. It does
   not reuse the target's code. Sections A–F are described under Verification.
4. Literature and novelty search (see "Novelty check").

There is no frozen Lean statement. `lean/InfoTheory/Problems/` contains no
Talagrand module, and the problem file has `lean_status: pending`, so no formal
scope check was possible.

## Claims

R1. **[proved]** (scope) The catalog conjecture as stated in
   `problems/talagrand-convolution-conjecture.md` follows from Lu–Guo–Fang,
   arXiv:2608.15515v1, Theorem 1.1. It also follows from Shaposhnikov,
   arXiv:2609.11290v2, Theorem 3.3. Both are unrefereed arXiv preprints, with no
   journal reference as of 2026-12-13. Lu–Guo–Fang have an external Lean 4
   formalization whose README claims zero `sorry` and standard axioms only. I did
   not build it.
R2. **[proved]** Target Claim 1 is correct as stated, for every strongly connected
   digraph $G$ fixed in advance, every positive channel $K$, and every positive
   $\pi$. Stationarity of $\pi$ is not needed for Claim 1.
R3. **[proved]** (corollary of R2) Specialize Claim 1 to the binary symmetric
   channel with $\pi$ uniform. For every $n$, every $f\ge0$ with $\int f\,d\mu_n=1$
   and every $s\ge1$, the catalog's bound holds with
   $C(\rho)=\sqrt{(1+\log 2)\,(1+\rho)/(1-\rho)}$. This gives a self-contained
   proof of the catalog statement, independent of Lu–Guo–Fang.
R4. **[proved]** Target Claim 2 is correct, including both logarithm conventions.
R5. **[proved]** The coefficient bounds in Claim 2 are not sharp in general.
   - On the cube (rate-$1/2$ coordinates, so $\rho=e^{-t}$), the upper coefficient is
     $D_*/(2\sqrt2)=1$ and the lower coefficient is $\sqrt{\log2/e}=0.50497$.
   - For a two-state chain with rates $0\to1$ equal to $a$ and $1\to0$ equal to
     $1$, the upper/lower ratio is $\sim\sqrt e/(2a\sqrt{\log(1/a)})$ as
     $a\downarrow0$. It is 2716 at $a=10^{-4}$.
R6. **[heuristic]** (floating-point numerics, not certified) No counterexample to
   Claim 1, to the intermediate inequalities of its proof, or to Claim 2's limits
   appeared in about 200k exhaustive LPs, 75 full martingale instances, 1344
   large-$n$ symmetric inputs and 300 random sparse chains.
R7. **[heuristic]** (literature) I found no prior source stating the $t^{-1/2}$
   order of the dimension-free constant for general finite-state chains. The
   sources checked are listed under "Novelty check".

## Details

### R1. Scope

- **Lu–Guo–Fang, arXiv:2608.15515v1 (16 Aug 2026, single version).**
  - Theorem 1.1: for every $0<a<1$, $u>1$, $n\ge1$,
    $\psi_{\mu_a}(u)\lesssim\kappa_a^2(\log\kappa_a/(\kappa_a-1))^{1/2}/\sqrt{\log u}$.
  - Here $\psi_\mu(u)=\sup\{u\lambda(T_\mu f\ge u): f\ge0,\|f\|_1=1\}$ uses closed
    tails, and $\kappa_a=(1+a)/(1-a)$.
  - $T_{\mu_a}f(x)=\int f(x\odot y)\,d\mu_a(y)$ with $\mu_a$ the $a$-biased product
    measure, which is exactly the catalog's $T_\rho$ with $\rho=a$.
  - "$\lesssim$" hides a universal constant. Their quoted conjecture uses $u\ge2$;
    the theorem covers $u>1$.
- **Shaposhnikov, arXiv:2609.11290v2 (1 Oct 2026; v1 10 Sep 2026).**
  - Theorem 3.3: $\mu(T_\rho f>\eta)\le\sqrt{(1+\rho)/(1-\rho)}/(\eta\sqrt{\log\eta})$
    for $\eta>1$, with strict tails.
  - Closed tails follow from $\mu(T_\rho f\ge s)\le\mu(T_\rho f>v)$ for $v<s$ and
    continuity of the bound in $v$.
- **Reduction to the catalog form.** For $1\le s\le e$, Markov gives
  $s\mu\le1$, and $\sqrt{\log(e+s)}\le\sqrt{\log 2e}$. For $s\ge e$, use
  $\log(e+s)\le2\log s$. Both theorems therefore give a finite $C(\rho)$.
- The target and the problem file state this correctly. Song's preprint (listed
  in the catalog under an SSRN URL, and also found as IACR ePrint 2026/2032) could
  not be opened from here (HTTP 403). Its constants are taken only from the
  abstract-level descriptions.

### R2. Claim 1, line by line

Notation is as in the target. $\mathbb Q$ is the joint law of $(Z,X)$. Given $Z$,
the coordinates $X_i$ are independent with $X_i\sim K(Z_i,\cdot)$. $a_i$ is the
$\mathbb Q$-law of $X_i$ given $X_{<i}$ (not given $Z$).

- *Predictability.* $\{i\le\tau\}=\{F_j<s\ \forall j<i\}$ is
  $\sigma(X_{<i})$-measurable. Hence $u_i$, $d$, $m$ and the routed amounts
  $c_{xy}$ depend on $X_{<i}$ only.
- *$M\ge L$ on $A$.* On $A=\{F_n\ge s\}$ the stopping time satisfies $\tau\le n$
  and $F_\tau\ge s$. Then
  $\log F_\tau=\sum_{i\le\tau}\log(a_i(X_i)/\pi_{X_i})\le\sum_{i\le\tau}(a_i/\pi-1)=M$.
  Correct.
- *Divergence.* Sending $d_+(x)d_-(y)/m$ from $x$ to $y$ gives total outflow
  $d_+(x)\sum_y d_-(y)/m=d_+(x)$ at sources, total inflow $d_-(y)$ at sinks,
  and zero net flow at intermediate vertices. So out minus in equals $d=\pi u_i$.
  The total amount is $m$ and each path costs at most $D_K$, so
  $\sum b c\le D_Km$. Correct; also asserted in my code (Section C).
- *$\mu$-side identity.* Condition on $X_{-i}$ and average $X_i\sim\pi$:
  $\sum_x\pi_x H_xu_i(x)=\sum_x H_x(\text{out}_x-\text{in}_x)=\sum_{x\to y}c_{xy}(H_x-H_y)$.
  Correct.
- *$\mathbb Q$-side identity.* Given $(Z,X_{-i})$, $X_i\sim k=K(Z_i,\cdot)$
  independently of $X_{-i}$. The edge term averages to
  $(c_{xy}/\pi_x)(k(x)H_x-k(x)H_y)$. Then
  $\mathbb Q(z,x_{-i})K(z_i,x)=\mathbb Q(z,x_{-i},X_i=x)$, and summing over $z$
  gives $\mu_{-i}(x_{-i})F(x^{i\to x})\pi_x$. This yields
  $E_{\mu_{-i}}[c_{xy}F_x(H_x-H_y)]$. Correct.
- *Sign.* $(F_x-s)(H_x-H_y)\ge0$: if $H_x=1,H_y=0$ then $F_x\ge s$; if
  $H_x=0,H_y=1$ then $F_x<s$. Correct for closed tails.
- *Variance.*
  - Conditionally on $(Z,X_{<i})$, the edge term has mean
    $k(x)-k(x)=0$ and $L^2$ norm
    $(c/\pi_x)\sqrt{k(x)+k(x)^2/k(y)}\le b_{xy}c_{xy}$.
  - The triangle inequality gives $\|S_i\|\le D_Km_i$. Pinsker gives $m_i^2\le D(a_i\Vert\pi)/2$.
  - The $S_i$ are martingale differences for $\sigma(Z,X_{\le i})$, so cross
    terms vanish.
  - $E_{\mathbb Q}\sum_{i\le\tau}D(a_i\Vert\pi)=E_{\mathbb Q}\log F_\tau$ by
    optional stopping at the bounded time $\tau\le n$.
  - Overshoot: $F_{\tau-1}<s$ and $a/\pi\le1/\min\pi$. Correct.
- *Conclusion.*
  $sL\mu(A)\le E_{\mathbb Q}[1_AS]\le E S_+=\tfrac12E|S|\le\tfrac12\sqrt{ES^2}$.
  Correct.

**Edge cases.**
- $s\le$ every value of $F$ is harmless.
- $m=0$ steps contribute nothing.
- $K$ must be strictly positive, so that $k(y)>0$; $K_t=P_t^*$ is positive for $t>0$
  by irreducibility.
- $|E|\ge2$ is needed only so that $\ell_0>0$ is meaningful.

### R3. Explicit Boolean constant from Claim 1

For the BSC with crossover $q=(1-\rho)/2$, $p=1-q$ and $\pi$ uniform, the single
edge lengths are $b=2\sqrt{p/q}$ (row $z=x$; row $z=y$ gives $2\sqrt{q/p}$). Hence
$D_K=2\sqrt{p/q}$, $\ell_0=\log2$, and Claim 1 gives
$s\mu(T_\rho f\ge s)\le\sqrt{p/(2q)}\sqrt{L+\log2}/L$.

- For $s\ge e$ ($L\ge1$), use $\sqrt{L+\log 2}\le\sqrt{(1+\log2)L}$ and
  $\log(e+s)\le2L$. This gives
  $s\sqrt{\log(e+s)}\,\mu\le\sqrt{(1+\log 2)p/q}$.
- For $1\le s<e$, Markov gives at most $\sqrt{\log 2e}=\sqrt{1+\log2}$.
- Since $p/q=(1+\rho)/(1-\rho)\ge1$, both cases give
  $C(\rho)=\sqrt{(1+\log2)(1+\rho)/(1-\rho)}$.

This is a modest variant of Shaposhnikov's argument. For large $L$ its constant
is $\sqrt{p/(2q)}$, against his $\sqrt{p/q}$. The 2026-12-12 attempt's Claim 2
($\sqrt{R/(2\pi L)}$) is sharper still.

### R4. Claim 2

- **Kernel asymptotics.** $K_t=P_t^*$ has generator $Q^*$. With
  $U=I+Q^*/R\ge0$, $K_t=e^{-Rt}\sum_j (Rt)^jU^j/j!$ and $U^j(z,x)>0$ iff $j\ge d(z,x)$.
  So $K_t(z,x)=\Theta(t^{d(z,x)})$. For a $Q^*$-edge $x\to y$, $d(z,y)\le d(z,x)+1$,
  so $tK_t(z,x)/K_t(z,y)=O(1)$.
  - Rows $z\ne x$ then contribute $o(1)$ to $tb_{xy}^2$.
  - Row $z=x$ gives $tb_{xy}^2\to1/(\pi_x^2Q^*_{xy})$.
  - The minimum over finitely many simple paths and the maximum over pairs are
    continuous, so $\sqrt t D_{K_t}\to D_*$.
- **Identity $F=P_t^{\otimes n}f$.** With $Z\sim f\pi^{\otimes n}$,
  $\sum_zf(z)\pi(z)K_t(z,x)=\pi(x)(P_tf)(x)$. Correct; also cross-checked to 1e-10
  in Section C of my code.
- **Upper limit.** The bound $C(t)\le\max\{\sqrt B,\ D_{K_t}\sqrt{1+\ell_0/B}/(2\sqrt2)\}$
  uses that $\sqrt{L+\ell_0}/L$ decreases in $L$. Correct.
- **Lower bound.** $f=\mathbf 1_{z^n}/\pi_z^n$, so $s=(P_t(z,z)/\pi_z)^n$ and
  $s\mu(F\ge s)\ge P_t(z,z)^n$.
  - With $n=c/(t\lambda_z)$, $\sqrt{t\log s}\,P_t(z,z)^n\to\sqrt{c\log(1/\pi_z)/\lambda_z}\,e^{-c}$,
    which is maximized at $c=1/2$. Correct.
  - $s>1$ for small $t$ because $\pi_z<1$.
  - $\lambda_z=-Q_{zz}>0$ by irreducibility with $|E|\ge2$, and $Q^*_{zz}=Q_{zz}$.
- **Consistency of the two bounds.** Lower $\le$ upper always holds:
  - $D_*\ge 1/(\pi_z\sqrt{\lambda_z})$, because some edge must leave $z$ and $Q^*_{zy}\le\lambda_z$.
  - Then lower $\le$ upper reduces to $\pi_z^2\log(1/\pi_z)\le e/4$, and the left
    side is at most $1/(2e)$.
  - Also checked numerically on 300 random chains (Section E).
- **What "optimal constant" quantifies over.** The supremum over $n\ge1$, $s>1$
  and $f\ge0$ of $\pi^{\otimes n}$-mean one, for a fixed chain. The $t^{-1/2}$
  order is for a fixed chain as $t\downarrow0$. It is **not** uniform in the
  chain: both coefficients degenerate as rates go to 0 (R5). The lower bound
  needs $n\sim1/t$, which is allowed because the constant is a supremum over $n$.
  Nothing is claimed for $t\to\infty$. There, $D_{K_t}$ stays bounded, so
  $C(t)=O(1)$, but no decay rate is stated.

### R5. Looseness of the coefficient bounds

- **Cube** (the catalog setting, with $\sqrt t$ normalization and $\rho=e^{-t}$):

  | Source | Coefficient |
  |---|---|
  | Point-mass lower bound | $\sqrt{\log2/e}=0.50497$ |
  | Song (abstract-level description) | $\sqrt2\times[0.3570,0.3577]=[0.5049,0.5059]$ |
  | 2026-12-12 attempt, Claim 3 | $\sqrt{\log2/2}=0.589$ |
  | Target | 1 |
  | Shaposhnikov | $\sqrt2$ |

  So on the cube the target's upper bound is roughly twice the truth. It is also
  weaker than the bound already recorded in this folder. The target does not say
  this.
- **Two-state chain with rates $(a,1)$, $a\downarrow0$.**
  $\pi_1\approx a$ and $D_*\approx1/a$, so the upper coefficient is $\approx1/(2\sqrt2a)$.
  The lower coefficient is $\approx\sqrt{\log(1/a)/(2e)}$. Section E reproduces
  this: ratio 5.9, 38.8, 313.9, 2716 at $a=10^{-1},\dots,10^{-4}$.
- **Random sparse chains** (Section E): the ratio has median 14.4 and maximum 2032.
- Which side is closer to the truth is undetermined.

## Verification

All commands were run on 2026-12-13 with Python 3.14, numpy 2.4.4 and scipy 1.17.1.

1. **Target script.** Extracted verbatim from the target's code block and run:
   `python3 target_check.py`. Output:
   `324 conditional variance checks, 86 stopped tail checks` (0.15 s).
2. **Referee script.**
   `cd attempts/talagrand-convolution-conjecture/code && python3 referee_numerics.py`.
   Exit 0, `FAILURES: 0`, 151 s.
   - **A.** $\sqrt t D_{K_t}$ at $t=10^{-1},\dots,10^{-5}$ converges to $D_*$ for
     5 chains: two-state $(1,3)$, cube coordinate, nonreversible 3-cycle,
     nonreversible 4-state cycle plus chord, reversible birth–death path. Example:
     the 4-state chain gives 11.72, 11.98, 12.003, 12.0056, 12.00579, against
     $D_*=12.00582$.
   - **B.** Exact supremum over $f$ at fixed $n$. For every set $A$, an LP gives
     $s^*(A)=\max\{s:\exists f\ge0,\ \int f=1,\ P^{\otimes n}f\ge s\text{ on }A\}$.
     Then $\sup_{f,s}s\sqrt{\log s}\,\mu(F\ge s)=\max_A s^*\sqrt{\log s^*}\mu(A)$.
     - Coverage: about 200k LPs over (cube, $n=3,4$), (two-state $(1,3)$, $n=3$),
       (3-cycle, $n=2$) and (birth–death, $n=2$), at $t\in\{0.05,0.3,1\}$.
     - The largest ratio to the Claim 1 bound was 0.9986.
     - **Caveat:** at these $n$, Claim 1's explicit bound is always $\ge1$. So
       Section B tests only the Markov branch. It still gives exact lower values
       $\sqrt tC_n(t)\in[0.08,0.49]$, all below the corresponding upper
       coefficients.
   - **C.** Independent re-implementation of every object in Claim 1's proof
     (prefix densities, stopping, routed flows along Floyd–Warshall shortest
     paths, $M$, $S$). Setting: 4-state sparse nonreversible chain, $n=3$, full
     joint enumeration over $64\times64$ pairs $(z,x)$, $t\in\{0.1,0.5\}$.
     - Inputs: point masses, Dirichlet(0.1) random $f$ and the diagonal indicator,
       at the 6 largest levels each (75 instances).
     - Each instance asserts: the divergence identity; path cost $\le D_Km$;
       $M\ge L$ on $A$; $E_{\mathbb Q}S=0$; $sE_\mu[1_AM]\le E_{\mathbb Q}[1_AS]$;
       $E S^2\le (D_K^2/2)E\log F_\tau$; $\log F_\tau\le L+\ell_0$; the final
       chain; and Claim 1.
     - All passed; the largest ratio to Claim 1 was 0.712.
   - **D.** Point-mass value $\sqrt t\,s\sqrt{\log s}\,\mu$ at $t=10^{-2},10^{-3},10^{-4}$
     for each chain. Example (cube): 0.50378, 0.50485, 0.50496, against the
     predicted 0.50497. These instances also satisfy Claim 1.
   - **E.** 300 random sparse irreducible chains with $|E|\in[2,6]$, a random
     Hamiltonian cycle plus chords, and Exp(1) rates. Lower $\le$ upper in every
     case. The ratio ranged over $[1.98, 2032]$.
   - **F.** Non-Markov branch. Two-state chains (cube coordinate and $(1,3)$),
     $n\in\{50,200,400\}$, $t\in\{0.05,0.3,1,3\}$. Inputs $f=g(\#\text{ones})$:
     level indicators, upper-set indicators, and exponential tilts (1344 inputs).
     - $F$ is computed exactly by a binomial convolution, and all closed
       thresholds are scanned.
     - 72,907 thresholds had a Claim 1 bound below 1. The largest ratio among
       them was 0.452. There were no violations.

**What this does and does not establish.** These are floating-point checks with
$10^{-9}$ tolerance, not certified arithmetic. They can refute but not prove. The
proofs in R2–R4 are the basis of the verdicts. No Lean work was done, and there is
no frozen statement to check against.

## Dead ends

- **Section B as a test of Claim 1's main branch.** Exhaustive LPs are feasible
  only for $|E|^n\le16$. In that range the threshold $L\le n\log(1/\min\pi)$ is
  too small for the bound to drop below 1. Section F was added to reach the
  non-trivial regime, at the price of restricting to symmetric inputs.
- **Reading Song's paper.** IACR ePrint 2026/2032 returns HTTP 403 to automated
  fetches, and no arXiv copy was found. Its numbers enter only R5's comparison
  table and the problem file, not any verdict.

## Novelty check and paper-worthiness

**Where I looked.**
- arXiv abstracts or HTML of:
  - Lu–Guo–Fang 2608.15515v1
  - Shaposhnikov 2609.11290v2
  - Marsh 2611.14869v1 (Theorem 1, Lemmas 2 and 4, Remark 3; first ~100k
    characters of the HTML)
  - Chen 2511.19374
  - Xiang–Zhang 2606.04573v1
  - Gozlan–Li–Madiman–Roberto–Samson 1907.10896 (Potential Anal. 2023) and 1706.08688
- Web searches combining "Talagrand convolution conjecture" with: "Markov
  semigroup finite state", "short time / small time constant", "1/sqrt(t)",
  "finite alphabet product channel martingale edge comparison".

**What I found.**
- Marsh proves the fixed-$t$ statement for every strictly positive kernel with
  stationary $\pi$ (Remark 3). His constant is not explicit. It comes through
  the minorization $\varepsilon_t=\min P_t(x,y)/\pi_y\asymp t^{d}$ and a refresh
  lemma with factor $\kappa^2\sqrt{\log\kappa/(\kappa-1)}$, $\kappa\asymp1/\varepsilon_t$,
  times an unspecified $\pi$-constant. That gives an upper bound of order
  $t^{-3d/2}\sqrt{\log(1/t)}$.
- Marsh has no small-$t$ discussion, no lower bound and no routing argument.
- Gozlan et al. treat diffusions, $M/M/\infty$ and Laguerre semigroups in
  dimension one, not finite chains.
- I found no statement of the $t^{-1/2}$ order for general finite chains. The
  routing device is the classical canonical-paths/multicommodity-flow idea
  (Diaconis–Saloff-Coste, Sinclair) grafted onto Shaposhnikov's Lemma 3.1. For
  the cube the order $t^{-1/2}$ is already known.

**Scores** (IEEE T-IT axes, `paper/MANUSCRIPT_STANDARDS.md` §2), for a
hypothetical manuscript built on the target:

| Axis | Score | Reason |
|---|---|---|
| Correctness | 5/5 | Mathematical content; no error found. The Lean gate is unmet. |
| Novelty | 3/5 | A new statement for general chains, by a natural extension of a known proof. |
| Significance | 2/5 | A refinement of the time constant in an already-solved problem, with coefficient bounds loose by unbounded factors. |
| Exposition | 3/5 | Terse but complete. The Marsh comparison and the cube comparison need fixing. |

**Recommendation: no standalone paper** (Significance $\le2$ means archive). It
could become a Note if combined with a sharper result, for example matching
leading coefficients for general chains, or the correct dependence on small rates.

**Strongest case for rejection.**
1. The proof is Shaposhnikov's edge comparison (his Lemmas 3.1–3.2) plus a
   standard flow-routing step. A referee would call it routine.
2. The qualitative conclusion $C(t)\asymp t^{-1/2}$ is what one expects from the
   cube case, where it is already known.
3. The explicit coefficients do not match, even on the cube. There the upper
   bound 1 is about twice the known value of about 0.505, and worse than the 0.589
   already recorded in this folder.
4. Across chains the upper/lower gap is unbounded (about $1/(a\sqrt{\log(1/a)})$),
   so the "explicit leading-coefficient bounds" say little about the true
   constant.
5. Every foundational source is a months-old unrefereed preprint.
6. There is no Lean formalization.

## What remains open

- Whether $\lim_{t\downarrow0}\sqrt t\,C(t)$ exists for a general finite chain, and
  its value. On the cube, Song's reported bracket $[0.3570,0.3577]$ (in
  $\sqrt{(1-\rho)/(1+\rho)}$ normalization) sits just above the point-mass value
  $\sqrt{\log2/(2e)}=0.35707$. Whether the point-mass bound is the truth there,
  or for general chains, is undetermined.
- The correct order of the leading coefficient as a rate goes to 0: between
  $\sqrt{\log(1/a)}$ and $1/a$ for the two-state chain.
- The exact optimal Boolean constant for all thresholds (the catalog's open
  quantitative question).
- A frozen Lean statement for this catalog entry; `lean_status` is still `pending`.

## References

- Prior attempts: [2026-12-12-codex-new-r1-h.md](2026-12-12-codex-new-r1-h.md)
  (Claims 1–4; used for the cube comparison) and
  [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) (the target).
- J. Lu, S. Guo, E. X. Fang, "Weak-Type Bounds for Convolution on the Boolean
  Hypercube," arXiv:2608.15515, **v1** (16 Aug 2026), HTML; Theorem 1.1 and
  definitions read. External Lean repository `junwei-lu/TalagrandConvolutionConjecture`:
  README read via the GitHub API (created 2026-08-17). Not built.
- A. Shaposhnikov, "Some remarks on Talagrand's convolution conjecture,"
  arXiv:2609.11290, **v2** (1 Oct 2026), HTML; Theorems 2.5 and 3.3 and Lemmas 3.1–3.2 read.
- A. Marsh, "Talagrand's Convolution Bound for Tensor Powers of Finite-State
  Markov Semigroups," arXiv:2611.14869, **v1** (11 Nov 2026), HTML (first ~100k
  characters); Theorem 1, Lemmas 2 and 4, Remark 3 read.
- Y. Chen, "Talagrand's convolution conjecture up to loglog via perturbed reverse
  heat," arXiv:2511.19374; abstract only.
- Y. Xiang, Z. Zhang, "Layerwise Terminal Discrepancy in Chen's Reverse-Heat
  Coupling on the Boolean Cube," arXiv:2606.04573v1; search-result description only.
- Z. Song, "Tight Constants in Talagrand's Boolean Convolution Inequality," IACR
  ePrint 2026/2032 (catalog cites SSRN 7462079). **Not read** (HTTP 403); numbers
  taken from abstract-level descriptions only.
- N. Gozlan, X.-M. Li, M. Madiman, C. Roberto, P.-M. Samson, "Log-Hessian and
  deviation bounds for Markov semi-groups, and regularization effect in $L^1$,"
  Potential Anal. 58 (2023) 123–158 (arXiv:1907.10896); abstract only.
- J. Lehec, "Regularization in $L^1$ for the Ornstein–Uhlenbeck semigroup," Ann.
  Fac. Sci. Toulouse Math. (2016); not re-read (cited from the problem file).
- R. Eldan, J. R. Lee, Duke Math. J. (2018); not re-read.
- Code: `attempts/talagrand-convolution-conjecture/code/referee_numerics.py`.

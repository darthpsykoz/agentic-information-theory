---
problem: rll-constrained-noisy-capacity
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee audit of the four unrefereed attempts in this
directory. They are [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md) (R1),
[2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) (S1),
[2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) (S2) and
[2026-12-13-codex-scheduled-bec.md](2026-12-13-codex-scheduled-bec.md) (S3), together with
their scripts in `code/`. I checked them line by line and recomputed the key quantities with my
own code (`code/referee_*.py`). I did not re-run the authors' scripts as evidence.

**Scope check.** All four attempts concern exactly the catalog's problem: the $(1,\infty)$-RLL
constraint (no `11`), no feedback, a memoryless BSC($p$) or BEC($\varepsilon$), and the block capacity
of `problems/rll-constrained-noisy-capacity.md`. None of them treats a general $(d,k)$ pair.
"Order $m$" always means a stationary input that is Markov of order $\le m$ on the golden-mean
shift. Two regimes occur:

- **High noise.** $t=1-\varepsilon\to0$ (BEC) or $t=(1-2p)^2\to0$ (BSC), with $s=t^{-1/3}$
  (R1, S2, S3).
- **Low erasure.** $\varepsilon\to0$ at a fixed order $m$ (S1).

All rates are in nats.

**Bottom line.**

- The high-noise package is correct as far as I can check. It consists of R1 Claim 1, S2
  Claims 1–2 and S3 Claims 1–2.
- I found no prior source for the $t^{5/3}$ second-order law. It is the strongest material
  here.
- S1 Claim 1 (the $K_m\varepsilon^{2m}$ order gap) agrees with exact numerics, including the
  constant $K_1$ and the order $\varepsilon^4$ for $m=2$. Its general-$m$ proof is long and was
  only spot-checked.
- S1 Claim 2 (finitely many exceptional erasure values) rests on an infinite-dimensional
  first-order optimality condition that is argued only at sketch level. It should not go into
  a paper as a theorem.

The sharpenings below hold at the $[\text{proved}]$ level conditional on R1 Claim 1, or as
certified numerics:

- S3's memory budget $34s$ can be lowered to $\approx 20.8\,s$.
- S3's printed constants can be tightened.
- The feedback gain on the BEC near $\varepsilon=1$ is of exact order $t^{5/3}$, with an
  explicit constant.

## Per-claim verdicts

| # | Claim | Verdict |
|---|---|---|
| R1.1 | $C_0-C=t^{5/3}(\tfrac32a_*^2+O(t^{1/6}))$, $a_*=(J/2)^{1/3}$, $J=\int_0^1F$; BEC $J=\ln2-\tfrac12$, BSC $J=\tfrac16$ | **PASS** (converse and achievability re-derived; see notes) |
| R1.2 | near-optimal inputs: $sP(00)\to a_*$, triangular correlation profile; Markov order needs $\liminf m/L_*\ge1$; HMM needs $\Omega(t^{-1/18})$ states | **PASS** for the profile and Markov parts. The HMM state-count part is checked only at sketch depth: the rank/Frobenius argument is plausible and its constants were not re-derived. |
| R1.3 | Markov-$m$ output test laws in the max-divergence dual bound lose $O(mt^2)$ only | **PASS** (short argument; it is a remark-level statement) |
| S1.1 | $C-C_m=K_m\varepsilon^{2m}+O_m(\varepsilon^{2m+1})$, $K_m>0$, $K_1=(\ln2)^2\rho^2(1-\rho)^2/(2(1+\rho))$ | **PASS for $K_1$ and the orders $\varepsilon^2$, $\varepsilon^4$ at $m=1,2$ (numerically)**. The general-$m$ proof is **unverified** (dense cluster-expansion bookkeeping). The authors' interval script only certifies the Fibonacci sign series. |
| S1.2 | $\{C_m=C\}$ finite for each $m$, empty for $m=1$ | **Not accepted as proved; downgrade to [sketch]** (see below) |
| S2.1 | for every $1\le m=o(s)$: $C_0-C_m=t^{5/3}(\tfrac32a_s^2+o(1))$, $a_s=(J_s/2)^{1/3}$, $J_s=\int_0^1F(u)/u\,du$; attained by first-order chains | **PASS** (independently confirmed numerically for $m=1$ on both channels) |
| S2.2 | Poisson limit of `00` counts and profile $e^{-2a_sx}$ for near-optimal short-memory inputs | **PASS** |
| S3.1 | explicit renewal-cell source of order $\le(N+1)L+12$ with loss constant $A_N^2/(2\lambda^2)+\lambda J_N$ | **PASS** |
| S3.2 | $m=\lceil34s\rceil$ gives constant $<0.390$ (BEC), $<0.363$ (BSC); $C-C_{\lceil bs\rceil}=O(t^{5/3}/b)$; $C-C_m=o(t^{5/3})$ if $m/s\to\infty$ | **PASS**. The comparison with $C$ is conditional on R1.1. The numbers are sharpened below. |

### Notes on R1.1 (unrestricted high-noise constant)

**Converse.** For a stationary legal input let $d=P(00)=E(-1)^{X_0}$. This identity holds because
$P(0)-P(1)=P(00)$ when `11` is forbidden. The sign correlation satisfies
$r_k=(-1)^kE[Z_0Z_k]=E(-1)^{N_k}\ge1-2E N_k=1-2kd$.

- On the BEC, the nearest-revelation chain-rule bound
  $\Delta\ge tD(d)+t^2\sum_k(1-t)^{k-1}I(X_0;X_{-k})$ is correct.
- The bound $I_k\ge D(r_k)-D(d)$ follows from $H(X_0\mid X_{-k})\le H(X_0\oplus X_{-k})$.
- On the BSC, the linear-projection bound uses $\Sigma=(1-t)I+t\,\mathrm{Cov}(Z)\preceq(1+Kt)I$.
  I re-derived it.
- $F$ is even and increasing in $|u|$, and $r_k\ge(1-2kd)_+\ge0$. Hence
  $\sum_kF(r_k)\ge\sum_kF((1-2kd)_+)\approx J/(2d)$. This gives
  $\Delta/t^{5/3}\ge a^2/2+J/(2a)\ge\tfrac32a_*^2$.
- All error terms are $O(t^{5/3}\cdot t^{1/3})$ or smaller.
- The reduction from the block capacity to stationary rates (blocks, zero separator, random
  origin) is standard and correct.

**Achievability.** The construction uses i.i.d. alternating cells of length $L\approx s/(2a_*)$
with a random shift and repairs of `11` across cuts. Independent blocks of length
$n=L^{5/2}$ keep $nt\to0$.

- The bias is $d_L=1/(2L)$: each cut creates one `00` with probability $1/2$.
- The pair correlation is $(1-k/L)_+$.
- For the BSC, the $(2,4)$ Bonami inequality $\|f\|_4^2\le\sum3^{|A|}\hat f(A)^2$ is the
  standard hypercontractive bound.
- The global inequality $|(1+x)\ln(1+x)-x-x^2/2|\le C|x|^3$ on $x\ge-1$ holds.

I found no gap. The $O(t^{1/6})$ remainder is driven by the achievability side.

### Notes on S2 (short memory)

- The cycle decomposition at the alternating context $A$ is sound. Its key inequality is
  $qu\le q\le d/P(A)\to2d$, hence $b\le2a$.
- $\int_0^\infty F(e^{-bx})dx=J_s/b$ then gives $a^2/2+J_s/(2a)$.
- The first-order filtering identity
  $E[(M^+-M)^2\mid\cdot]=t(1-M^2)^2/(1-tM^2)$ is correct. I re-derived it by averaging over
  $P(Y=\pm1)=(1\pm\sqrt tM)/2$. So is the recursion $M_{i+1}=q-(1-q)M_i^+$.
- The relative excess of the short-memory constant over the unrestricted one is
  $28.67\%$ (BEC) and $31.04\%$ (BSC). These match the stated "about 28.7%/31.0%".

### Notes on S3 (memory $\Theta(s)$)

- **Construction.** I checked by hand that `0000` occurs only at the marker. Inside the data,
  zero runs are at most 2, guard joins give at most 2, and the marker is flanked by `1`.
  Hence the renewal is recognisable within $(N+1)L+12$ symbols.
- **Formulas.** I re-derived the `00` count $(N+7)/2$ per block (marker 3, guards 1, internal
  cuts $(N-1)/2$). The closed forms $f_N(x)=1-x+x/(2N+1)$ on $[0,1]$ and $(2-x)^2/(2N+1)$ on
  $[1,2]$ also check.
- **Entropy-rate bounds.** The direction of every inequality in §3 is right. Conditioning on
  the hidden descriptor upper-bounds the loss, and $P(y)\ge(1-\sqrt t)^{2K}$ with $K\sqrt t\to0$.
- **Mixing lemma.** I checked it only at the level of its structure: a coupling through
  uniform residual lengths.

### Why S1.2 is downgraded

The proof of S1.2 has three main steps:

1. **Necessity in (1).** If $P$ attains $C$, the cross-entropy score $S_e(P,\nu)$ must be
   constant in $\nu$. This is an infinite-dimensional KKT statement. The argument perturbs the
   conditional law on a sparse grid. It needs uniform screening estimates, a coupled telescoping
   remainder bound and a divergence bound, and these are given in compressed prose.
2. **Analyticity.** The score must be real-analytic jointly in $(e,P,\nu)$, uniformly over all
   stationary $\nu$, via a projective-contraction argument on complex tubes.
3. **Analytic continuation** of optimizer branches.

Each step is plausible, but none is at the level of detail where a referee can certify it. I
also could not find a primary source that supplies them. The $m=1$ case uses the
log-cross-ratio identity $\det(P^2)=\det(P)^2>0$, which is a correct and nice observation, but
it still sits on step 1.

The endpoint $e\to1$ is excluded by R1.2, which is fine.

**Recommendation for S1.2:** keep it as `[sketch]`. A manuscript may state it only as a remark
or a conjecture.

## Independent verification (code)

All scripts are in `attempts/rll-constrained-noisy-capacity/code/`.

1. **`referee_highnoise_constants.py`.** Uses mpmath at 50 digits with tanh-sinh quadrature,
   and asserts every inequality. Results:
   - $J$ and $J_s$ match $\ln2-\tfrac12$, $\tfrac16$, $\ln2-\pi^2/24$, $\tfrac14$ and the series
     $\sum1/((2n)^2(2n-1))$ to $10^{-40}$.
   - Unrestricted constants: **0.315740416** (BEC) and **0.286178561** (BSC).
   - $o(s)$-memory constants: **0.406270554** (BEC) and **0.375** (BSC).
   - S3 at $N=32$, $\lambda=1$: the actual constants are **0.37619** (BEC, claimed $<0.390$) and
     **0.34929** (BSC, claimed $<0.363$).
   - The inequality $0\le J_N-J<1/(2N+1)$ holds at $N\in\{1,2,4,8,32,128,1024\}$.
2. **`referee_first_order_highnoise.py`.**
   - **BEC (exact float64 series, full optimisation over $P(1\mid0)$).** The values of
     $(C_0-C_1)/t^{5/3}$ are:

     | $t$ | $(C_0-C_1)/t^{5/3}$ |
     |---|---|
     | $10^{-3}$ | 0.37594 |
     | $10^{-4}$ | 0.39138 |
     | $10^{-5}$ | 0.39912 |
     | $10^{-6}$ | 0.40289 |
     | $10^{-7}$ | 0.40468 |
     | $10^{-8}$ | 0.40553 |

     They approach $0.406271$ with an error $\approx0.35\,t^{1/3}$. The optimal $a=sP(00\mid0)/2$
     tends to $0.5198\to a_s=0.52057$. This independently confirms S2.1 at $m=1$ (BEC),
     including the optimiser.
   - **BSC (Monte Carlo of the exact sign filter, $a=1/2$, $2\times10^4$ chains).** The ratio
     is 0.3631, 0.3696 and 0.3725 at $t=10^{-4},10^{-5},10^{-6}$, approaching 0.375. This is
     numerical evidence only.
3. **`referee_bec_markov_rates.py`.**
   - **Method.** It computes exact order-$m$ BEC rates on the golden-mean shift. It enumerates
     the belief tree since the last fully revealed $m$-block and merges identical beliefs. The
     pruned mass is bounded by $<10^{-14}$, so the error is at most $\ln2$ times the pruned mass.
   - **Cross-checks.** It agrees with the Li–Han first-order series to $10^{-12}$. Order-1
     chains embedded at orders 2 and 3 reproduce the order-1 rate.
   - **Optimisation.** It maximises $C_1,\dots,C_4$ at small $\varepsilon$ by Newton iteration
     (floating point).
   - **Results (nats):**

     | $\varepsilon$ | $(C_2-C_1)/\varepsilon^2$ | $(C_3-C_2)/\varepsilon^4$ |
     |---|---|---|
     | 0.005 | 0.0096661 | 0.0020039 |
     | 0.010 | 0.0096448 | 0.0020463 |
     | 0.020 | 0.0096014 | 0.0020529 |
     | 0.040 | 0.0095118 | 0.0020578 |

   - **Interpretation.** $C-C_2=O(\varepsilon^4)$ by the same claim, so $(C_2-C_1)/\varepsilon^2$
     estimates $K_1$. It is linear in $\varepsilon$ with slope $\approx-0.0044$ and
     extrapolates to $0.009688$ at $\varepsilon=0$. The predicted value is
     $K_1=0.00968719$, so **S1's $K_1$ is confirmed to about 4 digits**.
   - $(C_3-C_2)/\varepsilon^4$ stabilises near $0.0020$. This is a positive constant, so the
     $m=2$ gap has exact order $\varepsilon^4$ and not $\varepsilon^3$. It is consistent with
     $K_2\approx0.0020$, which S1 does not evaluate.
   - These are floating-point optimisations, so they are numerical evidence and not interval
     certificates. At $\varepsilon=0.005$ the $m=2\to3$ gap is $1.25\times10^{-12}$, near the
     resolution limit, and the last digits of that row are uncertain.

## Primary-source log (versions actually read)

- H. D. Pfister, "The capacity of finite-state channels in the high-noise regime", arXiv
  1001.1214v1 (Jan 2010; book chapter 2011), §4.2.
  - It gives only the leading term $8(1-p_{00})\theta^2/(2-p_{00})^2$, with $\theta=\tfrac12-p$,
    maximised as $p_{00}\to0$.
  - It has no second-order term.
- O. Ordentlich, "Novel lower bounds on the entropy rate of binary hidden Markov processes",
  arXiv 1601.06453v2, Thm 5 and Cor 1.
  - It gives the very-noisy expansion at **fixed** $q<1$ with an $O(\epsilon^4)$ remainder.
  - The remainder is not uniform as $q\to1$.
- Y. Li and G. Han, "Asymptotics of input-constrained erasure channel capacity", arXiv
  1605.02175v1, plus the authors' copy dated May 3, 2016 (published IEEE T-IT 64(1), 2018).
  - Thm 3.1 and Cor 3.3 give $C$ and $C^{(n)}$ agreeing only to $O(\varepsilon^2)$.
  - Thm 4.2 gives the full expansion of $C^{(1)}$ only.
  - **No Markov-order gap of order $\varepsilon^{2m}$ appears.** This contradicts the
    suggestion in my brief that Li–Han already "showed Markov-order gaps". What they show is
    that all orders share the constant and linear terms.
- G. Han and B. Marcus, "Asymptotics of input-constrained binary symmetric channel capacity",
  Ann. Appl. Probab. 19 (2009), arXiv 0803.3360v3, Thm 3.2 and Cor 3.3.
  - It is a low-noise BSC result, $C=C(S)+(f-1)\varepsilon\log(1/\varepsilon)+(g-1)\varepsilon+O(\varepsilon^2\log^2\varepsilon)$.
  - For $m\ge\hat m$, $h_m$ has the same form.
  - It says nothing about high noise and has no order-gap asymptotics.
- A. Thangaraj, "Dual capacity upper bounds for noisy runlength constrained channels", arXiv
  1609.00189v2: dual (Markov test) upper bounds, numerical, with no high-noise asymptotics.
- O. Sabag, H. H. Permuter, N. Kashyap, arXiv 1503.03359v1, Thm 1:
  $C^{fb}_\varepsilon=\max_{0\le p\le1/2}H_b(p)/(p+1/(1-\varepsilon))$.
- V. A. Rameshwar, PhD thesis (IISc, Nov 2023), §4.4, Thms 4.4.3–4.4.4: first-order
  lower bounds, with no $t^{5/3}$ asymptotics.
- **Searches.** Web searches covered (i) high-noise or large-erasure RLL capacity with Markov
  order gap asymptotics, and (ii) second-order very-noisy or low-SNR terms for
  no-consecutive-ones inputs. Hits:
  - Jacquet–Seroussi–Szpankowski (low noise, $(d,k)$, BSC).
  - Zeitz–Roth–Dörpinghaus–Fettweis arXiv 2607.20026 (BICM, low SNR). From its abstract it is
    a code-design paper with no capacity second-order term.

  No source states the $t^{5/3}$ law, the short-memory constant, or the $\varepsilon^{2m}$ gap.
  I did not access Han–Marcus 2007 "Derivatives of entropy rate…" Appendix E (cited by
  Ordentlich as a fixed-parameter high-noise expansion). It should be read before submission.

## Sharpening

1. **[proved given S3.1; constants from 50-digit quadrature, not interval-certified] Smaller memory suffices in S3.**
   - The construction of S3 Claim 1 with memory budget $m\sim bs$ achieves
     $\min\{A_N^2/(2\lambda^2)+\lambda J_N:\ N\ge1,\ (N+1)\lambda\le b\}$.
   - Optimising $N$ and $\lambda$ (instead of $\lambda=1$, $N=32$), the construction beats
     the $o(s)$-memory constant as soon as $b\gtrsim20.74$ (BEC) or $b\gtrsim20.31$ (BSC).
     The attempt used $b=34$.
   - At $b=34$ the achievable constants are $0.36764$ (BEC, $N=29$, $\lambda\approx1.133$) and
     $0.33575$ (BSC, $N=27$, $\lambda\approx1.214$). The printed values were $0.390$ and
     $0.363$.
   - Numerically, $b\cdot(\text{excess over the unrestricted constant})\to\approx1.6$ (BEC) and
     $\approx1.55$ (BSC), using $b\le272$. The script caps $N\le399$, so its $b=544$ row is
     not optimised. The $O(1/b)$ in S3.2 therefore has constant about $1.6$ for this family.
   - The thresholds are bisection outputs of a finite minimisation with quadrature at 50
     digits. A paper should state a rational $b$ (say $b=21$) and certify the strict
     inequality with interval quadrature, which I have not done.
2. **[proved, conditional on R1.1] Feedback gain at high erasure is of order $t^{5/3}$.**
   - In nats the Sabag–Permuter–Kashyap formula reads
     $C^{fb}=\max_{0\le p\le1/2}t\,h(p)/(1+tp)$, with $t=1-\varepsilon$.
   - Lower bound: take $p=1/2$, which gives $C^{fb}\ge t\ln2/(1+t/2)=t\ln2-\tfrac{\ln2}{2}t^2+O(t^3)$.
   - Upper bound: write $p=\tfrac12-x$ and use $h(\tfrac12-x)\le\ln2-2x^2$. Then
     $t\,h(p)/(1+tp)\le t\ln2-\tfrac{\ln2}{2}t^2+t(tx\ln2-2x^2)+O(t^3)$, and
     $tx\ln2-2x^2\le t^2(\ln2)^2/8$.
   - Hence $C_0-C^{fb}=\tfrac{\ln2}{2}t^2+O(t^3)$. The script confirms
     $(C_0-C^{fb})/t^2=0.34426,\,0.34634,\,0.34655$ at $t=10^{-2},10^{-3},10^{-4}$, against
     $\ln2/2=0.34657$.
   - Combined with R1.1:
     $$C^{fb}(\varepsilon)-C(\varepsilon)=\tfrac32a_*^2\,t^{5/3}\,(1+o(1)),\qquad \tfrac32a_*^2=0.315740\ldots\ \text{(BEC)}.$$
   - So feedback strictly increases capacity for all $\varepsilon$ sufficiently close to 1.
     At high erasure the whole non-feedback loss is recovered by feedback to leading order,
     because $C_0-C^{fb}=O(t^2)=o(t^{5/3})$.
   - Li–Han Thm 5.3 proves the strict increase only near $\varepsilon=0$, and Thangaraj's
     comparison is numerical. In the sources I read, the high-erasure order is new.
3. **[heuristic] The memory–penalty curve.**
   - Let $c(b)=\lim(C-C_{\lceil bs\rceil})/t^{5/3}$, if the limit exists.
   - R1.2 gives $c(b)>0$ for $b<1/(2a_*)\approx1.090$ (BEC) and $1.145$ (BSC).
   - S2 gives $c(0^+)=0.0905$ (BEC) and $0.0888$ (BSC).
   - S3 plus sharpening 1 gives $c(b)\le\approx1.6/b$ for large $b$.
   - Whether $c(b)=0$ for some finite $b$ is open. I have no argument either way.

## IEEE T-IT 4-axis triage

These scores are for a manuscript built on the high-noise package (R1.1, R1.2 Markov part,
S2.1–2.2, S3.1–3.2, sharpenings 1–2), with S1.1 as an optional second theme.

| Axis | Score | Reason |
|---|---|---|
| Correctness | 4/5 | Everything I re-derived holds, and the numerics confirm the $m=1$ constants on both channels and $K_1$. Capped at 4 because Lean is pending and several sub-lemmas (S3 mixing, R1 HMM rank bound, S1 general-$m$ cluster expansion) were spot-checked only. |
| Novelty | 4/5 | No prior source gives any second-order high-noise term for a constrained channel. The prior work stops at Pfister's $\theta^2$ term and at fixed-parameter expansions. The exact $t^{5/3}$ law with its constant, the $o(s)$-memory constant, and the $\varepsilon^{2m}$ gap are all absent from Li–Han and Han–Marcus. |
| Significance | 4/5 | Exact second-order asymptotics for a classic (Zehavi–Wolf 1988) open capacity problem. They give a clean structural message: optimal inputs need memory $\asymp(1-2p)^{-2/3}$, and short memory costs a computable 29–31%. There is also a new statement on the feedback gain. It is not a full resolution, and the results are confined to two limiting regimes. |
| Exposition (of the attempts) | 2/5 | Extremely compressed. Key lemmas are stated in one sentence, and notation shifts between files (R1 states its result in bits times $\ln 2$). A manuscript needs a full rewrite. |

## Strongest case for rejection

- **The results are asymptotic in limiting regimes.** No exact capacity is obtained at any
  interior parameter. The finite-order optimality question in the problem statement is
  answered only near the endpoints, plus the unproved finite-exception claim.
- **The proofs mostly re-use one idea.** The converse is a chain-rule/pair-correlation bound,
  and $r_k\ge1-2kd$ is elementary. A referee could call the $t^{5/3}$ law a routine
  "bias versus correlation length" optimisation.
- **The memory curve is incomplete.** The construction's memory budget for $b<20$ is not
  sharp, and the true constant at $m\asymp s$ is open.
- **Fragile low-erasure proof.** The rigorous low-erasure result needs a heavy
  cluster-expansion proof that no one has independently checked in full.
- **Missing primary source.** Han–Marcus 2007 Appendix E was not read. If it contains a
  uniform-in-$q$ high-noise expansion, part of S2's achievability would be known.

## Recommendation

**Draft as Full Paper**, on the high-noise theme, after one more referee pass of the full
proofs. A manuscript may include:

1. **R1.1** (unrestricted constant, both channels) as the main theorem.
2. **S2.1 and S2.2** (short-memory constant, Poisson structure, strict gap to R1.1).
3. **R1.2**, Markov-order part only ($\liminf m/L_*\ge1$). The HMM state-count bound becomes a
   remark unless it is written out in full.
4. **S3.1 and S3.2** (explicit $\Theta(s)$-memory inputs, $O(1/b)$ excess, $o(t^{5/3})$ for
   $m/s\to\infty$), with the sharpened constants of sharpening 1.
5. **Sharpening 2** (feedback gain $\sim0.3157\,t^{5/3}$) as a corollary.
6. **S1.1**, optional, as a separate section or Note. It may be included only if its
   general-$m$ proof is rewritten and refereed. Until then, state $K_1$ and the $m=1,2$ orders
   as numerically supported and the general $m$ as a theorem only after review.

Exclude **S1.2** (finite exceptional sets) except as a remark or conjecture. Exclude **R1.3**
except as a one-line remark.

Lean 4 formalisation (manuscript gate) is pending for all items.

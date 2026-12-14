---
problem: energy-harvesting-finite-battery
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-13-codex-scheduled.md`. It also covers the parts of `2026-12-12-codex-new-r1-d.md` and
`2026-12-12-gemini.md` that the target relies on. Verdicts on the target's three claims:

- **Claim 1** (the boosted program as a finite concave problem): PASS after a minor repair. The
  inequality $C\le b_N$ is used but is only proved through an attainment argument. A one-line
  simulation proof is supplied below. The identification with the upper Q-graph of
  Shemuel–Sabag–Permuter is a sketch. I corroborated it numerically in 6 of the 7 Table I rows I
  tested.
- **Claim 2** (the error bound $0<b_N-c\le\delta_N$): PASS. Every inequality was re-derived. The
  strict inequality depends on the attainment claim of `2026-12-12-codex-new-r1-d.md`. Numerically
  the true gap is $\approx0.29\,r^{N+1}$ at $q=1/2$, so the factor $N$ in $\delta_N$ is not sharp.
- **Claim 3** (certified digits of $C(1/2)$; Table I discrepancy): PASS. I re-certified the
  interval independently with a different route and Arb ball arithmetic, and tightened it from a
  width of $3.8\times10^{-9}$ to $2.35\times10^{-11}$ bits:
  $$0.611284904096588 < C(1/2) < 0.611284904120080\ \text{bits/slot}.$$
  The $\eta=0.5$ upper endpoint 0.610945 in Table I of arXiv:2502.07566v1 is indeed below
  $C(1/2)$.

New side finding: under the reading of their Theorem 2 that the target uses (a forced attempt at
node $N$, then return to $Q=0$), the *lower-bound* column of that Table I cannot be reached with
the printed node counts. At $\eta=0.9$ with $|Q|=7$, the lower-graph optimum is certified
$<0.874250708$, but the table prints 0.884596. The target's "contradiction" is safest phrased
through the upper entry and $C(1/2)$ alone.

Triage: Correctness 4 (capped; no Lean), Novelty 2, Significance 2, Exposition 3.
**Recommendation: Hold/archive.** No manuscript.

## Scope and model check

The problem file fixes strict causality, $X_t\le B_{t-1}$, $B_t=\min\{1,B_{t-1}-X_t+E_t\}$,
$B_0=0$, $Y_t=X_t$, and an encoder with causal battery knowledge and none at the decoder. This is
the "transmit first" model of Tutuncuoglu et al. [T, eq. (1)], with $S_{i+1}=\min\{S_i-X_i+E_i,1\}$.
It is also the model of [S, eq. (2)], with $S_i=\min\{S_{i-1}-X_i+E_i,1\}$, $X_i\le S_{i-1}$ and
$E_i\sim\mathrm{Bern}(\eta)$, so $\eta=q$. In [T, eq. (9)] the inter-one time is $T=V+Z$ with
$Z\sim$ geometric($q$) on $\{0,1,\dots\}$ and $V\ge1$. Hence $T\ge G:=Z+1$, with
$\Pr(G>t)=r^t$ and $r=1-q$. This is exactly the target's $G$. The initial forced zero is
irrelevant to capacity.

The capacity used is [T, Lemma 1 + Theorem 1]: $C=\sup I(U;T)/\mathbb E T$ over $U\perp G$ and
$T=f(U,G)\ge G$. Every $f(u,g)\ge g$ can be implemented causally: at slot $t$ the encoder sends
only if $f(u,G)=t$. That requires $G\le t$, and in that case $G$ is already known. So Shannon
strategies on the timing channel, with no decoder state information, are the right object. The
target's claims are all about this $C$.

## Per-claim verdicts

### Claim 1 — boosted program (PASS after a minor repair; the identification is a sketch)

1. *Schedule refinement.* The inclusion probabilities $w_t/(S_{t-1}-\Pr(G_m>t))$ do reproduce any
   conditional law that dominates $G_m$. By induction,
   $\Pr(T_S=t)=\theta_t\big(\Pr(T_S>t-1)-\Pr(G_m>t)\big)$, and $G_m>t$ implies $T_S>t-1$.
   Refining $U\to(U,S)$ preserves the joint law of $(U,T)$ and cannot decrease the information.
   Checked.
2. *Prefix/terminal decomposition and eq. (1).* Since $Z$ depends on the full schedule only
   through its prefix, $I(S_{\rm full};Z)=I(S;Z)$. On $Z=*$ the output is $J\ge m$, determined by
   the schedule, which gives $I=I(S;Z)+s\,H(J\mid Z=*)$ and
   $\mathbb E T=\mathbb E\ell(Z)+s\,\mathbb E[J-m\mid Z=*]$. The bound
   $\max\{H-x\mathbb E\}=-\ln(1-e^{-x})$ for laws on $\{0,1,\dots\}$ is attained by the geometric law
   $(1-\beta)\beta^k$. Concavity holds because $H(Z\mid S)$ is linear in the edge flows. Checked.
3. *The dual (2).* For any positive $u$,
   $\mathbb E\,D(P_{Z|S}\Vert u)=I(S;Z)+D(P_Z\Vert u)\ge I(S;Z)$. The per-schedule score is
   additive over edges, so a longest-path recursion gives its maximum. I checked the terminal score
   against the conditional mass $r^{s_k}$ of $Z=*$, its cost $m$, and the extra
   $-\ln(1-\beta)$. Checked.
4. *Repair: $C\le b_N$.* The upper certificate needs only $c\le b_N$. The target proves this only
   inside the strict-inequality argument, which relies on attainment from
   `2026-12-12-codex-new-r1-d.md`. A direct proof is a one-liner **[proved]**. Given a physical
   strategy $(U,f)$, the clipped encoder draws $G'=G_m$ if $G_m<m$ and otherwise
   $G'=m+\mathrm{Geom}_0(q)$ from private randomness that is folded into $U$. It then sends at
   $f(U,G')\ge G'\ge G_m$. The joint law of $(U,T)$ is unchanged, so $b_N\ge c$. The same fact is
   stated as "capacity of the boosted BEHC(N) is at least $C_{\rm BEHC}$" in [S, Thm 3].
5. *Identification with the [S, Thm 3] upper Q-graph.* The written argument (Markovising graph
   policies on the pair (last attempt, current decision), plus a constant terminal hazard $\theta$)
   is plausible but terse. It should be labelled `[sketch]`, not `[proved]`. Numerical
   corroboration (`code/referee_ssp_table.py`): $b_{|Q|-1}(\eta)$ reproduces the printed
   "Q-graph UB" at $\eta=0.3,0.4,0.6,0.7,0.8,0.9$ to within the paper's stated precision of
   $10^{-6}$. The values are 0.4570515, 0.5388206, 0.6784684, 0.7435335, 0.8100357 and 0.8845956.
   At $\eta=0.8$ the printed 0.810035 is $7\times10^{-7}$ *below* $b_7$, a rounding-direction
   issue in the paper. The bracket for $C(1/2)$ does not use this identification.

### Claim 2 — exponential error (PASS; the rate is not sharp)

I re-derived each step. $T=\max(T',G)$ is a valid physical strategy because $\max(f,g)\ge g$.
$\mathbb E T-\mathbb E T'\le\mathbb E(G-m)_+=r^m/q$, and $\mathbb E T'\ge\mathbb E G_m=(1-r^m)/q$.
$\Pr(B=1)\le\Pr(G>m)=\varepsilon$. On $B=1$, $T'\in[m,T-1]$ with $T=G$, so
$H(T'\mid T,B=1)\le\mathbb E[\ln(G-m)\mid\cdot]$. Jensen with the memoryless residual
$\mathbb E[G-m\mid G>m]=1/q$ gives the $\varepsilon\ln(1/q)$ term. $h(p)\le p(1-\ln p)$ holds and is
increasing. Then $I(U;T')\le I(U;T)+H(T'\mid T)$ and $I(U;T)\le c\,\mathbb E T$, with $c\le\ln2$.
The algebra gives exactly
$\delta_N=\frac{\varepsilon}{1-\varepsilon}[\ln2+q(1-\ln\varepsilon+\ln(1/q))]$.

The strictness $b_N>c$ is valid given an attaining physical schedule mixture: the residual
$s\,H(T\mid S_{\rm full},Z=*)>0$ because $G$ has unbounded support. Attainment is
`2026-12-12-codex-new-r1-d.md` Claim 1, a compactness argument that I read but did not
re-audit in full; the gemini attempt reports an audit of it. Verdict: PASS, conditional on that
lemma for the strict part only.

**Sharpness (numerical, `code/referee_rate_scan.py`).** At $q=1/2$, $N=4,\dots,30$, the value
$(b_N-c)/r^{N+1}$ stays in $[0.28,0.32]$, while $(b_N-c)/\delta_N$ falls from 0.094 to 0.023. So
$b_N-c=\Theta(r^N)$ empirically, and the $N\,r^N$ order in Claim 2 is off by the factor
$\ln(1/\varepsilon)$, which comes from the crude bound $H(B)\le h(\varepsilon)$ **[heuristic]**. A
proof of $O(r^N)$ seems to need tail control of near-optimal clipped strategies, of the kind in
`2026-12-12-codex-new-r1-d.md` Claim 1. I did not close it.

### Claim 3 — certified digits and Table I (PASS; one phrasing correction)

**Their certificate.** `verify_q_half.py` runs and prints the claimed numbers. Its logarithm
enclosure is a correct atanh series with a geometric tail bound, outward-rounded to $2^{-80}$.
Independently of their code, I re-evaluated their frozen flows with Arb
(`code/referee_check_attempt_flows.py`) using my own formulas:

| flow | their printed bound | referee Arb value (rounded down) |
|---|---|---|
| 20-slot reset flow | $>0.611114659298$ | $>0.6111146592987$ |
| $L=48$ physical flow, "attempt every slot after $L$" | $>0.611284902657$ | $>0.6112849026577$ |

The physical extension is valid. Every schedule has failure probability $r^L$ and the same
conditional tail beyond $L$, so the tail entropy cancels from $I$ and the cost grows by $r^L/q$.
The 20-node reset scheme is also physical: a failed forced attempt leaves the battery as after a
one, and the receiver resets after $L$ zeros.

**Independent bracket (different route).** `code/referee_certify.py` solves one boosted program
at $N$ in float64 (scipy trust-constr with Dinkelbach/Newton updates). It then converts the
transitions and the reference law to exact rationals and checks in Arb at 256 bits:

- the upper bound: the longest-path value of (2) is $<0$ at $\beta=e^{-x_{\rm hi}}$;
- the lower bound: $F(x_{\rm lo})>0$ for the explicit prefix flow, so $b_N>x_{\rm lo}$, and
  $C\ge b_N-\delta_N$ by Claim 2.

The lower route does not use a separate physical flow. Result:

| $N$ | $\delta_N$ (nats) | certified $C(1/2)$ bits | width |
|---|---|---|---|
| 40 | $7.16\times10^{-12}$ | $(0.611284904095320,\ 0.611284904120080)$ | $2.48\times10^{-11}$ |
| 60 | $9.84\times10^{-18}$ | lower $0.611284904096588$ only; upper not certified (see below) | — |

At $N=60$ the dual failed for every margin up to $10^{-10}$ nats. The float candidate from
trust-constr is accurate only to about $10^{-11}$, so the remaining width is limited by the
optimiser, not by $\delta_N$. A multiprecision Newton polish on the active set would remove this
limit; I did not do it. Combining the two rigorous runs gives
$$0.611284904096588<C(1/2)<0.611284904120080\ \text{bits/slot},\qquad\text{width }2.35\times10^{-11}.$$
The $N=40$ interval lies strictly inside the target's
$(0.611284902657,\,0.611284906501)$ and inside gemini's $[0.6112848987,\,0.6112850393]$. The
upper bound depends only on Claim 1, items 1–4. The lower bound additionally depends on Claim 2,
which I re-derived. The physical flow above gives an independent but weaker lower bound that
relies only on [T, Thm 1].

**Table I of [S].** In [S, Table I] the $\eta=0.5$ row prints $[0.610944,0.610945]$ with
$|Q|=20$. The rigorous $C(1/2)>0.6112849$ refutes the upper entry as an upper bound on capacity.
The model identity is corroborated by the six matching UB rows. Float values of what the
$|Q|=20$ graphs should give: UB $b_{19}=0.611285303$; reset lower graph optimum in
$[0.6111146592848,\ 0.6111146737119]$ (Arb-certified both sides).

**Side finding: the lower-bound column.** I read [S, Thm 2] directly. For $q\le N-1$,
$\mathcal U(q)=[0:q]$ and $\mathcal U^+=\{0,u+1\}$. At node $N$, $\mathcal U^+=\{0\}$, so (15)
forces an attempt, and the $X=0$ edge from $N$ leads to $Q=0$. That is exactly the reset scheme
with $L=|Q|$, so the target's reading is right. Under it, the printed LB column exceeds the
lower-graph optimum at the printed $|Q|$ in every row I tested. Float values: 0.874251 vs
0.884596 ($\eta=0.9$), 0.801597 vs 0.810034 (0.8), 0.742013 vs 0.743533 (0.7), 0.678059 vs 0.678468
(0.6), 0.538807 vs 0.538820 (0.4), 0.457047 vs 0.457051 (0.3). At $\eta=0.9$ this is rigorous: a
dual certificate gives a 7-node optimum $<0.874250708$. A brute-force BA over all 64 schedules
agrees. The likely explanation is that the LB column was computed with larger graphs than the
printed $|Q|$; the paper's text does not say the $|Q|$ column applies to both bounds. This does
not invalidate their method. It does mean the target's sentence "the 20-node lower graph exceeds
the printed upper endpoint" proves the $\eta=0.5$ row wrong only through the UB entry, which
$C(1/2)$ alone already refutes. I recommend rephrasing accordingly.

## Primary-source log

- [T] K. Tutuncuoglu, O. Ozel, A. Yener, S. Ulukus, "The binary energy harvesting channel with a
  unit-sized battery," arXiv:1408.6504 **v1** (27 Aug 2014; the only arXiv version). Read eq. (1)
  (transmit-first model), eq. (9) ($T=V+Z$, $Z\sim$ geometric on $\{0,1,\dots\}$, $V\ge1$), Lemma
  1, Theorem 1 (12), and Table I (the $q=0.5$ row: genie 0.6942, leakage UB 0.6164, $R^{ext}_A$
  0.6033). Journal version IEEE T-IT 63(7):4240–4256, 2017: not read (paywalled); the arXiv v1
  was used.
- [S] E. Shemuel, O. Sabag, H. H. Permuter, "Capacity of the binary energy harvesting channel,"
  arXiv:2502.07566 **v1** (11 Feb 2025; the only version on arXiv as of 2026-12-14). Read eq. (2),
  Theorems 2–3, (15), Remark 2 (gap $\le\max_p H(p)/(Np+1)$, called "$O(N)$" in the text) and
  Table I. **I could not confirm the journal publication** ("IEEE T-IT, 2025") cited in
  `problems/energy-harvesting-finite-battery.md`. arXiv lists no journal reference and a web
  search found none. The coordinator should verify or correct that reference.
- Literature search for prior numerical values of $C(1/2)$ beyond [T] and [S] (web searches for
  "binary energy harvesting channel" with "unit-sized battery", "capacity", "0.611", and
  2019–2024): nothing found that gives $C(1/2)$ to more than the 6 digits of [S]. Shaviv–Nguyen–
  Özgür, Dong–Farnia–Özgür, Ozel–Ulukus, Jog–Anantharam and Mao–Hassibi treat AWGN or
  constant-gap settings or general expressions. I found no closer numerics for this benchmark,
  but did not read those papers in full for this audit.

## Sharpening outcome

1. **[proved, numerically certified]** $0.611284904096588<C(1/2)<0.611284904120080$ bits/slot.
   The lower bound is from Arb at $N=60$ and the upper bound from Arb at $N=40$. The width is
   $2.35\times10^{-11}$, about 160 times narrower than the target's $3.84\times10^{-9}$. So
   $C(1/2)=0.611284904\ldots$ (9 certified decimals; the 10th is 0 or 1). Dependencies: [T, Thm 1], Claim 1 (items
   1–4 above) and Claim 2.
2. **[heuristic]** $b_N-C=\Theta(r^N)$ at $q=1/2$, with constant $\approx0.29$; Claim 2's
   $O(Nr^N)$ is loose by a factor $\ln(1/\varepsilon)$.
3. **[proved, numerically certified]** The 7-node reset (lower) graph optimum at $\eta=0.9$ is
   $<0.874250708$. So [S, Table I]'s LB column is not reachable at its printed $|Q|$ under the
   paper's own Theorem 2 graph.

## 4-axis triage (IEEE T-IT bar)

- **Correctness 4/5.** Everything I checked holds, including two independent certificates and
  re-derived proofs. It is capped at 4 because there is no Lean, the strictness rests on an
  attainment lemma I did not re-audit, and the Q-graph identification is a sketch.
- **Novelty 2/5.** [S] already computes $C(\eta)$ to any precision. The new elements are an
  exponential-rate gap bound for their upper graph (vs their $O(\log N/N)$-type Remark 2), a
  certified 9–11-digit bracket, and an erratum to one table row. These are routine refinements.
- **Significance 2/5.** The open problem is a closed form, and nothing here moves toward one.
  More digits of $C(1/2)$ and an erratum interest few readers.
- **Exposition 3/5.** Dense but checkable. Claim 1 over-labels the graph identification as
  proved, and the Table I contradiction is argued through the lower graph when the upper entry
  suffices.

## Strongest case for rejection

[S] already shows that $C(\eta)$ is computable to any precision and gives the method. The
attempt's content is a sharper error constant for that method, about 10 more digits at one
benchmark, and a correction of one row of a preprint table. Each step is a short
data-processing or Gibbs argument. None says anything structural about the capacity-achieving law
or a closed form. As a standalone paper it would be an erratum-plus-numerics note to an
unpublished preprint, below the Note bar on Significance.

## Recommendation

**Hold/archive.** Do not draft a manuscript. If this material is ever folded into a paper on
this channel, it may include:

- (i) the reduction of the boosted program to (1), and its dual (2), with the $C\le b_N$
  simulation proof;
- (ii) Claim 2's bound $\delta_N$, re-derived here;
- (iii) the certified bracket for $C(1/2)$, either the target's or this report's $N=40$ one;
- (iv) the statement that [S, Table I] $\eta=0.5$ is inconsistent with $C(1/2)>0.6112849$.

It should **not** state the Q-graph identification as a theorem without a full proof. It should
not attribute the LB column of [S] to the printed $|Q|$, and should not state $\Theta(r^N)$ as
proved.

## Verification

All scripts are in `code/` and need python-flint ≥0.9, numpy and scipy; the session venv was
used. Machine load was high, so wall times are long.

- `referee_solver.py`: float64 candidate solver. Trust-constr on the concave flow program with
  Dinkelbach/Newton outer updates. An earlier path-space Blahut–Arimoto version converged too
  slowly at $10^{-5}$ accuracy and was abandoned.
- `referee_certify.py 1/2 40` prints the $N=40$ bracket (about 45 s CPU). `referee_certify.py 1/2 60`
  prints the $N=60$ lower bound (about 270 s CPU).
- `referee_check_attempt_flows.py`: Arb re-evaluation of the target's frozen flows, the 20-node
  reset-graph bracket, and the $\eta=0.9$, 7-node upper bound.
- `referee_ssp_table.py`: float comparison with [S, Table I].
- `referee_rate_scan.py`: float $b_N-C$ scan.

What this establishes: rigorous enclosures of the stated finite optimisation values, plus the
analytical reductions cited. Float-only outputs (the table comparison and the rate scan) are
evidence, not proof. I did not audit the gemini attempt's other claims (Lambert-W asymptotics,
$q=1/8$ finite attainment).

## References

- [T] Tutuncuoglu, Ozel, Yener, Ulukus, IEEE T-IT 63(7), 2017; arXiv:1408.6504v1.
- [S] Shemuel, Sabag, Permuter, arXiv:2502.07566v1, 2025.
- Attempt files: `2026-12-13-codex-scheduled.md` (audited), `2026-12-12-codex-new-r1-d.md`
  (attainment and schedule lemmas), `2026-12-12-gemini.md` (prior bracket and discrepancy).

---
problem: collision-channel-ternary-feedback
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on two claims:

- the Count-2 scan-genie converse `C_RA <= 0.553` in `2026-12-12-gemini.md` (Claims 1–2);
- its improvement `C_RA <= 0.551` in `2026-12-13-claude-opus-5-5-count2-genie-0551.md` (Claims 1–2).

I re-derived the genie reduction line by line. That covers the posterior closure, the feedback
determination, the one-slot scan identity for every component type and both scan states, the
perspective bound, the `P0 = 0` cases, integrability, and the delay-to-throughput step. I found
**no error**. The relaxation of `psi1 <= 1-c` to `sup psi1 < c` is valid.

I then re-certified both potential certificates with my own code. The program
`code/referee_count2_certify_arb.py` uses Arb ball arithmetic (python-flint) and trusts no
floating-point transcendental. Both certificates **pass** on their full unbounded domains, in 30 s and
2 s. Two perturbed negative controls fail at genuine violations.

**Verdicts:**

| claim | verdict |
|---|---|
| gemini Claim 1 (reduction) | CONFIRMED-WITH-REPAIRS (minor) |
| gemini Claim 2 (`0.553`) | CONFIRMED |
| Claude-0551 Claim 1 (relaxed reduction) | CONFIRMED |
| Claude-0551 Claim 2 (`0.551`) | CONFIRMED |

I found no published upper bound below Tsybakov–Likhanov's `0.5683`.

## Approach

1. **Literature.** I read the primary sources that were legitimately accessible and recorded each version (References).
2. **Reduction.** I checked the reduction independently against the stated model. I asked three questions.
   - What does the genie reveal?
   - Why is a genie-aided bound an upper bound for every real CRA?
   - Why does a potential prove an *upper* bound for *all* policies, rather than stability of one policy?
3. **Certificates.** I re-certified both with new code: a different arithmetic (Arb balls in place of float
   `nextafter`), different coordinates for large arguments (`(a,b)` and `(d,r)` in place of `(u,f)`), and a
   different polynomial-range method (subdivision in `s`) with a different divided-difference enclosure.
4. **Bookkeeping test.** I tested the scan bookkeeping on literal Poisson points.

## Claims

1. **[proved]** *(Genie reduction, gemini Claim 1 and Claude-0551 Claim 1.)* Let `c in (1/2,1)` and `beta in (0,1]`.
   Let `psi1, psi2 : (0,inf) -> (0,inf)` be bounded with `sup psi1 < c`, and suppose conditions (F), (G1) and (G2)
   hold (Details §2). Then every CRA in the problem's model has `E[#successes in slots 1..T] <= cT` for all `T`.
   This includes arbitrary arrival-time dependence, private and common randomness, and non-FCFS mixing. Hence
   `C_RA <= c`.
   - **Verdict:** CONFIRMED for the relaxed version. For gemini's version it is CONFIRMED-WITH-REPAIRS. The repairs are
     minor and do not affect the bound (Details §1.6).
   - **Argument:** the complete argument is in `2026-12-12-gemini.md` §§1.1–1.3. I re-derived every identity; Details §1 lists the checkpoints.
2. **[proved]** *(computer-assisted, rigorous ball arithmetic.)* The `0.551` certificate of `2026-12-13-claude-opus-5-5-count2-genie-0551.md`
   satisfies (P), (F), (G1), (G2) and (K) on their whole domains. It uses `c = 551/1000`, `beta = 465/1000`, `rho = 7/20`, and
   degree-12 Bernstein polynomials in `s = e^{-rho u}`. Together with Claim 1 this gives **`C_RA <= 0.551`**.
   **Verdict: CONFIRMED.**
3. **[proved]** *(computer-assisted, rigorous ball arithmetic.)* The gemini certificate (`c = 553/1000`, `beta = 47/100`,
   degree-5 polynomials in `e^{-u/2}`) satisfies the same conditions. Hence `C_RA <= 0.553`. **Verdict: CONFIRMED.** It is superseded by Claim 2.
4. **[proved]** *(bibliography, checked against primary sources.)* Claude-0551 Claim 7 is correct.
   - Zhang–Berger appeared in *Probl. Peredachi Inf.* 21(4):83–87 (1985), English translation *Probl. Inf. Transm.* 21:313–317.
   - Tsybakov–Likhanov 1987 state that the penultimate inequality of Zhang–Berger is wrong.
   - `0.5683` is printed in Tsybakov–Likhanov 1987.
   - The `0.587` bound is Mikhailov–Tsybakov, *Probl. Peredachi Inf.* 17(1):90–95, 1981.

   I found no source for gemini's IEEE Trans. IT-31(2):265–268 citation of Zhang–Berger.
5. **[proved]** Claude-0551 Claim 6, the product-cell lemma, is correct. Proof: if `A1` contains `0`, then every element of `A2` is `>= 2`.
   Otherwise `A1 ⊆ {>=1}`. If `A1` contains `1`, then `A2 ⊆ {>=1}`. Otherwise `A1 ⊆ {>=2}`.
6. **[heuristic]** Monte-Carlo consistency of the scan bookkeeping on literal Poisson points.
   - 4 configurations, 60 000 trials each: the genie transcript reproduced the true ternary feedback in 240 000 of 240 000 trials.
   - The Monte-Carlo means of `ΔS + ΔΨ` agree with the exact scan recursion (|z| <= 2.2; a re-run of the `z = 2.18` case with 200 000 trials gave `z = -1.69`).
   - Over 200 000 random configurations, the largest exact one-slot drift was `0.551000`. It is attained by the trivial "send one known singleton" action, and it equals `c`, so there is no violation.
7. **[heuristic]** (Novelty.) I found no published upper bound below `0.5683` for 1988–2026 (searches listed in Verification).
   The genie *idea* is classical (Molle 1982; Cruz–Hajek 1982, whose genie reveals up to two packet locations).
   The specific Count-2 count-revealing genie, the additive potential with a perspective shadow function, and the value `0.551` appear new.

Not refereed:
- Claude-0551 Claims 3–5 and gemini Claims 3–4 (all `[heuristic]`), beyond the drift search in Claim 6 above;
- the codex attempt `2026-12-12-codex-new-r1-c.md`, which concerns a different restricted class.

## Details

### 1. The reduction, checked line by line

**1.1 What the genie reveals.** Arrivals and their private random tapes are represented as a unit-rate marked PPP on `[0,inf) x [0,1]`
(Borel isomorphism of the tape space, then the marking theorem). Common randomness is removed by conditioning on it.
The CRA's slot-`t` action is then a Borel set `S_t` that is measurable with respect to the feedback history. The genie
keeps a partition into conditionally independent components:
- `E`: empty;
- `K1`: exactly one point, with a known law;
- `G1(u) = PPP | N >= 1`;
- `G2(w) = PPP | N >= 2`;
- fresh space.

The genie scans the pieces `S_t ∩ component` in a fixed history-measurable order, with the fresh slice last, and stops as soon as
the running count reaches 2. It reveals:

| piece | count 0 so far | count 1 so far |
|---|---|---|
| `K1` piece | `0/1` | `0/1` |
| `G1` piece | `0/1/>=2` | `0/>=1` |
| `G2` piece | `0/1/>=2` | `0/1/>=2` |
| fresh slice | `0/1/>=2` | `0/>=1` |

Components after the stop are not inspected.
- **Feedback determination.** A stop means at least 2 points in `S_t`, i.e. a collision. Otherwise the fresh reveal decides the outcome given the count. Hence `σ(F_t) ⊆ H_t`. Checked.
- **Posterior closure.** Each transcript is a product event over the inspected components. The stopping index depends only on earlier
  components. Uninspected components and the uninspected part of fresh space keep their laws. The split laws follow from four identities, all checked:
  - `{N(A)=1, N(U)>=1} = {N(A)=1}`;
  - `{N(A)>=1, N(U)>=1} = {N(A)>=1}`;
  - `{N(D)=1, N(W)>=2} = {N(D)=1} ∩ {N(R)>=1}`;
  - `{N(D)=0, N(W)>=2} = {N(D)=0} ∩ {N(R)>=2}`.

  I also confirmed them on literal points (Claim 6).

**1.2 Why it bounds every real CRA.** A real CRA's `S_t` is `σ(F_1..F_{t-1})`-measurable, and `σ(F_1..F_{t-1}) ⊆ H_{t-1}`. The genie
reveals functions of the same point process and does not change it. The success count is therefore the same random variable, and a
bound valid for *every* `H`-measurable `S_t` covers the real CRA. The constraint `S_t ⊆ [0, λt] x [0,1]` (only arrived packets)
is dropped, which only enlarges the policy class. Feedback-only sensing, limited sensing, FCFS and non-FCFS are all special cases.

**1.3 Direction of the potential argument (duality).** The question is how a potential can give an *upper* bound for *all* policies.
The certificate is a sub-solution of the average-reward Bellman inequality: for *every* state and *every* action,
`E[ΔS + ΔΨ | H] <= c`, with `Ψ >= 0` and `Ψ_0 = 0`. Telescoping gives `E[S_T] <= cT - E[Ψ_T] <= cT` for every policy.
This is the dual (LP) side. It is not a Foster–Lyapunov stability argument for one policy, so the direction is correct.
The work lies in proving `E[ΔS + ΔΨ] <= c` for *arbitrary* multi-component `S_t`. The scan does this.
`Ξ_m = R_m + W̃(P0, P1)` is non-increasing along the scan, `Ξ_0 = W̃(1,0) = c`, and the fresh step is bounded by `W̃`.

**1.4 Scan identities, re-derived.** I re-derived the following from the Poisson formulas:
- the stay, shift and stop probabilities for each component type and each count;
- the transitions `(P0,P1) -> (q0 P0, q1 P0 + q0 P1)` (`G1`, `G2`) and `((1-q)P0, qP0 + (1-q)P1)` (`K1`);
- the expected `ΔΨ` in each branch: `G1` at count 0 gives `ψ1(b)`, `φ1` or `ψ2(a)`; `G1` at count 1 gives `ψ1(b)` or `ψ1(a)`;
  `G2` gives `ψ2(r)`, `φ1 + ψ1(r)` or `ψ2(d)` at either count;
- the identity `(1 - q0 e^{-βt})/(1-q0) = 1 + q̃1 β φ(βt)` with `t = q1/q0`.

With these, I obtained exactly gemini Conditions 3–5 and the equivalent `(Ã, B̃, C̃)` forms of Claude-0551 §1. Further checks:
- **`K1` step.** It reduces to `(1+s)(z+e^{-βz}) - (z+s+e^{-β(z+s)}) = s(z+e^{-βz}-1) + e^{-βz}(1-e^{-βs}) >= 0` for `β <= 1`. Checked.
- **`P0 = 0` cases.** They need `B̃ > 0` for `G1` and `G2`, and `B_F >= 0` for the fresh step. Both are verified by the certifier.
- **Count 1 at the end of the scan.** If the count is 1 at the end, the unique `K1` point succeeds. Its contribution is `1 - φ1 = c`, which requires `φ1 >= 1-c`. Equality is used.

**1.5 Integrability and delay.**
- At most 2 new components appear per slot, and `ψ` is bounded, so `Φ_t ∈ L^1`.
- `E[Q_T] >= (λ - c)T` holds.
- Finite mean delay, even in the Cesàro sense, or rate stability forces `E[Q_T] = o(T)`. Hence `λ <= c`.

All three steps are checked.

**1.6 Repairs (minor; none affects the bound).**
1. **`psi1 <= 1-c` is not needed.** Gemini's Condition 1 is used only for `B_F >= 0` at the fresh step and for `T1 <= c`. Both follow from `sup ψ1 < c`.
   The `0.551` certificate needs this relaxation: its `ψ1` reaches `0.454744 > 0.449` (my enclosure agrees).
   `ψ1(0^+) = 1-c` is not a hypothesis of the reduction. Its role is that the small-`u`, `f -> 1` corner of (G1) degenerates to
   `S = 0` unless `ψ1(0) >= 1-c`. Both certificates have equality.
2. **"Rigorous" float certification.** Both authors' certifiers trusted libm or numpy transcendental accuracy (8 ulp or `1e-13` relative). My
   Arb certification removes that assumption for both certificates.
3. **Missing gemini evidence.** Gemini's "50 000 random mixes" and "200 000-trial Monte Carlo" evidence, and the value-iteration code behind its Claims 3–4,
   are not in the file. Claude-0551 noted this. They are irrelevant to Claims 1–2.
4. **Citation.** Gemini's Zhang–Berger citation is unsupported (Claim 4).

**1.7 Residual risk, stated honestly.**
- **Measure-theoretic routine.** The reduction is a paper proof. Several measure-theoretic steps are routine but not written out:
  - conditional laws given a genie σ-algebra when the action sets `S_t` range over arbitrary Borel sets;
  - measurability of the scan order.

  I consider these standard (regular conditional laws of a PPP given a countable transcript). I do not consider them a gap.
- **Lean.** Neither the reduction nor the certificate is formalized in Lean.

### 2. Independent certification (Claims 2–3)

**Conditions** (`S(A,B,C) := sup_{z>=0} A - Bz - Ce^{-βz}`). Notation: `p1 = 1-e^{-x}`, `p2 = 1-(1+x)e^{-x}`, `φ(x) = (1-e^{-x})/x`,
`Q(x) = x/(e^x-1)`, `g = p2/x^2`, `H = (e^x-1-x)/x^2`. The conditions are:
- **(F)**: `S(xe^{-x} + p2 ψ2(x), p1(x)(c - ψ1(x)), c) <= 0`.
- **(G1)**: with `q = Q(a)` and `K = q p1(b)(ψ1(b) - ψ1(u))/a`, require `S(K + ψ2(a) + q(1-ψ2(a)) - ψ1(u), c - K - ψ1(a) + ψ1(u), c(1 + qβφ(βa/p1(b)))) <= 0`.
- **(G2)**: with `q = 1/(1 + dH(d)/p1(r))`, `E = (ψ2(r)-ψ2(w))/d` and `q0t = qE(1-Q(r))`, require
  `S(q0t + ψ2(d) + q(1+ψ1(r)-ψ2(d)) - ψ2(w), c - q0t - ψ2(d) - q(1-c+ψ1(r)-ψ2(d)) + ψ2(w), c(1+qβφ(βd/(1-Q(r))))) <= 0`.

These match gemini Conditions 3–5 term by term (§1.4).

**Method** (`code/referee_count2_certify_arb.py`, written from scratch):
- **Arithmetic.** Arb balls at 160 bits. Box endpoints are dyadic and exact.
- **Special functions.** `e^{-x}`, `p1`, `φ`, `Q`, `g` and `H` are monotone and evaluated at endpoints. Near 0, `g` and `H` use alternating or positive-series enclosures. Arb alone loses all bits at `x ~ 1e-24`; my first run failed there, which is how I found it.
- **The sup over `z`.** `S <= A_hi - C_lo m(B_lo/(βC_lo))`, with `m` increasing.
- **Polynomial ranges.** Two-step de Casteljau subdivision of the exact rational Bernstein coefficients onto `[s_lo, s_hi]`. Gemini's monomial
  coefficients are converted exactly to Bernstein form.
- **Divided differences.** In `s`: the mean-value range `P'(hull)` intersected with the centred form `DD(mid) ± sup|P''|/2·(r_x + r_y)`, and
  `(ψ(b)-ψ(u))/a = ρ s_b φ(ρa) DD(s_u, s_b)`.
- **Domains.**
  - (F): `(0, 2^-10]` by `S/x <= (T0/x)_hi - ((B/x)_lo/β)(1 + ln(βc/B_hi))`, using `m(y) >= y(1-ln y)` for all `y`; then `[2^-10, 80]` by bisection; then `[80, inf)`.
  - (G1) with `u <= 2`: `(u,f)` bisection. The corner `u <= 1/64`, `f >= 7/8` uses the factorisation `S <= Ã - c = u·M` once `B̃ >= βc(1+β) >= βC̃`.
  - (G1) with `u >= 2`: `(a,b)` bisection on `[0,20] x [0,60]`, skipping boxes with `a_hi + b_hi < 2`. Tails: `b >= 60`, and `a >= 20` with `|K| <= Q(20)·osc(ψ1)/20`.
  - (G2): the same, with `(w,f)` and `(d,r)`.
- **Self-tests.** 0 containment failures for `bern_range` and `dd_range` against exact rational evaluation on random boxes.

**Output** (`python-flint 0.9.0`, Python 3.14.3, macOS arm64):

```
=== referee certification (claude0551): c=551/1000, beta=93/200, rho=7/20; arb prec=160 ===
[PASS] (P) psi1 in [0.208046, 0.454744], psi2 >= 0.453992, psi1(0)=1-c exactly, sup psi1 < c; psi1<=1-c everywhere: False
[PASS] (F) (0,0.0009765625]: S/x <= -0.9332; [0.0009765625,80.0]: 1813 boxes, max S <= -1.708e-07; [80.0,inf): S <= -5.710e-04  (0s)
[PASS] (G1) corner u<=0.015625, f>=0.875: 1 boxes, max M <= -0.4101 (S <= u M); (u,f) u<=2.0: 22831 boxes, max S <= -5.090e-09; (a,b) a<=20.0, b<=60.0: 12922 boxes, max S <= -1.562e-08; b>=60.0: 443 boxes, max S <= -1.088e-05; a>=20.0: S <= -2.086e-01  (17s)
[PASS] (G2) (w,f) w<=2.0: 26616 boxes, max S <= -1.537e-08; (d,r) d<=20.0, r<=60.0: 2177 boxes, max S <= -1.455e-07; r>=60.0: 400 boxes, max S <= -1.350e-01; d>=20.0: S <= -5.505e-01  (30s)
[PASS] (K) automatic: beta = 93/200 <= 1
ALL CONDITIONS CERTIFIED (claude0551) in 30s  =>  C_RA <= 551/1000 (given the Count-2 genie reduction)

=== referee certification (gemini0553): c=553/1000, beta=47/100, rho=1/2; arb prec=160 ===
[PASS] (P) psi1 in [0.207107, 0.447000], psi2 >= 0.411800, psi1(0)=1-c exactly, sup psi1 < c; psi1<=1-c everywhere: False
[PASS] (F) ... [0.0009765625,80.0]: 583 boxes, max S <= -2.802e-06; [80.0,inf): S <= -1.412e-01
[PASS] (G1) corner: max M <= -0.0598; (u,f): 3285 boxes; (a,b): 1972 boxes; b>=60: 402 boxes; a>=20: S <= -3.489e-01
[PASS] (G2) (w,f): 5067 boxes; (d,r): 2523 boxes; r>=60: 406 boxes; d>=20: S <= -5.530e-01
ALL CONDITIONS CERTIFIED (gemini0553) in 2s  =>  C_RA <= 553/1000 (given the Count-2 genie reduction)
```

For gemini, "`psi1<=1-c everywhere: False`" only means that my enclosure's upper end exceeds `0.447` by rounding. It does not matter under the relaxed hypothesis.

**Tight spots (true values, point boxes):**
- `0.551`: the G1 sliver `a ≈ 0.028`, `b ≈ 50` has `S ≈ -3.1e-4`. The G2 "tiny pair" `w, f -> 0` has `S ≈ -5.2e-4`. The (F) limit `x -> inf` has `S = ψ2(inf) - c = -5.71e-4`.
- **Negative controls** (`neg_psi2`: `ψ2`'s first coefficient +0.001; `neg_c05505`: `c = 0.5505` with `ψ1(0) = 1-c` kept).
  - Both certifier runs fail in (F), at `x = 80` and `x ≈ 11.01` respectively.
  - Point evaluation of the `neg_c05505` certificate is positive in both G1 and G2: `S = +7.0e-4` at the G1 sliver, `+1.2e-3` at the tiny G2 pair.

  So none of the checks is vacuous.

## Verification

Run from `attempts/collision-channel-ternary-feedback/code/`. The certifier needs `pip install python-flint` (I used a private venv). The Monte Carlo needs numpy.

| command | result | time |
|---|---|---|
| `python referee_count2_certify_arb.py claude0551` | all PASS, `C_RA <= 551/1000` | 30 s |
| `python referee_count2_certify_arb.py gemini0553` | all PASS, `C_RA <= 553/1000` | 2 s |
| `python referee_count2_certify_arb.py neg_psi2` / `neg_c05505` | FAIL (as intended) | < 1 s |
| `python3 referee_genie_mc.py` | 0 feedback mismatches; MC matches exact; max drift `0.551000 = c` | 12 s |

What is established:
- The certificates satisfy the stated analytic conditions. This rests on Arb's ball arithmetic and on my derivation of the conditions from the scan, which matches both authors' derivations.
- The reduction has been checked by a second, independent reader.

What is not established:
- a Lean formalization of either part;
- an independent check of the heuristic LP "framework limit" claims (about `0.548–0.549`).

**Novelty searches.**
- **zbMATH API, 1986–2026.** Title searches for "random multiple access" with "bound", "capacity" with "random access" and "upper", and "collision resolution" with "bound". The only upper-bound hits are Tsybakov–Likhanov 1987/88 (and its 1989 variant with channel errors) and the 1991 delay bound.
- **Web.** "upper bound capacity random multiple access ternary feedback improved 0.5683 Tsybakov Likhanov"; an extended search for "0.568" with "collision resolution"/"random access", 2020–2025.
- **Surveys.** arXiv:1801.00074 (2018) still calls `0.568` the best known upper bound.

I did not search IEEE Xplore full text or Russian literature after 1991 beyond zbMATH and MathNet.

**Paper-worthiness.** If the reduction is accepted, `0.5683 -> 0.551` is the first improvement in 39 years of a classical converse. It closes about 21.5% of the gap. It would be a credible full-paper contribution (IEEE T-IT level). The method is new, and its limit is quantified (about `0.548–0.549`, heuristic).

Before a manuscript, this repository's protocol requires:
1. a Lean formalization of the reduction (a non-finite argument), or an explicit decision on how to gate it;
2. one more fresh referee of the reduction's measure-theoretic write-up;
3. citation of Cruz–Hajek's and Molle's genies as prior art for the genie idea.

The finite conditions may be labelled "numerically proved" with this Arb certifier.

## Dead ends

1. **Plain Arb evaluation of `g(x) = p2(x)/x^2` and `H(x)`.** At `x ~ 1e-24` the 160-bit evaluation returned `[±1.39]`, and bisection could not terminate. Fixed with series enclosures for `x < 2^-12`.
2. **A `(u,f)` split rule weighted by `u` (`Δf·u`).** It split only `u` as `u -> 0` and never refined `f` (the run failed at `w = 1.9e-321`). Near `u = 0` the conditions depend on `f` at scale `O(1)`, so the rule now uses `Δf·max(u,1)`.

## References

Prior attempts:
- `2026-12-12-gemini.md`: reduction re-derived, certificate re-certified.
- `2026-12-13-claude-opus-5-5-count2-genie-0551.md`: relaxation verified, certificate re-certified, Claims 6–7 checked.
- `2026-12-12-codex-new-r1-c.md`: read; not in scope.

Primary sources:
- B. S. Tsybakov and N. B. Likhanov, "Upper bound on the capacity of a random multiple-access system," *Probl. Peredachi Inf.* 23(3):64–78, 1987
  (Engl. transl. *Probl. Inf. Transm.* 23(3):224–236).
  - **Read in full:** the Russian original, MathNet ppi817 PDF.
  - **Checked there:** the model, `C <= 0,5683`, the Zhang–Berger remark, and the reference list.
- R. Cruz and B. Hajek, "A new upper bound to the throughput of a multi-access broadcast channel," *IEEE Trans. Inf. Theory* 28(3):402–405, 1982.
  - **Read:** the author copy (hajek.ece.illinois.edu), introduction and the genie table.
  - **Contents:** the bound 0.6126; a genie revealing up to two packet locations; it mentions Molle 0.674, Pippenger 0.744, Hajek 0.711, Humblet 0.704 and Tsybakov–Mikhailov 0.587.
- Z. Zhang and T. Berger, "Improved upper bound for the capacity of the random-access channel," *Probl. Peredachi Inf.* 21(4):83–87, 1985;
  *Probl. Inf. Transm.* 21:313–317. Bibliographic data from zbMATH 0603.94004 and Tsybakov–Likhanov's reference [5]; text not read.
- Cited only through Tsybakov–Likhanov's reference list or bibliographic records (not read):
  - V. A. Mikhailov and B. S. Tsybakov, *Probl. Peredachi Inf.* 17(1):90–95, 1981;
  - N. Pippenger, *IEEE Trans. Inf. Theory* 27(2):145–151, 1981;
  - M. Molle, *IEEE Trans. Inf. Theory* 28(3):396–401, 1982.
- S. Verdú, "Computation of the efficiency of the Mosely–Humblet contention resolution algorithm: A simple method," *Proc. IEEE* 74(4):613–614, 1986.
  Bibliographic record only.
- J. Mosely and P. A. Humblet, "A class of efficient contention resolution algorithms for multiple access channels." I saw only the record of the
  MIT LIDS report LIDS-P-1194 (1982). The *IEEE Trans. Commun.* 1985 venue is as cited in the problem file; I did not verify it.
- Gallager (1978, 1985): not accessed.

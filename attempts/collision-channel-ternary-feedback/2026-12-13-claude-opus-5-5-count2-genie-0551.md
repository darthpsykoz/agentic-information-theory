---
problem: collision-channel-ternary-feedback
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I audited the Count-2 scan-genie converse in `2026-12-12-gemini.md`. I re-derived every one-slot
identity from first principles and found no error in the reduction. I relaxed one hypothesis
(`psi1 <= 1-c` to `sup psi1 < c`). With a new potential certificate, checked by an interval-arithmetic
program I wrote independently of the gemini certifier, I obtain **`C_RA <= 0.551`**. This improves
Tsybakov–Likhanov's published `0.5683` and the unrefereed gemini bound `0.553`. Both depend on the
gemini reduction, which I re-checked but no one else has refereed.

LP computations ([heuristic]) indicate a floor for this genie. A one-exponential shadow function cannot
certify much below `0.5503`, and an unrestricted one cannot go much below about `0.548–0.549`. The excess of
the genie over splitting algorithms (about `0.06`) comes entirely from queries that mix two or more
independent components. I also record citation errors in the gemini file and in the problem file.

## Approach

1. **Check the existing claims first.** The gemini attempt claims `C_RA <= 0.553` with a computer-assisted
   proof. Its argument has two parts: a genie relaxation with an additive potential, plus a "perspective" shadow function
   that controls arbitrary mixing inside one slot. I re-derived the scan identities, re-ran its certifier and
   wrote an independent first-principles drift evaluator to look for counterexamples.
2. **Push the framework.** I set up a linear program in which the potential, the shadow function and `c` are
   all linear unknowns. A nonparametric version computes how far this genie can go. A parametric version
   (Bernstein polynomials in `s = e^{-0.35u}`, shadow `c(z+e^{-beta z})`) designs a certificate. I then certified
   the rounded rational certificate at `c = 0.551` with a new interval-arithmetic program.
3. **Locate the obstruction.** Restricted versions of the LP (stage graphs) measure which kinds of
   within-slot mixing let the genie beat splitting algorithms.

## Claims

1. **[proved]** *(Count-2 genie reduction; from `2026-12-12-gemini.md` Claim 1, re-derived here, with one
   hypothesis relaxed.)* Let `c in (1/2,1)`, `beta in (0,1]`, and let `psi1, psi2 : (0,inf) -> (0,inf)` be bounded
   with `sup psi1 < c`. Suppose conditions (F), (G1) and (G2) of Details §1 hold. Then every decentralized CRA
   with ternary feedback, any arrival-time dependence and any private or common randomness has
   `E[#successes in slots 1..T] <= cT` for every `T`. Hence `C_RA <= c`.
2. **[proved]** *(computer-assisted; rigour model in Verification.)* **`C_RA <= 0.551`.** Take
   `c = 551/1000`, `beta = 465/1000`, and `psi_i(u) = P_i(e^{-7u/20})`, where `P_1, P_2` are degree-12 Bernstein
   polynomials with the integer coefficients (divided by `10^6`) listed in Details §2. Conditions (F), (G1)
   and (G2) hold on their whole unbounded domains, so Claim 1 gives the bound. This improves `0.5683`
   (Tsybakov–Likhanov 1987) by `0.0173`, which closes `21.5%` of the gap `[0.48776, 0.5683]`. It also improves the
   unrefereed `0.553` of `2026-12-12-gemini.md` by `0.002`.
3. **[heuristic]** The gemini certificate for `0.553` reproduces. Its certifier prints PASS on this machine
   in 63 s. An independent search for a counterexample, which never uses the shadow function, found none. The search
   ran 3000 random restarts of hill-climbing over configurations with up to 6 components plus a fresh slice. The maximal
   one-slot drift found was `0.55243 < 0.553`. For the new certificate it was `0.55044 < 0.551`.
4. **[heuristic]** *(limits of the Count-2 genie.)* With a single-exponential shadow `c(z+e^{-beta z})`, the
   best sampled-LP value is `c ≈ 0.55037` (at `beta = 0.465`). Three exponentials `{0.465, 0.47, 0.475}` reach only
   `0.55033`. A nonparametric discretized LP (piecewise-linear `psi`, gridded shadow) gives `0.54835`. The same
   discretization gives `0.48725` for pure splitting, against the true `0.48776`, so it is biased low by about
   `5e-4`. Thus no certificate in this genie framework can give much below about `0.548–0.549`. Claim 2 is within about
   `0.0007` of the best one-exponential certificate.
5. **[heuristic]** *(where the genie leaks.)* Same discretization, minimal certifiable `c` for restricted
   classes of genie-aided policies:

   | policy class allowed within one slot | min `c` (LP) |
   |---|---|
   | pure splitting (one component piece alone, or fresh alone) | 0.48725 |
   | + known singletons (K1) mixed with anything | 0.48725–0.48726 |
   | one G1/G2 piece followed by a fresh slice | 0.53653 |
   | several G1/G2 pieces, no fresh, no K1 | 0.54347 |
   | everything (Count-2 genie) | 0.54835 |
   | everything, scan order forced G2 < G1 < K1 < fresh | 0.54829 |

   The whole gap between the genie and splitting comes from queries that cut two or more independent components.
   Mixing in known singletons and choosing the scan order are both negligible. The LP's active constraints
   are *slivers*: small pieces (`f -> 0`) of G1/G2 components scanned when `z = P1/P0 > 0`.
6. **[proved]** *(product-cell lemma.)* Let `N1, N2` be independent `Z_{\ge0}`-valued counts. Any product set
   `A1 x A2` contained in `{N1+N2 >= 2}` satisfies `A1 ⊆ {>=2}`, or `A2 ⊆ {>=2}`, or `A1, A2 ⊆ {>=1}`.
   Hence any genie whose posterior stays a product over components reveals, on a collision between two
   components, either that one component alone has `>= 2` packets or that both are nonempty. **[heuristic]**
   For slivers of vanishing measure, "nonempty" almost pins down the packet. I believe this localization is what
   keeps product-form genies with additive potentials near `0.548`. Pushing much lower seems to need
   non-product posterior states.
7. **[proved]** *(bibliographic corrections, checked against primary sources.)*
   (a) Zhang–Berger's `0.578` bound appeared in *Probl. Peredachi Inf.* 21(4):83–87 (1985). The IEEE Trans. IT-31(2):265–268
   citation in `2026-12-12-gemini.md` is not supported by any source I found.
   (b) Tsybakov–Likhanov (1987, last page) state that the penultimate inequality of Zhang–Berger is **incorrect**.
   The sequence `gamma_1..gamma_{t-1}` is not determined by `theta_1..theta_{t-1}`. So the `0.578` step in the
   problem file's list of converses had a flawed published proof.
   (c) The value `0.5683` is stated explicitly in Tsybakov–Likhanov 1987 (`C <= C̄ = 0,5683`; the abstract gives `0,568`).
   (d) The `0.587` bound is Mikhailov–Tsybakov, *Probl. Peredachi Inf.* 17(1):90–95, **1981**. The problem file says
   "Tsybakov–Mikhailov 1980".

## Details

### 1. The reduction (Claim 1)

**Model.** Following `2026-12-12-gemini.md` §1.1, arrivals with private random tapes form a unit-rate marked PPP
on `[0,inf) x [0,1]`. The slot-`t` transmission set `S_t` is measurable with respect to the (genie) history.

**Genie state.** The genie keeps a partition into conditionally independent components:
- `E`: empty;
- `K1`: exactly one packet, with a known law;
- `G1(u)`: `PPP | N >= 1`, measure `u`;
- `G2(w)`: `PPP | N >= 2`, measure `w`;
- fresh space.

The components cut by `S_t` are scanned in any fixed order, with the fresh slice last. The genie tracks
`C in {0,1}` and stops at 2. At `C = 0` it reveals `0/1/>=2` on a G1 piece and on a G2 piece. At `C = 1` it reveals `0/>=1` on a
G1 piece and `0/1/>=2` on a G2 piece. On fresh it reveals `0/1/>=2` at `C = 0` and `0/>=1` at `C = 1`.

I re-checked the posterior closure. The key events are:
- `{N(A)=1, N(U)>=1} = {N(A)=1} x Ω`;
- `{N(A)>=1, N(U)>=1} = {N(A)>=1} x Ω`;
- `{N(D)=1, N(W)>=2} = {N(D)=1} ∩ {N(R)>=1}`;
- `{N(D)=0, N(W)>=2} = {N(D)=0} ∩ {N(R)>=2}`.

**Potential.** `Psi = (1-c)·#K1 + Σ psi1(u_i) + Σ psi2(w_j)`. Fresh space has potential 0.

**Scan accounting.** Let `P0, P1` be the probabilities that the scan is still running with count 0 or 1.
Bound the remainder of the slot by `W̃(P0,P1) = P0·V(P1/P0)` with `V(z) = c(z + e^{-beta z})`. Let a scanned piece have
stay-probability `q0` and shift-probability `q1`. Then `(P0,P1) -> (q0 P0, q1 P0 + q0 P1)`, and with `t = q1/q0`,

`[Ξ_m - Ξ_{m-1}] / (P0(1-q0)) = Ã - B̃ z - C̃ e^{-beta z}`, `z = P1/P0`, `C̃ = c(1 + q̃1 beta φ(beta t))`,

where `φ(x) = (1-e^{-x})/x` and `q̃1 = q1/(1-q0)`. This uses `(1 - q0 e^{-beta t})/(1-q0) = 1 + q̃1 beta φ(beta t)`.

I re-derived this identity, and the `P0 = 0` case, which needs `B̃ > 0`. For the fresh step,
`P0 T0 + P1 T1 - W̃ = P0[T0 - B_F z - c e^{-beta z}]` with `T1 = c - B_F`. For a K1 piece the condition is
`V(z+s) <= (1+s)V(z)`. This holds for every `beta <= 1` and every shadow `cz + Σ γ_k e^{-beta_k z}`, because `e^{-beta s} <= 1 <= 1+s`.

Telescoping gives `E[S_T] + E[Psi_T] <= cT`. The integrability argument is gemini Lemma 1.3: at most two new
components per slot, and `psi` bounded. With `S(A,B,C) := sup_{z>=0}(A - Bz - Ce^{-beta z}) = A - C·m(B/(beta C))`,
where `m(y) = y(1 - ln y)` for `y < 1` and `m(y) = 1` for `y >= 1`, the conditions are:

- **(F)** for all `x > 0`: `S(T0, B_F, c) <= 0`, where `T0 = x e^{-x} + p2(x) psi2(x)` and `B_F = p1(x)(c - psi1(x)) > 0`.
- **(G1)** for all `0 < a <= u`, `b = u - a`. Set `q̃1 = a/(e^a - 1)` and `K = q̃1 p1(b)(psi1(b) - psi1(u))/a`. Then
  - `Ã = K + q̃1 + (1-q̃1) psi2(a) - psi1(u)`;
  - `B̃ = c - K - psi1(a) + psi1(u) > 0`;
  - `t = a/p1(b)`.
- **(G2)** for all `0 < d <= w`, `r = w - d`. Set `q̃1 = 1/(1 + p2(d) e^{d}/(d p1(r)))`,
  `E = (psi2(r) - psi2(w))/d` and `q0t = q̃1 E p2(r)/p1(r)`. Then
  - `Ã = q0t + q̃1(1 + psi1(r)) + (1-q̃1) psi2(d) - psi2(w)`;
  - `B̃ = c - q0t - q̃1(1 - c + psi1(r)) - (1-q̃1) psi2(d) + psi2(w) > 0`;
  - `t = d p1(r)/p2(r)`.

These are algebraically the same as gemini Conditions 3–5; I checked the identity term by term. Gemini's Condition 1
(`psi1 <= 1-c`, `psi1(0+) = 1-c`) is used only to get `B_F >= 0` and `T1 <= c`. Both follow from `sup psi1 < c`,
which is the relaxation in Claim 1. `p1(x) = 1-e^{-x}` and `p2(x) = 1-(1+x)e^{-x}`.

### 2. The certificate (Claim 2)

The potentials are `c = 551/1000`, `beta = 465/1000` and `rho = 35/100`, with
`psi_i(u) = Σ_{k=0}^{12} (coef_k/10^6) C(12,k) s^k (1-s)^{12-k}`, `s = e^{-rho u}`:

```
psi1: [208046, 1327287, -4721640, 13254743, -20487310, 23535318, -19859705, 13865768, -7026116, 3146124, -428456, 546119, 449000]
psi2: [550429, 507553, 572088, 903789, -824382, 2463843, -1999893, 2774238, -1202521, 1480203, 243576, 721813, 655813]
```

`psi1(0) = P_1(1) = 449/1000 = 1 - c` exactly. The certifier asserts this, and the small-`u` corner analysis needs it.
On `[0,inf)`, `psi1 in [0.20804, 0.45475]` and `psi2 >= 0.45399`. Note that `psi1` exceeds `1-c = 0.449` slightly near
`u ≈ 0.1`. Gemini's Condition 1 forbids this, but Claim 1 allows it, because `0.4548 < c`.

**Certifier design** (`code/claude_g2_certify.py`, numpy only, written from scratch):
- Interval arithmetic: every `+ - * /` result is widened outward by one ulp (`np.nextafter`).
- The functions `e^{-x}`, `1-e^{-x}`, `x/(e^x-1)`, `(1-e^{-x})/x`, `p2(x)/x^2` and `(e^x-1-x)/x^2` are monotone. They
  are evaluated only at interval endpoints and widened by a relative `1e-13`. Near 0, alternating or positive series
  with 25 terms are used. `x e^{-x}` is handled as a unimodal function.
- Polynomial ranges: interval de Casteljau subdivision of the Bernstein coefficients to the `s`-interval
  (range-enclosure property).
- Divided differences `(psi(b) - psi(a+b))/a`: a centred form. The value at the box centre, plus
  `max|psi''|·(Δb/2 + Δa/4)`, where `|∂D/∂b|, 2|∂D/∂a| <= max|psi''|` on `[b, a+b]`. This is intersected with the
  mean-value range `-psi'([b, a+b])`.
- `sup_z`: `S` is increasing in `A` and decreasing in `B` and `C`, so `S <= A_hi - C_lo·m(B_lo/(beta C_lo))`. Here `m` is increasing,
  and `y` is rounded down.
- Domains:
  - (F): `(0, 1e-3]` via `S/x <= T0/x - ((B/x)_lo/beta)(1 + ln(beta c/B_hi))`; `[1e-3, 80]` by bisection; `[80, inf)` as a single box.
  - (G1): the corner `u <= 0.02`, `f = a/u >= 0.9`. There, `B̃ >= beta·C̃_hi` is checked, so the sup is at `z = 0` and
    `S <= G̃0 - c q̃2 = u·[q̃1(1-f)φ(b)D1 + q̃1 (1-c-psi1(u))/u + (f g(a)/φ(a))(psi2(a) - psi1(u) - c)]`, with
    `(1-c-psi1(u))/u` enclosed by the mean-value theorem. The rest of `u <= 80` is covered by `(u,f)` bisection. Tails:
    `a <= 40` with `b >= 40`, and `a >= 40` with any `b`.
  - (G2): `w <= 80` by `(w,f)` bisection, using singularity-free `f`-forms of `q̃1` and `t`. The tails are as for (G1).
- Output on this machine (macOS arm64, Python 3.14.3, numpy 2.4.4):

```
=== Count-2 scan genie, independent certificate: c = 551/1000, beta = 465/1000 ===
[PASS] (P) psi1 in [0.208046,0.454744], psi2 >= 0.453992, c - max psi1 > 0
[PASS] (F) (0,0.001]: S/x <= -0.9279;  [0.001,80.0]: 4731 boxes, max S <= -2.497e-06;  [80.0,inf): 1 boxes, max S <= -5.710e-04
[PASS] (G1) corner [0,0.02]x[0.9,1]: 256 boxes, max S/u <= -0.2844;  compact u<=80.0: 149929 boxes, max S <= -1.483e-09;  tails: 300+41 boxes, max S <= -5.496e-06
[PASS] (G2) compact w<=80.0: 65738 boxes, max S <= -1.039e-08;  tails: 200+41 boxes, max S <= -5.035e-02
[PASS] (K) automatic (beta = 465/1000 <= 1)
ALL CONDITIONS CERTIFIED in 13.0s  =>  C_RA <= 0.551
```

A "max S" close to 0 does not mean the margin is small. Bisection stops as soon as a box's upper bound is negative.
The sampled true margins are about `2e-5` to `6e-4`. The tightest spots are the small-`x` fresh corner, the small-`u` G1 corner and
G1 slivers at large `u`, where the true `S ≈ -3.2e-4` at `a ≈ 0.028`.

### 3. Audit of `2026-12-12-gemini.md` (Claim 3 and errors found)

- The reduction (its Claim 1) checks out: §1 above.
- Its certifier was extracted verbatim and re-run: all 5 checks PASS in 63.2 s. Their file says 193 s; this is irrelevant.
- `code/claude_drift_check.py` computes the exact one-slot drift `E[ΔS + ΔPsi]` of the genie scan from the Poisson
  probabilities. It does not use the shadow function. It maximizes this drift by random-restart hill-climbing over up to 6 components
  (K1/G1/G2 with arbitrary parameters) plus a fresh slice. The maxima found were `0.552434` (gemini, `c = 0.553`) and
  `0.550439` (this certificate, `c = 0.551`). No violation.
- **Errors and omissions in the gemini file:**
  1. The Zhang–Berger citation (venue, pages) is unsupported; see Claim 7a. It also lists `0.578` without the
     Tsybakov–Likhanov caveat (7b).
  2. The "Independent Red-Team & Literal Poisson Monte Carlo Verification" (50,000 random mixes, 200,000-trial Monte Carlo) and
     the value-iteration code behind its Claims 3–4 (`0.6162`, `0.5492`, `0.48711415`, `0.48775975`) are **not in the file**. Those
     numbers are therefore unreproducible as recorded. My LP gives `0.54835` for its "unrestricted shadow" limit, consistent
     with its `0.5492` given my `-5e-4` bias. Its one-exponential limit `0.55062` (at `beta = 0.47`) matches my `0.55059` at `beta = 0.47`.
  3. "Rigorous" in its Claim 2 rests on an assumption that libm is accurate to within 8 ulp. That is reasonable but should be stated as an
     assumption. The same caveat applies to mine, at 1e-13 relative.
  4. Its Condition 1 is stronger than needed (Claim 1 here).
  5. It says "No prior attempts exist in this repository". The codex attempt was committed the same day, so this was
     presumably true when it was written.
- `2026-12-12-codex-new-r1-c.md`: I re-ran its exact-integer Bernstein certificate, which prints `OK` in 0.2 s. I did
  not audit its argument. Its 0.4879 ceiling for degenerate-intersection algorithms agrees with my LP for
  "pure splitting" (0.48725, biased low). It is not superseded by this work, because it concerns a restricted class.

### 4. LP computations (Claims 4–5)

- `code/claude_design_lp.py`. Unknowns: `c`, the Bernstein coefficients of `psi1, psi2`, and shadow weights.
  Constraints: sampled `(u, f, z)` and `(x, z)`, with each G row normalized by `1-q0`. It reproduces the `beta` scan of Claim 4 and the
  coefficients of Claim 2 (fix `c = 0.551`, maximize the sampled margin: `5.71e-4`, then round to `1e-6`).
- `code/claude_leak_lp.py`. A nonparametric stage-graph LP: piecewise-linear `psi` on 49 `u`-nodes, a
  50-point `f` grid, and a shadow on a 41-point `z` grid with linear interpolation. Each stage lists the allowed scan moves
  (G1/G2/K1 piece, fresh, end), which gives the table in Claim 5.

## Verification

Commands (from `attempts/collision-channel-ternary-feedback/code/`):

| command | result | time |
|---|---|---|
| `python3 claude_g2_certify.py` | all PASS, `C_RA <= 0.551` | 11–13 s |
| `python3 claude_g2_consistency_test.py` | 4000 random `(type,u,f,z)`: the first-principles drift lies inside the certifier's enclosure | 3 s |
| `python3 claude_drift_check.py 7 claude 1500` | max drift 0.550439 < 0.551 | a few min |
| `python3 claude_drift_check.py 1 gemini 3000` | max drift 0.552434 < 0.553 | a few min |
| `python3 claude_design_lp.py` | `beta`-scan (`0.550788, 0.550569, 0.550369, 0.550587, 0.551139, 0.551712` for `beta = 0.455..0.48`) and certificate design; reproduces the Claim 2 coefficients exactly (scipy 1.17 HiGHS) | 42 s |
| `python3 claude_leak_lp.py` | Claim 5 table | ~1 min |

Negative controls:
- the same certifier with `c = 549/1000` (and `psi1(0)` set to `451/1000`) fails;
- with `psi2`'s first Bernstein coefficient raised by `0.003` it fails.

Both stop in (F) with `box budget exceeded -- certification FAILED`, so the program is not vacuous (Dead ends, item 7).
The final run of the committed certifier, which adds the box-budget guard, reproduces the PASS output above in 12.0 s.

**What the computation establishes:** conditions (F), (G1), (G2) and positivity on their full unbounded domains for
the stated rational certificate. This assumes IEEE-754 `+ - * /` and numpy `exp`/`expm1`/`log` accurate to `1e-13`
relative.

**What it does not establish:** the reduction (Claim 1). That is a paper proof, originally gemini's, re-derived
here. Neither the reduction nor the certificate is formalized in Lean. Claims 4–5 are discretized LPs and are not bounds.

**Rigour model caveat:** directed-rounding emulation by `nextafter` after round-to-nearest is valid because round-to-nearest is
within half an ulp. No one has reviewed it independently.

## Dead ends

1. **Optimizing the scan order** (type-priority orders, e.g. G2 before G1 before K1). The LP gain is at most `6e-5`
   (Claim 5). It is not worth the extra stage state.
2. **Multi-exponential shadows** `c z + Σ γ_k e^{-beta_k z}`. These keep the closed-form `sup_z` trick available via a
   split of the linear term. On grids like `{0.3, 0.6, 1.2}` they are *worse* than the single `beta = 0.465`. Near-optimal
   triples gain only `4e-5`. The nonparametric shadow from the LP is close to `e^{-0.46z}` for `z <= 2`.
3. **Monomial basis in `s`** (gemini-style, higher degree). The LP returns coefficients of size `~10^12`, which are useless for
   interval evaluation. The Bernstein basis fixes this.
4. **Plain mean-value enclosure** of `(psi(b) - psi(u))/a`. Its width does not shrink with the box when `a` is
   moderate (about 0.05) because `|P1''|` reaches about 4. Bisection did not terminate. The centred form fixes this.
5. **Tail cut-offs `U0 = 40, A0 = 20`.** `|P1'|` reaches 13 near `s = 0`, so a single box `b in [20, inf)` overestimates
   by about `4e-3`. `U0 = 80, A0 = 40` works.
6. **Getting below about 0.548 with any product-form genie and additive potential.** Claim 6 shows that
   product posteriors must localize nonempty slivers, and Claim 5 shows that sliver mixing is the whole leak. A
   "deferred" genie, revealing only `>=1` for a G1/fresh piece and resolving `1` vs `>=2` later, does not escape
   this, because tiny `G1(a)` already has `psi1(a) ≈ 1-c`. I did not find a tractable non-product state space.
7. **Negative-control outputs.** Both perturbed certificates stop at the first condition checked, (F):
   `AssertionError: fresh: box budget exceeded -- certification FAILED`. Both fail because (F) is genuinely violated.
   At `c = 0.549` the LP shows that no `psi` with this shadow is feasible. Raising `psi2` near `u = inf`
   pushes `T0` above `c` for large `x`.
8. **The direct problem.** I made no attempt to beat `0.48776`. The prior gemini dead ends 1–3 (fresh augmentation,
   zero-oracle pooling) are cited, not re-checked. The LP shows that the genie's advantage over splitting depends
   on information that real ternary feedback does not supply. This is consistent with, but no evidence of, the conjecture that mixing is
   (nearly) useless for real CRAs.

## Novelty check

- Literature consulted (primary sources read):
  - Tsybakov–Likhanov 1987, the full Russian text from MathNet (ppi817): the method, the constant `0.5683` and the remark on the Zhang–Berger error.
  - MathNet abstracts: Tsybakov–Likhanov 1989 (ppi672, a bound with channel errors) and 1991 (ppi572, a delay lower bound, infinite at `0.587`).
  - The MaRDI/zbMATH record of Zhang–Berger 1985.
- Web searches: "upper bound capacity random multiple access ternary feedback 0.5683 Tsybakov Likhanov improvement";
  "collision resolution algorithm ternary feedback capacity upper bound genie 0.568 new bound 2023/2024/2025";
  "'random multiple access' capacity 'upper bound' ternary feedback Poisson improved below 0.568". The results (including the 2018 survey
  arXiv:1801.00074 and a 2004 SIAM paper) still cite `0.568` as the best known upper bound.
- I found no published bound below `0.568`, and no Count-2-type genie in the literature. The Tsybakov–Likhanov method is
  different: a potential of the form successes + `q0`·measure scanned + multiplicity-2 conflict accounting + a feedback-entropy term.
- **Credit:** the Count-2 genie and the perspective-shadow reduction are from `2026-12-12-gemini.md`. New here:
  - the independent verification;
  - the relaxed hypothesis;
  - the `0.551` certificate and its independent certifier;
  - the framework-limit and leak analyses;
  - the citation corrections.
- Not searched: IEEE Xplore full text, or Russian-language work after 1991 beyond MathNet abstracts.

## References

- Prior attempts: `2026-12-12-gemini.md` (reduction re-verified, certificate re-run, errors listed in Details §3);
  `2026-12-12-codex-new-r1-c.md` (certificate re-run).
- B. S. Tsybakov and N. B. Likhanov, "Upper bound on the capacity of a random multiple-access system," *Probl. Peredachi Inf.*
  23(3):64–78, 1987 (Engl. transl. *Probl. Inf. Transm.* 23(3):224–236); MathNet ppi817.
- Z. Zhang and T. Berger, "Improved upper bound for the capacity of the random-access channel," *Probl. Peredachi Inf.* 21(4):83–87,
  1985 (zbMATH/MaRDI Q1083424).
- V. A. Mikhailov and B. S. Tsybakov, "Upper bound for the capacity of a random multiple access system," *Probl. Peredachi Inf.*
  17(1):90–95, 1981.
- N. Pippenger, IEEE Trans. Inf. Theory 27(2):145–151, 1981. M. Molle, IEEE Trans. Inf. Theory 28(3):396–401, 1982.
  R. Cruz and B. Hajek, IEEE Trans. Inf. Theory 28(3):402–405, 1982. (Bibliographic data as cited in Tsybakov–Likhanov 1987.)
- J. Mosely and P. A. Humblet, IEEE Trans. Commun. 33(2):145–151, 1985 (`0.48776`, as cited in the problem file; not re-read).
- B. S. Tsybakov and N. B. Likhanov, *Probl. Peredachi Inf.* 25(4):50–62, 1989; 27(3):73–88, 1991 (abstracts only).
- Survey: arXiv:1801.00074 ("Randomized Communication in Radio Networks"), which states that `0.568` is the best known upper bound.

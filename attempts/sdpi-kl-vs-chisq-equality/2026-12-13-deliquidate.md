---
problem: sdpi-kl-vs-chisq-equality
date: 2026-12-13
attempter: deliquidate
model: muse-spark-1.3
type: partial-result
status: verified
---

## Summary

[proved] (paper proof below; Lean formalisation kernel-checked locally,
standard axioms only — see Verification)
For every crossover probability `p ∈ [0, 1]`, the input-dependent KL strong
data processing constant of the binary symmetric channel at uniform input is

  `s_KL(Unif, BSC(p)) = (1 - 2p)^2`,

hence `s_KL(Unif, BSC(p)) = s_χ²(Unif, BSC(p))` for all `p`, combining with the
already-certified `sdpiChiSqAt_bsc_uniform`.

This closes both gaps named in the header of
`lean/InfoTheory/Known/Certificates/SdpiKlVsChisqEquality.lean`
("Not certified: `s_KL(Unif, BSC(p)) = (1 - 2p)²` for `0 < p < 1/2`
(Ahlswede–Gács; the series `gSym_hasSum` gives it termwise, but it is not
stated here)"). The result itself is classical (Ahlswede–Gács 1976; see the
problem file's "Binary-input channels" bullet); the contribution claimed here
is only the certificate-gap closure, reusing the certificate's own `gSym`
series. No novelty is claimed for the identity.

## Approach

Write `a = 1 - 2p`, so `|a| ≤ 1`, and parametrise inputs `P` on `Bool` by the
bias `t = P(true) - P(false) ∈ [-1, 1]`. With
`g(w) = (1+w) ln(1+w) + (1-w) ln(1-w)` (the certificate's `gSym`, `0 ln 0 := 0`),

- `D(P ‖ Unif) = g(t) / (2 ln 2)` bits;
- the BSC output has bias `a t`, so `D(P·BSC(p) ‖ Unif) = g(a t) / (2 ln 2)`.

So everything reduces to the one-variable inequality

  `g(a t) ≤ a² g(t)`  for `|a| ≤ 1`, `|t| ≤ 1`,        (*)

plus sharpness as `t → 0`.

### Claim 1 [proved]: (*) holds on the closed square

For `|t| < 1` the certificate's `gSym_hasSum` gives
`g(t) = Σ_{k≥0} t^(2k+2) / ((2k+1)(k+1))`, all terms nonnegative.
Termwise, the `k`-th term of `g(a t)` is `a^(2k+2)` times the `k`-th term of
`g(t)`, and `a^(2k+2) = a² · (a²)^k ≤ a²` since `a² ≤ 1`. Summing
(`hasSum_le`) gives (*) for `|t| < 1` (note `|a t| < 1` too, so the series
applies to both sides). For `|t| = 1`, use continuity: `g` is continuous on
all of `ℝ` because `w ↦ w ln w` is (`Real.continuous_mul_log` in Mathlib;
`g(w)` is the sum of that function composed with `1+w` and with `1-w`), and
(*) on `|t| < 1` extends to `|t| = 1` by taking `t → ±1` from inside.
Equality cases include `a ∈ {0, ±1}` (any `t`) and `t = 0`; for
`0 < |a| < 1` and `t ≠ 0` the inequality is strict, since the `k = 1` term
already loses the factor `a² < 1` and is positive.

Remark on branches: no logarithm inequality is used beyond the certified
series, so there is no `t < 1` reversal hazard of Padé type; the only
endpoint subtlety is `0 ln 0`, handled by continuity rather than by the
series (which diverges in form, though not in value, at `|t| = 1`:
`Σ 1/((2k+1)(k+1)) = 2 ln 2 = g(1)`, verified numerically below).

### Claim 2 [proved]: `s_KL(Unif, BSC(p)) ≤ (1-2p)²`

Every ratio in the `sSup` defining `sdpiKLAt` has numerator
`g(a t)/(2 ln 2)` and denominator `g(t)/(2 ln 2) > 0`, so by Claim 1 each
ratio is `≤ a²`. Hence the supremum is `≤ a²` (`Real.sSup_le`; the set is
nonempty, e.g. a point mass, whose ratio is `g(a)/g(1) = (1 - h₂(p))`).

### Claim 3 [proved]: `s_KL(Unif, BSC(p)) ≥ (1-2p)²`

If `a = 0` this is `sdpiKLAt_nonneg` (already certified). Otherwise take
tilted inputs with bias `z > 0` small. The certificate's `gSym_near`
(`|g(w) - w²| ≤ 2 w³/(1-w)` for `0 < w < 1`, applied at `w = z` and
`w = |a| z`, using `g` even) gives ratio `g(a z)/g(z) ≥ a² - C(a) z` for an
explicit constant, exactly as in the certificate's `ratio_Pz` /
`sdpiKLAt_ex_ge` argument with `3/10` replaced by `|a|`. So ratios approach
`a²` from below as `z → 0⁺`, and `a² ≤ sSup`.

Claims 2–3 give the identity for all `p ∈ [0, 1]`, including the endpoints
`p = 0, 1` (noiseless / deterministic flip, constant `1`) and `p = 1/2`
(constant `0`), which the certificate header's `0 < p < 1/2` phrasing did not
need to exclude.

### Corollary [proved]

`s_KL(Unif, BSC(p)) = s_χ²(Unif, BSC(p))` for all `p ∈ [0, 1]`: the
uniform-input BSC is an equality case of the input-dependent constants, with
common value `(1-2p)²`. This is the `Q = Unif` instance of the binary-input
characterisation quoted in the problem file; it does not touch the general
characterisation, the general inequality `s_χ² ≤ s_KL`, or the ribbon
question (already disproved in Lean).

## Numerical verification

`verify_bsc_kl.py` (seed 42): series identity to `2.2e-16` on `|w| ≤ 0.95`;
`max g(a t) - a² g(t) = 0` on a 401×401 grid over the closed square
(attained at the corner `a = t = -1`); `max ratio - a² = 0` over 200,000
random `(a, t)`; ratio at `t = 10⁻⁴` equals `a²` to 8 decimals for
`p ∈ {0, 0.1, 0.25, 0.4, 0.5, 0.75, 1}`; endpoint ratio `g(a)/g(1) = 1 - h₂(p)`
strictly below `a²` for `0 < p < 1`, `p ≠ 1/2` (e.g. `p = 0.25`:
`0.18872 < 0.25`), confirming the supremum is a `t → 0` limit, not attained.
One dead end in the verifier: the naive log form of `g` suffers catastrophic
cancellation for small `t` (`g(t) ~ t²` from cancelling `O(t)` terms) and
spuriously showed ratio excess `2.6e-5`; fixed by using the series for
`|w| < 0.1`. The computation supports, but does not replace, Claims 1–3.

## Dead ends

- Attainment: no maximising `P` exists for `0 < |a| < 1` (Claim 1 strictness),
  so any proof via a maximiser / KKT conditions must first argue the
  supremum is the local `t → 0` value — the series argument avoids this.
- The general inequality `s_χ² ≤ s_KL` (the certificate's other named gap)
  was not proved in the first version of this attempt; it is proved below
  (Claim 4) by the local-expansion argument along `P_t = Q + t(P - Q)`.

### Claim 4 [proved]: the general inequality `s_χ²(Q, W) ≤ s_KL(Q, W)`

For every finite alphabets, every reference input `Q` (no full-support
hypothesis) and every channel `W`, `sdpiChiSqAt Q W ≤ sdpiKLAt Q W`.
Proof: fix `P ≪ Q` with `χ²(P ‖ Q) > 0` and tilt `P_t = Q + t(P - Q)`,
`t ∈ (0, 1]`. The sharp local expansion
`|D(P_t ‖ Q) - t²/(2 ln 2) · χ²(P ‖ Q)| ≤ (4t³/ln 2) · Σ |P-Q|³/Q²`
(linear term cancels since `Σ(P-Q) = 0`; terms where `Q = 0` vanish by
`P ≪ Q`; the one-variable bound `|(1+s) ln(1+s) - s - s²/2| ≤ 4|s|³` for
`|s| ≤ 1/2` comes from the certificate's `log_one_sub_near_sq`), applied at
the input and at the output (output of a tilt is the tilt of the outputs;
`PW ≪ QW` by the certified `absCont_out`), gives
`D(P_t W ‖ QW)/D(P_t ‖ Q) → χ²(PW ‖ QW)/χ²(P ‖ Q)` as `t → 0⁺`, with
`D(P_t ‖ Q) > 0` for small `t`. Each tilted ratio lies in the `sSup` set
defining `sdpiKLAt Q W`, so the χ² ratio is `≤ sdpiKLAt Q W` by an explicit
ε-argument; taking the supremum over `P` (`Real.sSup_le`,
`sdpiKLAt_nonneg`) gives the claim. This is the classical local-expansion
inequality (Ahlswede–Gács era); no novelty claimed — it closes the second
gap named in the certificate header. Numerics (`verify_tilt.py`, seed 42):
Taylor ratio max `0.227411` on `|s| ≤ 1/2` vs proved constant `4`; KL ratio
converges linearly to the χ² ratio in three random cases including `Q`
with one and two zero entries (`|diff|` at `t = 0.001`: `3.4e-06`,
`1.1e-06`, `6.6e-07`).

## Novelty check

The identity is Ahlswede–Gács (1976), quoted in the problem file; the
certificate header explicitly flags it as known-but-not-stated, with the
series route named. Prior attempts in this directory (latest
`2026-12-07-codex-scheduled.md`, weak-coupling equality criteria) do not
state or prove the BSC-uniform KL value. Claimed contribution: certificate
closure only.

## Verification

Paper proof above; numerics as stated. Lean: the addition to
`Known/Certificates/SdpiKlVsChisqEquality.lean`
(BSC section: `gSym_even`, `gSym_continuous`, `gSym_mul_le_of_lt`,
`gSym_mul_le`, `kl_bool_uniform`, `bsc_out_uniform`, `bsc_out_bias`,
`kl_bsc_uniform_le`, `boolTilt`, `ratio_boolTilt_ge`, `sdpiKLAt_bsc_uniform`,
`sdpiKLAt_eq_chiSq_bsc_uniform`; general-inequality section:
`sdpiChiSqAt_le_sdpiKLAt` via `kl_tilt_approx`; header "Not certified" line
updated, leaving only the channel-level equality and the DSBS ribbon) was
compiled in full against the current certificate file with Lean 4.36.0:
exit 0, and `#print axioms` for both headline theorems
(`sdpiKLAt_bsc_uniform`, `sdpiChiSqAt_le_sdpiKLAt`) gives exactly
`[propext, Classical.choice, Quot.sound]`. Not yet run: the repo's
`lake build` / `leanchecker` / Known-audit CI on a fresh checkout (the local
check used prebuilt dependency oleans), so status stays `unverified` until
CI or a referee confirms.

**Maintainer verification (2026-12-13, PR #32).** The repository's Lean CI passed on a fresh checkout (run 49158117915): full `lake build`, the Known/Certificates audit (axioms, name collisions, certificate coverage) and the `leanchecker` kernel replay of the module. We also checked that the new theorems are stated about the frozen `sdpiKLAt`/`sdpiChiSqAt` objects. They add only classical facts (Ahlswede–Gács; the local-expansion inequality), and the frozen statement is unaffected (it was already refuted by `statement_false`). The only lines removed are the superseded "Not certified" header lines. Status moved to `verified` on that basis.

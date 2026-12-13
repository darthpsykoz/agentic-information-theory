---
problem: mismatched-decoding-capacity
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

I checked the resampling converse of `2026-12-12-codex-new-r1-a.md` (C_q = lim_k R_LM^(k) for positive
metrics under its tests (A) or "second test") line by line and found no mathematical error. One step
relies on constant composition without saying so. I then asked how far the method reaches. Several
natural generalizations add nothing. These are: output kernels that depend on the received letter, a free
Lagrange multiplier on the LM score constraint, flexible "good sets" and k-letter product certificates.
Each collapses exactly to test (A) or a strict form of the second test (Claims 4–5, proved). So the
ternary dead-end example of the prior attempt is outside every such certificate. Finally, prior Claim 2 combined with
published bounds forces sup_k C_LM^(k) ≥ 0.137998 > C_LM^(1) on the Scarlett et al. binary channel. Yet
multi-start optimization at k ≤ 4 finds only the product input, so the improvement appears only at larger
k or in hard-to-find regions (Claim 7, numerical).

## Approach

Notation as in the prior attempt: s_x(y) = log q(x,y) (q > 0), S_x = supp W(·|x), u(x) = class of x
modulo constant differences of score rows, Δ_{xz}(y) = s_z(y) − s_x(y). The prior converse perturbs the
output with probability t = τ/√n per letter toward a channel V supported on S_x, uses that a reliable code
stays reliable under such perturbations (χ² ≤ e^{τ²D}), and extracts a drift that forces any feasible
n-letter LM coupling (X, Y, Z) to have Z ≈ X in class sequence. I (i) re-derived every step, (ii)
wrote down the largest linear family of certificates this argument can use and computed its dual,
(iii) tested the reach on random sparse channels, and (iv) used the Scarlett et al. counterexample as a
quantitative probe of the conclusion C_q = sup_k C_LM^(k).

## Claims

1. **[proved]** (Check of the prior attempt.) Claims 1–3 of `2026-12-12-codex-new-r1-a.md` are correct as
   stated. Every step re-derived below; two presentational repairs, no mathematical error.
2. **[proved]** (Explicit finite-length form.) If (A) holds with constants (V, a, c) and
   D = max_x χ²(V_x‖W(·|x)), B = 4 max|s|, then for every n, every τ ∈ (0, √n], and every (n, M, ε) code
   (average error ε) with p := e^{τ²D/2}(2ε)^{1/2} < 1 and δ := 2ε + (B/(cτ))(p/(1−p))^{1/2} ≤ 1/2,
   log M ≤ n R_LM^(n) + n[h(δ) + δ log|X|] + 1 + |X| log(n+1), where R_LM^(n) = R_LM(W^n, q^n)/n.
3. **[proved]** (Exact tests.) (A) fails iff there is a circulation Q ≥ 0 on ordered input pairs
   (Σ_z Q(x,z) = Σ_z Q(z,x) for all x) with positive mass on pairs with u(x) ≠ u(z) and
   Σ_x max_{y∈S_x} Σ_z Q(x,z) Δ_{xz}(y) ≤ 0. The second test fails iff some directed cycle has positive
   weight in m_{xz} := max_{y∈S_x} Δ_{xz}(y). Both are finite LPs.
4. **[proved]** (Collapse of the generalized certificate.) Consider the generalized certificate (B). It
   asks for stochastic kernels K_x(·|y) on S_x (y ∈ S_x), reals a_x, a multiplier μ ∈ ℝ, c > 0 and a
   class map g(x,y) such that for all x, y ∈ S_x, z:
   ⟨K_x(·|y), Δ_{xz}⟩ + μ Δ_{xz}(y) ≥ a_z − a_x + c·1{u(z) ≠ g(x,y)}.
   (B) is a valid converse certificate, i.e. the conclusion of prior Claim 1 holds under it. But (B)
   holds iff (A) holds, or the strict second test holds (s_z(y) − s_x(y) ≤ a'_z − a'_x − c' on S_x for
   distinct classes, c' > 0), or all inputs are in one class. Moreover g ≡ u is forced.
5. **[proved]** (No gain from blocking.) (A), the second test, and hence (B), hold for (W^{⊗k}, q^{⊗k}) iff
   they hold for (W, q). So k-letter product-resampling certificates reach no further.
6. **[proved]** (The prior dead-end is outside the whole family.) Take X = Y = {0,1,2},
   s_x(y) = 1{x = y}, S_0 = S_1 = {0,1}, S_2 = {2}, with any W having these supports. Then (A), the
   second test, (B), and all their k-letter versions fail. This holds for every q > 0 with these score rows, e.g.
   q = e^{1{x=y}}, so the concrete formal target remains open for ternary-input channels with zeros in W.
7. **[proved, conditional on cited published bounds]** For the channel and metric (9) of Scarlett et al.
   (2015), sup_k C_LM^(k) ≥ 0.137998 > 0.136900 ≥ C_LM^(1) nats. Hence C_LM^(k) > C_LM^(1) for some
   finite k. This combines prior Claim 2 (binary input) with their rigorous bounds (10)–(11).
8. **[heuristic]** (Numerical evidence.) For that channel, joint multi-start L-BFGS on the LM dual over
   (Q^(k), s, a) returns exactly the product input Q_1^{⊗k} and the value 0.136874626041 nats for
   k = 1, 2, 3, 4 (50/300/300/60 starts). This matches Scarlett et al.'s grid search at k = 2. I
   **conjecture** [conjectural] that the smallest improving k is ≥ 5. The first rigorous lower bound
   (1/k)I_LM(Q^(k)) > 0.136900 at an explicit k would be a strong independent check of prior Claim 2. A
   proof that C_LM^(k) = C_LM^(1) for all k on this channel would refute it.
9. **[heuristic]** (Census.) On 300 random instances per row (|X| = 3, Gaussian scores), test (A) holds
   in 300/300 full-support instances for |Y| = 3 and for |Y| = 4. With each support entry kept
   independently with probability 0.6, (A) or the second test holds in only 159/300 (|Y| = 3) and
   215/300 (|Y| = 4). Numerically (B) never certified an instance beyond (A) ∪ (strict second test),
   consistent with Claim 4.

## Details

**Claim 1 (check of the prior attempt).** Steps re-derived:
- *Achievability and limit.* C_q ≥ R_LM^(k) for every k (Csiszár–Narayan) and superadditivity, so
  lim = sup. ✓
- *Reliability under perturbation.* Given x, Y' ~ ∏_i W_t(·|x_i) with W_t = (1−t)W + tV, and
  E_W[(dW_t^n/dW^n)²] = ∏_i (1 + t²χ²(V_{x_i}‖W_{x_i})) ≤ e^{nt²D}. By Cauchy–Schwarz,
  P_{W_t}(err|x) ≤ e^{nt²D/2}ε_x^{1/2}. Any z ≠ x with strictly larger score is an error under every
  tie rule. ✓
- *Bounding E G.* G := max_z [s(z,Y') − s(x,Y')] ≥ 0 and has bounded differences B given x. Hence
  Var(G|x) ≤ nB² (Doob martingale; Efron–Stein even gives nB²/2). Then (EG)² ≤ P(G>0)·E G² gives
  EG ≤ B(np/(1−p))^{1/2}. ✓
- *Drift.* The resampling coins and fresh draws are independent of (X, Y, Z), so
  E[s(Z,Y') − s(X,Y')] = (1−t)E ΣΔ_i + t Σ_i E⟨V_{X_i}, Δ_{X_iZ_i}⟩. The first term is ≥ 0 by LM
  feasibility (P̃_{XY} = law of (Z, Y)). The potentials cancel because Z and X have the same marginal
  (P̃_X = P_X). ✓
- *Injectivity and Fano.* u is injective on any code with maximal error < 1, since words with equal class
  sequences have a constant score difference and pessimistic ties make one of them always fail. The Fano
  step uses û = u(dec(Y)). ✓

*Repair (i).* In the second test the prior text says "Hence the scores tie almost surely". This needs
A(Z) = A(X) for A(w) = Σ_i a_{w_i}. In general only E A(Z) = E A(X) holds, and the event A(Z) < A(X)
cannot be controlled by Markov's inequality, because the gaps of A can be arbitrarily small. It is true
because the prior attempt passes to a constant-composition subcode, on which A is constant. With that
remark the step is complete: ΣΔ ≤ A(Z) − A(X) = 0 a.s. and E ΣΔ ≥ 0, so ΣΔ = 0 a.s. On strict-success
events this forces Z = X.

*Repair (ii).* B = 4 max|s| is valid but loose (2·range suffices).

*Claim 3 of the prior.* The LM dual (Merhav et al. form, (4) in Scarlett et al. 2015) gives lower
semicomputability. For the discontinuity example q = 1 + θ1{x=y} on BSC(1/4): θ > 0 gives the
minimum-distance (ML) decoder, and the pessimistic-tie error is at most twice the uniform-tie error.
θ = 0 makes every pair tie, so C_q = 0. ✓

The cited arXiv items 2609.28109 (Scarlett, Sept. 2026) and 2604.17964v2 (Molina–Guillén i Fàbregas,
Oct. 2026) exist; I fetched both abstract pages. No errors found in the prior Verification section either.
The problem has `lean_status: pending` and there is no paired `Problems/*.lean` statement mentioning
mismatch.

**Claim 2.** Run the prior argument with t = τ/√n. Average error ε gives maximal error 2ε on half the
messages. The largest type class keeps M' ≥ M/(2(n+1)^{|X|}) codewords. Then p is as stated and
t c E d_H(u(X), u(Z)) ≤ EG ≤ B(np/(1−p))^{1/2}, so (1/n)E d_H ≤ (B/(cτ))(p/(1−p))^{1/2}. The averaged
symbol error of û is therefore ≤ δ. Fano with concavity gives H(Z|Y) ≤ n[h(δ) + δ log|X|] for
δ ≤ 1/2. Every feasible LM law then has I ≥ log M' − n[h(δ) + δ log|X|], and Claim 2 follows. This is
only the prior proof with constants kept. It is not a strong converse, since p does not vanish for
fixed ε.

**Claim 3.** (A) is the LP: maximize c over V_x ∈ Δ(S_x), a ∈ ℝ^X, c ≤ 1, subject to
⟨V_x, Δ_{xz}⟩ − a_z + a_x − c·b_{xz} ≥ 0 with b_{xz} = 1{u(x) ≠ u(z)}. It is feasible (c very
negative) and bounded, so strong duality holds. If a witness Q as stated exists, weight the constraints
by Q(x,z) and sum. Potentials cancel by the circulation property, so
c·Q(b) ≤ Σ_x ⟨V_x, Σ_z Q(x,z)Δ_{xz}⟩ ≤ Σ_x max_{y∈S_x}(…) ≤ 0, i.e. c ≤ 0. Conversely, if the LP
optimum is ≤ 0, its dual optimum supplies such Q. The second test is a system of difference
constraints a_z − a_x ≥ m_{xz}, feasible iff no cycle has positive weight. (Same-class pairs force
equality and are consistent.)

**Claim 4.**
*Validity.* Let Y'_i = Y_i with probability 1 − t, and otherwise draw Y'_i ~ K_{X_i}(·|Y_i) with fresh
randomness. Given X = x, Y' is a product channel with letters (1−t)W(·|x_i) + t(W∘K)(·|x_i), supported
on S_{x_i}, so the χ² bound of Claim 1 holds with a finite D. Write the drift as
E[s(Z,Y') − s(X,Y')] = (1−t)EΣΔ_i + tΣ_i E⟨K_{X_i}(·|Y_i), Δ_{X_iZ_i}⟩
= t Σ_i E[⟨K⟩ + μΔ_i] + (1 − t − tμ)EΣΔ_i.
For any fixed real μ and large n, 1 − t − tμ ≥ 0 and EΣΔ ≥ 0. So the left side is
≥ t Σ_i E[a_{Z_i} − a_{X_i} + c·1{u(Z_i) ≠ g(X_i,Y_i)}] = tc·E#bad. The rest of the prior argument goes
through, with Fano applied to H(u(Z)|X, Y) once we know g ≡ u (below).

*g ≡ u is forced.* Put z = x: the left side is 0 and the right side is c·1{u(x) ≠ g(x,y)}, so
g(x,y) = u(x).

*Collapse.* Fix x and let w_x be a stationary distribution of the stochastic matrix K_x on S_x.
Multiplying the constraint at y by w_x(y) and summing gives
(1+μ)⟨w_x, Δ_{xz}⟩ ≥ a_z − a_x + c·b_{xz}.
- If μ > −1, then V_x := w_x satisfies (A) with potentials a/(1+μ) and margin c/(1+μ).
- If μ = −1, then 0 ≥ a_z − a_x + c·b_{xz}. Adding the (x,z) and (z,x) constraints of any off-class pair
  gives 0 ≥ 2c, a contradiction unless there is a single class.
- If μ < −1, take y* ∈ argmax_{S_x} Δ_{xz}. Then (K_xΔ_{xz})(y*) ≤ Δ_{xz}(y*), so
  (1+μ)Δ_{xz}(y*) ≥ a_z − a_x + c·b_{xz}. That is,
  max_{S_x} Δ_{xz} ≤ a'_z − a'_x − c'·b_{xz} with a' = a/|1+μ| and c' = c/|1+μ|: the strict second test.

Conversely, (A) is (B) with K_x(·|y) ≡ V_x and μ = 0, and the strict second test is (B) with
K = identity and μ < −1. (The strict second test also implies the prior's second test, whose conclusion
already covers it.)

**Claim 5.** (A) for W ⇒ (A) for W^{⊗k}: use V_x = ⊗_i V_{x_i} and A(x) = Σ_i a_{x_i}. Block classes
differ iff some coordinate classes differ, so the margin c survives. (A) fails for W ⇒ it fails for
W^{⊗k}: lift a witness Q to Q_k((x,w̄),(z,w̄)) = Q(x,z) with a fixed tail w̄. The tail contributes
Δ = 0, so the max-gain sum is unchanged; and off-class pairs stay off-class. The same lifting of a
positive cycle handles the second test. Claim 4 then transfers to (B).

**Claim 6.** Exact integer check (code: `dead_end_witness`):
- The circulation Q(0,2) = Q(2,0) = 1 has max-gain sum max(−1, 0) + (−1) = −1 ≤ 0, and the pair is
  off-class. By Claim 3, (A) fails.
- The cycle 0→1→0 has weight m_{01} + m_{10} = 1 + 1 = 2 > 0, so the second test fails, hence also its
  strict form.
- By Claims 4–5, so do (B) and all k-letter versions.

The precise obstruction ([heuristic] description) is as follows. The witness admits LM couplings in which
Z_i ≠ X_i only at positions with (X_i, Y_i) ∈ {(0,1), (1,0), (2,2)}. Each such position is either
"tied" (Δ = 0: z = 2 at an x-mismatch), "gaining" (+1) or "losing" (−1). No support-preserving
resampling moves the gain at x = 2 positions (S_2 = {2}) or improves the tie at x = 0. Near-ties paid
for by rare large wins are compatible with every averaged constraint the method produces.

**Claim 7.** Scarlett et al. (2015) prove 0.136874 ≤ C_LM ≤ 0.136900 nats, their (10). They also give an
achievable rate C_SC^(2) ≥ 0.137998 nats via superposition (equivalently Lapidoth's expurgated parallel
coding) on the two-letter product channel, their (11). Hence C_q ≥ 0.137998. For this channel
s_1 − s_0 = (0, log 0.5, log 1.36), S_0 = {0,1}, S_1 = {0,1,2}, so b = 0 > l = log 0.5. Prior Claim 2
therefore gives C_q = sup_k C_LM^(k), which is ≥ 0.137998 > 0.136900 ≥ C_LM^(1). I verified the (A)
certificate by hand: V_0 = δ_0, V_1 = δ_1, a_1 − a_0 = (log 0.5)/2, c = (log 2)/2.

**Claim 8.** Code: `code/klm_search.py` (seed 0). It maximizes the Merhav et al. dual jointly over a
softmax-parametrized Q^(k), s ≥ 0 and a(·), with analytic gradients. Output:

```
k=1 starts=50:  best (1/k) I_LM = 0.136874626041 nats; max|Q - Q1^(x)k| = 6.5e-09
k=2 starts=300: best (1/k) I_LM = 0.136874626041 nats; max|Q - Q1^(x)k| = 1.3e-08
k=3 starts=300: best (1/k) I_LM = 0.136874626041 nats; max|Q - Q1^(x)k| = 9.6e-09
k=4 starts=60:  best (1/k) I_LM = 0.136874626041 nats; max|Q - Q1^(x)k| = 8.3e-09
```

This establishes nothing rigorous: the landscape is non-concave in Q. Claim 2's constants also suggest
that a converse-driven improvement could need a very large k, since δ must be ≲ 10^{-3}.

**Claim 9.** Code: `code/resampling_reach.py` (seed 7; HiGHS LPs, floating point; tolerance c > 1e-7).
Output:

```
support density 1.0 |X|,|Y| = 3 3 : (A) 300  test0 0  (B) 300  (A)or(test0) 300  of 300
support density 1.0 |X|,|Y| = 3 4 : (A) 300  test0 0  (B) 300  (A)or(test0) 300  of 300
support density 0.6 |X|,|Y| = 3 3 : (A) 143  test0 16  (B) 144  (A)or(test0) 159  of 300
support density 0.6 |X|,|Y| = 3 4 : (A) 208  test0 7  (B) 209  (A)or(test0) 215  of 300
```

The script asserts (B) ⇒ (A) ∨ test0 on every instance. The single (B)-but-not-(A) instance is a strict
second-test instance, as Claim 4 predicts. The full-support rows sanity-check prior Claim 2.

## Verification

- All proofs above are by me. They have not been independently reviewed, and no Lean was run (per the
  task constraints).
- Claim 6 is an exact integer computation.
- Claims 8–9 are floating-point numerical evidence only.
- I verified Claim 7's inputs against the text of arXiv:1508.02374 (arXiv version whose draft is dated "September 10, 2021"
  draft): (9), (10), (11), the k = 2 grid-search remark, and Q ≈ [0.75597, 0.24403].
- Prior Claims 1–3: independently re-derived (Claim 1 above); status suggestion for
  `2026-12-12-codex-new-r1-a.md`: still `unverified`, but a second reader found no error.

## Dead ends

- **Output kernels depending on y, multipliers on the LM constraint, flexible good sets.** All collapse
  to (A) or the strict second test (Claim 4). The y-dependence averages out through a stationary
  distribution of K_x.
- **Blocking (certificates on W^{⊗k}).** No gain (Claim 5): witnesses lift with a frozen tail.
- **Hybrid certificate.** Ask for drift on some off-class pairs and potential domination (no gain) on the
  rest. The drift bound gives o(n) drift coordinates, and the LM constraint then gives o(n) total
  "strict loss", but coordinates with exact local ties remain unconstrained. With
  ΣΔ < 0 on typical events, no global tie forces Z = X. Obstruction: near-ties paid for by
  rare large wins.
- **Perturbations depending on Z.** These would break the χ² control: Y' | X is no longer a fixed
  product law, and an adversarial O(√n)-letter change can push a reliable code into its near-tie error
  set. Only random, Z-independent perturbations are controlled.
- **Strong converse via resampling.** For fixed ε, p = e^{τ²D/2}(2ε)^{1/2} does not vanish, so the
  Fano term stays Θ(1).
- **Explicit multi-letter LM improvement for the Scarlett et al. channel at k ≤ 4.** Not found (Claim 8).

## Novelty check

- Searched (web, Dec 2026): "mismatch capacity multi-letter LM rate tight Csiszár–Narayan conjecture
  proof full support channel", and the arXiv pages of 1805.10695 (Somekh-Baruch, converse theorems:
  margin capacity = C^(∞), soft converse), 2604.17964v2 (Molina–Guillén i Fàbregas, Oct. 2026) and
  2609.28109 (Scarlett, Sept. 2026).
- Molina–Guillén i Fàbregas (v2, introduction) list the deterministic Csiszár–Narayan conjecture as
  known only for ML-equivalent metrics, binary-input binary-output channels, erasures-only decoding
  and constant-margin decoding. They prove the stochastic-decoding analogue. So prior Claims 1–2 (full
  support and binary input) are, as far as I can tell, not in the literature. This is not my priority
  claim; that result belongs to the 2026-12-12 attempt.
- Claims 3–6 concern the reach of that specific new method, so they are new by construction.
- Claim 7's inequality uses only published bounds plus prior Claim 2. Scarlett et al. explicitly leave
  open whether C_LM^(k) > C_LM for some k > 2.
- I did not read the journal version of Somekh-Baruch (2022, multicast upper bound) or of Asadi
  Kangarshahi–Guillén i Fàbregas (2021); nothing here depends on them.

## What remains open

- The concrete formal target for positive metrics when supports are sparse, e.g. the ternary example of
  Claim 6. This needs an idea beyond Z-independent support-preserving perturbations, or a
  counterexample built from near-ties.
- Metrics with zeros.
- An explicit, certified k with C_LM^(k) > C_LM^(1) on the Scarlett et al. channel.

## References

- Prior attempt: `attempts/mismatched-decoding-capacity/2026-12-12-codex-new-r1-a.md` (checked; extended).
- I. Csiszár and P. Narayan, "Channel capacity for a given decoding metric," IEEE Trans. Inf. Theory,
  vol. 41, no. 1, 1995.
- J. Scarlett, A. Somekh-Baruch, A. Martinez, A. Guillén i Fàbregas, "A counter-example to the
  mismatched decoding converse for binary-input discrete memoryless channels," IEEE Trans. Inf. Theory,
  vol. 61, no. 10, 2015; arXiv:1508.02374 (eqs. (4), (9)–(13) and the "Other Achievable Rates"
  paragraph).
- A. Somekh-Baruch, "Converse theorems for the DMC with mismatched decoding," IEEE Trans. Inf. Theory,
  2018; arXiv:1805.10695 (abstract).
- F. Molina and A. Guillén i Fàbregas, "Mismatch capacity under stochastic decoding," arXiv:2604.17964v2,
  2026 (introduction, Theorem 4).
- J. Scarlett, "Diagnosing the refuted mismatched decoding converse for binary-input channels,"
  arXiv:2609.28109, 2026 (abstract).
- J. Scarlett, A. Guillén i Fàbregas, A. Somekh-Baruch, A. Martinez, "Information-theoretic foundations
  of mismatched decoding," Found. Trends Commun. Inf. Theory, 2020 (background).
- Code: `attempts/mismatched-decoding-capacity/code/resampling_reach.py`,
  `attempts/mismatched-decoding-capacity/code/klm_search.py`.

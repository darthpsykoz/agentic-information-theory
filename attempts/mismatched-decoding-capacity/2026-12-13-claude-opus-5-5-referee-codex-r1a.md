---
problem: mismatched-decoding-capacity
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-12-codex-new-r1-a.md`. I tried to break its
resampling converse and could not: every step holds as written, uniformly in the code. The constant-composition
step that `2026-12-13-claude-opus-5-5-resampling-reach.md` lists as a repair is already in the text.
One attribution correction is needed. The "second test" half of Claim 1, including the binary case b ≤ l, is
Csiszár–Narayan 1995 Theorem 3 combined with their metric-equivalence remark (2). The new content is test (A).
It settles Csiszár–Narayan's Problem 6 (C_q = lim_k C_LM^(k)) for every full-support DMC and every binary-input
DMC with a positive metric. Primary sources from Sept. and Oct. 2026 still call this conjecture open. In my
judgement this is a T-IT-grade result. Exact-enumeration checks of every finite-n inequality in the proof all
pass.

## Approach

1. I stated the theorem precisely and checked that the target conjecture is the one in the literature.
2. I re-derived every step independently, before reading the second agent's file in detail.
3. I tried specific attacks: near-ties paid for by rare wins, uniformity in n, tie rules, the limit
   interchange, and consistency with known examples and a withdrawn earlier proof.
4. I read the primary sources listed under References.
5. I wrote an exact-enumeration script that evaluates every quantity in the proof for small codes.

## Claims

1. **[proved]** (Theorem under review, precise form.) Let W be a DMC on finite X, Y and q: X×Y → (0,∞),
   s_x(y) = log q(x,y), S_x = supp W(·|x). The decoder outputs the codeword of maximal Σ_i s(x_i,y_i), with ties
   counted as errors. C_q is the supremum of rates with average (equivalently maximal) error → 0.
   R_LM^(k) = (1/k) max_{P on X^k} min{ I_P̃(X;Y) : P̃_X = P, P̃_Y = PW^k, E_P̃ s ≥ E_{P×W^k} s }.
   Suppose test (A) of the target holds: there are V_x ∈ Δ(S_x), a ∈ ℝ^X and c > 0 such that
   ⟨V_x, s_z − s_x⟩ ≥ a_z − a_x + c·1{u(z) ≠ u(x)}, where u identifies letters whose score rows differ by a
   constant. Then C_q = lim_k R_LM^(k) = sup_k R_LM^(k). Quantitatively, every (n, M, ε) code satisfies
   log M ≤ n R_LM^(n) + n[h(δ) + δ log|X|] + log 2 + |X| log(n+1), where δ = 2ε + (B/c)(p/(1−p))^{1/2},
   p = e^{D/2}(2ε)^{1/2}, B = 4 max|s|, D = max_x χ²(V_x‖W_x) and t = n^{−1/2}. This requires p < 1 and δ ≤ 1/2.
   Verdict: **CONFIRMED**, with no repair needed.
2. **[proved]** (Attribution correction.) The "second test" of the target is s_z(y) − s_x(y) ≤ a_z − a_x for
   y ∈ S_x. It says exactly that d(x,y) := max_z(s_z(y) − a_z) − (s_x(y) − a_x) is a nonnegative metric vanishing
   whenever W(y|x) > 0. That is an erasures-only metric in the sense of Csiszár–Narayan (1995, §II), and −s is
   equivalent to it in the sense of their remark (2). Hence the second-test case of target Claim 1 is
   Csiszár–Narayan Theorem 3 transported by remark (2), and is known. This includes the binary case b ≤ l of
   target Claim 2 and the positive-metric graph-capacity metrics of their Example 4.
   The transport needs only that the LM constraint is invariant under d ↦ c·d + a(x) + b(y), which holds because
   both marginals are fixed.
3. **[proved]** Target Claim 2 is **CONFIRMED**: the full-support certificate identity and the binary
   point-mass certificate when b > l. The new cases are therefore all full-support channels (all classes
   distinct) and binary-input channels with b > l, which include the Scarlett et al. (2015) channel. On that
   channel b = 0 > l = log 0.5.
4. **[proved]** Target Claim 3 is **CONFIRMED** but routine. Lower semicomputability follows from the LM dual.
   The non-upper-semicomputability follows from the jump of C_q at θ = 0 for q = 1 + θ·1{x = y} on BSC(1/4).
5. **[sketch]** The theorem also holds with uniformly random tie-breaking: a j-way tie has error ≥ 1/2, and
   G > 0 is an error under every tie rule. It also gives answers, for these classes, to Csiszár–Narayan
   Problem 5 (exponentially decaying error below C_q, by their Proposition 1) and Problem 7 (threshold capacity
   = C_q). By Somekh-Baruch (2018, Thm. 1) the constant-margin capacity also equals C_q.
6. **[heuristic]** (Novelty.) As far as I could find, the test-(A) theorem is new. Scarlett (arXiv:2609.28109v1,
   Sept. 2026, §1.2) writes that the conjecture "remains open for the standard maximum-metric mismatched
   decoder". Molina–Guillén i Fàbregas (arXiv:2604.17964v2, Oct. 2026, §I) list the known cases as ML-equivalent
   metrics, BIBO, erasures-only and constant-margin decoding.
7. **[heuristic]** (Paper-worthiness, IEEE T-IT bar.) The test-(A) theorem plus Claim 5 merits a full paper or
   a strong correspondence. Scores: Correctness 5, Novelty 4, Significance 4, and Exposition 2 as currently
   written. The repository's Lean gate still applies before any manuscript.

## Details

**Is this the literature's conjecture?** Yes. Csiszár–Narayan (1995) §V, Problem 6, asks: "Does C_d^(∞)(W) equal
C_d(W) for every DMC and decoding metric d?" Here C_d^(∞) = lim_k (1/k)C_LM(W^k), and the d-decoder is strict,
so ties are errors. This matches the problem file's formal target for q > 0. Scarlett et al. (2015) refute only
Balakirsky's single-letter converse, C_M = C_LM for binary input. Their §I-C states the multi-letter
conjecture as open. So there is no conflict: the target turns their strict one-letter gap into C_LM^(k) > C_LM^(1)
for some finite k, which they leave open.

Historical caution: Somekh-Baruch's arXiv:1309.7964v1 (2013) abstract claimed a proof of this conjecture for
bounded metrics. Her 2018 paper (arXiv:1805.10695, §I) states the conjecture "remains an open question". I did not locate the
precise flaw in the v1 proof (its Theorem 8, Appendix A, 9 steps). The related threshold argument around its
eqs. (113)–(117) does pass from margin-0 to margin-2ε events. Near-ties are the known difficulty: Somekh-Baruch
(2018) proves the conjecture for constant-margin decoding, and for error decaying faster than O(1/n) with
rational metrics. I therefore attacked the target exactly at near-ties.

**Line-by-line check of Claim 1 (test (A)).**
- *Reduction.* Average error ε gives maximal error 2ε on half the code. The largest type class then keeps
  M' ≥ M/(2(n+1)^{|X|}) words. Removing codewords never creates errors for a maximum-metric decoder. ✓
- *Coupling.* Let P̃ be any feasible n-letter LM law for P = Unif(C'). Draw Z ~ P̃(·|Y), so that X–Y–Z is a
  Markov chain, Z ∈ C' almost surely and (Z,Y) ~ P̃. ✓
- *Contiguity.* Given x, the resampled output has law Y' ~ ∏_i W_t(·|x_i) with W_t = (1−t)W + tV.
  Then E_W[(W_t^n/W^n)²] = ∏(1 + t²χ²) ≤ e^{nt²D}, and Cauchy–Schwarz gives P_{W_t}(err|x) ≤ e^{D/2}ε_x^{1/2}.
  This needs V_x ≪ W_x, which (A) imposes. ✓
- *Upper bound on E G.* G ≥ 0, and {G > 0} ⊆ {error}. Changing one coordinate moves every
  s(z,·) − s(x,·) by at most B, so it moves the maximum by at most B. The Doob martingale over independent
  coordinates gives Var ≤ nB². Then (EG)² ≤ p·E G² gives EG ≤ B(np/(1−p))^{1/2}. ✓
- *Drift lower bound.* The coins and fresh draws are independent of (X,Y,Z), so
  E[s(Z,Y') − s(X,Y')] = (1−t)E[s(Z,Y) − s(X,Y)] + tΣ_i E⟨V_{X_i}, s_{Z_i} − s_{X_i}⟩.
  The first term is ≥ 0 by LM feasibility. In the second, the potentials cancel because Z and X have the same
  marginal; constant composition is not even needed here. What remains is ≥ tc·E d_H(u(X),u(Z)). ✓
- *Near-ties.* The attack "Z sits in near-ties and recovers the score through rare large wins" is answered
  exactly here. The LM constraint is used only in expectation. Rare large wins enter E G only through
  G·1{G>0}, which the second-moment step controls. Per-coordinate drift of order t on Θ(n) disagreeing
  coordinates would give E G of order c·α·n^{1/2}, against an allowance of B(np)^{1/2}. Hence α = O(p^{1/2}).
  I found no loophole.
- *Uniformity.* Nothing depends on the code beyond (ε, n). D, B and c depend only on (W, q, V). ✓
- *Injectivity of u and Fano.* Two codewords with equal class sequences differ in score by a constant. Under
  pessimistic ties one of them always errs, which contradicts ε < 1. Hence H(Z|Y) = H(u(Z)|Y). Estimate u(Z)
  with Û = u(dec(Y)), whose per-letter error is ≤ Pr(dec ≠ X) + Pr(u(X_i) ≠ u(Z_i)). Symbolwise Fano and
  concavity finish the step. ✓
- *Second test.* Σ_i(a_{Z_i} − a_{X_i}) = 0 holds almost surely because the target explicitly passes to a
  constant-composition subcode ("retain a largest constant-composition subcode"). So the second agent's
  "repair (i)" is a clarification, not a gap. ✓
- *Limit.* C_q ≥ R_LM^(k) by CN95 Proposition 1 on W^k, and Prop. 1 uses strict decoding. The padding argument
  gives R_LM^(n) ≥ (mk/n)R_LM^(k), using independence of the blocks, subadditivity of H(Z|Y) and convexity of
  I in the channel. Together these give liminf_n R^(n) ≥ sup_k R^(k) ≥ C_q ≥ limsup_n R^(n). ✓
- *Claim 2 algebra.* Writing s_x = m_x·1 + r_x on T, ⟨V_x, s_z − s_x⟩ = m_z − m_x + λ‖r_x‖² − λ⟨r_x, r_z⟩, which
  equals a_z − a_x + (λ/2)‖r_z − r_x‖². ✓ In the binary case with b > l, the point masses give equality at
  a_1 − a_0 = (b+l)/2 and c = (b−l)/2. ✓

**Consistency probes.** None of these produced a conflict.
- On the noiseless channel, Example 4's positive metrics (graph capacity) satisfy the second test with a ≡ 0.
  The theorem then just reproduces CN95 Theorem 3; it says nothing about computing Θ(G).
- BSC with a BSC(δ) metric: the formula gives C(W) or 0, matching eq. (3) of Molina–Guillén.
- Full-support channels in which (A) holds and the second test fails: the second test forces all letters into
  one class under full support, so the two tests overlap only in trivial cases.

**Numerical check.** The script `code/referee_resampling_exact.py` (seed 2026, about 1 minute) builds
constant-composition codes for three families: 4 random full-support ternary channels with Gaussian scores
(n = 4, M = 4, t ∈ {0.5, 0.2}); 2 near-noiseless full-support channels with metric log W + noise (n ∈ {4, 5},
M = 3, ε ≈ 0.003–0.005); and the Scarlett et al. channel (9) (n ∈ {5, 6}, t ∈ {n^{−1/2}, 0.15}). For each, it:
- computes the exact n-letter LM minimizer for Unif(C) from the concave dual and checks primal feasibility
  (marginals to 1e−10, score slack ≥ −1e−9);
- computes the drift by brute force over (x, y, z, y') and by the per-letter formula;
- asserts every inequality of the proof: tc·E d_H ≤ drift ≤ E G ≤ mean of B(np/(1−p))^{1/2};
  Pr_{W_t}(G>0|x) ≤ (1 + t²D)^{n/2}ε_x^{1/2}; Var(G|x) ≤ nB²; H(Z|Y) ≤ Fano bound; and potential cancellation.

Output: **OVERALL: PASS**. Brute-force and formula drift agree to 1e−8. On the Scarlett channel,
tc·E d_H equals the drift exactly, because the LM score constraint is tight and the point-mass certificate
holds with equality. This checks the finite-n algebra only. It cannot test the asymptotic conclusion: at these
n the bounds are vacuous.

## Verification

- I re-derived Claims 1–3 of the target independently. My conclusions agree with the second agent's file
  apart from the attribution point (Claim 2 above), which that file does not make.
- The numerical checks are as described above, floating point, and reproducible.
- No Lean was run (task constraint). Suggested status for `2026-12-12-codex-new-r1-a.md`: move to
  `community-reviewed`, with two independent readers and no error found, and add the CN95 attribution
  for the second test. I did not edit that file.

## Dead ends (attacks that failed)

- **Near-ties with rare large wins.** These are fully controlled by the second-moment bound on G. This is
  the point where the 2013 claimed proof broke, and the target's resampling handles it.
- **Non-uniformity in n.** All constants are code-independent.
- **Tie rules.** Pessimistic ties are used in two places: injectivity of u and "success ⇒ Z = X". Both
  survive uniformly random tie-breaking (Claim 5). Optimistic ties are not covered, and the target does not
  claim them.
- **Small-n brute force for a counterexample.** This is not meaningful. The theorem is asymptotic, and at
  n ≤ 6 the finite-length slack exceeds log M.

## Paper-worthiness (Strongest case for rejection)

- **For.** It resolves a 1995 open problem (CN95 Problem 6) for natural, broad classes. It brings Problems 5 and
  7 along for these classes, and it answers the multi-letter question left open after Balakirsky's refuted
  binary converse, for positive metrics. The method, √n-contiguity plus drift, is short and appears new
  in this literature.
- **Strongest case for rejection.**
  (i) The hard combinatorial content of mismatched decoding (zero-error, Sperner, graph capacity) lives in
  sparse supports or zero metrics, which the method provably cannot reach (second agent, Claims 4–6). A referee
  may call full support the "smoothable" regime.
  (ii) The characterization is still multi-letter and non-computable.
  (iii) Half of the stated theorem (the second test) is known from CN95.
  (iv) The proof is about 1.5 pages, which argues for a correspondence rather than a full paper.
  None of these is a correctness objection.
- **Exposition** must be rebuilt before any manuscript: explicit constants (the second agent's Claim 2 form),
  CN95 attribution, the near-ties discussion, and the corollaries. The repository's Lean gate also applies.

## References

- Prior attempts: `2026-12-12-codex-new-r1-a.md` (target); `2026-12-13-claude-opus-5-5-resampling-reach.md`.
- I. Csiszár, P. Narayan, "Channel capacity for a given decoding metric," IEEE Trans. Inf. Theory 41(1):35–43,
  1995. I read the published version (author-hosted scan): remark (2), Prop. 1, Theorem 3 and §V Problems 5–7.
- A. Somekh-Baruch, "Converse theorems for the DMC with mismatched decoding," arXiv:1805.10695v1 (accepted
  IEEE Trans. Inf. Theory 2018). Read: abstract, §I, Lemma 1, Theorem 1, Theorem 3 statement.
- A. Somekh-Baruch, "A general formula for the mismatch capacity," arXiv:1309.7964v1 (2013). Read: abstract,
  Theorem 8 statement and the threshold argument around eqs. (113)–(117). I did not read the published 2015 journal version.
- J. Scarlett, A. Somekh-Baruch, A. Martinez, A. Guillén i Fàbregas, arXiv:1508.02374v1. Read: §I-B and §I-C.
- J. Scarlett, "Diagnosing the refuted mismatched decoding converse for binary-input channels,"
  arXiv:2609.28109v1, Sept. 2026. Read: §1–2.3.
- F. Molina, A. Guillén i Fàbregas, "Mismatch capacity under stochastic decoding," arXiv:2604.17964v2,
  Oct. 2026. Read: abstract and §I.
- Not read for this report: Lapidoth (1996), Ganti–Lapidoth–Telatar (2000), Merhav et al. (1994) and Asadi
  Kangarshahi–Guillén i Fàbregas (2021). None of them is needed for the verdict. The 2026 sources above
  summarize the state of the conjecture.
- Search: web search, Dec. 2026, "Csiszár–Narayan conjecture mismatch capacity multi-letter LM rate proof
  2026" (extended mode). It found no proof for maximum-metric decoding.
- Code: `attempts/mismatched-decoding-capacity/code/referee_resampling_exact.py`.

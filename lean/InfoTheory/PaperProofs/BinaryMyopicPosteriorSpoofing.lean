import Mathlib

/-!
# Posterior spoofing against stochastic codes on the binary myopic channel

A jammer observes `z`, a BSC(q) image of the transmitted codeword `x = c a` (label `a`
drawn from an arbitrary prior `π` over codeword labels, so stochastic encoders are
covered: a label is a pair (message, private key)). The jammer samples a label `b`
from the posterior `P(b | z)` and, if `d(z, c b) ≤ t`, flips `z ⊕ c b`, so that the
receiver sees `c a ⊕ z ⊕ c b`, a word symmetric in `a` and `b`.

`spoof_core` is the abstract exchangeability inequality and `posterior_spoof_bound`
its instantiation: for every decoder, twice the attack's error is at least the mass of
the event "both labels lie within distance `t` of `z` and carry different messages".
All sums are finite and unnormalised, so no probability library is needed.
-/

namespace InfoTheory.PaperProofs.BinaryMyopicPosteriorSpoofing

open Finset

/-- Abstract spoofing inequality: a weight symmetric in the two labels, an event
symmetric in them, and an output symmetric on that event force any decoder to err
on at least half of the mass of the event where the two labels carry different
messages. -/
theorem spoof_core {Ω ι μ Y : Type*} [Fintype Ω] [Fintype ι] [DecidableEq μ]
    (J : Ω → ι → ι → ℝ) (hJ0 : ∀ z a b, 0 ≤ J z a b)
    (hJs : ∀ z a b, J z a b = J z b a)
    (ok : Ω → ι → ι → Prop) [∀ z a b, Decidable (ok z a b)]
    (hok : ∀ z a b, ok z a b → ok z b a)
    (y : Ω → ι → ι → Y) (hy : ∀ z a b, ok z a b → y z a b = y z b a)
    (msg : ι → μ) (dec : Y → μ) :
    (∑ z, ∑ a, ∑ b, J z a b * (if ok z a b ∧ msg a ≠ msg b then (1 : ℝ) else 0))
      ≤ 2 * ∑ z, ∑ a, ∑ b,
          J z a b * (if dec (y z a b) ≠ msg a then (1 : ℝ) else 0) := by
  -- error indicator for the true label and for the spoofed label on the event
  set E1 : ℝ := ∑ z, ∑ a, ∑ b,
    J z a b * (if dec (y z a b) ≠ msg a then (1 : ℝ) else 0) with hE1
  set E2 : ℝ := ∑ z, ∑ a, ∑ b,
    J z a b * (if ok z a b ∧ dec (y z a b) ≠ msg b then (1 : ℝ) else 0) with hE2
  have step1 : (∑ z, ∑ a, ∑ b,
      J z a b * (if ok z a b ∧ msg a ≠ msg b then (1 : ℝ) else 0)) ≤ E1 + E2 := by
    rw [hE1, hE2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have h0 := hJ0 z a b
    by_cases hk : ok z a b
    · by_cases hm : msg a = msg b
      · simp only [hk, hm, ne_eq, not_true_eq_false, and_false, ite_false, mul_zero]
        split_ifs <;> nlinarith
      · by_cases hd : dec (y z a b) = msg a
        · simp [hk, hm, hd]
        · simp [hk, hm, hd]
          split_ifs <;> nlinarith
    · simp only [hk, false_and, ite_false, mul_zero, add_zero]
      split_ifs <;> nlinarith
  have step2 : E2 ≤ E1 := by
    rw [hE1, hE2]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    refine Finset.sum_le_sum fun b _ => ?_
    -- the swapped term is `J z b a * [ok z b a ∧ dec (y z b a) ≠ msg a]`
    rw [hJs z b a]
    have h0 := hJ0 z a b
    by_cases hk : ok z b a
    · have hk' : ok z a b := hok z b a hk
      rw [hy z b a hk]
      simp only [hk, true_and]
      split_ifs <;> nlinarith
    · simp only [hk, false_and, ite_false, mul_zero]
      split_ifs <;> nlinarith
  linarith

/-- Hamming distance on `Fin n → Bool`. -/
def hamming {n : ℕ} (x z : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ z i).card

lemma hamming_comm {n : ℕ} (x z : Fin n → Bool) : hamming x z = hamming z x := by
  unfold hamming
  congr 1
  ext i
  simp [eq_comm]

/-- BSC(q)^n transition weight `q^d (1-q)^(n-d)`. -/
noncomputable def bsc {n : ℕ} (q : ℝ) (x z : Fin n → Bool) : ℝ :=
  q ^ hamming x z * (1 - q) ^ (n - hamming x z)

lemma bsc_nonneg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x z : Fin n → Bool) :
    0 ≤ bsc q x z := by
  unfold bsc
  exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)

variable {n : ℕ} {ι μ : Type*} [Fintype ι] [DecidableEq μ]

/-- Unnormalised law of the jammer's observation. -/
noncomputable def pZ (π : ι → ℝ) (c : ι → Fin n → Bool) (q : ℝ) (z : Fin n → Bool) : ℝ :=
  ∑ a, π a * bsc q (c a) z

/-- Joint weight of (observation `z`, true label `a`, posterior-sampled label `b`):
`P(a, z) · P(b | z)`. -/
noncomputable def jointW (π : ι → ℝ) (c : ι → Fin n → Bool) (q : ℝ)
    (z : Fin n → Bool) (a b : ι) : ℝ :=
  π a * bsc q (c a) z * (π b * bsc q (c b) z / pZ π c q z)

/-- The jammer's error vector: `z ⊕ c b` when it has weight at most `t`, else zero. -/
def attackErr (c : ι → Fin n → Bool) (t : ℕ) (z : Fin n → Bool) (b : ι) :
    Fin n → Bool :=
  fun i => if hamming z (c b) ≤ t then xor (z i) (c b i) else false

/-- Bob's received word under the posterior-spoofing attack. -/
def received (c : ι → Fin n → Bool) (t : ℕ) (z : Fin n → Bool) (a b : ι) :
    Fin n → Bool :=
  fun i => xor (c a i) (attackErr c t z b i)

omit [Fintype ι] in
/-- The attack respects the weight budget `t`. -/
theorem attackErr_weight (c : ι → Fin n → Bool) (t : ℕ) (z : Fin n → Bool) (b : ι) :
    (Finset.univ.filter fun i => attackErr c t z b i = true).card ≤ t := by
  by_cases h : hamming z (c b) ≤ t
  · refine le_trans (le_of_eq ?_) h
    unfold hamming
    congr 1
    ext i
    simp only [attackErr, h, ite_true, Finset.mem_filter, Finset.mem_univ, true_and]
    cases z i <;> cases c b i <;> simp
  · simp [attackErr, h]

/-- Error of the posterior-spoofing attack against decoder `dec`, weighted by the
prior `π` (normalised when `∑ π = 1`, `0 < q < 1`). -/
noncomputable def attackError (π : ι → ℝ) (c : ι → Fin n → Bool) (msg : ι → μ) (q : ℝ)
    (t : ℕ) (dec : (Fin n → Bool) → μ) : ℝ :=
  ∑ z, ∑ a, ∑ b, jointW π c q z a b *
    (if dec (received c t z a b) ≠ msg a then (1 : ℝ) else 0)

/-- **Posterior spoofing bound.** For any stochastic binary code (labels `ι` with prior
`π`, codewords `c`, messages `msg`), any `0 ≤ q ≤ 1`, any budget `t` and any decoder,
the posterior-spoofing attack (which flips at most `t` bits) has error at least half
the mass of `{d(z, x) ≤ t, d(z, x') ≤ t, m ≠ m'}`, where `(x, x')` is the true and
the posterior-resampled codeword. -/
theorem posterior_spoof_bound (π : ι → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (c : ι → Fin n → Bool) (msg : ι → μ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (t : ℕ) (dec : (Fin n → Bool) → μ) :
    (∑ z, ∑ a, ∑ b, jointW π c q z a b *
      (if (hamming z (c a) ≤ t ∧ hamming z (c b) ≤ t) ∧ msg a ≠ msg b
        then (1 : ℝ) else 0))
      ≤ 2 * attackError π c msg q t dec := by
  have hJ0 : ∀ z a b, 0 ≤ jointW π c q z a b := by
    intro z a b
    have hp : 0 ≤ pZ π c q z :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hπ a) (bsc_nonneg hq0 hq1 _ _)
    unfold jointW
    exact mul_nonneg (mul_nonneg (hπ a) (bsc_nonneg hq0 hq1 _ _))
      (div_nonneg (mul_nonneg (hπ b) (bsc_nonneg hq0 hq1 _ _)) hp)
  have hJs : ∀ z a b, jointW π c q z a b = jointW π c q z b a := by
    intro z a b
    unfold jointW
    ring
  have hy : ∀ z a b, (hamming z (c a) ≤ t ∧ hamming z (c b) ≤ t) →
      received c t z a b = received c t z b a := by
    intro z a b h
    funext i
    simp only [received, attackErr, h.1, h.2, ite_true]
    cases c a i <;> cases z i <;> cases c b i <;> rfl
  exact spoof_core (jointW π c q) hJ0 hJs
    (fun z a b => hamming z (c a) ≤ t ∧ hamming z (c b) ≤ t)
    (fun z a b h => ⟨h.2, h.1⟩) (received c t) hy msg dec

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.BinaryMyopicPosteriorSpoofing
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "no theorems found in {ns}"

end InfoTheory.PaperProofs.BinaryMyopicPosteriorSpoofing

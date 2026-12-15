import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.LessNoisy
import Mathlib.Probability.Moments.Variance

/-! Operational codewords and power enforcement for the coherent fading
broadcast channel in Theorem 3. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The coherent outputs of two receivers across a block. Each receiver
observes both the fading coefficient and the corresponding noisy symbol. -/
noncomputable def fadingBroadcastBlockLaw {n : ℕ} (μ₁ μ₂ : Measure ℂ)
    (x : Fin n → ℂ) : Measure ((Fin n → CoherentOutput) × (Fin n → CoherentOutput)) :=
  (Measure.pi fun i => fadingReceiverKernel μ₁ (x i)).prod
    (Measure.pi fun i => fadingReceiverKernel μ₂ (x i))

instance {n : ℕ} (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (x : Fin n → ℂ) : IsProbabilityMeasure (fadingBroadcastBlockLaw μ₁ μ₂ x) := by
  unfold fadingBroadcastBlockLaw
  infer_instance

/-- A deterministic encoder and two measurable private-message decoders. -/
structure FadingBroadcastCode (n M₁ M₂ : ℕ) where
  encode : Fin M₁ × Fin M₂ → Fin n → ℂ
  decode₁ : (Fin n → CoherentOutput) → Fin M₁
  decode₂ : (Fin n → CoherentOutput) → Fin M₂
  measurable_decode₁ : Measurable decode₁
  measurable_decode₂ : Measurable decode₂

/-- The squared energy of one word. The printed per-word average cap is
equivalently this total energy bounded by `n * P` for `n > 0`. -/
noncomputable def fadingWordEnergy {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  ∑ i, ‖x i‖ ^ 2

theorem fadingWordEnergy_measurable (n : ℕ) : Measurable (fadingWordEnergy (n := n)) := by
  unfold fadingWordEnergy
  fun_prop

/-- Joint decoding error conditional on the transmitted pair of messages. -/
noncomputable def FadingBroadcastCode.errorAt {n M₁ M₂ : ℕ}
    (C : FadingBroadcastCode n M₁ M₂) (μ₁ μ₂ : Measure ℂ) (m : Fin M₁ × Fin M₂) : ℝ :=
  (fadingBroadcastBlockLaw μ₁ μ₂ (C.encode m)
    {y | C.decode₁ y.1 ≠ m.1 ∨ C.decode₂ y.2 ≠ m.2}).toReal

/-- Error under independent uniform private messages. -/
noncomputable def FadingBroadcastCode.averageError {n M₁ M₂ : ℕ}
    (C : FadingBroadcastCode n M₁ M₂) (μ₁ μ₂ : Measure ℂ) : ℝ :=
  (∑ m, C.errorAt μ₁ μ₂ m) / (M₁ * M₂ : ℕ)

/-- Fraction of encoder inputs whose words violate the block power cap. -/
noncomputable def FadingBroadcastCode.powerOutage {n M₁ M₂ : ℕ}
    (C : FadingBroadcastCode n M₁ M₂) (P : ℝ) : ℝ :=
  (∑ m, if (n : ℝ)*P < fadingWordEnergy (C.encode m) then (1 : ℝ) else 0) / (M₁ * M₂ : ℕ)

/-- Replace precisely the over-budget words by zero, retaining the two
original decoding maps. -/
noncomputable def FadingBroadcastCode.enforcePower {n M₁ M₂ : ℕ}
    (C : FadingBroadcastCode n M₁ M₂) (P : ℝ) : FadingBroadcastCode n M₁ M₂ :=
  { C with encode := fun m => if fadingWordEnergy (C.encode m) ≤ (n : ℝ)*P then C.encode m else 0 }

theorem FadingBroadcastCode.enforcePower_word_bound {n M₁ M₂ : ℕ}
    (C : FadingBroadcastCode n M₁ M₂) {P : ℝ} (hP : 0 ≤ P) (m : Fin M₁ × Fin M₂) :
    fadingWordEnergy ((C.enforcePower P).encode m) ≤ (n : ℝ)*P := by
  change fadingWordEnergy (if fadingWordEnergy (C.encode m) ≤ (n : ℝ)*P then C.encode m else 0) ≤ _
  split_ifs with h
  · exact h
  · simpa [fadingWordEnergy] using mul_nonneg (Nat.cast_nonneg n) hP

/-- The new error is bounded by the old error plus the actual probability
that the selected message word was changed. It uses the same coherent
product channel and the same decoders for both codes. -/
theorem FadingBroadcastCode.enforcePower_averageError_le {n M₁ M₂ : ℕ}
    (C : FadingBroadcastCode n M₁ M₂) (P : ℝ) (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    (C.enforcePower P).averageError μ₁ μ₂ ≤ C.averageError μ₁ μ₂ + C.powerOutage P := by
  unfold averageError powerOutage
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro m _
  by_cases hg : fadingWordEnergy (C.encode m) ≤ (n : ℝ)*P
  · unfold errorAt enforcePower
    simp [hg, not_lt.mpr hg]
  · have hbad : (n : ℝ)*P < fadingWordEnergy (C.encode m) := lt_of_not_ge hg
    have he : (C.enforcePower P).errorAt μ₁ μ₂ m ≤ 1 := by
      unfold errorAt
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (show _ ≤ 1 by
        rw [← measure_univ (μ := fadingBroadcastBlockLaw μ₁ μ₂ ((C.enforcePower P).encode m))]
        exact measure_mono (subset_univ _))
    have hnn : 0 ≤ C.errorAt μ₁ μ₂ m := ENNReal.toReal_nonneg
    simp only [ite_eq_left hbad]
    linarith

/-- The cloud/satellite rate split for every strict point of the two
rate cuts in Theorem 3. A zero-rate stream uses a singleton, including
when the corresponding information is zero. -/
theorem fading_strict_rate_split {R₁ R₂ a b c : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hb : 0 ≤ b)
    (hweak : R₂ = 0 ∨ R₂ < b) (hsum₁ : R₁+R₂ < a) (hsum₂ : R₁+R₂ < b+c) :
    ∃ satellite cloud : ℝ, 0 ≤ satellite ∧ satellite ≤ R₁ ∧ 0 ≤ cloud ∧
      cloud = R₁-satellite+R₂ ∧ (satellite = 0 ∨ satellite < c) ∧
      (cloud = 0 ∨ cloud < b) ∧ cloud+satellite < a := by
  rcases eq_or_lt_of_le hb with hb₀ | hb'
  · have hR₂₀ : R₂ = 0 := hweak.resolve_right (by linarith)
    refine ⟨R₁, 0, hR₁, le_rfl, le_rfl, by simp [hR₂₀], Or.inr ?_, Or.inl rfl, ?_⟩
    · linarith
    · simpa [hR₂₀] using hsum₁
  · have hwb : R₂ < b := hweak.elim (fun h => h ▸ hb') id
    by_cases hcloud : R₁+R₂ < b
    · exact ⟨0, R₁+R₂, le_rfl, hR₁, add_nonneg hR₁ hR₂, by ring,
        Or.inl rfl, Or.inr hcloud, by simpa using hsum₁⟩
    · let satellite := ((R₁+R₂-b) + min R₁ c)/2
      have hcl : 0 ≤ R₁+R₂-b := sub_nonneg.mpr (le_of_not_gt hcloud)
      have hl : R₁+R₂-b < min R₁ c := lt_min (by linarith) (by linarith)
      have hs₁ : R₁+R₂-b < satellite := by dsimp [satellite]; linarith
      have hs₂ : satellite < min R₁ c := by dsimp [satellite]; linarith
      have hsR : satellite ≤ R₁ := hs₂.le.trans (min_le_left _ _)
      refine ⟨satellite, R₁-satellite+R₂, hcl.trans hs₁.le, hsR,
        add_nonneg (sub_nonneg.mpr hsR) hR₂, rfl,
        Or.inr (hs₂.trans_le (min_le_right _ _)), Or.inr (by linarith), by linarith⟩

/-- Exact rectangle probabilities identify both the letter-wise product law
and the independent two-receiver channel used for the code. -/
theorem fadingBroadcastBlockLaw_rectangle {n : ℕ} (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (x : Fin n → ℂ)
    (A B : Fin n → Set CoherentOutput) :
    fadingBroadcastBlockLaw μ₁ μ₂ x ((univ.pi A) ×ˢ (univ.pi B)) =
      (∏ i, fadingReceiverLaw μ₁ (x i) (A i)) *
        (∏ i, fadingReceiverLaw μ₂ (x i) (B i)) := by
  unfold fadingBroadcastBlockLaw
  rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp only [fadingReceiverKernel_apply]

set_option maxHeartbeats 1800000 in
/-- Weak-law estimate for a word drawn i.i.d. with strict mean power slack.
Bounded constellations meet the moment hypothesis. -/
theorem fadingWordEnergy_iid_upper (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (h₂ : MemLp (fun z : ℂ => ‖z‖ ^ 2) 2 ν) {n : ℕ} (hn : 0 < n) {P : ℝ}
    (hP : (∫ z, ‖z‖ ^ 2 ∂ν) < P) :
    (Measure.pi fun _ : Fin n => ν) {x | (n : ℝ)*P < fadingWordEnergy x} ≤
      ENNReal.ofReal (variance (fun z : ℂ => ‖z‖ ^ 2) ν /
        ((n : ℝ)*(P - ∫ z, ‖z‖ ^ 2 ∂ν)^2)) := by
  let μ := Measure.pi fun _ : Fin n => ν
  let f (z : ℂ) : ℝ := ‖z‖ ^ 2
  let m := ∫ z, f z ∂ν
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hcoord (i : Fin n) : MemLp (fun x => f (x i)) 2 μ :=
    h₂.comp_measurePreserving (measurePreserving_eval _ i)
  have hE : (∫ x, fadingWordEnergy x ∂μ) = (n : ℝ)*m := by
    unfold fadingWordEnergy
    rw [integral_finsetSum _ (fun i _ => (hcoord i).integrable (by norm_num))]
    have hsingle (i : Fin n) : (∫ x, f (x i) ∂μ) = m := by
      have hmap : μ.map (fun x : Fin n → ℂ => x i) = ν :=
        (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
      rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable, hmap]
    change (∑ i : Fin n, ∫ x, f (x i) ∂μ) = _
    simp only [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hV : variance (fadingWordEnergy (n := n)) μ = (n : ℝ)*variance f ν := by
    have h := variance_sum_pi (μ := fun _ : Fin n => ν) (X := fun _ => f) (fun _ => h₂)
    have he : (∑ i : Fin n, (fun x : Fin n → ℂ => f (x i))) = fadingWordEnergy := by
      funext x
      simp [fadingWordEnergy, f, Finset.sum_apply]
    rw [he] at h
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hF : MemLp (fadingWordEnergy (n := n)) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ => hcoord i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < P-m := sub_pos.mpr hP
  calc
    _ ≤ μ {x | (n : ℝ)*(P-m) ≤ |fadingWordEnergy x - (∫ y, fadingWordEnergy y ∂μ)|} := by
      apply measure_mono
      intro x hx
      change (n : ℝ)*P < fadingWordEnergy x at hx
      change (n : ℝ)*(P-m) ≤ |fadingWordEnergy x - (∫ y, fadingWordEnergy y ∂μ)|
      rw [hE]
      exact (show (n : ℝ)*(P-m) ≤ fadingWordEnergy x - (n : ℝ)*m by linarith only [hx]).trans
        (le_abs_self _)
    _ ≤ ENNReal.ofReal (variance (fadingWordEnergy (n := n)) μ / ((n : ℝ)*(P-m))^2) :=
      meas_ge_le_variance_div_sq hF (mul_pos hn' hd)
    _ = _ := by
      rw [hV]
      change ENNReal.ofReal ((n : ℝ)*variance f ν / ((n : ℝ)*(P-m))^2) =
        ENNReal.ofReal (variance f ν / ((n : ℝ)*(P-m)^2))
      congr 1
      field_simp [hn'.ne', hd.ne']

/-- The actual outage probability for the bounded i.i.d. codewords used in
the proof of Theorem 3 tends to zero. -/
theorem fadingWordEnergy_iid_outage_tendsto (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {L P : ℝ} (hL : ∀ᵐ z ∂ν, ‖z‖ ≤ L) (hP : (∫ z, ‖z‖ ^ 2 ∂ν) < P) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν)
      {x | (n : ℝ)*P < fadingWordEnergy x}) atTop (𝓝 0) := by
  have hm : AEStronglyMeasurable (fun z : ℂ => ‖z‖ ^ 2) ν := by
    exact (show Measurable (fun z : ℂ => ‖z‖ ^ 2) by fun_prop).aestronglyMeasurable
  have h₂ : MemLp (fun z : ℂ => ‖z‖ ^ 2) 2 ν := by
    refine MemLp.of_bound hm (L^2) (hL.mono fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg z) hz _
  have ht : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (variance (fun z : ℂ => ‖z‖ ^ 2) ν /
        ((n : ℝ)*(P - ∫ z, ‖z‖ ^ 2 ∂ν)^2))) atTop (𝓝 0) := by
    have hnum := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have ht' := (hnum.const_mul (variance (fun z : ℂ => ‖z‖ ^ 2) ν /
      (P - ∫ z, ‖z‖ ^ 2 ∂ν)^2))
    simp only [mul_zero] at ht'
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht'
    simpa only [Function.comp_def, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm,
      ENNReal.ofReal_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact fadingWordEnergy_iid_upper ν h₂ (Nat.succ_le_iff.mp hn) hP

/-- A finite random ensemble with bounds on expected error and power outage
contains a deterministic hard-power code with their sum as error bound. -/
theorem exists_fading_power_constrained_code {A : Type*} [Fintype A] [Nonempty A] {n M₁ M₂ : ℕ}
    (codes : A → FadingBroadcastCode n M₁ M₂) (weight : A → ℝ)
    (hw : ∀ a, 0 ≤ weight a) (hweight : ∑ a, weight a = 1)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {P e outage : ℝ} (hP : 0 ≤ P)
    (he : (∑ a, weight a * (codes a).averageError μ₁ μ₂) ≤ e)
    (hp : (∑ a, weight a * (codes a).powerOutage P) ≤ outage) :
    ∃ C : FadingBroadcastCode n M₁ M₂, (∀ m, fadingWordEnergy (C.encode m) ≤ (n : ℝ)*P) ∧
      C.averageError μ₁ μ₂ ≤ e+outage := by
  let loss (a : A) := ((codes a).enforcePower P).averageError μ₁ μ₂
  obtain ⟨a, _, ha⟩ := (Finset.univ : Finset A).exists_min_image loss Finset.univ_nonempty
  refine ⟨(codes a).enforcePower P, (codes a).enforcePower_word_bound hP, ?_⟩
  calc
    loss a = ∑ b, weight b * loss a := by rw [← Finset.sum_mul, hweight, one_mul]
    _ ≤ ∑ b, weight b * ((codes b).averageError μ₁ μ₂ + (codes b).powerOutage P) := by
      apply Finset.sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_left ((ha b hb).trans
        ((codes b).enforcePower_averageError_le P μ₁ μ₂)) (hw b)
    _ ≤ e+outage := by simp only [mul_add, Finset.sum_add_distrib]; exact add_le_add he hp

open Lean in
run_cmd do
  for result in #[``fadingWordEnergy_measurable,
      ``FadingBroadcastCode.enforcePower_word_bound,
      ``FadingBroadcastCode.enforcePower_averageError_le, ``fading_strict_rate_split,
      ``fadingBroadcastBlockLaw_rectangle, ``fadingWordEnergy_iid_upper,
      ``fadingWordEnergy_iid_outage_tendsto, ``exists_fading_power_constrained_code] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders

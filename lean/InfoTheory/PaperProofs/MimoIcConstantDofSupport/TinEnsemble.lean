import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TestDecoder
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TinSelection

/-! Average over the whole tuple of random codebooks, for each
fixed transmitted message vector, before selecting a deterministic code. -/

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Set
open scoped Classical

abbrev TinAddress {K : ℕ} (m : Fin K → ℕ) := Σ j, Fin (m j)
abbrev TinBook {K : ℕ} (m : Fin K → ℕ) (M n : ℕ) := Fin n → TinAddress m → Fin M → ℂ
abbrev TinJointData (M N n : ℕ) := Fin n → (Fin M → ℂ) × (Fin N → ℂ)

variable {K M N n : ℕ}

def tinJointLaw (H : ConstantMimoChannel K M N)
    (p : Fin K → Measure (Fin M → ℂ)) (j : Fin K) :=
  inputOutputLaw p (tinNoiseLaw K N) j (tinOutput H j)

instance tinJointLaw_prob (H : ConstantMimoChannel K M N)
    (p : Fin K → Measure (Fin M → ℂ)) [∀ i, IsProbabilityMeasure (p i)] (j : Fin K) :
    IsProbabilityMeasure (tinJointLaw H p j) :=
  inputOutputLaw_prob p _ j _ (measurable_tinOutput H j)

def tinBookLaw (m : Fin K → ℕ) (p : Fin K → Measure (Fin M → ℂ)) (n : ℕ) :
    Measure (TinBook m M n) :=
  Measure.pi fun _ : Fin n => Measure.pi (fun a : TinAddress m => p a.1)

instance tinBookLaw_prob (m : Fin K → ℕ) (p : Fin K → Measure (Fin M → ℂ))
    [∀ i, IsProbabilityMeasure (p i)] (n : ℕ) : IsProbabilityMeasure (tinBookLaw m p n) := by
  unfold tinBookLaw
  infer_instance

def tinCandidates (H : ConstantMimoChannel K M N) {m : Fin K → ℕ}
    (w : ∀ i, Fin (m i)) (j : Fin K)
    (b : TinBook m M n × (Fin n → TinNoiseIndex K N → ℝ)) (u : Fin (m j)) :
    TinJointData M N n :=
  fun t => (b.1 t ⟨j,u⟩, tinOutput H j (fun i => b.1 t ⟨i, w i⟩, b.2 t))

@[fun_prop] theorem measurable_tinCandidates (H : ConstantMimoChannel K M N) {m : Fin K → ℕ}
    (w : ∀ i, Fin (m i)) (j : Fin K) : Measurable (tinCandidates (n := n) H w j) := by
  unfold tinCandidates
  fun_prop


theorem tin_user_error (H : ConstantMimoChannel K M N)
    (p : Fin K → Measure (Fin M → ℂ)) [∀ i, IsProbabilityMeasure (p i)]
    {m : Fin K → ℕ} (w : ∀ i, Fin (m i)) (j : Fin K)
    (S : Set (TinJointData M N n)) (hS : MeasurableSet S)
    (d : (Fin (m j) → TinJointData M N n) → Fin (m j))
    (hd : ∀ v a, d v ≠ a → v a ∉ S ∨ ∃ u, u ≠ a ∧ v u ∈ S) :
    let P := tinJointLaw H p j
    let Q := (P.map Prod.fst).prod (P.map Prod.snd)
    ((tinBookLaw m p n).prod (Measure.pi fun _ : Fin n => tinNoiseLaw K N)).real
      {b | d (tinCandidates H w j b) ≠ w j} ≤
      (Measure.pi (fun _ : Fin n => P)).real Sᶜ +
      ((m j - 1 : ℕ) : ℝ) * (Measure.pi (fun _ : Fin n => Q)).real S := by
  intro P Q
  let r := fun a : TinAddress m => p a.1
  let a := fun i => (⟨i, w i⟩ : TinAddress m)
  have ha : Function.Injective a := fun _ _ e => congrArg Sigma.fst e
  apply test_decoder_error _ _ _ S hS d hd (tinCandidates H w j) (w j)
  · exact iid_pair_map (Measure.pi r) (tinNoiseLaw K N) P _
      (intended_symbol r _ a ha j _ (measurable_tinOutput H j))
  · intro u hu
    have hne : ∀ i, (⟨j,u⟩ : TinAddress m) ≠ a i := by
      intro i h
      have : j = i := congrArg Sigma.fst h
      subst i
      exact hu (by simpa [a] using h)
    exact iid_pair_map (Measure.pi r) (tinNoiseLaw K N) Q _
      (competing_symbol r _ a ha j _ (measurable_tinOutput H j) ⟨j,u⟩ hne rfl)


abbrev TinDecoder (m : Fin K → ℕ) (M N n : ℕ) :=
  ∀ j, (Fin (m j) → TinJointData M N n) → Fin (m j)

def tinCode {m : Fin K → ℕ} (hm : ∀ i, 0 < m i)
    (d : TinDecoder m M N n) (hd : ∀ j, Measurable (d j)) (b : TinBook m M n) :
    ConstantMimoCode K M N n where
  messages := m
  messages_pos := hm
  encode i u t := b t ⟨i, u⟩
  decode j y := d j (fun u t => (b t ⟨j,u⟩, y t))
  measurable_decode j := (hd j).comp (by fun_prop)

theorem tin_power {m : Fin K → ℕ} (hm : ∀ i, 0 < m i)
    (d : TinDecoder m M N n) (hd : ∀ j, Measurable (d j))
    (p : Fin K → Measure (Fin M → ℂ)) [∀ i, IsProbabilityMeasure (p i)]
    (P : ℝ) (hp : ∀ i, ∀ᵐ x ∂p i, ∑ a, ‖x a‖ ^ 2 ≤ P) :
    ∀ᵐ b ∂tinBookLaw m p n, (tinCode hm d hd b).RespectsPower P := by
  let r := fun a : TinAddress m => p a.1
  have h (t : Fin n) (u : TinAddress m) :
      ∀ᵐ b ∂tinBookLaw m p n, ∑ a, ‖b t u a‖ ^ 2 ≤ P := by
    have he := (measurePreserving_eval r u).comp
      (measurePreserving_eval (fun _ : Fin n => Measure.pi r) t)
    exact he.quasiMeasurePreserving.ae (hp u.1)
  filter_upwards [ae_all_iff.mpr (fun t => ae_all_iff.mpr (h t))] with b hb
  intro i u
  simpa [tinCode] using (Finset.sum_le_sum (s := Finset.univ) fun t _ => hb t ⟨i,u⟩)


def tinFailure (H : ConstantMimoChannel K M N) {m : Fin K → ℕ} (d : TinDecoder m M N n)
    (w : ∀ i, Fin (m i)) : Set (TinBook m M n × (Fin n → TinNoiseIndex K N → ℝ)) :=
  ⋃ j, {b | d j (tinCandidates H w j b) ≠ w j}

theorem tinFailure_measurable (H : ConstantMimoChannel K M N) {m : Fin K → ℕ}
    (d : TinDecoder m M N n) (hd : ∀ j, Measurable (d j)) (w : ∀ i, Fin (m i)) :
    MeasurableSet (tinFailure H d w) := by
  apply MeasurableSet.iUnion
  intro j
  exact ((hd j).comp (measurable_tinCandidates H w j)) (measurableSet_singleton (w j)).compl

theorem tin_average_error (H : ConstantMimoChannel K M N) {m : Fin K → ℕ}
    (hm : ∀ i, 0 < m i) (d : TinDecoder m M N n) (hd : ∀ j, Measurable (d j))
    (b : TinBook m M n) :
    (tinCode hm d hd b).averageError H =
      (∑ w : ∀ i, Fin (m i), (Measure.pi fun _ : Fin n => tinNoiseLaw K N).real
        (Prod.mk b ⁻¹' tinFailure H d w)) / (Fintype.card (∀ i, Fin (m i)) : ℝ) := by
  unfold ConstantMimoCode.averageError
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [coherentGaussianDensity_setIntegral_eq_tinNoise _ (mimoErrorRegion_measurable _ _)]
  congr 1
  ext z
  simp only [Set.mem_preimage, mimoErrorRegion, Set.mem_ofPred_eq, tinFailure, Set.mem_iUnion]
  have he (j : Fin K) := funext (tinOutput_block H (tinCode hm d hd b) w z j)
  simp_rw [he]
  rfl


/-- A single deterministic codebook tuple works for every user at once. -/
theorem tin_block_feasible (H : ConstantMimoChannel K M N)
    (p : Fin K → Measure (Fin M → ℂ)) [∀ i, IsProbabilityMeasure (p i)]
    (P : ℝ) (hp : ∀ i, ∀ᵐ x ∂p i, ∑ a, ‖x a‖ ^ 2 ≤ P)
    (R : Fin K → ℝ) (ε : ℝ) (hε : 0 < ε)
    (m : Fin K → ℕ) (hm : ∀ i, 0 < m i)
    (hr : ∀ i, Real.exp ((n:ℝ) * R i) ≤ m i)
    (S : Fin K → Set (TinJointData M N n)) (hS : ∀ j, MeasurableSet (S j))
    (hT : ∀ j,
      let L := tinJointLaw H p j
      let Q := (L.map Prod.fst).prod (L.map Prod.snd)
      (Measure.pi (fun _ : Fin n => L)).real (S j)ᶜ +
        ((m j - 1 : ℕ) : ℝ) * (Measure.pi (fun _ : Fin n => Q)).real (S j)
          < ε / (K + 1 : ℝ)) : mimoBlockFeasible P R ε n H := by
  choose d hd hd' using fun j => exists_test_decoder (S j) (hS j) (m j) (hm j)
  let μ := tinBookLaw m p n
  let ν := Measure.pi fun _ : Fin n => tinNoiseLaw K N
  have he (w : ∀ i, Fin (m i)) : (μ.prod ν).real (tinFailure H d w) < ε := by
    unfold tinFailure
    refine (measureReal_iUnion_fintype_le _).trans_lt ?_
    calc
      _ ≤ ∑ _ : Fin K, ε / (K + 1 : ℝ) := by
        exact Finset.sum_le_sum fun j _ =>
          (tin_user_error H p w j (S j) (hS j) (d j) (hd' j)).trans (hT j).le
      _ < ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_div_assoc, div_lt_iff₀ (by positivity)]
        linarith
  have : Nonempty (∀ i, Fin (m i)) := ⟨fun i => ⟨0,hm i⟩⟩
  obtain ⟨b, hb, he'⟩ := exists_good_book μ ν _ (tin_power hm d hd p P hp)
    (tinFailure H d) (tinFailure_measurable H d hd) ε he
  refine ⟨tinCode hm d hd b, hb, hr, ?_⟩
  rw [tin_average_error]
  exact he'


run_cmd do
  for result in #[``tinJointLaw_prob, ``measurable_tinCandidates, ``tin_user_error, ``tin_power, ``tinFailure_measurable, ``tin_average_error, ``tin_block_feasible] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof

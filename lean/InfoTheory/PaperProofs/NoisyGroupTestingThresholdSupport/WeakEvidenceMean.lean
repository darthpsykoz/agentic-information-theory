import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ReadBoundVariance
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TiltedSurvival

/-! The Bernoulli background expectation in the weak-evidence count. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- Exact conditioning on one Bernoulli bit when the other factor does not
depend on that bit. -/
theorem bernoulliCubeExpect_notBit {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ)
    (i : V) (f : (V → Bool) → ℝ)
    (hf : ∀ x y : V → Bool, (∀ v ≠ i, x v = y v) → f x = f y) :
    bernoulliCubeExpect p (fun x => if x i then 0 else f x) =
      (1-p i)*bernoulliCubeExpect p f := by
  classical
  let e := Equiv.funSplitAt i Bool
  have hi (b) (x : {v : V // v ≠ i} → Bool) : e.symm (b,x) i = b := by
    simp [e, Equiv.funSplitAt_symm_apply]
  have hp (b) (x : {v : V // v ≠ i} → Bool) (v) (hv : v ≠ i) :
      e.symm (b,x) v = x ⟨v,hv⟩ := by
    simp [e, Equiv.funSplitAt_symm_apply, hv]
  let M (x : {v : V // v ≠ i} → Bool) :=
    ∏ v ∈ Finset.univ.erase i, if e.symm (false,x) v then p v else 1-p v
  have hm (b) (x : {v : V // v ≠ i} → Bool) :
      bernoulliCubeMass p (e.symm (b,x)) = (if b then p i else 1-p i)*M x := by
    unfold bernoulliCubeMass
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hv' := (Finset.mem_erase.mp hv).1
    rw [hp b x v hv', hp false x v hv']
  have hsplit (g : (V → Bool) → ℝ) :
      bernoulliCubeExpect p g =
        ∑ b : Bool, ∑ x : {v : V // v ≠ i} → Bool,
          bernoulliCubeMass p (e.symm (b,x))*g (e.symm (b,x)) := by
    unfold bernoulliCubeExpect
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have he (x : {v : V // v ≠ i} → Bool) : f (e.symm (true,x)) = f (e.symm (false,x)) :=
    hf _ _ (fun v hv => by rw [hp true x v hv, hp false x v hv])
  rw [hsplit, hsplit]
  simp only [Fintype.sum_bool, hm, hi, he, Bool.false_eq_true, ite_false, ite_true,
    mul_zero, Finset.sum_const_zero, zero_add, mul_assoc, ← Finset.mul_sum]
  ring

/-- Step 1's exact conditioning identity for the paper's weak-evidence weight. -/
theorem weakEvidenceWeight_mean {n : ℕ} {Test : Type*} [Fintype Test]
    (pool : Test → Finset (Fin n)) (i : Fin n) (f : ℕ → ℝ) (ρ : ℝ) :
    bernoulliCubeExpect (fun _ => ρ) (weakEvidenceWeight pool f i) =
      (1-ρ)*bernoulliCubeExpect (fun _ => ρ)
        (fun A => f (∑ j ∈ incidentRows pool i, rowAvoidance ((pool j).erase i) A)) := by
  unfold weakEvidenceWeight
  apply bernoulliCubeExpect_notBit
  intro a b hab
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold rowAvoidance
  congr 1
  apply propext
  constructor <;> intro he v hv
  · rw [← hab v (Finset.mem_erase.mp hv).1]
    exact he v hv
  · rw [hab v (Finset.mem_erase.mp hv).1]
    exact he v hv

/-- For an incident-row array, the cavity minorant has at least the independent
signed survival mass divided by the printed factor D + 1. -/
theorem cavityMinorant_mean_bound {V : Type*} [Fintype V] [DecidableEq V]
    {d D : ℕ} (hd : d ≤ D) (rows : Fin d → Finset V) (i : V) (hi : ∀ j, i ∈ rows j)
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    let q (j : Fin d) := (1-ρ)^((rows j).card-1)
    let w := signedWalkSurvival p hp t
    let f := convexMinorant D w
    bernoulliCubeExpect q (fun x => w (bernoulliTrueCount x)) / ((D : ℝ)+1) ≤
      bernoulliCubeExpect (fun _ => ρ)
        (fun A => f (rowAvoidanceCount (fun j => (rows j).erase i) A)) := by
  dsimp only
  let q (j : Fin d) := (1-ρ)^((rows j).card-1)
  let w := signedWalkSurvival p hp t
  let f := convexMinorant D w
  have hq (j : Fin d) : q j ∈ Icc (0 : ℝ) 1 := by
    exact ⟨pow_nonneg (sub_nonneg.mpr hρ.2) _, pow_le_one₀ (sub_nonneg.mpr hρ.2) (by linarith [hρ.1])⟩
  obtain ⟨_, hc, hw⟩ := convexMinorant_properties D w
    (fun u _ => (signedWalkSurvival_unit p hp t u).1)
    ((signedWalkSurvival_antitone p hp t).antitoneOn (Iic D))
  have hCount (x : Fin d → Bool) : bernoulliTrueCount x ≤ D := by
    calc
      _ ≤ ∑ _ : Fin d, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs <;> omega
      _ ≤ _ := by simpa using hd
  have hf :
      bernoulliCubeExpect q (fun x => w (bernoulliTrueCount x)) / ((D : ℝ)+1) ≤
        bernoulliCubeExpect q (fun x => f (bernoulliTrueCount x)) := by
    simp only [bernoulliCubeExpect, Finset.sum_div, mul_div_assoc]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hw _ (hCount x)).1
      (bernoulliCubeMass_nonneg q (fun j => (hq j).1) (fun j => (hq j).2) x)
  apply hf.trans
  have he := rowAvoidanceCount_decouple (fun _ : V => ρ) (fun _ => hρ.1) (fun _ => hρ.2)
    (fun j => (rows j).erase i) f (hc.mono (Set.Iio_subset_Iio hd))
  have hq' (j : Fin d) : (∏ v ∈ (rows j).erase i, (1-ρ)) = q j := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (hi j)]
  simp_rw [hq'] at he
  exact he

/-- The uniform per-item expectation lower bound in Step 1 of Lemma 5,
using the actual trimmed incident rows and their cavity probabilities. -/
theorem weakEvidenceWeight_individual_lower {p θ δ η : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Ioo (0 : ℝ) (1/3)) (hη : η ∈ Ioo (0 : ℝ) (min (1-θ) (δ*θ/2))) :
    ∀ᶠ n : ℕ in atTop, ∀ (T D : ℕ) (pool : Fin T → Finset (Fin n)) (i : Fin n)
      (ρ : ℝ), ρ ∈ Icc (0 : ℝ) 1 → (incidentRows pool i).card ≤ D →
      (∑ j ∈ incidentRows pool i,
        deletionTiltMaximum θ p ((1-ρ)^((pool j).card-1))) ≤ (1-δ)*Real.log n →
      (1-ρ) * ((n : ℝ)^(-θ+δ*θ/2) / ((D : ℝ)+1)) ≤
        bernoulliCubeExpect (fun _ => ρ)
          (weakEvidenceWeight pool
            (convexMinorant D (signedWalkSurvival p hp ((1-θ-η)*Real.log n))) i) := by
  filter_upwards [runningMaximumSurvival_tilt_uniform hp hθ hδ hη] with
    n hn T D pool i ρ hρ hD hbudget
  let I := incidentRows pool i
  let e := I.equivFin
  let rows (j : Fin I.card) := pool (e.symm j).val
  let t := (1-θ-η)*Real.log (n : ℝ)
  let w := signedWalkSurvival p hp t
  let f := convexMinorant D w
  let q (j : Fin I.card) : Icc (0 : ℝ) 1 :=
    ⟨(1-ρ)^((rows j).card-1), pow_nonneg (sub_nonneg.mpr hρ.2) _,
      pow_le_one₀ (sub_nonneg.mpr hρ.2) (by linarith [hρ.1])⟩
  have hi (j : Fin I.card) : i ∈ rows j := (Finset.mem_filter.mp (e.symm j).property).2
  have hqb : (∑ j, deletionTiltMaximum θ p (q j)) ≤ (1-δ)*Real.log n := by
    change (∑ j, (fun v : I => deletionTiltMaximum θ p ((1-ρ)^((pool v.val).card-1)))
      (e.symm j)) ≤ _
    calc
      _ = ∑ v : I, deletionTiltMaximum θ p ((1-ρ)^((pool v.val).card-1)) :=
        Equiv.sum_comp e.symm (fun v : I => deletionTiltMaximum θ p ((1-ρ)^((pool v.val).card-1)))
      _ ≤ _ := by
        rw [Finset.sum_coe_sort I (fun j => deletionTiltMaximum θ p ((1-ρ)^((pool j).card-1)))]
        exact hbudget
  have hn' : (n : ℝ)^(-θ+δ*θ/2) ≤ bernoulliCubeExpect (fun j => (q j : ℝ))
      (fun z => w (bernoulliTrueCount z)) := hn _ q hqb
  have hC : bernoulliCubeExpect (fun j => (q j : ℝ)) (fun x => w (bernoulliTrueCount x)) /
      ((D : ℝ)+1) ≤ bernoulliCubeExpect (fun _ : Fin n => ρ)
        (fun A => f (rowAvoidanceCount (fun j : Fin I.card => (rows j).erase i) A)) :=
    cavityMinorant_mean_bound hD rows i hi p hp t ρ hρ
  have hU (A : Fin n → Bool) :
      rowAvoidanceCount (fun j : Fin I.card => (rows j).erase i) A =
        ∑ j ∈ incidentRows pool i, rowAvoidance ((pool j).erase i) A := by
    change (∑ j, (fun v : I => rowAvoidance ((pool v.val).erase i) A) (e.symm j)) = _
    calc
      _ = ∑ v : I, rowAvoidance ((pool v.val).erase i) A :=
        Equiv.sum_comp e.symm (fun v : I => rowAvoidance ((pool v.val).erase i) A)
      _ = _ := Finset.sum_coe_sort I (fun j => rowAvoidance ((pool j).erase i) A)
  simp_rw [hU] at hC
  rw [weakEvidenceWeight_mean]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hρ.2)
  exact (div_le_div_of_nonneg_right hn' (by positivity)).trans hC

open Lean in
run_cmd do
  for decl in #[``bernoulliCubeExpect_notBit, ``weakEvidenceWeight_mean, ``cavityMinorant_mean_bound,
      ``weakEvidenceWeight_individual_lower] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold

import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VectorDigitProduct

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter
open scoped Classical

/-- Transposing finitely many independent iid words gives an iid word over
the product alphabet. -/
theorem iidWords_pi {ι α : Type} [Fintype ι] [MeasurableSpace α]
    (p : Measure α) [IsProbabilityMeasure p] :
    (Measure.pi (fun _ : ι => Measure.infinitePi (fun _ : ℕ => p))).map
      (fun w k i => w i k) =
        Measure.infinitePi (fun _ : ℕ => Measure.pi (fun _ : ι => p)) := by
  let A : Measure (ι × ℕ → α) := Measure.infinitePi (fun _ : ι × ℕ => p)
  let B : Measure (ℕ × ι → α) := Measure.infinitePi (fun _ : ℕ × ι => p)
  let f : (ι × ℕ → α) → (ι → ℕ → α) := fun w i k => w (i,k)
  let g : (ℕ × ι → α) → (ℕ → ι → α) := fun w k i => w (k,i)
  let h : (ι × ℕ → α) → (ℕ × ι → α) := fun w z => w (z.2,z.1)
  let t : (ι → ℕ → α) → (ℕ → ι → α) := fun w k i => w i k
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hh : Measurable h := by unfold h; fun_prop
  have ht : Measurable t := by unfold t; fun_prop
  have hA : A.map f = Measure.pi (fun _ : ι => Measure.infinitePi (fun _ : ℕ => p)) := by
    have he : f = MeasurableEquiv.curry ι ℕ α := by funext w i k; rfl
    rw [he]
    simpa [A, Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_curry (fun (_ : ι) (_ : ℕ) => p))
  have hB : B.map g = Measure.infinitePi (fun _ : ℕ => Measure.pi (fun _ : ι => p)) := by
    have he : g = MeasurableEquiv.curry ℕ ι α := by funext w k i; rfl
    rw [he]
    simpa [B, Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : ι) => p))
  have hswap : A.map h = B := by
    have he : h = MeasurableEquiv.piCongrLeft (fun _ : ℕ × ι => α) (Equiv.prodComm ι ℕ) := by
      funext w z
      cases z
      rfl
    rw [he]
    simpa [A, B] using
      (Measure.infinitePi_map_piCongrLeft (fun _ : ℕ × ι => p) (Equiv.prodComm ι ℕ))
  rw [← hA, Measure.map_map ht hf, ← hB, ← hswap, Measure.map_map hg hh]
  rfl

/-- Any real-linear combination of finitely many independent vector digit
laws is itself a digit law. Its alphabet is the product of the actual input
alphabets, so every output digit is an image of actual input digits. -/
theorem vectorDigitLaw_pi_linear {ι α : Type} [Fintype ι] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {n m : ℕ} (digit : ι → α → Fin n → ℝ)
    (L : (ι → Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    (Measure.pi (fun i => vectorDigitLaw p ρ (digit i))).map L =
      vectorDigitLaw (Measure.pi (fun _ : ι => p)) ρ
        (fun a => L (fun i => digit i (a i))) := by
  let μ := Measure.infinitePi (fun _ : ℕ => p)
  let F : (ι → ℕ → α) → (ι → Fin n → ℝ) := fun w i => digitSeries ρ (digit i) (w i)
  let Z : (ι → ℕ → α) → (ℕ → ι → α) := fun w k i => w i k
  let D : (ι → α) → Fin m → ℝ := fun a => L (fun i => digit i (a i))
  have hF : Measurable F := measurable_pi_iff.mpr fun i =>
    (vectorDigitSeries_measurable ρ hρ (digit i)).comp (measurable_pi_apply i)
  have hZ : Measurable Z := by unfold Z; fun_prop
  have hD : Measurable (digitSeries ρ D) := vectorDigitSeries_measurable ρ hρ D
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hpi : Measure.pi (fun i => vectorDigitLaw p ρ (digit i)) = (Measure.pi (fun _ : ι => μ)).map F := by
    rw [Measure.pi_map_pi (fun i => (vectorDigitSeries_measurable ρ hρ (digit i)).aemeasurable)]
    rfl
  rw [hpi, Measure.map_map hL hF]
  unfold vectorDigitLaw
  rw [← iidWords_pi p, Measure.map_map hD hZ]
  apply Measure.map_congr
  apply Filter.Eventually.of_forall
  intro w
  have hs : HasSum (fun k : ℕ => ρ^k • (fun i => digit i (w i k))) (F w) := by
    apply Pi.hasSum.mpr
    intro i
    apply Pi.hasSum.mpr
    intro j
    exact (digit_series_summable hρ (digit i) (w i) j).1.hasSum
  have hmap := hs.mapL L.toContinuousLinearMap
  have hseries : HasSum (fun k : ℕ => ρ^k • L (fun i => digit i (w i k)))
      (digitSeries ρ D (Z w)) := by
    apply Pi.hasSum.mpr
    intro j
    exact (digit_series_summable hρ D (Z w) j).1.hasSum
  have hmap' : HasSum (fun k : ℕ => ρ^k • L (fun i => digit i (w i k))) (L (F w)) := by
    simpa only [map_smul, LinearMap.coe_toContinuousLinearMap'] using hmap
  exact hmap'.unique hseries

open Lean in
run_cmd do
  for decl in #[``iidWords_pi, ``vectorDigitLaw_pi_linear] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof

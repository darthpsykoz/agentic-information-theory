import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TestInformationVariance

/-! The reference product law and its exact decomposition into revealed and
test information. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

variable {n k : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]

private noncomputable def hubReferenceBit (q : ℝ) (h : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ h then q else 1-q

private noncomputable def hubReferenceMass (q : ℝ) (H h : Finset (Fin n)) : ℝ :=
  if h ⊆ H then ∏ i ∈ H, hubReferenceBit q h i else 0

private theorem hubReferenceMass_card (q : ℝ) (H h : Finset (Fin n)) (hh : h ⊆ H) :
    hubReferenceMass q H h = q^h.card*(1-q)^(H.card-h.card) := by
  rw [hubReferenceMass, if_pos hh, ← Finset.prod_sdiff hh]
  have hlo : (∏ i ∈ H \ h, hubReferenceBit q h i) = (1-q)^(H.card-h.card) := by
    rw [← Finset.card_sdiff_of_subset hh, ← Finset.prod_const]
    exact Finset.prod_congr rfl (fun i hi => by simp [hubReferenceBit, (Finset.mem_sdiff.mp hi).2])
  have hhi : (∏ i ∈ h, hubReferenceBit q h i) = q^h.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (fun i hi => by simp [hubReferenceBit,hi])
  rw [hlo,hhi,mul_comm]

private theorem hubReferenceMass_sum (q : ℝ) (H : Finset (Fin n)) :
    ∑ h, hubReferenceMass q H h = 1 := by
  classical
  have hrestrict : (Finset.univ : Finset (Finset (Fin n))).filter (fun h => h ⊆ H) = H.powerset := by
    ext h
    simp
  have h : (∑ h, hubReferenceMass q H h) = ∑ h ∈ H.powerset, q^h.card*(1-q)^(H.card-h.card) := by
    rw [← hrestrict, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hh : h ⊆ H
    · simpa [hh] using hubReferenceMass_card q H h hh
    · simp [hubReferenceMass,hh]
  rw [h, Finset.sum_powerset_apply_card (fun a => q^a*(1-q)^(H.card-a))]
  simp only [nsmul_eq_mul, mul_comm (↑(_ : ℕ) : ℝ)]
  rw [← add_pow, show q+(1-q) = 1 by ring, one_pow]

/-- The reference product of all revealed-bit and test-output marginals. -/
noncomputable def infoReferenceMass (k : ℕ) (p : ℝ) (H : Finset (Fin n))
    (pool : Test → Finset (Fin n)) (o : Finset (Fin n) × (Test → Bool)) : ℝ :=
  hubReferenceMass ((k : ℝ)/n) H o.1 * ∏ j, testReferenceMass k p (pool j) (o.2 j)

theorem infoReferenceMass_sum (k : ℕ) (p : ℝ) (H : Finset (Fin n)) (pool : Test → Finset (Fin n)) :
    ∑ o, infoReferenceMass k p H pool o = 1 := by
  unfold infoReferenceMass
  rw [Fintype.sum_prod_type]
  have h : (∑ y : Test → Bool, ∏ j, testReferenceMass k p (pool j) (y j)) = 1 := by
    rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
    apply Finset.prod_eq_one
    intro j _
    rw [Fintype.sum_bool]
    simp [testReferenceMass]
  simp only [← Finset.mul_sum, h, mul_one, hubReferenceMass_sum]

private theorem hubReferenceBit_pos {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (h : Finset (Fin n))
    (i : Fin n) : 0 < hubReferenceBit q h i := by
  unfold hubReferenceBit
  split_ifs
  · exact hq.1
  · exact sub_pos.mpr hq.2

private theorem sparsity_mem (hk₀ : 0 < k) (hk : k < n) :
    (k : ℝ)/n ∈ Ioo (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (hk₀.trans hk)
  exact ⟨div_pos (by exact_mod_cast hk₀) hn, (div_lt_one hn).mpr (by exact_mod_cast hk)⟩

theorem infoReferenceMass_nonneg (hk₀ : 0 < k) (hk : k < n) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (H : Finset (Fin n)) (pool : Test → Finset (Fin n))
    (o : Finset (Fin n) × (Test → Bool)) :
    0 ≤ infoReferenceMass k p H pool o := by
  apply mul_nonneg
  · unfold hubReferenceMass
    split_ifs
    · exact Finset.prod_nonneg (fun i _ => (hubReferenceBit_pos (sparsity_mem hk₀ hk) o.1 i).le)
    · exact le_rfl
  · exact Finset.prod_nonneg (fun j _ => hp.1.le.trans
      (testReferenceMass_range hk.le hp (pool j) _).1)

/-- The information density is exactly the sum of the reveal and test terms
on a genuine observation at support (S). -/
theorem informationDensity_decompose (hk₀ : 0 < k) (hk : k < n) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (pool : Test → Finset (Fin n)) (H S : Finset (Fin n))
    (y : Test → Bool) :
    Real.log (modifiedObservationMass p H pool S (S ∩ H,y)/infoReferenceMass k p H pool (S ∩ H,y)) =
      revealedInformation (k := k) H S + testInformation k p pool S y := by
  let q := (k : ℝ)/n
  let t (j : Test) := testReferenceMass k p (pool j) (y j)
  let w (j : Test) := noisyRowMass p (pool j) S (y j)
  let b (i : Fin n) := hubReferenceBit q (S ∩ H) i
  have ht (j : Test) : 0 < t j := hp.1.trans_le (testReferenceMass_range hk.le hp (pool j) _).1
  have hw (j : Test) : 0 < w j := by
    unfold w noisyRowMass
    split_ifs <;> linarith [hp.1,hp.2]
  have hb (i : Fin n) : 0 < b i := hubReferenceBit_pos (sparsity_mem hk₀ hk) _ i
  rw [modifiedObservationMass, if_pos rfl, infoReferenceMass, hubReferenceMass,
    if_pos Finset.inter_subset_right]
  change Real.log ((∏ j, w j)/((∏ i ∈ H, b i)*(∏ j, t j))) = _
  have hrev : revealedInformation (k := k) H S = -(∑ i ∈ H, Real.log (b i)) := by
    unfold revealedInformation
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hSi : i ∈ S <;> simp [revealedBitInformation, b, hubReferenceBit, hi, hSi, q]
  have htest : testInformation k p pool S y = (∑ j, Real.log (w j))-(∑ j, Real.log (t j)) := by
    unfold testInformation
    change (∑ j, Real.log (w j/t j)) = _
    simp_rw [Real.log_div (hw _).ne' (ht _).ne', Finset.sum_sub_distrib]
  rw [hrev, htest, Real.log_div (Finset.prod_pos (fun j _ => hw j)).ne'
    (mul_pos (Finset.prod_pos (fun i _ => hb i)) (Finset.prod_pos (fun j _ => ht j))).ne',
    Real.log_mul (Finset.prod_pos (fun i _ => hb i)).ne' (Finset.prod_pos (fun j _ => ht j)).ne',
    Real.log_prod (fun j _ => (hw j).ne'), Real.log_prod (fun i _ => (hb i).ne'),
    Real.log_prod (fun j _ => (ht j).ne')]
  ring

private theorem infoDensity_threshold (hk₀ : 0 < k) (hk : k < n) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (pool : Test → Finset (Fin n)) (H S : Finset (Fin n))
    (y : Test → Bool) (u : ℝ) :
    (Real.exp u*infoReferenceMass k p H pool (S ∩ H,y) < modifiedObservationMass p H pool S (S ∩ H,y)) ↔
      u < revealedInformation (k := k) H S+testInformation k p pool S y := by
  have hQ : 0 < infoReferenceMass k p H pool (S ∩ H,y) := by
    unfold infoReferenceMass hubReferenceMass
    rw [if_pos Finset.inter_subset_right]
    exact mul_pos (Finset.prod_pos (fun i _ => hubReferenceBit_pos (sparsity_mem hk₀ hk) _ i))
      (Finset.prod_pos (fun j _ => hp.1.trans_le (testReferenceMass_range hk.le hp (pool j) _).1))
  have hP : 0 < modifiedObservationMass p H pool S (S ∩ H,y) := by
    rw [modifiedObservationMass, if_pos rfl]
    apply Finset.prod_pos
    intro j _
    unfold noisyRowMass
    split_ifs <;> linarith [hp.1,hp.2]
  rw [← informationDensity_decompose hk₀ hk hp pool H S y, Real.lt_log_iff_exp_lt (div_pos hP hQ),
    lt_div_iff₀ hQ]

/-- The actual finite decoder admits the Verdú–Han bound with the
reference-product information-density tail. -/
theorem modifiedSuccess_le_informationTail (hk₀ : 0 < k) (hk : k < n) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (pool : Test → Finset (Fin n)) (H : Finset (Fin n))
    (D : Finset (Fin n) → (Finset (Fin n) × (Test → Bool)) → ℝ)
    (hD : ∀ S o, 0 ≤ D S o) (hDsum : ∀ o, ∑ S ∈ supports k, D S o ≤ 1) (u : ℝ) :
    modifiedDecoderSuccess p H pool k D ≤ Real.exp u/(n.choose k : ℝ) +
      (supportTestLaw k p hp pool).real
        {z | u < revealedInformation (k := k) H z.1 + testInformation k p pool z.1 z.2} := by
  classical
  have hp₁ : p ≤ 1 := by linarith [hp.2]
  let P := modifiedObservationMass p H pool
  let Q := infoReferenceMass k p H pool
  have hP (S o) : 0 ≤ P S o := by
    change 0 ≤ modifiedObservationMass p H pool S o
    rw [← modifiedObservationMass_eq_real_probability p hp.1.le hp₁ H S pool]
    exact measureReal_nonneg
  let E : Set (Finset (Fin n) × (Test → Bool)) :=
    {z | u < revealedInformation (k := k) H z.1 + testInformation k p pool z.1 z.2}
  have hE := (Set.to_countable E).measurableSet
  let f := E.indicator (fun _ => (1 : ℝ))
  have htail (S : Finset (Fin n)) :
      (∑ o, if Real.exp u*Q o < P S o then P S o else 0) =
      ∫ y, f (S,y) ∂Measure.infinitePi (conditionalTestLaw p hp.1.le hp₁ pool S) := by
    let μ := Measure.infinitePi (conditionalTestLaw p hp.1.le hp₁ pool S)
    let m (y : Test → Bool) := (S ∩ H,y)
    let M := Measure.map m μ
    letI : IsProbabilityMeasure M :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
    let I (o : Finset (Fin n) × (Test → Bool)) := if Real.exp u*Q o < P S o then (1 : ℝ) else 0
    have he : (∑ o, if Real.exp u*Q o < P S o then P S o else 0) = ∫ o, I o ∂M := by
      rw [integral_fintype Integrable.of_finite]
      apply Finset.sum_congr rfl
      intro o _
      have hm : M.real {o} = P S o :=
        modifiedObservationMass_eq_real_probability p hp.1.le hp₁ H S pool o
      rw [hm, smul_eq_mul]
      by_cases h : Real.exp u*Q o < P S o <;> simp [I,h]
    rw [he, integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by
      have h := infoDensity_threshold hk₀ hk hp pool H S y u
      change (Real.exp u*Q (m y) < P S (m y)) ↔ (S,y) ∈ E at h
      simp [I, f, Set.indicator, h])
  have hwhole :
      (∑ S ∈ supports k, ∑ o, if Real.exp u*Q o < P S o then P S o else 0)/(n.choose k : ℝ) =
      (supportTestLaw k p hp pool).real E := by
    rw [← integral_indicator_one hE, supportTestLaw_integral hk.le hp, completionSample_integral]
    simp only [Finset.card_univ, Fintype.card_fin]
    simp_rw [htail]
    rfl
  have h := finiteInformationSpectrum_le (supports k) P D Q u hP hD hDsum
    (infoReferenceMass_nonneg hk₀ hk hp H pool) (infoReferenceMass_sum k p H pool)
  have hcard : ((supports k : Finset (Finset (Fin n))).card : ℝ) = (n.choose k : ℝ) := by
    simp [supports, Finset.card_powersetCard]
  rw [hcard,hwhole] at h
  exact h

open Lean in
run_cmd do
  for decl in #[``infoReferenceMass, ``infoReferenceMass_sum, ``infoReferenceMass_nonneg,
      ``informationDensity_decompose, ``modifiedSuccess_le_informationTail] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold

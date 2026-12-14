import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.QuadricHull
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-! Restriction of a quadric to the rational normal curve and its secant. -/

open Polynomial
open scoped BigOperators

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

private def monomialDegree {k : ℕ} (m : QuadraticMonomial k) : ℕ :=
  (m.1.1 : ℕ) + (m.1.2 : ℕ)

/-- Restriction to the affine parametrization `x ↦ (1, x, ..., x^d)`. -/
noncomputable def restrictPolynomial {F : Type*} [Field F] {d : ℕ} (Q : Quadric F (d+1)) : F[X] :=
  ∑ m, monomial (monomialDegree m) (Q m)

private theorem restrictPolynomial_natDegree_le {F : Type*} [Field F]
    {d : ℕ} (Q : Quadric F (d+1)) : (restrictPolynomial Q).natDegree ≤ 2*d := by
  apply natDegree_sum_le_of_forall_le _
  intro m _
  have hi := m.1.1.isLt
  have hj := m.1.2.isLt
  exact (natDegree_monomial_le _).trans (by unfold monomialDegree; omega)

private theorem eval_on_curve_chart {F : Type*} [Field F] {d : ℕ} (Q : Quadric F (d+1))
    (a t : F) : evalQuadric Q (fun i => a * t ^ (i : ℕ)) =
      a^2 * (restrictPolynomial Q).eval t := by
  simp only [evalQuadric, restrictPolynomial, eval_finsetSum, eval_monomial, monomialDegree,
    pow_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- More than `2d` distinct affine parameters force the whole restriction to vanish. -/
theorem restrictPolynomial_eq_zero_of_many_points {F : Type*} [Field F] {d : ℕ}
    (Q : Quadric F (d+1)) (T : Finset F) (hT : 2*d < T.card)
    (h : ∀ t ∈ T, evalQuadric Q (fun i => t ^ (i : ℕ)) = 0) : restrictPolynomial Q = 0 := by
  classical
  by_contra h₀
  have hsub : T ⊆ (restrictPolynomial Q).roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots h₀]
    have he : evalQuadric Q (fun i => (1 : F) * t ^ (i : ℕ)) = 0 := by simpa using h t ht
    rwa [eval_on_curve_chart, one_pow, one_mul] at he
  have hcard : (restrictPolynomial Q).roots.toFinset.card ≤ (restrictPolynomial Q).roots.card :=
    Multiset.toFinset_card_le _
  exact (not_le_of_gt hT) ((Finset.card_le_card hsub).trans
    (hcard.trans ((card_roots' _).trans (restrictPolynomial_natDegree_le Q))))

private def firstSquare (d : ℕ) : QuadraticMonomial (d+1) :=
  ⟨(0, 0), le_rfl⟩

private def lastSquare (d : ℕ) : QuadraticMonomial (d+1) :=
  ⟨(Fin.last d, Fin.last d), le_rfl⟩

private def crossMonomial (d : ℕ) : QuadraticMonomial (d+1) :=
  ⟨(0, Fin.last d), Fin.zero_le _⟩

private theorem restrictPolynomial_coeff_endpoint {F : Type*} [Field F] {d : ℕ}
    (Q : Quadric F (d+1)) :
    (restrictPolynomial Q).coeff 0 = Q (firstSquare d) ∧
      (restrictPolynomial Q).coeff (2*d) = Q (lastSquare d) := by
  classical
  simp only [restrictPolynomial, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  constructor
  · rw [Finset.sum_eq_single (firstSquare d)]
    · simp [firstSquare, monomialDegree]
    · intro m _ hne
      apply ite_eq_right
      intro he
      apply hne
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;> simp [monomialDegree, firstSquare] at he ⊢ <;> omega
    · simp
  · rw [Finset.sum_eq_single (lastSquare d)]
    · simp [lastSquare, monomialDegree, two_mul]
    · intro m _ hne
      apply ite_eq_right
      intro he
      apply hne
      have hi := m.1.1.isLt
      have hj := m.1.2.isLt
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;> simp [monomialDegree, lastSquare] at he ⊢ <;> omega
    · simp

private theorem is_lastSquare_of_nonzero {F : Type*} [Field F] {d : ℕ}
    {v : Fin (d+1) → F} (hv : ∀ i : Fin (d+1), (i : ℕ) < d → v i = 0)
    (m : QuadraticMonomial (d+1)) (hm : v m.1.1 * v m.1.2 ≠ 0) : m = lastSquare d := by
  have hi := m.1.1.isLt
  have hj := m.1.2.isLt
  have h₁ : ¬ (m.1.1 : ℕ) < d := fun h => hm (by rw [hv _ h, zero_mul])
  have h₂ : ¬ (m.1.2 : ℕ) < d := fun h => hm (by rw [hv _ h, mul_zero])
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> simp [lastSquare] <;> omega

private theorem eval_zero_on_curve_of_restriction_zero {F : Type*} [Field F] {d : ℕ}
    {Q : Quadric F (d+1)} (hQ : restrictPolynomial Q = 0) {v : Fin (d+1) → F}
    (hv : v ∈ rationalNormalCone d) : evalQuadric Q v = 0 := by
  classical
  rcases hv with ⟨a, t, h⟩ | h
  · have he : v = fun i : Fin (d+1) => a * t ^ (i : ℕ) := funext h
    rw [he, eval_on_curve_chart, hQ, eval_zero, mul_zero]
  · have hlast : Q (lastSquare d) = 0 := by
      simpa [hQ] using (restrictPolynomial_coeff_endpoint Q).2.symm
    unfold evalQuadric
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : v m.1.1 * v m.1.2 = 0
    · rw [hm, mul_zero]
    · rw [is_lastSquare_of_nonzero h m hm, hlast, zero_mul]

private theorem eval_on_chord_of_restriction_zero {F : Type*} [Field F] {d : ℕ}
    {Q : Quadric F (d+1)} (hQ : restrictPolynomial Q = 0) {v : Fin (d+1) → F}
    (hv : v ∈ endpointChordCone d) :
    evalQuadric Q v = Q (crossMonomial d) * (v 0 * v (Fin.last d)) := by
  classical
  have hfirst : Q (firstSquare d) = 0 := by
    simpa [hQ] using (restrictPolynomial_coeff_endpoint Q).1.symm
  have hlast : Q (lastSquare d) = 0 := by
    simpa [hQ] using (restrictPolynomial_coeff_endpoint Q).2.symm
  unfold evalQuadric
  rw [Finset.sum_eq_single (crossMonomial d)]
  · rfl
  · intro m _ hne
    by_cases hm : v m.1.1 * v m.1.2 = 0
    · rw [hm, mul_zero]
    · have hu (i : Fin (d+1)) (hi : v i ≠ 0) : i = 0 ∨ i = Fin.last d := by
        have h₀ : ¬ (0 < (i : ℕ) ∧ (i : ℕ) < d) := fun h => hi (hv i h.1 h.2)
        have hi' := i.isLt
        rcases eq_or_ne (i : ℕ) 0 with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext (by simp; omega))
      have h₁ : v m.1.1 ≠ 0 := fun h => hm (by rw [h, zero_mul])
      have h₂ : v m.1.2 ≠ 0 := fun h => hm (by rw [h, mul_zero])
      rcases hu _ h₁ with h₁' | h₁' <;> rcases hu _ h₂ with h₂' | h₂'
      · have he : m = firstSquare d := Subtype.ext (Prod.ext h₁' h₂')
        rw [he, hfirst, zero_mul]
      · exact (hne (Subtype.ext (Prod.ext h₁' h₂'))).elim
      · have hb := m.2
        rw [h₁', h₂'] at hb
        have hw : Fin.last d = 0 := le_antisymm hb (Fin.zero_le _)
        have he : m = firstSquare d := Subtype.ext (Prod.ext (h₁'.trans hw) h₂')
        rw [he, hfirst, zero_mul]
      · have he : m = lastSquare d := Subtype.ext (Prod.ext h₁' h₂')
        rw [he, hlast, zero_mul]
  · simp

/-- Once the curve restriction is zero, a non-endpoint chord point supplies a
single extra condition and forces the quadric to vanish on the whole chord. -/
theorem eval_zero_on_curve_and_chord {F : Type*} [Field F] {d : ℕ}
    {Q : Quadric F (d+1)} (hQ : restrictPolynomial Q = 0) {u : Fin (d+1) → F}
    (hu : u ∈ endpointChordCone d) (hfirst : u 0 ≠ 0) (hlast : u (Fin.last d) ≠ 0)
    (h : evalQuadric Q u = 0) {v : Fin (d+1) → F}
    (hv : v ∈ rationalNormalCone d ∪ endpointChordCone d) : evalQuadric Q v = 0 := by
  rcases hv with hv | hv
  · exact eval_zero_on_curve_of_restriction_zero hQ hv
  · have he := eval_on_chord_of_restriction_zero hQ hu
    rw [h, eq_comm, mul_eq_zero] at he
    rw [eval_on_chord_of_restriction_zero hQ hv, he.resolve_right (mul_ne_zero hfirst hlast), zero_mul]

/-- A sample with more than `2d` distinct affine curve points and one interior
chord point has exactly the curve-plus-chord hull, even after adding other points
from that union. -/
theorem quadraticHull_sample_curve_and_chord {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    (S : Set (Fin (d+1) → F)) (T : Finset F) (hT : 2*d < T.card)
    (hcurve : ∀ t ∈ T, (fun i : Fin (d+1) => t ^ (i : ℕ)) ∈ S)
    (hsub : S ⊆ rationalNormalCone d ∪ endpointChordCone d) {u : Fin (d+1) → F}
    (hu : u ∈ S) (huchord : u ∈ endpointChordCone d) (hfirst : u 0 ≠ 0)
    (hlast : u (Fin.last d) ≠ 0) :
    quadraticHull S = rationalNormalCone d ∪ endpointChordCone d := by
  ext v
  constructor
  · intro hv
    rw [← quadraticHull_rationalNormal_union_endpointChord hd]
    exact fun Q h => hv Q fun w hw => h w (hsub hw)
  · intro hv Q hQ
    apply eval_zero_on_curve_and_chord _ huchord hfirst hlast (hQ u hu) hv
    exact restrictPolynomial_eq_zero_of_many_points Q T hT fun t ht => hQ _ (hcurve t ht)

private noncomputable def restrictionCoordinates {F : Type*} [Field F] (d : ℕ) :
    Quadric F (d+1) →ₗ[F] ((Fin (2*d+1) → F) × F) where
  toFun Q := (fun i => (restrictPolynomial Q).coeff i, Q (crossMonomial d))
  map_add' P Q := by
    ext i
    · simp [restrictPolynomial, Finset.sum_add_distrib]
    · rfl
  map_smul' c Q := by
    ext i
    · simp [restrictPolynomial, Finsupp.single_apply, Finset.mul_sum, mul_ite]
    · rfl

private theorem restrictPolynomial_single {F : Type*} [Field F] {d : ℕ}
    (m : QuadraticMonomial (d+1)) :
    restrictPolynomial (Pi.single m (1 : F)) = monomial (monomialDegree m) 1 := by
  classical
  simp [restrictPolynomial, Pi.single_apply, apply_ite, Finset.sum_ite_eq']

private def selectedMonomial {d : ℕ} (hd : 2 ≤ d) (i : Fin (2*d+1)) :
    QuadraticMonomial (d+1) :=
  if he : (i : ℕ) = d then
    ⟨(⟨1, by omega⟩, ⟨d-1, by omega⟩), by change 1 ≤ d-1; omega⟩
  else if hlt : (i : ℕ) < d then
    ⟨(0, ⟨i, by omega⟩), Fin.zero_le _⟩
  else
    ⟨(⟨(i : ℕ)-d, by omega⟩, Fin.last d), by change (i : ℕ)-d ≤ d; omega⟩

private theorem selectedMonomial_degree {d : ℕ} (hd : 2 ≤ d) (i : Fin (2*d+1)) :
    monomialDegree (selectedMonomial hd i) = i := by
  by_cases he : (i : ℕ) = d
  · simp [selectedMonomial, monomialDegree, he]
    omega
  · by_cases hlt : (i : ℕ) < d
    · simp [selectedMonomial, monomialDegree, he, hlt]
    · simp [selectedMonomial, monomialDegree, he, hlt]
      omega

private theorem selectedMonomial_ne_cross {d : ℕ} (hd : 2 ≤ d) (i : Fin (2*d+1)) :
    selectedMonomial hd i ≠ crossMonomial d := by
  intro heq
  by_cases he : (i : ℕ) = d
  · have h := congrArg (fun m : QuadraticMonomial (d+1) => (m.1.1 : ℕ)) heq
    simp [selectedMonomial, crossMonomial, he] at h
  · by_cases hlt : (i : ℕ) < d
    · have h := congrArg (fun m : QuadraticMonomial (d+1) => (m.1.2 : ℕ)) heq
      simp [selectedMonomial, crossMonomial, he, hlt] at h
    · have h := congrArg (fun m : QuadraticMonomial (d+1) => (m.1.1 : ℕ)) heq
      simp [selectedMonomial, crossMonomial, he, hlt] at h
      omega

private theorem restrictionCoordinates_selected {F : Type*} [Field F] {d : ℕ}
    (hd : 2 ≤ d) (i : Fin (2*d+1)) :
    restrictionCoordinates (F := F) d (Pi.single (selectedMonomial hd i) 1) =
      (Pi.single i 1, 0) := by
  classical
  have hne := selectedMonomial_ne_cross hd i
  apply Prod.ext
  · funext j
    change (restrictPolynomial (Pi.single (selectedMonomial hd i) (1 : F))).coeff j = (Pi.single i 1 : Fin (2*d+1) → F) j
    rw [restrictPolynomial_single, coeff_monomial, Finsupp.single_apply, selectedMonomial_degree]
    simp only [Pi.single_apply, Fin.ext_iff]
    by_cases hji : (j : ℕ) = i
    · simp [hji]
    · simp [hji, Ne.symm hji]
  · change (Pi.single (selectedMonomial hd i) 1 : Quadric F (d+1)) (crossMonomial d) = 0
    simp [Ne.symm hne]

private theorem restrictionCoordinates_surjective {F : Type*} [Field F] {d : ℕ} (hd : 2 ≤ d) :
    Function.Surjective (restrictionCoordinates (F := F) d) := by
  classical
  intro ⟨a, c⟩
  let i₀ : Fin (2*d+1) := ⟨d, by omega⟩
  have hcross : restrictionCoordinates d (Pi.single (crossMonomial d) (1 : F)) =
      (Pi.single i₀ 1, 1) := by
    apply Prod.ext
    · funext j
      change (restrictPolynomial (Pi.single (crossMonomial d) (1 : F))).coeff j = (Pi.single i₀ 1 : Fin (2*d+1) → F) j
      rw [restrictPolynomial_single, coeff_monomial, Finsupp.single_apply]
      simp only [crossMonomial, monomialDegree, Fin.val_zero, Fin.val_last, zero_add, Pi.single_apply, Fin.ext_iff]
      change (if (i₀ : ℕ) = j then (1 : F) else 0) = if (j : ℕ) = i₀ then 1 else 0
      by_cases hji : (j : ℕ) = i₀
      · simp [hji]
      · simp [hji, Ne.symm hji]
    · change (Pi.single (crossMonomial d) 1 : Quadric F (d+1)) (crossMonomial d) = 1
      simp
  refine ⟨(∑ i, a i • Pi.single (selectedMonomial hd i) 1) +
    c • (Pi.single (crossMonomial d) 1 - Pi.single (selectedMonomial hd i₀) 1), ?_⟩
  simp only [map_add, map_sum, map_smul, map_sub, restrictionCoordinates_selected hd, hcross]
  have hterm (i : Fin (2*d+1)) :
      a i • (Pi.single i 1, (0 : F)) = (a i • (Pi.single i 1 : Fin (2*d+1) → F), 0) := by
    ext <;> simp
  have hdiff : c • ((Pi.single i₀ 1, (1 : F)) - (Pi.single i₀ 1, 0)) =
      ((0 : Fin (2*d+1) → F), c) := by
    ext <;> simp
  simp_rw [hterm, hdiff]
  apply Prod.ext
  · funext j
    simp only [Prod.fst_add, Pi.add_apply, Pi.zero_apply, add_zero]
    change (LinearMap.fst F (Fin (2*d+1) → F) F (∑ i, (a i • Pi.single i 1, (0 : F)))) j = a j
    rw [map_sum]
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  · simp only [Prod.snd_add]
    suffices (∑ i, (a i • Pi.single i 1, (0 : F)) : (Fin (2*d+1) → F) × F).2 = 0 by
      rw [this, zero_add]
    change LinearMap.snd F (Fin (2*d+1) → F) F _ = _
    simp only [map_sum, LinearMap.snd_apply, Finset.sum_const_zero]

private theorem restrictPolynomial_eq_zero_of_coeff_zero {F : Type*} [Field F] {d : ℕ}
    {Q : Quadric F (d+1)} (h : ∀ i : Fin (2*d+1), (restrictPolynomial Q).coeff i = 0) :
    restrictPolynomial Q = 0 := by
  ext n
  by_cases hn : n ≤ 2*d
  · exact h ⟨n, by omega⟩
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_zero]
    exact lt_of_le_of_lt (restrictPolynomial_natDegree_le Q) (by omega)

/-- Any code generated by columns on a rational normal curve has Schur-square
rank at most `2d+1`, including scaled columns and the point at infinity. -/
theorem quadraticEvaluation_rank_le_on_rationalNormal {F : Type*} [Field F] {d : ℕ}
    {ι : Type*} (v : ι → Fin (d+1) → F) (h : Set.range v ⊆ rationalNormalCone d) :
    Module.finrank F (quadraticEvaluation v).range ≤ 2*d+1 := by
  let r := (LinearMap.fst F (Fin (2*d+1) → F) F).comp (restrictionCoordinates (F := F) d)
  have hker : r.ker ≤ (quadraticEvaluation v).ker := by
    intro Q hQ
    apply LinearMap.mem_ker.mpr
    have hr := LinearMap.mem_ker.mp hQ
    have hrest := restrictPolynomial_eq_zero_of_coeff_zero (fun i => congrFun hr i)
    funext i
    exact eval_zero_on_curve_of_restriction_zero hrest (h (Set.mem_range_self i))
  have h₁ := (quadraticEvaluation v).finrank_range_add_finrank_ker
  have h₂ := r.finrank_range_add_finrank_ker
  have hr : Module.finrank F r.range ≤ 2*d+1 := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using r.range.finrank_le
  have hmono := Submodule.finrank_mono hker
  omega

/-- The sample in Theorem 6 contributes exactly `2d+2` independent quadratic
conditions in coordinates where the chord joins the endpoints. -/
theorem quadraticEvaluation_rank_sample_curve_and_chord {F : Type*} [Field F] {d : ℕ}
    (hd : 3 ≤ d) {ι : Type*} (v : ι → Fin (d+1) → F)
    (T : Finset F) (hT : 2*d < T.card)
    (hcurve : ∀ t ∈ T, (fun i : Fin (d+1) => t ^ (i : ℕ)) ∈ Set.range v)
    (hsub : Set.range v ⊆ rationalNormalCone d ∪ endpointChordCone d) {u : Fin (d+1) → F}
    (hu : u ∈ Set.range v) (huchord : u ∈ endpointChordCone d) (hfirst : u 0 ≠ 0)
    (hlast : u (Fin.last d) ≠ 0) : Module.finrank F (quadraticEvaluation v).range = 2*d+2 := by
  have hker : (quadraticEvaluation v).ker = (restrictionCoordinates (F := F) d).ker := by
    ext Q
    simp only [LinearMap.mem_ker]
    constructor
    · intro hQ
      have hv (w : Fin (d+1) → F) (hw : w ∈ Set.range v) : evalQuadric Q w = 0 := by
        obtain ⟨i, rfl⟩ := hw
        exact congrFun hQ i
      have hrest := restrictPolynomial_eq_zero_of_many_points Q T hT fun t ht => hv _ (hcurve t ht)
      have hcross : Q (crossMonomial d) = 0 := by
        have he := eval_on_chord_of_restriction_zero hrest huchord
        rw [hv _ hu, eq_comm, mul_eq_zero] at he
        exact he.resolve_right (mul_ne_zero hfirst hlast)
      change (fun i : Fin (2*d+1) => (restrictPolynomial Q).coeff i, Q (crossMonomial d)) = 0
      simp [hrest, hcross]
      rfl
    · intro hQ
      have hcross : Q (crossMonomial d) = 0 := congrArg Prod.snd hQ
      have hrest : restrictPolynomial Q = 0 :=
        restrictPolynomial_eq_zero_of_coeff_zero (fun i => congrFun (congrArg Prod.fst hQ) i)
      funext i
      change evalQuadric Q (v i) = 0
      rcases hsub (Set.mem_range_self i) with hc | hc
      · exact eval_zero_on_curve_of_restriction_zero hrest hc
      · rw [eval_on_chord_of_restriction_zero hrest hc, hcross, zero_mul]
  have h₁ := (quadraticEvaluation v).finrank_range_add_finrank_ker
  have h₂ := (restrictionCoordinates (F := F) d).finrank_range_add_finrank_ker
  have hr := LinearMap.range_eq_top.mpr (restrictionCoordinates_surjective (F := F) (d := d) (by omega))
  rw [hker] at h₁
  rw [hr, finrank_top, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Module.finrank_self] at h₂
  omega

/-- The computed Schur-square rank excludes equality with any code generated by
columns on a rational normal curve, as for generalized Reed--Solomon evaluation. -/
theorem generatedCode_ne_of_schur_rank {F : Type*} [Field F] {d : ℕ} {ι : Type*}
    (v w : ι → Fin (d+1) → F) (hv : 2*d+1 < Module.finrank F (quadraticEvaluation v).range)
    (hw : Set.range w ⊆ rationalNormalCone d) : generatedCode v ≠ generatedCode w := by
  intro heq
  have hr := quadraticEvaluation_rank_le_on_rationalNormal w hw
  rw [quadraticEvaluation_range_eq_schurSquare, ← heq,
    ← quadraticEvaluation_range_eq_schurSquare] at hr
  exact (not_le_of_gt hv) hr

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification

import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RestrictionMarginal

/-! Restricting a uniform Reed–Muller codeword to linear coordinates. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open InfoTheory.Solutions.ReedMullerCapacityGeneralDmcSupport
  (reedMullerCode_comp_linear)
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2

private def takeCoordinates {n d : ℕ} (h : n ≤ d) : Point d →ₗ[ZMod 2] Point n :=
  LinearMap.pi fun j => LinearMap.proj (Fin.castLE h j)

private def padCoordinates {n d : ℕ} : Point n →ₗ[ZMod 2] Point d where
  toFun x i := if h : i.val < n then x ⟨i.val, h⟩ else 0
  map_add' x y := by ext i; by_cases h : i.val < n <;> simp [h]
  map_smul' k x := by ext i; by_cases h : i.val < n <;> simp [h]

private theorem take_pad {n d : ℕ} (h : n ≤ d) (x : Point n) :
    takeCoordinates h (padCoordinates x) = x := by
  ext i
  change (if hi : i.val < n then x ⟨i.val, hi⟩ else 0) = x i
  rw [dite_eq_left i.isLt]

private theorem lift_codeword {n d r : ℕ} (h : n ≤ d) {f : Point n → ZMod 2}
    (hf : f ∈ reedMullerCode n r) : (fun x => f (takeCoordinates h x)) ∈ reedMullerCode d r := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    apply Submodule.subset_span
    refine ⟨S.map (Fin.castLEEmb h), by simpa using hS, ?_⟩
    ext x
    unfold rmMonomial
    rw [prod_map]
    rfl
  · exact Submodule.zero_mem _
  · intro f g _ _ hf hg
    exact Submodule.add_mem _ hf hg
  · intro a f _ hf
    exact Submodule.smul_mem _ a hf

private theorem drop_codeword {n d r : ℕ} (h : n ≤ d) {f : Point d → ZMod 2}
    (hf : f ∈ reedMullerCode d r) : (fun x : Point n => f (padCoordinates x)) ∈ reedMullerCode n r := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    by_cases hSmall : ∀ j ∈ S, (j : ℕ) < n
    · let T : Finset (Fin n) := univ.filter (fun j => Fin.castLE h j ∈ S)
      have hT : T.map (Fin.castLEEmb h) = S := by
        ext j
        constructor
        · intro hj
          obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
          exact (mem_filter.mp hi).2
        · intro hj
          exact mem_map.mpr ⟨⟨j.val, hSmall j hj⟩, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
      have htCard : T.card ≤ r := by
        rw [← card_map (f := Fin.castLEEmb h), hT]
        exact hS
      apply Submodule.subset_span
      refine ⟨T, htCard, ?_⟩
      ext x
      unfold rmMonomial
      rw [← hT, prod_map]
      apply prod_congr rfl
      intro i _
      change (if hi : i.val < n then x ⟨i.val, hi⟩ else 0) = x i
      rw [dite_eq_left i.isLt]
    · have hz : ∃ j ∈ S, ¬ j.val < n := by simpa only [not_forall, exists_prop] using hSmall
      obtain ⟨j, hj, hj'⟩ := hz
      have hz' : (fun x : Point n => rmMonomial d S (padCoordinates x)) = 0 := by
        ext x
        exact prod_eq_zero hj (dite_eq_right hj')
      rw [hz']
      exact Submodule.zero_mem _
  · exact Submodule.zero_mem _
  · intro f g _ _ hf hg
    exact Submodule.add_mem _ hf hg
  · intro a f _ hf
    exact Submodule.smul_mem _ a hf

/-- Linear precomposition preserves the RM order even across dimensions. -/
theorem reedMullerCode_comp_linear_dimensions {n m r : ℕ} {f : Point m → ZMod 2}
    (hf : f ∈ reedMullerCode m r) (p : Point n →ₗ[ZMod 2] Point m) :
    (fun x => f (p x)) ∈ reedMullerCode n r := by
  let d := max n m
  have hn : n ≤ d := le_max_left _ _
  have hm : m ≤ d := le_max_right _ _
  let p' : Point d →ₗ[ZMod 2] Point d :=
    padCoordinates.comp (p.comp (takeCoordinates hn))
  have h' := drop_codeword hn (reedMullerCode_comp_linear (lift_codeword hm hf) p')
  have hEq : (fun x : Point n => f (takeCoordinates hm (p' (padCoordinates x)))) = fun x => f (p x) := by
    ext x
    change f (takeCoordinates hm (padCoordinates (p (takeCoordinates hn (padCoordinates x))))) = _
    rw [take_pad, take_pad]
  exact hEq ▸ h'

/-- Pull back codeword restrictions along a linear isomorphism onto the
subspace. This map is defined on the frozen Reed–Muller models in both dimensions. -/
@[simps]
noncomputable def restrictCodeword {n d r : ℕ} {U : Submodule (ZMod 2) (Point n)}
    (e : Point d ≃ₗ[ZMod 2] U) : reedMullerCode n r →ₗ[ZMod 2] reedMullerCode d r where
  toFun c := ⟨fun x => c.val (e x), reedMullerCode_comp_linear_dimensions c.property (U.subtype.comp e.toLinearMap)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every lower-dimensional Reed–Muller word extends over the ambient code. -/
theorem restrictCodeword_surjective {n d r : ℕ} {U : Submodule (ZMod 2) (Point n)}
    (e : Point d ≃ₗ[ZMod 2] U) : Function.Surjective (restrictCodeword (r := r) e) := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl U
  let P := U.projectionOnto K hK
  let p := e.symm.toLinearMap.comp P
  intro c
  refine ⟨⟨fun x => c.val (p x), reedMullerCode_comp_linear_dimensions c.property p⟩, ?_⟩
  apply Subtype.ext
  ext x
  change c.val (e.symm (P (e x : Point n))) = c.val x
  rw [Submodule.projectionOnto_apply_left, e.symm_apply_apply]

private noncomputable def split_surjection {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [Module (ZMod 2) A] [Module (ZMod 2) B]
    (p : A →ₗ[ZMod 2] B) (hp : Function.Surjective p) : A ≃ B × p.ker where
  toFun a := ⟨p a, ⟨a - (hp (p a)).choose, by simp [map_sub, (hp (p a)).choose_spec]⟩⟩
  invFun z := (hp z.1).choose + z.2.val
  left_inv a := by simp
  right_inv z := by
    obtain ⟨b, k, hk⟩ := z
    have hb : p ((hp b).choose + k) = b := by simp [map_add, (hp b).choose_spec, LinearMap.mem_ker.mp hk]
    apply Prod.ext
    · exact hb
    · apply Subtype.ext
      change (hp b).choose + k - (hp (p ((hp b).choose + k))).choose = k
      rw [hb]
      abel

private theorem card_fibers_by_subtype {n d r : ℕ} {U : Submodule (ZMod 2) (Point n)}
    (e : Point d ≃ₗ[ZMod 2] U) (g : Point d → ZMod 2) :
    Nat.card {c : reedMullerCode n r | (restrictCodeword e c).val = g} =
      Nat.card {c : reedMullerCode d r | c.val = g} * Nat.card ((restrictCodeword (r := r) e).ker) := by
  let p := restrictCodeword (r := r) e
  let z := split_surjection p (restrictCodeword_surjective e)
  let E : {c : reedMullerCode n r | (p c).val = g} ≃
      {c : reedMullerCode d r | c.val = g} × p.ker :=
    ⟨fun c => (⟨(z c.val).1, c.property⟩, (z c.val).2),
     fun c => ⟨z.symm (c.1.val, c.2), by
      have h := congrArg Prod.fst (z.apply_symm_apply (c.1.val, c.2))
      exact (congrArg Subtype.val h).trans c.1.property⟩,
     fun c => Subtype.ext (z.symm_apply_apply c.val),
     fun c => by
      have hz := z.apply_symm_apply (c.1.val, c.2)
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst hz
      · change (z (z.symm (c.1.val, c.2))).2 = c.2
        exact congrArg Prod.snd hz⟩
  exact (Nat.card_congr E).trans (Nat.card_prod _ _)

/-- Lemma 1(3), lower-dimensional marginal law. Every pair of labels on a
linear subspace has precisely its probability under the smaller uniform RM
code and the same memoryless channel. -/
theorem jointRestrictionProbability_eq_lowerDimension {n d r k : ℕ} (W : DMC Bool (Fin k))
    {U : Submodule (ZMod 2) (Point n)} (e : Point d ≃ₗ[ZMod 2] U)
    (f : Point n → ZMod 2) (y : Point n → Fin k) :
    jointRestrictionProbability (r := r) W (↑U : Set (Point n)) f y =
      jointRestrictionProbability (r := r) W (Set.univ : Set (Point d))
        (fun x => f (e x)) (fun x => y (e x)) := by
  classical
  simp only [jointRestrictionProbability_eq_fiber_product]
  let p := restrictCodeword (r := r) e
  let g (x : Point d) := f (e x)
  have hFull := Nat.card_congr (split_surjection p (restrictCodeword_surjective e))
  rw [Nat.card_prod] at hFull
  have hFib : (Nat.card {c : reedMullerCode n r | ∀ x ∈ (↑U : Set (Point n)), c.val x = f x} : ℝ) =
      (Nat.card {c : reedMullerCode d r | ∀ x ∈ (Set.univ : Set (Point d)), c.val x = g x} : ℝ) *
      (Nat.card p.ker : ℝ) := by
    have h₁ : {c : reedMullerCode n r | ∀ x ∈ (↑U : Set (Point n)), c.val x = f x} =
        {c : reedMullerCode n r | (p c).val = g} := by
      ext c
      constructor
      · intro hc
        funext x
        exact hc (e x) (e x).property
      · intro hc x hx
        obtain ⟨u, hu⟩ := e.surjective ⟨x, hx⟩
        have h := congrFun hc u
        change c.val (e u : Point n) = f (e u : Point n) at h
        rw [hu] at h
        exact h
    have h₂ : {c : reedMullerCode d r | c.val = g} =
        {c : reedMullerCode d r | ∀ x ∈ (Set.univ : Set (Point d)), c.val x = g x} := by
      ext c
      simp [funext_iff]
    rw [h₁, card_fibers_by_subtype e g, h₂, Nat.cast_mul]
  have hProd : (∏ x ∈ univ.filter (fun x : Point n => x ∈ (↑U : Set (Point n))), W.trans (decide (f x = 1)) (y x)) =
      ∏ x : Point d, W.trans (decide (g x = 1)) (y (e x)) := by
    symm
    apply prod_bij (fun x _ => (e x : Point n))
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _, (e i).property⟩
    · intro i _ j _ h
      exact e.injective (Subtype.ext h)
    · intro i hi
      obtain ⟨j, hj⟩ := e.surjective ⟨i, (mem_filter.mp hi).2⟩
      exact ⟨j, mem_univ _, congrArg Subtype.val hj⟩
    · intros
      rfl
  simp only [prod_filter, Set.mem_univ, ite_true] at hProd ⊢
  rw [hProd, hFib, hFull, Nat.cast_mul]
  have hKer : (Nat.card p.ker : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := p.ker)).ne'
  rw [mul_div_mul_right _ _ hKer]
  rfl

run_cmd do
  for result in #[``reedMullerCode_comp_linear_dimensions, ``restrictCodeword_surjective,
      ``jointRestrictionProbability_eq_lowerDimension] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc

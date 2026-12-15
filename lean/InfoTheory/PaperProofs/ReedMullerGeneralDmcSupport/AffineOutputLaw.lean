import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.EntropyInitialization

/-! Affine invariance of the Reed–Muller code and translation invariance of its output law. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc (reedMullerCode_mono)
open InfoTheory.Solutions.ReedMullerCapacityGeneralDmcSupport (reedMullerCode_comp_linear)
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Word (m : ℕ) := Point m → ZMod 2

private def supportedMonomialSpan {m : ℕ} (S : Finset (Fin m)) : Submodule (ZMod 2) (Word m) :=
  Submodule.span (ZMod 2) {w | ∃ T ⊆ S, w = rmMonomial m T}

private theorem translated_monomial_supported {m : ℕ} (v : Point m) (S : Finset (Fin m)) :
    (fun x => rmMonomial m S (x + v)) ∈ supportedMonomialSpan S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have hh : (fun x => rmMonomial m ∅ (x + v)) = rmMonomial m ∅ := by funext x; simp [rmMonomial]
      rw [hh]
      exact Submodule.subset_span ⟨∅, Subset.rfl, rfl⟩
  | @insert i S hi ih =>
      have mulMem {w : Word m} (hw : w ∈ supportedMonomialSpan S) :
          (fun x => (x i + v i) * w x) ∈ supportedMonomialSpan (insert i S) := by
        refine Submodule.span_induction (p := fun w _ =>
          (fun x => (x i + v i) * w x) ∈ supportedMonomialSpan (insert i S)) ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨T, hT, rfl⟩
          have hiT : i ∉ T := fun h => hi (hT h)
          have hExpand : (fun x => (x i + v i) * rmMonomial m T x) =
              rmMonomial m (insert i T) + v i • rmMonomial m T := by
            funext x
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rmMonomial, prod_insert hiT, add_mul]
          rw [hExpand]
          exact Submodule.add_mem _ (Submodule.subset_span ⟨insert i T, insert_subset_insert _ hT, rfl⟩)
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, hT.trans (subset_insert _ _), rfl⟩))
        · convert (supportedMonomialSpan (insert i S)).zero_mem using 1
          funext x
          simp
        · intro a b _ _ ha hb
          convert Submodule.add_mem (supportedMonomialSpan (insert i S)) ha hb using 1
          funext x
          simp only [Pi.add_apply, mul_add]
        · intro c a _ ha
          convert Submodule.smul_mem (supportedMonomialSpan (insert i S)) c ha using 1
          funext x
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
      convert mulMem ih using 1
      funext x
      simp only [rmMonomial, prod_insert hi, Pi.add_apply]

/-- Every translation preserves the original Reed–Muller degree bound. -/
theorem reedMullerCode_comp_translate {m r : ℕ} {f : Word m} (hf : f ∈ reedMullerCode m r) (v : Point m) :
    (fun x => f (x + v)) ∈ reedMullerCode m r := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    refine (Submodule.span_le.mpr ?_) (translated_monomial_supported v S)
    rintro f ⟨T, hT, rfl⟩
    exact Submodule.subset_span ⟨T, (card_le_card hT).trans hS, rfl⟩
  · exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    exact Submodule.add_mem _ ha hb
  · intro a f _ hf
    exact Submodule.smul_mem _ a hf

/-- Precomposition by any affine map preserves the code, including
noninvertible linear parts, as stated in Proposition 1(3). -/
theorem reedMullerCode_comp_affine {m r : ℕ} {f : Word m} (hf : f ∈ reedMullerCode m r)
    (A : Point m →ₗ[ZMod 2] Point m) (v : Point m) : (fun x => f (A x + v)) ∈ reedMullerCode m r :=
  reedMullerCode_comp_linear (reedMullerCode_comp_translate hf v) A

private theorem binary_add_self (a : ZMod 2) : a + a = 0 := by decide +revert

private theorem point_translate_twice {m : ℕ} (v x : Point m) : (x + v) + v = x := by
  funext j
  simp [add_assoc, binary_add_self]

/-- Translation is a permutation of the evaluation coordinates. -/
def coordinateTranslate {m : ℕ} (v : Point m) : Point m ≃ Point m :=
  ⟨fun x => x + v, fun x => x + v, point_translate_twice v, point_translate_twice v⟩

private noncomputable def translateCodeword {m r : ℕ} (v : Point m) : reedMullerCode m r ≃ reedMullerCode m r :=
  let tr := fun c : reedMullerCode m r => ⟨fun x => c.val (x + v), reedMullerCode_comp_translate c.property v⟩
  ⟨tr, tr, fun c => Subtype.ext (funext fun x => congrArg c.val (point_translate_twice v x)),
    fun c => Subtype.ext (funext fun x => congrArg c.val (point_translate_twice v x))⟩

/-- Translation acts on the complete output vector by precomposition. -/
def translateOutput {m k : ℕ} (v : Point m) : (Point m → Fin k) ≃ (Point m → Fin k) :=
  (coordinateTranslate v).symm.arrowCongr (Equiv.refl (Fin k))

private theorem jointAtom_translate {m r k : ℕ} (W : DMC Bool (Fin k)) (v : Point m) (a : JointState m r k) :
    jointAtom W (translateCodeword v a.1, translateOutput v a.2) = jointAtom W a := by
  classical
  unfold jointAtom
  congr 1
  exact (coordinateTranslate v).prod_comp (fun x => W.trans (decide (a.1.val x = 1)) (a.2 x))

/-- Simultaneous translation of the input word and all output coordinates. -/
noncomputable def jointStateTranslate {m r k : ℕ} (v : Point m) : JointState m r k ≃ JointState m r k :=
  (translateCodeword v).prodCongr (translateOutput v)

@[simp]
theorem jointStateTranslate_word_origin {m r k : ℕ} (v : Point m) (a : JointState m r k) :
    (jointStateTranslate v a).1.val 0 = a.1.val v := by
  change a.1.val (0+v) = a.1.val v
  rw [zero_add]

@[simp]
theorem jointStateTranslate_output {m r k : ℕ} (v : Point m) (a : JointState m r k) :
    (jointStateTranslate v a).2 = translateOutput v a.2 := rfl

/-- Every observable has the same expectation under joint translation. -/
theorem jointState_translate_expectation {m r k : ℕ} (W : DMC Bool (Fin k)) (v : Point m)
    (f : JointState m r k → ℝ) :
    (by classical exact ∑ a : JointState m r k, jointAtom W a * f a) =
      (by classical exact ∑ a : JointState m r k, jointAtom W a * f (jointStateTranslate v a)) := by
  classical
  rw [← (jointStateTranslate v).sum_comp (fun a : JointState m r k => jointAtom W a * f a)]
  exact sum_congr rfl fun a _ => by rw [show jointAtom W (jointStateTranslate v a) = jointAtom W a from
    jointAtom_translate W v a]

private noncomputable local instance rmAffineCodeFintype (m r : ℕ) :
    Fintype (reedMullerCode m r) := by classical infer_instance

/-- A fixed coordinate translation leaves every atom of the actual
Reed–Muller marginal output law unchanged. -/
theorem reedMullerOutputLaw_translate_pmf {m r k : ℕ} (W : DMC Bool (Fin k))
    (v : Point m) (y : Point m → Fin k) :
    (reedMullerOutputLaw (r := r) W).pmf (translateOutput v y) = (reedMullerOutputLaw (r := r) W).pmf y := by
  classical
  simp only [reedMullerOutputLaw, ProbDist.snd, reedMullerJointLaw_pmf]
  rw [← (translateCodeword v).sum_comp (fun c : reedMullerCode m r => jointAtom W (c, translateOutput v y))]
  exact sum_congr rfl fun c _ => jointAtom_translate W v (c,y)

/-- The entire actual marginal output law is invariant under each translation. -/
theorem reedMullerOutputLaw_map_translate {m r k : ℕ} (W : DMC Bool (Fin k)) (v : Point m) :
    (reedMullerOutputLaw (r := r) W).map (translateOutput v) = reedMullerOutputLaw (r := r) W := by
  classical
  unfold ProbDist.map
  congr
  funext y
  rw [sum_eq_single ((translateOutput v).symm y)]
  · rw [ite_eq_left ((translateOutput v).apply_symm_apply y)]
    obtain ⟨z, rfl⟩ := (translateOutput v).surjective y
    rw [(translateOutput v).symm_apply_apply]
    exact (reedMullerOutputLaw_translate_pmf (r := r) W v z).symm
  · intro z _ h
    exact ite_eq_right (fun hz => h ((translateOutput v).eq_symm_apply.mpr hz))
  · intro h
    exact False.elim (h (mem_univ _))

run_cmd do
  for result in #[``reedMullerCode_comp_translate, ``reedMullerCode_comp_affine,
      ``reedMullerOutputLaw_translate_pmf, ``reedMullerOutputLaw_map_translate,
      ``jointStateTranslate_word_origin, ``jointStateTranslate_output, ``jointState_translate_expectation] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc

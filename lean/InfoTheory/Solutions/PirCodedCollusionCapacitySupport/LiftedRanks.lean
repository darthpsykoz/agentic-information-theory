import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import InfoTheory.Problems.PirCodedCollusionCapacity

/-!
# Rank bounds for storage-field-linear PIR

The lift adds the answer coefficient spaces after multiplying them by their
storage columns. This generalizes the relation and triple bounds of
`MdsPirLinearCapLemmas` to arbitrary server count and storage dimension.
-/

open Module
open scoped BigOperators

namespace InfoTheory.Solutions.PirCodedCollusionCapacitySupport

variable {F : Type*} [Field F] {ι κ E : Type*} [Fintype ι] [Fintype κ]
variable [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- The sum of lifted answer rows, with one output coordinate per storage row. -/
def liftedSum (g : ι → κ → F) (Y : ι → Submodule F E) :
    (∀ i, Y i) →ₗ[F] (κ → E) :=
  LinearMap.pi fun k => ∑ i, g i k • ((Y i).subtype.comp (LinearMap.proj i))

omit [Fintype κ] [FiniteDimensional F E] in
@[simp] theorem liftedSum_apply (g : ι → κ → F) (Y : ι → Submodule F E)
    (y : ∀ i, Y i) (k : κ) :
    liftedSum g Y y k = ∑ i, g i k • (y i : E) := by
  simp [liftedSum, LinearMap.sum_apply]

omit [Fintype κ] in
private theorem rank_nullity_liftedSum (g : ι → κ → F) (Y : ι → Submodule F E) :
    finrank F (LinearMap.range (liftedSum g Y)) +
      finrank F (LinearMap.ker (liftedSum g Y)) = ∑ i, finrank F (Y i) := by
  rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi_fintype]

/-- Restricting each input to its intersection with the chosen server's query
space bounds the dimension of the restricted image by the storage dimension
times that server's local rank. This holds for arbitrary storage columns. -/
theorem liftedSum_rank_add_intersections_le (g : ι → κ → F)
    (Y : ι → Submodule F E) (i : ι) :
    finrank F (LinearMap.range (liftedSum g Y)) + ∑ j, finrank F ↥(Y i ⊓ Y j) ≤
      (∑ j, finrank F (Y j)) + Fintype.card κ * finrank F (Y i) := by
  let Z : ι → Submodule F E := fun j => Y i ⊓ Y j
  let incl : (∀ j, Z j) →ₗ[F] (∀ j, Y j) :=
    LinearMap.pi fun j => (Submodule.inclusion inf_le_right).comp (LinearMap.proj j)
  have hcomp (z : ∀ j, Z j) : liftedSum g Y (incl z) = liftedSum g Z z := by
    ext k
    simp only [liftedSum_apply]
    rfl
  have hker : finrank F (LinearMap.ker (liftedSum g Z)) ≤
      finrank F (LinearMap.ker (liftedSum g Y)) := by
    have hmem (z : ∀ j, Z j) (hz : z ∈ LinearMap.ker (liftedSum g Z)) :
        incl z ∈ LinearMap.ker (liftedSum g Y) := by
      simpa only [LinearMap.mem_ker, hcomp] using hz
    apply LinearMap.finrank_le_finrank_of_injective (f := incl.restrict hmem)
    intro a b hab
    apply Subtype.ext
    funext j
    apply Subtype.ext
    exact congrArg (fun z : LinearMap.ker (liftedSum g Y) => (z.1 j : E)) hab
  let into : LinearMap.range (liftedSum g Z) →ₗ[F] (κ → Y i) :=
    LinearMap.pi fun k =>
      ((LinearMap.proj k).comp (LinearMap.range (liftedSum g Z)).subtype).codRestrict (Y i)
        (by
          rintro ⟨v, z, rfl⟩
          change liftedSum g Z z k ∈ Y i
          rw [liftedSum_apply]
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.mem_inf.mp (z j).2).1)
  have hrange : finrank F (LinearMap.range (liftedSum g Z)) ≤
      Fintype.card κ * finrank F (Y i) := by
    suffices hr : finrank F (LinearMap.range (liftedSum g Z)) ≤ finrank F (κ → Y i) by
      simpa [Module.finrank_pi_fintype] using hr
    apply LinearMap.finrank_le_finrank_of_injective (f := into)
    intro a b hab
    apply Subtype.ext
    funext k
    exact congrArg (fun z : κ → Y i => (z k : E)) hab
  have hY := rank_nullity_liftedSum g Y
  have hZ := rank_nullity_liftedSum g Z
  change _ + _ = ∑ j, finrank F ↥(Y i ⊓ Y j) at hZ
  omega

private theorem circuit_relation [Nonempty ι] (g : ι → κ → F)
    (hcard : Fintype.card ι = Fintype.card κ + 1)
    (hind : ∀ i : ι, LinearIndependent F (fun j : {j // j ≠ i} => g j)) :
    ∃ c : ι → F, (∀ i, c i ≠ 0) ∧ (∀ k, ∑ i, g i k * c i = 0) ∧
      ∀ x : ι → F, (∀ k, ∑ i, g i k * x i = 0) → ∃ a : F, ∀ i, x i = a * c i := by
  classical
  let f := Fintype.linearCombination F g
  have hf (x : ι → F) (k : κ) : f x k = ∑ i, g i k * x i := by
    simp [f, Fintype.linearCombination_apply, Finset.sum_apply, mul_comm]
  have hdrop (x : ι → F) (hx : f x = 0) (i : ι) (hi : x i = 0) : x = 0 := by
    have hz : Fintype.linearCombination F (fun j : {j // j ≠ i} => g j)
        (fun j => x j) = 0 := by
      funext k
      have hk := congrFun hx k
      rw [hf, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hk
      simp only [hi, mul_zero, add_zero, Pi.zero_apply] at hk
      simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      rw [← Finset.sum_subtype (Finset.univ.erase i) (fun j => by simp)
        (fun j => x j * g j k)]
      simpa [mul_comm] using hk
    have hzero := (linearIndependent_iff_injective_fintypeLinearCombination.mp (hind i))
      (hz.trans (map_zero _).symm)
    funext j
    by_cases hji : j = i
    · simpa [hji] using hi
    · exact congrFun hzero ⟨j, hji⟩
  have hkpos : 0 < finrank F (LinearMap.ker f) := by
    have hrle : finrank F (LinearMap.range f) ≤ Fintype.card κ := by
      simpa using (Submodule.finrank_le (LinearMap.range f))
    have he := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_fintype_fun_eq_card, hcard] at he
    omega
  have hne : LinearMap.ker f ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hkpos
    exact (Nat.lt_irrefl 0) hkpos
  obtain ⟨c, hc, hcne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hfc := LinearMap.mem_ker.mp hc
  have hcfull (i : ι) : c i ≠ 0 := fun hi => hcne (hdrop c hfc i hi)
  refine ⟨c, hcfull, fun k => (hf c k).symm.trans (congrFun hfc k), ?_⟩
  intro x hx
  let i : ι := Classical.arbitrary ι
  let a := x i / c i
  have hfx : f x = 0 := funext fun k => (hf x k).trans (hx k)
  have hdiff : f (x - a • c) = 0 := by rw [map_sub, map_smul, hfx, hfc, smul_zero, sub_zero]
  have hi : (x - a • c) i = 0 := by
    change x i - x i / c i * c i = 0
    rw [div_mul_cancel₀ _ (hcfull i), sub_self]
  refine ⟨a, fun j => ?_⟩
  exact sub_eq_zero.mp (congrFun (hdrop _ hdiff _ hi) j)

/-- On a circuit of storage columns, the lifted relation space consists exactly
of the storage relation times an element of the common query intersection. -/
theorem liftedSum_circuit_rank {ℓ : Type*} [Fintype ℓ] [Nonempty ι]
    (g : ι → κ → F) (Y : ι → Submodule F (ℓ → F))
    (hcard : Fintype.card ι = Fintype.card κ + 1)
    (hind : ∀ i : ι, LinearIndependent F (fun j : {j // j ≠ i} => g j)) :
    finrank F (LinearMap.range (liftedSum g Y)) + finrank F ↥(⨅ i, Y i) =
      ∑ i, finrank F (Y i) := by
  classical
  obtain ⟨c, hc, hrel, hspan⟩ := circuit_relation g hcard hind
  let Z := ⨅ i, Y i
  let embed : Z →ₗ[F] (∀ i, Y i) :=
    LinearMap.pi fun i => c i • Submodule.inclusion (iInf_le Y i)
  have he (x : Z) (i : ι) : (embed x i : ℓ → F) = c i • (x : ℓ → F) := rfl
  let embKer : Z →ₗ[F] LinearMap.ker (liftedSum g Y) :=
    embed.codRestrict _ (by
      intro x
      rw [LinearMap.mem_ker]
      funext k l
      simp only [liftedSum_apply, he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        ← mul_assoc, ← Finset.sum_mul, hrel, zero_mul])
  let pivot : ι := Classical.arbitrary ι
  have hinj : Function.Injective embKer := by
    intro a b hab
    apply Subtype.ext
    funext l
    have h := congrArg (fun z : LinearMap.ker (liftedSum g Y) => (z.1 pivot : ℓ → F) l) hab
    change c pivot * (a : ℓ → F) l = c pivot * (b : ℓ → F) l at h
    exact mul_left_cancel₀ (hc pivot) h
  have hsurj : Function.Surjective embKer := by
    intro y
    let x : ℓ → F := fun l => (y.1 pivot : ℓ → F) l / c pivot
    have hy (i : ι) : (y.1 i : ℓ → F) = c i • x := by
      funext l
      obtain ⟨a, ha⟩ := hspan (fun j => (y.1 j : ℓ → F) l) (fun k => by
        simpa only [liftedSum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          using congrFun (congrFun (LinearMap.mem_ker.mp y.2) k) l)
      change (y.1 i : ℓ → F) l = c i * ((y.1 pivot : ℓ → F) l / c pivot)
      rw [ha i, ha pivot, mul_div_cancel_right₀ _ (hc pivot), mul_comm]
    have hx : x ∈ Z := by
      apply (Submodule.mem_iInf Y).mpr
      intro i
      have hi : (c i)⁻¹ • (y.1 i : ℓ → F) ∈ Y i := Submodule.smul_mem _ _ (y.1 i).2
      rwa [hy i, smul_smul, inv_mul_cancel₀ (hc i), one_smul] at hi
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact (hy i).symm
  have equivRank := (LinearEquiv.ofBijective embKer ⟨hinj, hsurj⟩).finrank_eq
  rw [equivRank]
  exact rank_nullity_liftedSum g Y

open InfoTheory.Problems.PirCodedCollusionCapacity (IsMDSGenerator)

private theorem mds_linearIndependent_columns {F : Type} [Field F] [Fintype F] {N K : ℕ}
    (G : Matrix (Fin K) (Fin N) F) (hG : IsMDSGenerator F N K G)
    {σ : Type*} [Fintype σ] (j : σ ↪ Fin N) (hcard : Fintype.card σ = K) :
    LinearIndependent F (fun i : σ => fun r : Fin K => G r (j i)) := by
  let e := Fintype.equivFinOfCardEq hcard
  let A : Matrix (Fin K) (Fin K) F := fun r k => G r (j (e.symm k))
  have hinj : Function.Injective (fun v => Matrix.vecMul v A) := by
    intro x y hxy
    refine hG (Finset.univ.map j) (by simpa using hcard) x y ?_
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
    simpa [A, Matrix.vecMul, dotProduct] using congrFun hxy (e i)
  have hcol : LinearIndependent F A.col :=
    Matrix.linearIndependent_col_iff_row.mpr (Matrix.vecMul_injective_iff.mp hinj)
  change LinearIndependent F (fun k r => G r (j (e.symm k))) at hcol
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using hcol.comp e e.injective

/-- The exact lifted rank on any `K+1` servers of a catalog MDS generator. -/
theorem liftedSum_mds_subset_rank {F : Type} [Field F] [Fintype F] {N K : ℕ}
    {ℓ : Type*} [Fintype ℓ] (G : Matrix (Fin K) (Fin N) F)
    (hG : IsMDSGenerator F N K G) (Y : Fin N → Submodule F (ℓ → F))
    (B : Finset (Fin N)) (hB : B.card = K + 1) :
    finrank F (LinearMap.range (liftedSum (fun i : B => fun r => G r i)
      (fun i : B => Y i))) + finrank F ↥(⨅ i : B, Y i) = ∑ i : B, finrank F (Y i) := by
  classical
  have hcard : Fintype.card B = K + 1 := (Fintype.card_coe B).trans hB
  have : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  apply liftedSum_circuit_rank _ _ (by simpa using hcard)
  intro i
  let j : {j : B // j ≠ i} ↪ Fin N :=
    ⟨fun j => j.1.1, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  apply mds_linearIndependent_columns G hG j
  rw [Fintype.card_subtype_compl (fun j : B => j = i), hcard]
  simp

/-- Summing the pointwise bound over the distinguished server. Diagonal
intersections contribute the total local rank once. -/
theorem liftedSum_rank_add_ordered_intersections_le (g : ι → κ → F)
    (Y : ι → Submodule F E) :
    Fintype.card ι * finrank F (LinearMap.range (liftedSum g Y)) +
      ∑ i, ∑ j, finrank F ↥(Y i ⊓ Y j) ≤
      (Fintype.card ι + Fintype.card κ) * ∑ i, finrank F (Y i) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    liftedSum_rank_add_intersections_le g Y i
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, add_mul] using h

omit [Fintype κ] in
/-- Restricting to a subset of servers can only decrease the lifted rank. -/
theorem liftedSum_subset_rank_le [DecidableEq ι] (g : ι → κ → F)
    (Y : ι → Submodule F E) (B : Finset ι) :
    finrank F (LinearMap.range (liftedSum (fun i : B => g i) (fun i : B => Y i))) ≤
      finrank F (LinearMap.range (liftedSum g Y)) := by
  apply Submodule.finrank_mono
  rintro _ ⟨y, rfl⟩
  let x (i : ι) : Y i := if hi : i ∈ B then y ⟨i, hi⟩ else 0
  refine ⟨x, funext fun k => ?_⟩
  simp only [liftedSum_apply]
  calc
    (∑ i, g i k • (x i : E)) = ∑ i ∈ B, g i k • (x i : E) := by
      symm
      exact Finset.sum_subset (Finset.subset_univ B) (fun i _ hi => by simp [x, hi])
    _ = ∑ i : B, g i k • (x i : E) := Finset.sum_subtype B (fun _ => Iff.rfl) _
    _ = ∑ i : B, g i k • (y i : E) :=
      Finset.sum_congr rfl fun i _ => by simp [x, i.property]

/-- Each `K+1` server subset bounds the total rank from below, with the
common intersection accounting for all relations on the subset. -/
theorem liftedSum_mds_subset_lower_bound {F : Type} [Field F] [Fintype F] {N K : ℕ}
    {ℓ : Type*} [Fintype ℓ] (G : Matrix (Fin K) (Fin N) F)
    (hG : IsMDSGenerator F N K G) (Y : Fin N → Submodule F (ℓ → F))
    (B : Finset (Fin N)) (hB : B.card = K + 1) :
    (∑ i ∈ B, finrank F (Y i)) ≤
      finrank F (LinearMap.range (liftedSum (fun i r => G r i) Y)) +
        finrank F ↥(⨅ i : B, Y i) := by
  rw [Finset.sum_subtype B (fun _ => Iff.rfl), ← liftedSum_mds_subset_rank G hG Y B hB]
  exact Nat.add_le_add_right (liftedSum_subset_rank_le (fun i r => G r i) Y B) _

end InfoTheory.Solutions.PirCodedCollusionCapacitySupport

open InfoTheory.Solutions.PirCodedCollusionCapacitySupport in
run_cmd do
  for result in [
      ``liftedSum_apply,
      ``liftedSum_rank_add_intersections_le,
      ``liftedSum_circuit_rank,
      ``liftedSum_mds_subset_rank,
      ``liftedSum_rank_add_ordered_intersections_le,
      ``liftedSum_subset_rank_le,
      ``liftedSum_mds_subset_lower_bound] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

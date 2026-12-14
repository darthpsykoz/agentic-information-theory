import InfoTheory.Core.Entropy
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Finite signed graph laws and planted Walsh character means. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset
open scoped symmDiff

/-- Potential edges are unordered pairs of distinct vertices. -/
abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}
abbrev GraphSample (n : ℕ) := Edge n → Bool
abbrev CliqueSet (n k : ℕ) := {K : Finset (Fin n) // K.card = k}

noncomputable instance (n : ℕ) : Fintype (Edge n) := Fintype.ofFinite _
noncomputable instance (n k : ℕ) : Fintype (CliqueSet n k) := Fintype.ofFinite _

noncomputable def nullGraphLaw (n : ℕ) : ProbDist (GraphSample n) := ProbDist.uniform

noncomputable def plantedSample {n : ℕ} (K : Finset (Fin n)) (G : GraphSample n) : GraphSample n :=
  fun e => if e.1.toFinset ⊆ K then true else G e

private theorem cliqueSet_card (n k : ℕ) : Fintype.card (CliqueSet n k) = n.choose k := by
  classical
  let E : CliqueSet n k ≃ ((univ : Finset (Fin n)).powersetCard k : Finset (Finset (Fin n))) :=
    { toFun := fun K => ⟨K, mem_powersetCard.mpr ⟨subset_univ _,K.2⟩⟩
      invFun := fun K => ⟨K,(mem_powersetCard.mp K.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr E, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

noncomputable def plantedGraphLaw (n k : ℕ) (hk : k ≤ n) : ProbDist (GraphSample n) := by
  letI : Nonempty (CliqueSet n k) := Fintype.card_pos_iff.mp (cliqueSet_card n k ▸ Nat.choose_pos hk)
  exact (ProbDist.uniform.prod (nullGraphLaw n)).map
    (fun t : CliqueSet n k × GraphSample n => plantedSample t.1.1 t.2)

private def edgeSign (x : Bool) : ℝ := if x then 1 else -1

noncomputable def walshCharacter {n : ℕ} (E : Finset (Edge n)) (G : GraphSample n) : ℝ :=
  ∏ e ∈ E, edgeSign (G e)

noncomputable def incidentVertices {n : ℕ} (E : Finset (Edge n)) : Finset (Fin n) :=
  E.biUnion fun e => e.1.toFinset

noncomputable def graphMean {n : ℕ} (P : ProbDist (GraphSample n)) (f : GraphSample n → ℝ) : ℝ :=
  ∑ G, P.pmf G * f G

private theorem planted_walsh_restrict {n : ℕ} (K : Finset (Fin n)) (E : Finset (Edge n))
    (G : GraphSample n) :
    walshCharacter E (plantedSample K G) =
      walshCharacter (E.filter fun e => ¬ e.1.toFinset ⊆ K) G := by
  classical
  simp only [walshCharacter, prod_filter]
  apply prod_congr rfl
  intro e he
  by_cases h : e.1.toFinset ⊆ K <;> simp [plantedSample, h, edgeSign]

private theorem walshCharacter_full_product {n : ℕ} (E : Finset (Edge n)) (G : GraphSample n) :
    walshCharacter E G = ∏ i : Edge n, if i ∈ E then edgeSign (G i) else 1 := by
  classical
  rw [walshCharacter, ← prod_filter]
  simp

theorem walshCharacter_mul {n : ℕ} (E F : Finset (Edge n)) (G : GraphSample n) :
    walshCharacter E G * walshCharacter F G = walshCharacter (E ∆ F) G := by
  classical
  simp_rw [walshCharacter_full_product, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  by_cases hE : i ∈ E <;> by_cases hF : i ∈ F <;>
    cases G i <;> norm_num [mem_symmDiff, hE, hF, edgeSign]

theorem null_walsh_mean {n : ℕ} (E : Finset (Edge n)) :
    graphMean (nullGraphLaw n) (walshCharacter E) = (if E = ∅ then 1 else 0) := by
  classical
  by_cases hE : E = ∅
  · subst E
    simp [graphMean, walshCharacter, (nullGraphLaw n).sum_one]
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hE
  have hsum : (∑ G : GraphSample n, walshCharacter E G) = 0 := by
    simp_rw [walshCharacter_full_product]
    rw [← Fintype.prod_sum (fun (i : Edge n) (b : Bool) => if i ∈ E then edgeSign b else 1)]
    apply prod_eq_zero (mem_univ e)
    simp [he, edgeSign]
  simp only [graphMean, nullGraphLaw, ProbDist.uniform, ← mul_sum, hsum, mul_zero, if_neg hE]

theorem conditional_walsh_mean {n : ℕ} (K : Finset (Fin n)) (E : Finset (Edge n)) :
    graphMean (nullGraphLaw n) (fun G => walshCharacter E (plantedSample K G)) =
      (if incidentVertices E ⊆ K then 1 else 0) := by
  classical
  have h : (E.filter fun e => ¬ e.1.toFinset ⊆ K) = ∅ ↔ incidentVertices E ⊆ K := by
    simp [filter_eq_empty_iff, incidentVertices, biUnion_subset]
  simp_rw [planted_walsh_restrict]
  change graphMean (nullGraphLaw n) (walshCharacter _) = _
  simp only [null_walsh_mean, h]

private theorem clique_subset_card {n k : ℕ} (U : Finset (Fin n)) (hk : U.card ≤ k) :
    Fintype.card {K : CliqueSet n k // U ⊆ K.1} = (n-U.card).choose (k-U.card) := by
  classical
  let T := ((univ : Finset (Fin n)).powersetCard k).filter (U ⊆ ·)
  let eqv : {K : CliqueSet n k // U ⊆ K.1} ≃ T :=
    { toFun := fun K => ⟨K.1.1, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, K.1.2⟩, K.2⟩⟩
      invFun := fun K => ⟨⟨K.1, (mem_powersetCard.mp (mem_filter.mp K.2).1).2⟩, (mem_filter.mp K.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr eqv, Fintype.card_coe]
  simpa [T] using card_filter_powersetCard_subset U (univ : Finset (Fin n)) k (subset_univ _) hk

private theorem choose_choose_ratio {n k v : ℕ} (hk : k ≤ n) (hv : v ≤ k) :
    ((n-v).choose (k-v) : ℝ) / (n.choose k) = (k.choose v : ℝ) / (n.choose v) := by
  have hn : v ≤ n := hv.trans hk
  have hs : n-v-(k-v) = n-k := by omega
  have f₁ : ((n-v).choose (k-v) : ℝ) * (k-v).factorial * (n-k).factorial = (n-v).factorial := by
    exact_mod_cast (show (n-v).choose (k-v) * (k-v).factorial * (n-k).factorial = (n-v).factorial by
      rw [← hs]; exact Nat.choose_mul_factorial_mul_factorial (by omega))
  have f₂ : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have f₃ : (k.choose v : ℝ) * v.factorial * (k-v).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hv
  have f₄ : (n.choose v : ℝ) * v.factorial * (n-v).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne')).2
  apply mul_right_cancel₀ (show ((v.factorial:ℝ) * (k-v).factorial * (n-k).factorial) ≠ 0 by positivity)
  calc
    _ = ((n-v).choose (k-v) : ℝ) * (k-v).factorial * (n-k).factorial *
        ((n.choose v : ℝ) * v.factorial) := by ring
    _ = n.factorial := by rw [f₁, ← f₄]; ring
    _ = _ := by rw [← f₂, ← f₃]; ring

/-- The true planted Walsh mean, including the zero contribution above the clique size. -/
theorem planted_walsh_mean {n k : ℕ} (hk : k ≤ n) (E : Finset (Edge n)) :
    graphMean (plantedGraphLaw n k hk) (walshCharacter E) =
      (k.choose (incidentVertices E).card : ℝ) / (n.choose (incidentVertices E).card) := by
  classical
  let U := incidentVertices E
  letI : Nonempty (CliqueSet n k) := Fintype.card_pos_iff.mp (cliqueSet_card n k ▸ Nat.choose_pos hk)
  have hmean : graphMean (plantedGraphLaw n k hk) (walshCharacter E) =
      ∑ K : CliqueSet n k, if U ⊆ K.1 then (1 : ℝ) / n.choose k else 0 := by
    simp only [graphMean, plantedGraphLaw, ProbDist.map]
    simp_rw [sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ z : CliqueSet n k × GraphSample n,
          ((ProbDist.uniform : ProbDist (CliqueSet n k)).prod (nullGraphLaw n)).pmf z *
            walshCharacter E (plantedSample z.1.1 z.2) := by
        apply sum_congr rfl
        intro z hz
        simp [ite_mul, eq_comm (a := plantedSample z.1.1 z.2)]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [ProbDist.prod]
        simp_rw [mul_assoc, ← mul_sum]
        change (∑ K : CliqueSet n k, (ProbDist.uniform : ProbDist (CliqueSet n k)).pmf K *
          graphMean (nullGraphLaw n) (fun G => walshCharacter E (plantedSample K.1 G))) = _
        simp_rw [conditional_walsh_mean]
        simp [ProbDist.uniform, cliqueSet_card, mul_ite, U]
  rw [hmean]
  by_cases hv : U.card ≤ k
  · rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype (fun K : CliqueSet n k => U ⊆ K.1)]
    rw [clique_subset_card U hv, mul_one_div, choose_choose_ratio hk hv]
  · have hz (K : CliqueSet n k) : ¬ U ⊆ K.1 := fun h => hv (K.2 ▸ card_le_card h)
    simp [hz, Nat.choose_eq_zero_of_lt (lt_of_not_ge hv), U]

/-- Distinct Walsh characters are orthogonal for the true null graph law. -/
theorem null_walsh_orthogonal {n : ℕ} (E F : Finset (Edge n)) :
    graphMean (nullGraphLaw n) (fun G => walshCharacter E G * walshCharacter F G) =
      (if E = F then 1 else 0) := by
  classical
  simp_rw [walshCharacter_mul]
  change graphMean (nullGraphLaw n) (walshCharacter (E ∆ F)) = _
  simp only [null_walsh_mean, symmDiff_eq_empty]

def VertexHomogeneous {n : ℕ} (block : Finset (Finset (Edge n))) (v : ℕ) : Prop :=
  ∀ E ∈ block, (incidentVertices E).card = v

/-- Each possible support has the same size slice in a relabeling-invariant block. -/
noncomputable def blockSlice {n : ℕ} (block : Finset (Finset (Edge n)))
    (U : Finset (Fin n)) : Finset (Finset (Edge n)) := by
  classical
  exact block.filter (fun E => incidentVertices E = U)

/-- The exact chi-square mass of a block with common slice cardinality `B`. -/
theorem block_chi_square_mass {n k v B : ℕ} (hk : k ≤ n) (hv : v ≤ n)
    (block : Finset (Finset (Edge n))) (homogeneous : VertexHomogeneous block v)
    (slices : ∀ U : Finset (Fin n), U.card = v → (blockSlice block U).card = B) :
    (∑ E ∈ block, graphMean (plantedGraphLaw n k hk) (walshCharacter E) ^ 2) =
      (B:ℝ) * (k.choose v : ℝ)^2 / (n.choose v : ℝ) := by
  classical
  have hb : block.card = (n.choose v)*B := by
    calc
      _ = ∑ U ∈ (univ : Finset (Fin n)).powersetCard v, (blockSlice block U).card := by
        exact card_eq_sum_card_fiberwise (f := incidentVertices) (fun E hE =>
          mem_powersetCard.mpr ⟨subset_univ _,homogeneous E hE⟩)
      _ = _ := by
        rw [sum_congr rfl (fun U hU => slices U (mem_powersetCard.mp hU).2)]
        simp [card_powersetCard]
  calc
    _ = ∑ E ∈ block, ((k.choose v : ℝ)/(n.choose v : ℝ))^2 := by
      apply sum_congr rfl
      intro E hE
      rw [planted_walsh_mean, homogeneous E hE]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,hb,Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hv).ne']

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

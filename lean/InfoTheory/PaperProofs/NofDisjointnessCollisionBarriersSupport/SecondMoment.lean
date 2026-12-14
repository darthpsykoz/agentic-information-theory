import InfoTheory.Core.Entropy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-! Finite density-ratio moments, including the zero-mass fibers. -/

namespace InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers

open Finset
open scoped BigOperators

/-- The second moment of the density ratio. For the divergence statements,
absolute continuity ensures that zero denominators have zero numerators. -/
noncomputable def secondMoment {T : Type*} [Fintype T] (P Q : ProbDist T) : ℝ :=
  ∑ t, (P.pmf t) ^ 2 / Q.pmf t

theorem secondMoment_eq_chiSq {T : Type*} [Fintype T] {P Q : ProbDist T} (h : AbsCont P Q) :
    secondMoment P Q = 1 + chiSqDivergence P Q := by
  classical
  have he (t : T) : (if Q.pmf t ≤ 0 then 0 else (P.pmf t - Q.pmf t) ^ 2 / Q.pmf t) =
      (P.pmf t) ^ 2 / Q.pmf t - 2 * P.pmf t + Q.pmf t := by
    rcases (Q.nonneg t).eq_or_lt with hz | hp
    · simp [← hz, h t hz.symm]
    · rw [ite_eq_right (not_le.mpr hp)]
      field_simp
      ring
  unfold secondMoment chiSqDivergence
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, P.sum_one, Q.sum_one]
  ring

open Classical in
private theorem map_pmf_fiber {S T : Type*} [Fintype S] [Fintype T] (P : ProbDist S)
    (f : S → T) (t : T) : (P.map f).pmf t = ∑ s ∈ Finset.univ.filter (fun s => f s = t), P.pmf s := by
  unfold ProbDist.map
  rw [Finset.sum_filter]

theorem secondMoment_map_le {S T : Type*} [Fintype S] [Fintype T]
    {P Q : ProbDist S} (h : AbsCont P Q) (f : S → T) :
    secondMoment (P.map f) (Q.map f) ≤ secondMoment P Q := by
  classical
  unfold secondMoment
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_le_sum
  intro t _
  let I := Finset.univ.filter fun s => f s = t
  rw [map_pmf_fiber P, map_pmf_fiber Q]
  change (∑ s ∈ I, P.pmf s) ^ 2 / (∑ s ∈ I, Q.pmf s) ≤
    ∑ s ∈ I, (P.pmf s) ^ 2 / Q.pmf s
  have hn : 0 ≤ ∑ s ∈ I, Q.pmf s := Finset.sum_nonneg fun s _ => Q.nonneg s
  rcases hn.eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact Finset.sum_nonneg fun s _ => div_nonneg (sq_nonneg _) (Q.nonneg s)
  · apply (div_le_iff₀ hp).mpr
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun s _ => div_nonneg (sq_nonneg _) (Q.nonneg s)
    · exact fun s _ => Q.nonneg s
    · intro s _
      rcases (Q.nonneg s).eq_or_lt with hz | hp
      · simp [← hz, h s hz.symm]
      · exact (div_mul_cancel₀ _ hp.ne').symm.le

theorem map_absCont {S T : Type*} [Fintype S] [Fintype T]
    {P Q : ProbDist S} (h : AbsCont P Q) (f : S → T) :
    AbsCont (P.map f) (Q.map f) := by
  classical
  intro t ht
  rw [map_pmf_fiber] at ht ⊢
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => Q.nonneg s)).mp ht
  exact Finset.sum_eq_zero fun s hs => h s (hz s hs)

private theorem probDist_ext {A : Type*} [Fintype A] {P Q : ProbDist A}
    (h : P.pmf = Q.pmf) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

private theorem map_map {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (P : ProbDist A) (f : A → B) (g : B → C) :
    (P.map f).map g = P.map fun a => g (f a) := by
  classical
  apply probDist_ext
  funext c
  simp only [ProbDist.map]
  have he (b : B) :
      (if g b = c then ∑ a, if f a = b then P.pmf a else 0 else 0) =
        ∑ a, if g b = c then (if f a = b then P.pmf a else 0) else 0 := by
    by_cases hb : g b = c <;> simp [hb]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single_of_mem (f a) (Finset.mem_univ _) (fun b _ hb => by simp [Ne.symm hb])]
  simp

/-- Repeated runs share the input to the two speakers. The coupled law gives
the two speakers the same input and the decoupled law gives independent inputs. -/
noncomputable def sharedRun {Z T : Type*} [Fintype Z] [Fintype T] (D : ProbDist Z)
    (run : Z → Z → T) : ProbDist T :=
  D.map fun z => run z z

noncomputable def splitRun {Z T : Type*} [Fintype Z] [Fintype T] (D : ProbDist Z)
    (run : Z → Z → T) : ProbDist T :=
  D.prod D |>.map fun z => run z.1 z.2

theorem sharedRun_absCont_splitRun {Z T : Type*} [Fintype Z] [Fintype T] (D : ProbDist Z)
    (run : Z → Z → T) : AbsCont (sharedRun D run) (splitRun D run) := by
  classical
  intro t ht
  unfold sharedRun
  unfold splitRun at ht
  rw [map_pmf_fiber] at ht ⊢
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => (D.prod D).nonneg z)).mp ht
  apply Finset.sum_eq_zero
  intro z hz'
  have hpair : (z,z) ∈ Finset.univ.filter (fun uv : Z × Z => run uv.1 uv.2 = t) := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hz'
  have hzero : D.pmf z * D.pmf z = 0 := hz _ hpair
  exact (mul_eq_zero.mp hzero).elim id id

open Classical in
/-- Proposition 1(1) pointwise: a repeated silent-output transcript has at least
the second moment of any one of its coordinates, with the exact chi-square identities. -/
theorem repeated_projection_barrier {Z T J : Type*} [Fintype Z] [Fintype T] [Fintype J]
    (D : ProbDist Z) (run : J → Z → Z → T) (j : J) :
    let all := fun u v i => run i u v
    let P := sharedRun D all
    let Q := splitRun D all
    let Pj := sharedRun D (run j)
    let Qj := splitRun D (run j)
    secondMoment P Q = 1 + chiSqDivergence P Q ∧
      1 + chiSqDivergence Pj Qj ≤ 1 + chiSqDivergence P Q ∧
      secondMoment Pj Qj = 1 + chiSqDivergence Pj Qj := by
  dsimp only
  let all := fun u v i => run i u v
  let P := sharedRun D all
  let Q := splitRun D all
  let Pj := sharedRun D (run j)
  let Qj := splitRun D (run j)
  have hP : P.map (fun t => t j) = Pj := by
    dsimp only [P, Pj, sharedRun]
    rw [map_map]
  have hQ : Q.map (fun t => t j) = Qj := by
    dsimp only [Q, Qj, splitRun]
    rw [map_map]
  have h := sharedRun_absCont_splitRun D all
  have h₁ := secondMoment_eq_chiSq h
  have h₂ := secondMoment_eq_chiSq (sharedRun_absCont_splitRun D (run j))
  have hd := secondMoment_map_le h (fun t => t j)
  change secondMoment (P.map (fun t => t j)) (Q.map (fun t => t j)) ≤ secondMoment P Q at hd
  rw [hP, hQ, h₁, h₂] at hd
  exact ⟨h₁, hd, h₂⟩

open Classical in
/-- The finite law of independent coordinates. -/
def productLaw {J T : Type*} [Fintype J] [Fintype T] (P : J → ProbDist T) :
    ProbDist (J → T) where
  pmf := fun t => ∏ j, (P j).pmf (t j)
  nonneg := fun _ => Finset.prod_nonneg fun j _ => (P j).nonneg _
  sum_one := by
    classical
    rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
    simp [ProbDist.sum_one]

open Classical in
/-- The product-law identity used in Proposition 1(2). -/
theorem secondMoment_productLaw {J T : Type*} [Fintype J] [Fintype T]
    (P Q : J → ProbDist T) :
    secondMoment (productLaw P) (productLaw Q) = ∏ j, secondMoment (P j) (Q j) := by
  classical
  unfold secondMoment
  simp only [productLaw]
  simp_rw [pow_two, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, ← pow_two]
  simpa only [Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (Finset.univ : Finset T)
      (fun (j : J) t => ((P j).pmf t) ^ 2 / (Q j).pmf t))

open Classical in
/-- Signed mass at one transcript leaf for the bit inspected at a singleton. -/
noncomputable def signedLeafBias {Z T : Type*} [Fintype Z] (D : ProbDist Z)
    (trace : Z → T) (bit : Z → Bool) (t : T) : ℝ :=
  ∑ z, if trace z = t then D.pmf z * (if bit z then -1 else 1) else 0

open Classical in
/-- The discrepant collision mass is exactly half the difference between the
squared leaf mass and the squared signed leaf bias. This is the finite identity
used in the weighted collision-vs.-prediction proof. -/
theorem discrepant_collision_mass {Z T : Type*} [Fintype Z] [Fintype T]
    (D : ProbDist Z) (trace : Z → T) (bit : Z → Bool) (t : T) :
    (∑ z : Z, ∑ z' : Z, if trace z = t ∧ trace z' = t ∧ bit z ≠ bit z'
      then D.pmf z * D.pmf z' else 0) =
      (((D.map trace).pmf t) ^ 2 - signedLeafBias D trace bit t ^ 2) / 2 := by
  let a (z : Z) := if trace z = t then D.pmf z else 0
  let b (z : Z) := if trace z = t then D.pmf z * (if bit z then -1 else 1) else 0
  have h (z z' : Z) : (if trace z = t ∧ trace z' = t ∧ bit z ≠ bit z'
      then D.pmf z * D.pmf z' else 0) = (a z * a z' - b z * b z') / 2 := by
    by_cases hx : trace z = t <;> by_cases hy : trace z' = t <;>
      cases h₁ : bit z <;> cases h₂ : bit z' <;> simp [a, b, hx, hy, h₁, h₂] <;> ring
  simp_rw [h, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [a, b, ProbDist.map, signedLeafBias, pow_two]

end InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers

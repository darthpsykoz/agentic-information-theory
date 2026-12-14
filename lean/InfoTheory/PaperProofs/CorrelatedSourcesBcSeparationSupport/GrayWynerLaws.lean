import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.RegionBounds
import InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers

/-! Exact finite-source time sharing and marginal entropy constraints for the
lossless Gray–Wyner region. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers (map_pair_snd)
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

section Mixture

variable {S A B C : Type*} [Fintype S] [Fintype A] [Fintype B] [Fintype C]

private def sourceTimeShare (P : ProbDist (S × A)) (Q : ProbDist (S × B))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : ProbDist (S × (A ⊕ B)) where
  pmf := fun x => x.2.elim (fun y => a*P.pmf (x.1,y)) (fun y => b*Q.pmf (x.1,y))
  nonneg := fun ⟨_,i⟩ => by
    cases i
    · exact mul_nonneg ha (P.nonneg _)
    · exact mul_nonneg hb (Q.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Fintype.sum_prod_type]
    rw [P.sum_one, Q.sum_one, mul_one, mul_one, hab]

private theorem sourceTimeShare_fst (P : ProbDist (S × A)) (Q : ProbDist (S × B))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h : P.fst = Q.fst) :
    (sourceTimeShare P Q a b ha hb hab).fst = P.fst := by
  apply probDist_eq_of_pmf
  intro x
  change (∑ i : A ⊕ B, (sourceTimeShare P Q a b ha hb hab).pmf (x,i)) = P.fst.pmf x
  simp only [Fintype.sum_sum_type, sourceTimeShare, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
  change a * P.fst.pmf x + b * Q.fst.pmf x = _
  rw [← h,← add_mul,hab,one_mul]

private theorem sourceTimeShare_snd_entropy (P : ProbDist (S × A)) (Q : ProbDist (S × B))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    shannonEntropy (sourceTimeShare P Q a b ha hb hab).snd =
      negPLogP a + negPLogP b + a*shannonEntropy P.snd + b*shannonEntropy Q.snd := by
  have hP (i : A) : (sourceTimeShare P Q a b ha hb hab).snd.pmf (Sum.inl i) = a*P.snd.pmf i := by
    change (∑ x : S, a*P.pmf (x,i)) = a*∑ x : S, P.pmf (x,i)
    rw [Finset.mul_sum]
  have hQ (i : B) : (sourceTimeShare P Q a b ha hb hab).snd.pmf (Sum.inr i) = b*Q.snd.pmf i := by
    change (∑ x : S, b*Q.pmf (x,i)) = b*∑ x : S, Q.pmf (x,i)
    rw [Finset.mul_sum]
  unfold shannonEntropy
  rw [Fintype.sum_sum_type]
  simp_rw [hP,hQ,negPLogP_mul ha (P.snd.nonneg _),negPLogP_mul hb (Q.snd.nonneg _),
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [P.snd.sum_one,Q.snd.sum_one,one_mul,one_mul]
  ring

private theorem sourceTimeShare_joint_entropy (P : ProbDist (S × A)) (Q : ProbDist (S × B))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    shannonEntropy (sourceTimeShare P Q a b ha hb hab) =
      negPLogP a + negPLogP b + a*shannonEntropy P + b*shannonEntropy Q := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, sourceTimeShare, Sum.elim_inl, Sum.elim_inr]
  simp_rw [negPLogP_mul ha (P.nonneg _),negPLogP_mul hb (Q.nonneg _),
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Fintype.sum_prod_type]
  rw [P.sum_one,Q.sum_one,one_mul,one_mul]
  simp_rw [Fintype.sum_prod_type]
  ring

private theorem sourceTimeShare_marginal (P : ProbDist (S × A)) (Q : ProbDist (S × B))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (f : S → C) :
    (sourceTimeShare P Q a b ha hb hab).map (fun z => (f z.1,z.2)) =
      sourceTimeShare (P.map (fun z => (f z.1,z.2))) (Q.map (fun z => (f z.1,z.2))) a b ha hb hab := by
  apply probDist_eq_of_pmf
  rintro ⟨x,y⟩
  cases y with
  | inl i =>
    simp only [ProbDist.map, sourceTimeShare, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr_ne_inl, and_false,
      ite_false, Finset.sum_const_zero, add_zero, Finset.mul_sum, mul_ite, mul_zero]
  | inr i =>
    simp only [ProbDist.map, sourceTimeShare, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inr.injEq, Sum.inl_ne_inr, and_false,
      ite_false, Finset.sum_const_zero, zero_add, Finset.mul_sum, mul_ite, mul_zero]

private theorem sourceTimeShare_condEntropy (P : ProbDist (S × A)) (Q : ProbDist (S × B))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    condEntropy (sourceTimeShare P Q a b ha hb hab) = a*condEntropy P + b*condEntropy Q := by
  unfold condEntropy
  rw [sourceTimeShare_joint_entropy, sourceTimeShare_snd_entropy]
  ring

private theorem sourceTimeShare_mutualInfo (P : ProbDist (S × A)) (Q : ProbDist (S × B))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h : P.fst = Q.fst) :
    mutualInfo (sourceTimeShare P Q a b ha hb hab) = a*mutualInfo P + b*mutualInfo Q := by
  unfold mutualInfo
  rw [sourceTimeShare_fst P Q ha hb hab h,sourceTimeShare_joint_entropy,sourceTimeShare_snd_entropy,← h]
  calc
    _ = (a+b)*shannonEntropy P.fst + shannonEntropy (P.snd)*a + shannonEntropy (Q.snd)*b -
      a*shannonEntropy P - b*shannonEntropy Q := by rw [hab,one_mul]; ring
    _ = _ := by ring

private theorem condEntropy_relabel_aux (Q : ProbDist (S × A)) (e : A ≃ B) :
    condEntropy (Q.map (Equiv.prodCongr (Equiv.refl S) e)) = condEntropy Q := by
  unfold condEntropy
  rw [shannonEntropy_map_equiv, ← map_snd_eq_snd, map_comp_eq]
  change _ - shannonEntropy (Q.map (e ∘ Prod.snd)) = _
  rw [← map_comp_eq, shannonEntropy_map_equiv, map_snd_eq_snd]

private theorem mutualInfo_relabel_aux (Q : ProbDist (S × A)) (e : A ≃ B) :
    mutualInfo (Q.map (Equiv.prodCongr (Equiv.refl S) e)) = mutualInfo Q := by
  unfold mutualInfo
  rw [shannonEntropy_map_equiv, ← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq, map_comp_eq]
  change shannonEntropy (Q.map Prod.fst) + shannonEntropy (Q.map (e ∘ Prod.snd)) -
    shannonEntropy Q = _
  rw [← map_comp_eq, shannonEntropy_map_equiv, map_fst_eq_fst, map_snd_eq_snd]

private theorem sourceTimeShare_condEntropy_relabel (P : ProbDist (S × A)) (Q : ProbDist (S × B))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    {D : Type*} [Fintype D] (e : A ⊕ B ≃ D) (f : S → C) :
    condEntropy (((sourceTimeShare P Q a b ha hb hab).map (Equiv.prodCongr (Equiv.refl S) e)).map
      (fun z => (f z.1,z.2))) =
      a*condEntropy (P.map (fun z => (f z.1,z.2))) +
      b*condEntropy (Q.map (fun z => (f z.1,z.2))) := by
  let T := sourceTimeShare P Q a b ha hb hab
  have h : (T.map (Equiv.prodCongr (Equiv.refl S) e)).map (fun z => (f z.1,z.2)) =
      (T.map (fun z => (f z.1,z.2))).map (Equiv.prodCongr (Equiv.refl C) e) := by
    rw [map_comp_eq,map_comp_eq]
    rfl
  rw [h,condEntropy_relabel_aux]
  dsimp only [T]
  rw [sourceTimeShare_marginal,sourceTimeShare_condEntropy]

end Mixture

section Source

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Two points in the single-auxiliary lossless region time-share using a
tagged sum of their finite auxiliaries with the same source law. -/
theorem grayWynerAuxiliaryRates_convex (P : ProbDist (U × V)) :
    Convex ℝ (grayWynerAuxiliaryRates P) := by
  intro r hr s hs a b ha hb hab
  obtain ⟨m,Q,hQ,hQ₀,hQ₁,hQ₂⟩ := hr
  obtain ⟨n,R,hR,hR₀,hR₁,hR₂⟩ := hs
  let T := sourceTimeShare Q R a b ha hb hab
  let e := Fintype.equivFin (Fin m ⊕ Fin n)
  let T' := T.map (Equiv.prodCongr (Equiv.refl (U × V)) e)
  have hT : T.fst = P := (sourceTimeShare_fst Q R ha hb hab (hQ.trans hR.symm)).trans hQ
  have hT' : T'.fst = P := by
    rw [← map_fst_eq_fst]
    dsimp only [T']
    rw [map_comp_eq]
    exact (map_fst_eq_fst T).trans hT
  have hmi := sourceTimeShare_mutualInfo Q R ha hb hab (hQ.trans hR.symm)
  refine ⟨_,T',hT',?_,?_,?_⟩
  · have he : mutualInfo T' = mutualInfo T := mutualInfo_relabel_aux T e
    rw [he,hmi]
    exact add_le_add (mul_le_mul_of_nonneg_left hQ₀ ha) (mul_le_mul_of_nonneg_left hR₀ hb)
  · change condEntropy
      (((sourceTimeShare Q R a b ha hb hab).map (Equiv.prodCongr (Equiv.refl (U × V)) e)).map
        (fun z => (z.1.1,z.2))) ≤ _
    rw [sourceTimeShare_condEntropy_relabel Q R ha hb hab e (Prod.fst : U × V → U)]
    exact add_le_add (mul_le_mul_of_nonneg_left hQ₁ ha) (mul_le_mul_of_nonneg_left hR₁ hb)
  · change condEntropy
      (((sourceTimeShare Q R a b ha hb hab).map (Equiv.prodCongr (Equiv.refl (U × V)) e)).map
        (fun z => (z.1.2,z.2))) ≤ _
    rw [sourceTimeShare_condEntropy_relabel Q R ha hb hab e (Prod.snd : U × V → V)]
    exact add_le_add (mul_le_mul_of_nonneg_left hQ₂ ha) (mul_le_mul_of_nonneg_left hR₂ hb)

/-- The paper's time-sharing hull has the same closure as the unrestricted
single-auxiliary union in the published Gray–Wyner theorem. -/
theorem grayWynerRegion_eq_closure (P : ProbDist (U × V)) :
    grayWynerRegion P = closure (grayWynerAuxiliaryRates P) := by
  unfold grayWynerRegion
  rw [(grayWynerAuxiliaryRates_convex P).convexHull_eq]

private theorem grayWynerAuxiliary_marginal_cut {S A C : Type*} [Fintype S] [Fintype A] [Fintype C]
    (Q : ProbDist (S × A)) (f : S → C) :
    shannonEntropy (Q.fst.map f) ≤ mutualInfo Q + condEntropy (Q.map (fun z => (f z.1,z.2))) := by
  let T := Q.map (fun z => (f z.1,z.2))
  have hf : T.fst = Q.fst.map f := by
    rw [← map_fst_eq_fst, ← map_fst_eq_fst]
    dsimp only [T]
    rw [map_comp_eq,map_comp_eq]
    rfl
  have h := InfoTheory.Known.Certificates.BroadcastChannel.mi_map_left_le Q f
  change mutualInfo T ≤ mutualInfo Q at h
  unfold mutualInfo at h
  unfold condEntropy
  change shannonEntropy (Q.fst.map f) ≤ mutualInfo Q + (shannonEntropy T - shannonEntropy T.snd)
  rw [← hf,mutualInfo]
  have hsnd : T.snd = Q.snd := by
    dsimp only [T]
    rw [map_pair_snd, map_snd_eq_snd]
  rw [hsnd] at h ⊢
  linarith only [h]

/-- The two marginal inequalities of Gray–Wyner (1974), Theorem 2(b,c),
for the same closed time-sharing region used in the manuscript. -/
theorem grayWyner_marginal_cuts (P : ProbDist (U × V)) {r : Rates} (hr : r ∈ grayWynerRegion P) :
    shannonEntropy P.fst ≤ r 0 + r 1 ∧ shannonEntropy P.snd ≤ r 0 + r 2 := by
  let C := {r : Rates | shannonEntropy P.fst ≤ r 0 + r 1 ∧ shannonEntropy P.snd ≤ r 0 + r 2}
  have hclosed : IsClosed C :=
    (isClosed_le continuous_const ((continuous_apply 0).add (continuous_apply 1))).inter
      (isClosed_le continuous_const ((continuous_apply 0).add (continuous_apply 2)))
  rw [grayWynerRegion_eq_closure] at hr
  refine closure_minimal ?_ hclosed hr
  rintro s ⟨m,Q,hQ,h₀,h₁,h₂⟩
  have hu := grayWynerAuxiliary_marginal_cut Q Prod.fst
  have hv := grayWynerAuxiliary_marginal_cut Q Prod.snd
  rw [hQ,map_fst_eq_fst] at hu
  rw [hQ,map_snd_eq_snd] at hv
  exact ⟨hu.trans (add_le_add h₀ h₁),hv.trans (add_le_add h₀ h₂)⟩

end Source

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

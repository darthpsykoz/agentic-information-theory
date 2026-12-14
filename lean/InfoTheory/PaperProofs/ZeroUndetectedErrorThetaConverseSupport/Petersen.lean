import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.HoffmanTight
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.OneSided

/-! The Petersen `KG(5,2)` entry in Theorem 4(c). -/

open InfoTheory InfoTheory.Known InfoTheory.Problems.ZeroUndetectedErrorCapacity
open scoped BigOperators Classical Matrix

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

private def petersenPair : Fin 10 → Finset (Fin 5) :=
  ![{0,1}, {0,2}, {0,3}, {0,4}, {1,2}, {1,3}, {1,4}, {2,3}, {2,4}, {3,4}]

private def petersenAdj (i j : Fin 10) : Prop := i ≠ j ∧ Disjoint (petersenPair i) (petersenPair j)

private instance : DecidableRel petersenAdj := fun i j => by unfold petersenAdj; infer_instance

def petersenGraph : SimpleGraph (Fin 10) where
  Adj := petersenAdj
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem petersenGraph_adj_iff (i j : Fin 10) : petersenGraph.Adj i j ↔ petersenAdj i j := Iff.rfl

private theorem petersenPair_injective : Function.Injective petersenPair := by decide
private theorem petersenPair_card : ∀ i, (petersenPair i).card = 2 := by decide
private theorem petersenPair_surjective : ∀ A : Finset (Fin 5), A.card = 2 → ∃ i, petersenPair i = A := by decide

/-- The explicit ordering used in the matrix certificate gives the literal
Kneser graph on the two-element subsets of five vertices. -/
noncomputable def petersenKneserIso :
    petersenGraph ≃g InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.kneserGraph 5 2 := by
  let e : Fin 10 ≃ InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.KneserVertices 5 2 :=
    Equiv.ofBijective (fun i => ⟨petersenPair i,petersenPair_card i⟩)
      ⟨fun _ _ h => petersenPair_injective (congrArg Subtype.val h), fun A => by
        obtain ⟨i,hi⟩ := petersenPair_surjective A.val A.property
        exact ⟨i,Subtype.ext hi⟩⟩
  refine ⟨e,fun {i j} => ?_⟩
  change (e i ≠ e j ∧ Disjoint (petersenPair i) (petersenPair j)) ↔
    (i ≠ j ∧ Disjoint (petersenPair i) (petersenPair j))
  exact and_congr (e.injective.ne_iff) Iff.rfl

theorem petersen_regular (i : Fin 10) :
    (@Finset.filter _ (petersenGraph.Adj i) (fun j => Classical.propDecidable (petersenGraph.Adj i j))
      Finset.univ).card = 3 := by
  have he : ∀ a : Fin 10, (Finset.univ.filter (petersenAdj a)).card = 3 := by decide
  change (@Finset.filter _ (petersenAdj i) (fun j => Classical.propDecidable (petersenAdj i j))
    Finset.univ).card = 3
  rw [Finset.filter_congr_decidable]
  exact he i

private def petersenProjection (i j : Fin 10) : ℤ :=
  (if i=j then 4 else 0) + (if petersenAdj i j then 2 else 0) - 1

private theorem petersenProjection_symm : ∀ i j, petersenProjection i j = petersenProjection j i := by decide

set_option maxRecDepth 4000 in
private theorem petersenProjection_sq : ∀ i j,
    (∑ k : Fin 10, petersenProjection i k * petersenProjection k j) = 6*petersenProjection i j := by decide

theorem petersen_spectralShift_posSemidef : (spectralShift petersenGraph (-2)).PosSemidef := by
  let w (i : Fin 10) (j : Option (Fin 10)) : ℝ :=
    match j with
    | none => Real.sqrt (1/2)
    | some j => petersenProjection i j / Real.sqrt 12
  have hgram : spectralShift petersenGraph (-2) = fun i j => ∑ k, w i k * w j k := by
    ext i j
    rw [Fintype.sum_option]
    have hproj := congrArg (Int.cast : ℤ → ℝ) (petersenProjection_sq i j)
    push_cast at hproj
    simp only [w]
    simp_rw [petersenProjection_symm j, div_mul_div_comm, ← Finset.sum_div]
    rw [← pow_two, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    rw [← pow_two, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12), hproj]
    by_cases hij : i = j
    · subst i
      have hnot : ¬ petersenAdj j j := fun h => h.1 rfl
      norm_num [spectralShift, petersenGraph, petersenProjection, hnot, Matrix.one_apply]
    · by_cases ha : petersenAdj i j <;>
        norm_num [spectralShift, petersenGraph, petersenProjection, hij, ha, Matrix.one_apply]
  rw [hgram]
  exact posSemidef_gram w

private def petersenMinusTwoVector : Fin 10 → ℤ := ![0,1,1,1,-1,-1,-1,0,0,0]

private theorem petersenMinusTwoIdentity : ∀ i : Fin 10,
    (∑ j : Fin 10, (if petersenAdj i j then (1:ℤ) else 0) * petersenMinusTwoVector j) =
      (-2) * petersenMinusTwoVector i := by decide

/-- Minus two is attained by a real adjacency eigenvector and bounds all others. -/
theorem petersen_least_eigenvalue :
    (∃ v : Fin 10 → ℝ, v ≠ 0 ∧ (petersenGraph.adjMatrix ℝ) *ᵥ v = (-2:ℝ) • v) ∧
      ∀ μ : ℝ, ∀ v : Fin 10 → ℝ, v ≠ 0 → (petersenGraph.adjMatrix ℝ) *ᵥ v = μ • v → (-2:ℝ) ≤ μ := by
  refine ⟨?_,fun μ v hv h => eigenvalue_ge_of_spectralShift_posSemidef petersenGraph (-2) μ
      petersen_spectralShift_posSemidef hv h⟩
  refine ⟨fun i => petersenMinusTwoVector i, ?_, ?_⟩
  · intro h
    have he := congrFun h (1:Fin 10)
    norm_num [petersenMinusTwoVector] at he
  · funext i
    have he := congrArg (Int.cast : ℤ → ℝ) (petersenMinusTwoIdentity i)
    push_cast at he
    simpa [Matrix.mulVec, dotProduct, petersenGraph_adj_iff] using he

private def petersenStar : Finset (Fin 10) := {0,1,2,3}

private theorem petersenStar_card : petersenStar.card = 4 := by decide
private theorem petersenStar_indep : InfoTheory.IsIndepSet petersenGraph petersenStar := by
  have h : ∀ x ∈ petersenStar, ∀ y ∈ petersenStar, ¬ petersenAdj x y := by decide
  exact h
private theorem petersenStar_neighbors (y : Fin 10) (hy : y ∉ petersenStar) :
    outsideNeighborCount petersenGraph petersenStar y = 2 := by
  have he : ∀ a : Fin 10, a ∉ petersenStar → (petersenStar.filter (petersenAdj a)).card = 2 := by decide
  change (@Finset.filter _ (petersenAdj y) (fun j => Classical.propDecidable (petersenAdj y j))
    petersenStar).card = 2
  rw [Finset.filter_congr_decidable]
  exact he y hy

private theorem petersen_closed_neighborhoods : ∀ x y : Fin 10,
    x = y ∨ petersenGraph.Adj x y ∨ ∃ z, petersenGraph.Adj x z ∧ petersenGraph.Adj y z := by
  have h : ∀ x y : Fin 10, x = y ∨ petersenAdj x y ∨ ∃ z, petersenAdj x z ∧ petersenAdj y z := by decide
  exact h

/-- The independence number, Lovász theta, and Shannon graph capacity of the
Petersen graph all equal four. -/
theorem petersen_indepNumber_and_theta :
    indepNumber petersenGraph = 4 ∧ lovaszTheta petersenGraph = 4 ∧ shannonCapacity petersenGraph = 4 := by
  have hu := lovaszTheta_le_hoffmanRatio petersenGraph 3 (-2) petersen_regular
    (by norm_num) petersen_spectralShift_posSemidef
  have hu' : lovaszTheta petersenGraph ≤ 4 := by norm_num at hu; exact hu
  have hi : 4 ≤ indepNumber petersenGraph := petersenStar_card ▸ card_le_indepNumber petersenStar_indep
  have hi' : indepNumber petersenGraph ≤ 4 := by
    exact_mod_cast (indepNumber_le_lovaszTheta petersenGraph).trans hu'
  have he := hi'.antisymm hi
  have htheta := hu'.antisymm (by simpa [he] using indepNumber_le_lovaszTheta petersenGraph)
  have hcapacity := ((shannonCapacity_le_lovaszTheta petersenGraph).trans_eq htheta).antisymm
    (by simpa [he] using le_shannonCapacity petersenGraph)
  exact ⟨he,htheta,hcapacity⟩

/-- Exact capacity on the full low-noise interval, using the named one-letter
Forney lower bound. -/
theorem noisyPetersen_exact (hForney : ForneyOneLetterLowerBound)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (hsmall : ε ≤ 3/5) :
    let W := graphNoise petersenGraph 3 petersen_regular (by decide) ε hε hε₁
    zeroUndetectedErrorCapacity W = 2 - ε ∧ thetaCirc W = 2 - ε ∧
      (ε < 3/5 → (0 < zeroUndetectedErrorCapacity W ∧ zeroUndetectedErrorCapacity W < W.capacity)) ∧
      (∀ n M, (∃ (enc : Fin M → Fin n → Fin 10)
        (dec : (Fin n → Fin 10) → Option (Fin M)),
        ∀ k y, 0 < (W.power n).trans (enc k) y → dec y = some k) ↔ M ≤ 1) := by
  have hθ := petersen_indepNumber_and_theta.2.1
  have hcall : ε ≤ 1 - lovaszTheta petersenGraph / (Fintype.card (Fin 10) : ℝ) := by
    rw [hθ]
    norm_num
    linarith
  have hstar : (petersenStar.card : ℝ) = lovaszTheta petersenGraph := by simp [hθ,petersenStar_card]
  have hne (y : Fin 10) (hy : y ∉ petersenStar) :
      (outsideNeighborCount petersenGraph petersenStar y : ℝ) = (3:ℝ)*(petersenStar.card : ℝ) /
        ((Fintype.card (Fin 10) : ℝ) - petersenStar.card) := by
    rw [petersenStar_neighbors y hy,petersenStar_card]
    norm_num
  have hresult := graphNoise_equitableCapacity hForney petersenGraph 3 petersen_regular
    (by decide) ε hε hε₁ hcall petersenStar (by decide) petersenStar_indep hstar hne
  have hlog4 : log2 4 = 2 := by
    unfold log2
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    field_simp [(Real.log_pos one_lt_two).ne']
    norm_num
  have hlog2 : log2 2 = 1 := div_self (Real.log_pos one_lt_two).ne'
  have hbranch : (1-ε)*log2 petersenStar.card + ε*log2
      (((Fintype.card (Fin 10) : ℝ) - petersenStar.card) / 3) = 2 - ε := by
    norm_num [petersenStar_card,hlog4,hlog2,show ((10:ℝ)-4)/3 = 2 by norm_num]
    ring
  have hnotComplete : petersenGraph ≠ ⊤ := by
    intro hc
    have h := (SimpleGraph.top_adj (V := Fin 10) 0 1).2 (by decide : (0:Fin 10) ≠ 1)
    rw [← hc] at h
    exact (by decide : ¬ petersenAdj 0 1) h
  dsimp only
  refine ⟨hresult.1.trans hbranch,hresult.2.trans hbranch,?_,
    graphNoise_zeroError_codeSize petersenGraph 3 petersen_regular (by decide) hε hε₁
      petersen_closed_neighborhoods⟩
  intro hl
  have hs : ε < 1 - lovaszTheta petersenGraph / (Fintype.card (Fin 10) : ℝ) := by
    rw [hθ]
    norm_num
    linarith
  exact graphNoise_equitableCapacity_separation hForney petersenGraph 3 petersen_regular
    (by decide) ε hε hε₁ hs petersenStar
    (petersenStar_card.trans petersen_indepNumber_and_theta.1.symm) hnotComplete petersenStar_indep hstar hne

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.RandomGraphExistence

/-! The two infima and reciprocal supremum in Theorem 1. -/

open Filter InfoTheory.Bridge InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped Topology

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

/-- One finite source and broadcast channel in the extrema of Theorem 1. -/
structure FiniteSeparationCase where
  U : Type
  V : Type
  X : Type
  Y₁ : Type
  Y₂ : Type
  [finiteU : Fintype U]
  [finiteV : Fintype V]
  [finiteX : Fintype X]
  [finiteY₁ : Fintype Y₁]
  [finiteY₂ : Fintype Y₂]
  [eqU : DecidableEq U]
  [eqV : DecidableEq V]
  [nonemptyU : Nonempty U]
  [nonemptyV : Nonempty V]
  [nonemptyX : Nonempty X]
  [nonemptyY₁ : Nonempty Y₁]
  [nonemptyY₂ : Nonempty Y₂]
  P : ProbDist (U × V)
  W : BroadcastChannel X Y₁ Y₂
  positiveEntropy : 0 < shannonEntropy P
  positiveRatio : 0 < optimalBcTransmissionRatio P W

attribute [local instance] FiniteSeparationCase.finiteU FiniteSeparationCase.finiteV
  FiniteSeparationCase.finiteX FiniteSeparationCase.finiteY₁ FiniteSeparationCase.finiteY₂
  FiniteSeparationCase.eqU FiniteSeparationCase.eqV FiniteSeparationCase.nonemptyU
  FiniteSeparationCase.nonemptyV FiniteSeparationCase.nonemptyX FiniteSeparationCase.nonemptyY₁
  FiniteSeparationCase.nonemptyY₂

namespace FiniteSeparationCase

/-- The separation ratio divided by joint transmission. -/
noncomputable def normalizedSeparation (c : FiniteSeparationCase) : ℝ :=
  separationRatio c.P c.W / optimalBcTransmissionRatio c.P c.W

/-- The trivial-split ratio divided by joint transmission. -/
noncomputable def normalizedTrivial (c : FiniteSeparationCase) : ℝ :=
  trivialSeparationRatio c.P c.W / optimalBcTransmissionRatio c.P c.W

/-- The multiplicative gain from joint source/channel coding. -/
noncomputable def jointGain (c : FiniteSeparationCase) : ℝ :=
  optimalBcTransmissionRatio c.P c.W / separationRatio c.P c.W

private theorem all_universal_bounds (c : FiniteSeparationCase) :
    separationConstant ≤ c.normalizedTrivial ∧ separationConstant ≤ c.normalizedSeparation ∧
      c.jointGain ≤ (6+2*Real.sqrt 2)/7 :=
  operational_universal_separation_lower c.P c.W c.positiveEntropy c.positiveRatio

private theorem separationCurve_at_optimum :
    separationCurve (3 - Real.sqrt 2) = separationConstant := by
  unfold separationCurve separationConstant
  have h₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [show ((3 - Real.sqrt 2)^2 - 4*(3 - Real.sqrt 2)+7)/4 = (3 - Real.sqrt 2)/2 by nlinarith,
    max_self]

private theorem curve_optimum_interior : 3 - Real.sqrt 2 ∈ Set.Ioo (1 : ℝ) 2 := by
  have hlo : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith,by linarith⟩

private theorem sharp_separation_sequence : ∃ C : ℕ → FiniteSeparationCase,
    Tendsto (fun n => (C n).normalizedTrivial) atTop (𝓝 separationConstant) ∧
    Tendsto (fun n => (C n).normalizedSeparation) atTop (𝓝 separationConstant) ∧
    Tendsto (fun n => (C n).jointGain) atTop (𝓝 ((6+2*Real.sqrt 2)/7)) := by
  classical
  obtain ⟨G,hG,_,_,_,hH,hbc,hsep,htriv⟩ := erdosRenyi_separation_sharp curve_optimum_interior
  have hpos : 0 < 3-Real.sqrt 2 := by linarith [curve_optimum_interior.1]
  have hposD (n : ℕ) : 0 < log2 (n+2 : ℕ) := by
    have hm : (1 : ℝ) < (n+2 : ℕ) := by exact_mod_cast (show 1 < n+2 by omega)
    exact div_pos (Real.log_pos hm) (Real.log_pos (by norm_num))
  have hEv : ∀ᶠ n in atTop, 0 < shannonEntropy (edgeSource (G n) (hG n)) := by
    filter_upwards [hH.eventually (lt_mem_nhds hpos)] with n hn
    exact (div_pos_iff_of_pos_right (hposD n)).mp hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 hEv
  let C (n : ℕ) : FiniteSeparationCase :=
    { U := Fin (n+N+2)
      V := Fin (n+N+2)
      X := ↥(G (n+N))
      Y₁ := Fin (n+N+2)
      Y₂ := Fin (n+N+2)
      nonemptyX := ⟨⟨(hG (n+N)).choose,(hG (n+N)).choose_spec⟩⟩
      P := edgeSource (G (n+N)) (hG (n+N))
      W := graphChannel (G (n+N))
      positiveEntropy := hN (n+N) (by omega)
      positiveRatio := by rw [hbc]; norm_num }
  rw [separationCurve_at_optimum] at hsep htriv
  let shift (n : ℕ) := n+N
  have hshift : Tendsto shift atTop atTop := tendsto_add_atTop_nat _
  have hs := hsep.comp hshift
  have ht := htriv.comp hshift
  have hi := hs.inv₀ separationConstant_pos.ne'
  rw [inv_separationConstant] at hi
  refine ⟨C,ht.congr (fun n => ?_),hs.congr (fun n => ?_),hi.congr (fun n => ?_)⟩
  · change _ = trivialSeparationRatio (edgeSource (G (n+N)) (hG (n+N))) (graphChannel (G (n+N))) /
      optimalBcTransmissionRatio (edgeSource (G (n+N)) (hG (n+N))) (graphChannel (G (n+N)))
    rw [hbc,div_one]
    rfl
  · change _ = separationRatio (edgeSource (G (n+N)) (hG (n+N))) (graphChannel (G (n+N))) /
      optimalBcTransmissionRatio (edgeSource (G (n+N)) (hG (n+N))) (graphChannel (G (n+N)))
    rw [hbc,div_one]
    rfl
  · change _ = optimalBcTransmissionRatio (edgeSource (G (n+N)) (hG (n+N))) (graphChannel (G (n+N))) /
      separationRatio (edgeSource (G (n+N)) (hG (n+N))) (graphChannel (G (n+N)))
    rw [hbc,one_div]
    rfl

end FiniteSeparationCase

private theorem infimum_of_bound_and_limit {A : Type*} (f : A → ℝ) (a : ℝ)
    (hl : ∀ c, a ≤ f c) (C : ℕ → A) (hC : Tendsto (fun n => f (C n)) atTop (𝓝 a)) :
    sInf (Set.range f) = a := by
  have hne : (Set.range f).Nonempty := ⟨_,⟨C 0,rfl⟩⟩
  refine IsGLB.csInf_eq ⟨?_,?_⟩ hne
  · rintro _ ⟨c,rfl⟩
    exact hl c
  · intro b hb
    exact ge_of_tendsto hC (Eventually.of_forall fun n => hb ⟨C n,rfl⟩)

private theorem supremum_of_bound_and_limit {A : Type*} (f : A → ℝ) (a : ℝ)
    (hu : ∀ c, f c ≤ a) (C : ℕ → A) (hC : Tendsto (fun n => f (C n)) atTop (𝓝 a)) :
    sSup (Set.range f) = a := by
  have hne : (Set.range f).Nonempty := ⟨_,⟨C 0,rfl⟩⟩
  refine IsLUB.csSup_eq ⟨?_,?_⟩ hne
  · rintro _ ⟨c,rfl⟩
    exact hu c
  · intro b hb
    exact le_of_tendsto hC (Eventually.of_forall fun n => hb ⟨C n,rfl⟩)

/-- Theorem 1(2): both universal infima and the corresponding reciprocal supremum
are exact over all finite source/channel pairs with positive entropy and joint transmission. -/
theorem operational_worstCase_separation_extrema :
    sInf (Set.range FiniteSeparationCase.normalizedSeparation) = separationConstant ∧
    sInf (Set.range FiniteSeparationCase.normalizedTrivial) = separationConstant ∧
    sSup (Set.range FiniteSeparationCase.jointGain) = (6+2*Real.sqrt 2)/7 := by
  obtain ⟨C,htriv,hsep,hgain⟩ := FiniteSeparationCase.sharp_separation_sequence
  exact ⟨infimum_of_bound_and_limit _ _ (fun c => c.all_universal_bounds.2.1) C hsep,
    infimum_of_bound_and_limit _ _ (fun c => c.all_universal_bounds.1) C htriv,
    supremum_of_bound_and_limit _ _ (fun c => c.all_universal_bounds.2.2) C hgain⟩

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

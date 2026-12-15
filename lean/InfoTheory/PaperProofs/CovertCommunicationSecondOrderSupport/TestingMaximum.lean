import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingConverse

/-! Theorem 2(1) for TV and for missed detection under either test convention. -/

open InfoTheory InfoTheory.Bridge Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

universe u v
variable {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z]

/-- Attainment and both rate formulas from matching uniform bounds. -/
theorem keyedMeasure_maximum (B : DMC Bool Y) (W : DMC Bool Z) (ε : ℝ)
    (cover : (n : ℕ) → ProbDist (Fin n → Z) → Prop) {D V a : ℝ} (ha : 0 < a)
    (hlo' : ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, KeyedMeasure B W ε n (cover n) M ∧
      binaryRate D V ε (a*√n) ≤ log M + L)
    (hhi' : ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, KeyedMeasure B W ε n (cover n) M →
      log M ≤ binaryRate D V ε (a*√n) + L) :
    ∃ L > 0, ∀ᶠ n : ℕ in atTop,
      let S := {M | KeyedMeasure B W ε n (cover n) M}
      let M := sSup S
      IsGreatest S M ∧ |log M - binaryRate D V ε (a*√n)| ≤ L ∧
        |log M - thirdOrderRate D V ε a n| ≤ L := by
  obtain ⟨P,hP,hlo⟩ := hlo'
  obtain ⟨Q,hQ,hhi⟩ := hhi'
  let b := (if 0 < V then (1:ℝ)/2 else 0)*log a
  refine ⟨P + Q + |b|, by positivity, ?_⟩
  filter_upwards [hlo, hhi, eventually_gt_atTop 0] with n hn hn' hpos
  intro S M
  obtain ⟨m,hm,hl⟩ := hn
  have hmem : m ∈ S := hm
  let f := binaryRate D V ε (a*√n)
  have hbound : BddAbove S := by
    obtain ⟨N,hN⟩ := exists_nat_ge (exp (f+Q))
    refine ⟨N,?_⟩
    intro k hk
    have hk' : 0 < k := (show KeyedMeasure B W ε n (cover n) k from hk).choose
    have he := exp_le_exp.mpr (hn' k hk)
    rw [exp_log (Nat.cast_pos.mpr hk')] at he
    exact Nat.cast_le.mp (he.trans hN)
  have hM : M ∈ S := Nat.sSup_mem ⟨m,hmem⟩ hbound
  have hmax : IsGreatest S M := ⟨hM,fun _ hk => le_csSup hbound hk⟩
  have hm' : 0 < m := hm.choose
  have hlog := log_le_log (Nat.cast_pos.mpr hm') (Nat.cast_le.mpr (hmax.2 hmem))
  have hu : log M ≤ f + Q := hn' M hM
  change f ≤ log m + P at hl
  have he : f = thirdOrderRate D V ε a n + b :=
    binaryRate_expand ha (Nat.cast_pos.mpr hpos)
  refine ⟨hmax,abs_le.mpr ?_,abs_le.mpr ?_⟩
  · change _ ≤ log M - f ∧ log M - f ≤ _
    constructor <;> linarith [abs_nonneg b]
  · constructor <;> linarith [le_abs_self b, neg_le_abs b]

theorem keyedMeasure_mono {n M : ℕ} {B : DMC Bool Y} {W : DMC Bool Z} {ε : ℝ}
    {P Q : ProbDist (Fin n → Z) → Prop} (h : KeyedMeasure B W ε n P M)
    (himp : ∀ R, P R → Q R) : KeyedMeasure B W ε n Q M := by
  obtain ⟨hm,K,hk,enc,dec,herr,hcov⟩ := h
  exact ⟨hm,K,hk,enc,dec,herr,himp _ hcov⟩

/-- The two definitions of missed detection. The false-alarm constraint
is the same for both. -/
noncomputable def testingBeta {Ω : Type*} [Fintype Ω]
    (randomized : Bool) (α : ℝ) (N R : ProbDist Ω) : ℝ :=
  if randomized then randomizedBeta α N R else betaAlpha α N.pmf R.pmf

/-- Theorem 2(1), total variation. -/
theorem keyedTV_thirdOrder
    (hBob : PetrovBerryEsseenFiniteIID.{u}) (hWard : PetrovBerryEsseenFiniteIID.{v})
    (B : DMC Bool Y) (W : DMC Bool Z) (hb : ∀ y, 0 < B.trans false y)
    (hw : ∀ z, 0 < W.trans false z) (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) (hδ' : δ < 1) :
    let s := 2 * gaussQinv ((1-δ)/2)
    let a := s / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    ∃ L > 0, ∀ᶠ n : ℕ in atTop,
      let S := {M | KeyedMeasure B W ε n
        (fun R => finiteTV R.pmf (iidDist (dmcRow W false) n).pmf ≤ δ) M}
      let M := sSup S
      IsGreatest S M ∧ |log M - binaryRate D V ε (a*√n)| ≤ L ∧
        |log M - thirdOrderRate D V ε a n| ≤ L := by
  intro s a D V
  have hχ := chi_pos_of_ne _ _ hw hne
  have hs : 0 < s := (tv_shift_margin hδ hδ').1
  have ha : 0 < a := by unfold a; positivity
  let α := (1-δ)/2
  have hα : 0 < α := by unfold α; linarith
  have hα' : α < 1 := by unfold α; linarith
  have he : stdNormalCDF (gaussQinv α - s) = 1 - α - δ := by
    have hn : stdNormalCDF (-gaussQinv α) = 1 - stdNormalCDF (gaussQinv α) :=
      normalCDF_neg _
    have hc : stdNormalCDF (gaussQinv α) = 1-α := gaussQinv_cdf hα hα'
    rw [show gaussQinv α - s = -gaussQinv α by change _ - 2 * gaussQinv α = _; ring, hn, hc]
    unfold α
    ring
  obtain ⟨Q,hQ,hu⟩ := testing_converse hBob hWard B W hb hw hne hD hε hε' hα hα' hs he
  refine keyedMeasure_maximum B W ε
    (fun n R => finiteTV R.pmf (iidDist (dmcRow W false) n).pmf ≤ δ) ha
    (keyedTV_achievable hBob hWard B W hb hw hne hD hε hε' hδ hδ') ⟨Q,hQ,?_⟩
  filter_upwards [hu] with n hn m hm
  exact hn m (keyedMeasure_mono hm (fun R hR => betaAlpha_ge_of_finiteTV _ R hα.le hR))

/-- Theorem 2(1), missed detection at fixed false-alarm probability. -/
theorem keyedMD_thirdOrder (randomized : Bool)
    (hBob : PetrovBerryEsseenFiniteIID.{u}) (hWard : PetrovBerryEsseenFiniteIID.{v})
    (B : DMC Bool Y) (W : DMC Bool Z) (hb : ∀ y, 0 < B.trans false y)
    (hw : ∀ z, 0 < W.trans false z) (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε α δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hα : 0 < α) (hδ : 0 < δ) (hδ' : δ < 1 - α) :
    let s := gaussQinv α - gaussQinv (α+δ)
    let a := s / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    ∃ L > 0, ∀ᶠ n : ℕ in atTop,
      let S := {M | KeyedMeasure B W ε n
        (fun R => 1 - α - δ ≤ testingBeta randomized α (iidDist (dmcRow W false) n) R) M}
      let M := sSup S
      IsGreatest S M ∧ |log M - binaryRate D V ε (a*√n)| ≤ L ∧
        |log M - thirdOrderRate D V ε a n| ≤ L := by
  intro s a D V
  have hχ := chi_pos_of_ne _ _ hw hne
  have hs : 0 < s := (md_shift_margin hα hδ hδ').1
  have ha : 0 < a := by unfold a; positivity
  have hα' : α < 1 := by linarith
  have he : stdNormalCDF (gaussQinv α - s) = 1 - α - δ := by
    rw [show gaussQinv α - s = gaussQinv (α+δ) by unfold s; ring]
    have h : stdNormalCDF (gaussQinv (α+δ)) = 1-(α+δ) :=
      gaussQinv_cdf (by positivity) (by linarith)
    linarith
  obtain ⟨Q,hQ,hu⟩ := testing_converse hBob hWard B W hb hw hne hD hε hε' hα hα' hs he
  obtain ⟨P,hP,hl⟩ := keyedMD_achievable hBob hWard B W hb hw hne hD hε hε' hα hδ hδ'
  refine keyedMeasure_maximum B W ε (fun n R =>
    1-α-δ ≤ testingBeta randomized α (iidDist (dmcRow W false) n) R) ha
    ⟨P,hP,?_⟩ ⟨Q,hQ,?_⟩
  · filter_upwards [hl] with n hn
    obtain ⟨m,hm,hlm⟩ := hn
    refine ⟨m,keyedMeasure_mono hm ?_,hlm⟩
    intro R hR
    cases randomized
    · exact hR.trans (randomizedBeta_le_deterministic _ _ _ hα.le)
    · exact hR
  · filter_upwards [hu] with n hn m hm
    refine hn m (keyedMeasure_mono hm ?_)
    intro R hR
    cases randomized
    · exact hR
    · exact hR.trans (randomizedBeta_le_deterministic _ _ _ hα.le)


run_cmd do
  for result in #[``keyedMeasure_maximum, ``keyedMeasure_mono, ``testingBeta, ``keyedTV_thirdOrder, ``keyedMD_thirdOrder] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

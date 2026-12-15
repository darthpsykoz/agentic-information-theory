import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.RateExpansion
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeyedTransfer
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellExistence
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellRound
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellNullKL

/-! Theorem 2(1) under KL covertness, with no limit on the key length. -/

open InfoTheory InfoTheory.Bridge Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

universe u v
variable {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z]

/-- The attainable message counts include one within a constant logarithmic
gap of the target for every sufficiently large blocklength. -/
theorem keyedKL_achievable (hBE : PetrovBerryEsseenFiniteIID.{u})
    (B : DMC Bool Y) (W : DMC Bool Z) (hb : ∀ y, 0 < B.trans false y)
    (hw : ∀ z, 0 < W.trans false z) (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) :
    let a := √(2*δ) / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let f := binaryRate (klNats (dmcRow B true) (dmcRow B false)) (binaryVariance B) ε
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, KeyedKL B W ε δ n M ∧
      f (a*√n) ≤ log M + L := by
  intro a f
  have hχ := chi_pos_of_ne _ _ hw hne
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨R,hR,hr⟩ := binaryShell_kl_null_le W hw hχ ha
  obtain ⟨H,hH,hs⟩ := shell_round_kl hδ hχ hR
  obtain ⟨P,hP,N,hN⟩ := shellML_exists hBE B hb hD hε hε' ha
  let D := klNats (dmcRow B true) (dmcRow B false)
  let V := binaryVariance B
  let T := D + |√V * gaussQinv (1-ε)| + 1
  have ht : 0 < T := by unfold T D; positivity
  refine ⟨P + T*H, by positivity, ?_⟩
  filter_upwards [hr, hs (max N 1)] with n hn hs'
  obtain ⟨w,hw',hwn,hwc,hgap,hkl⟩ := hs'
  obtain ⟨hwN,hw1⟩ := max_le_iff.mp hw'
  obtain ⟨M,X,hX,hsize⟩ := hN w hwN n hwn hwc
  obtain ⟨m,hm,hm',hcode⟩ := keyedKL_of_shell B W hwn hX ((hn w hwn hwc).trans hkl)
  refine ⟨m,hcode,?_⟩
  have h1 : (1:ℝ) ≤ w := by exact_mod_cast hw1
  have hsub := binaryRate_add_le (D := D) (V := V) (ε := ε) h1 (sub_nonneg.mpr hwc)
  rw [show (w:ℝ) + (a*√n - w) = a*√n by ring] at hsub
  change f (a * √n) ≤ f w + T * (a * √n - w) at hsub
  have hgap' : a * √n - w ≤ H := by change a * √n ≤ (w:ℝ) + H at hgap; linarith
  have hl : -P ≤ log m - f w := (abs_le.mp (hsize m hm hm')).1
  linarith [mul_le_mul_of_nonneg_left hgap' ht.le]

/-- Theorem 2(1), KL clause. The supremum over arbitrary finite independent
keys is attained. Both asymptotic formulas have a constant absolute error. -/
theorem keyedKL_thirdOrder (hBE : PetrovBerryEsseenFiniteIID.{u})
    (B : DMC Bool Y) (W : DMC Bool Z) (hb : ∀ y, 0 < B.trans false y)
    (hw : ∀ z, 0 < W.trans false z) (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) :
    let a := √(2*δ) / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    ∃ L > 0, ∀ᶠ n : ℕ in atTop,
      let S := {M | KeyedKL B W ε δ n M}
      let M := sSup S
      IsGreatest S M ∧ |log M - binaryRate D V ε (a*√n)| ≤ L ∧
        |log M - thirdOrderRate D V ε a n| ≤ L := by
  intro a D V
  have hχ := chi_pos_of_ne _ _ hw hne
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨P,hP,hlo⟩ := keyedKL_achievable hBE B W hb hw hne hD hε hε' hδ
  obtain ⟨Q,hQ,hhi⟩ := keyedKL_converse hBE B W hb hw hne hD hε hε' hδ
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
    have hk' : 0 < k := (show KeyedKL B W ε δ n k from hk).choose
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


run_cmd do
  for result in #[``keyedKL_achievable, ``keyedKL_thirdOrder] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

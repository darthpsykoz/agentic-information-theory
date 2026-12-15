import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeyedTransfer
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellExistence
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShiftRound
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShiftMargin
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellTesting

/-! Theorem 2(1). Attainability with a uniform permutation key for the two
testing criteria, allowing randomized warden tests. -/

open InfoTheory InfoTheory.Bridge Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

universe u v
variable {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z]

theorem keyedMeasure_achievable (hBE : PetrovBerryEsseenFiniteIID.{u})
    (B : DMC Bool Y) (W : DMC Bool Z) (hb : ∀ y, 0 < B.trans false y)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε s χ p R : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hs : 0 < s)
    (hχ : 0 < χ) (hp : 0 < p) (hR : 0 < R)
    (cover : (n : ℕ) → ProbDist (Fin n → Z) → Prop)
    (hcov : ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, ∀ hw : w ≤ n, 0 < w →
      (w:ℝ) ≤ s / √χ * √n → (w:ℝ)*√(χ/n) ≤ s → R/√n ≤ p*(s-(w:ℝ)*√(χ/n)) →
        cover n (binaryShell (dmcRow W false) (dmcRow W true) hw)) :
    let a := s / √χ
    let f := binaryRate (klNats (dmcRow B true) (dmcRow B false)) (binaryVariance B) ε
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, KeyedMeasure B W ε n (cover n) M ∧
      f (a*√n) ≤ log M + L := by
  intro a f
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨H,hH,hr⟩ := shell_round_shift hs hχ hR hp
  obtain ⟨P,hP,N,hN⟩ := shellML_exists hBE B hb hD hε hε' ha
  let D := klNats (dmcRow B true) (dmcRow B false)
  let V := binaryVariance B
  let T := D + |√V * gaussQinv (1-ε)| + 1
  have ht : 0 < T := by unfold T D; positivity
  refine ⟨P + T*H, by positivity, ?_⟩
  filter_upwards [hcov, hr (max N 1)] with n hn hs'
  obtain ⟨w,hw',hwn,hwc,hgap,hshift,hslack⟩ := hs'
  obtain ⟨hwN,hw1⟩ := max_le_iff.mp hw'
  obtain ⟨M,X,hX,hsize⟩ := hN w hwN n hwn hwc
  obtain ⟨m,hm,hm',hcode⟩ := keyedMeasure_of_shell B W (cover n) hwn hX
    (hn w hwn hw1 hwc hshift hslack)
  refine ⟨m,hcode,?_⟩
  have h1 : (1:ℝ) ≤ w := by exact_mod_cast hw1
  have hsub := binaryRate_add_le (D := D) (V := V) (ε := ε) h1 (sub_nonneg.mpr hwc)
  rw [show (w:ℝ) + (a*√n - w) = a*√n by ring] at hsub
  change f (a * √n) ≤ f w + T * (a * √n - w) at hsub
  have hgap' : a * √n - w ≤ H := by change a * √n ≤ (w:ℝ) + H at hgap; linarith
  have hl : -P ≤ log m - f w := (abs_le.mp (hsize m hm hm')).1
  linarith [mul_le_mul_of_nonneg_left hgap' ht.le]

theorem keyedTV_achievable
    (hBob : PetrovBerryEsseenFiniteIID.{u}) (hWard : PetrovBerryEsseenFiniteIID.{v})
    (B : DMC Bool Y) (W : DMC Bool Z) (hb : ∀ y, 0 < B.trans false y)
    (hw : ∀ z, 0 < W.trans false z) (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) (hδ' : δ < 1) :
    let s := 2 * gaussQinv ((1-δ)/2)
    let a := s / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let f := binaryRate (klNats (dmcRow B true) (dmcRow B false)) (binaryVariance B) ε
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, KeyedMeasure B W ε n
      (fun F => finiteTV F.pmf (iidDist (dmcRow W false) n).pmf ≤ δ) M ∧
      f (a*√n) ≤ log M + L := by
  intro s a f
  have hχ := chi_pos_of_ne _ _ hw hne
  obtain ⟨hs,p,hp,hgap⟩ := tv_shift_margin hδ hδ'
  have hs' : 0 < s := hs
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨R,hR,herr⟩ := binaryShell_testing_uniform hWard (dmcRow W false)
    (dmcRow W true) hw hχ ha (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine keyedMeasure_achievable hBob B W hb hD hε hε' hs' hχ hp hR
    (fun n F => finiteTV F.pmf (iidDist (dmcRow W false) n).pmf ≤ δ) ?_
  filter_upwards [herr] with n hn w hwn hwpos hwc hr hslack
  have h := hgap _ (by positivity) hr
  have he := (hn w hwn hwpos hwc).1
  exact he.trans ((add_le_add le_rfl hslack).trans h)

theorem keyedMD_achievable
    (hBob : PetrovBerryEsseenFiniteIID.{u}) (hWard : PetrovBerryEsseenFiniteIID.{v})
    (B : DMC Bool Y) (W : DMC Bool Z) (hb : ∀ y, 0 < B.trans false y)
    (hw : ∀ z, 0 < W.trans false z) (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε α δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hα : 0 < α) (hδ : 0 < δ) (hδ' : δ < 1 - α) :
    let s := gaussQinv α - gaussQinv (α+δ)
    let a := s / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let f := binaryRate (klNats (dmcRow B true) (dmcRow B false)) (binaryVariance B) ε
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, KeyedMeasure B W ε n
      (fun F => 1 - α - δ ≤ randomizedBeta α (iidDist (dmcRow W false) n) F) M ∧
      f (a*√n) ≤ log M + L := by
  intro s a f
  have hχ := chi_pos_of_ne _ _ hw hne
  obtain ⟨hs,p,hp,hgap⟩ := md_shift_margin hα hδ hδ'
  have hs' : 0 < s := hs
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨R,hR,herr⟩ := binaryShell_testing_uniform hWard (dmcRow W false)
    (dmcRow W true) hw hχ ha hα (by linarith)
  refine keyedMeasure_achievable hBob B W hb hD hε hε' hs' hχ hp hR
    (fun n F => 1 - α - δ ≤ randomizedBeta α (iidDist (dmcRow W false) n) F) ?_
  filter_upwards [herr] with n hn w hwn hwpos hwc hr hslack
  have h := hgap _ (by positivity) hr
  have he := (hn w hwn hwpos hwc).2
  exact le_trans (le_sub_iff_add_le.mpr (le_trans (add_le_add le_rfl hslack) h)) he


run_cmd do
  for result in #[``keyedMeasure_achievable, ``keyedTV_achievable, ``keyedMD_achievable] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.DetectionMargin
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.DetectionRound
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.DetectionApproximation
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellConstraint
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingAchievability
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.RateExpansion

/-! Theorem 2(1). A deterministic Neyman–Pearson test against a nearby
reference product gives the converse even when the constraint only
controls deterministic tests. -/

open InfoTheory InfoTheory.Bridge Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

universe u v
variable {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z]

theorem testing_converse
    (hBob : PetrovBerryEsseenFiniteIID.{u}) (hWard : PetrovBerryEsseenFiniteIID.{v})
    (B : DMC Bool Y) (W : DMC Bool Z) (hb : ∀ y, 0 < B.trans false y)
    (hw : ∀ z, 0 < W.trans false z) (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε α δ s : ℝ} (hε : 0 < ε) (hε' : ε < 1) (ha : 0 < α) (ha' : α < 1)
    (hs : 0 < s) (he : stdNormalCDF (gaussQinv α - s) = 1 - α - δ) :
    let a := s / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let f := binaryRate (klNats (dmcRow B true) (dmcRow B false)) (binaryVariance B) ε
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, KeyedMeasure B W ε n
      (fun R => 1 - α - δ ≤ betaAlpha α (iidDist (dmcRow W false) n).pmf R.pmf) M →
      log M ≤ f (a*√n) + L := by
  intro a f
  let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
  have hχ : 0 < χ := chi_pos_of_ne _ _ hw hne
  obtain ⟨H,hH,hpow⟩ := shellPower_converse B W hw (weightShortfall hBob B hb hD hε hε')
  obtain ⟨K,hK,happ⟩ := detection_approx hWard W hw hχ (by positivity : 0 < s+1)
    (by positivity : 0 < |gaussQinv α| + 1)
  obtain ⟨A,hA,E,hE,hgap⟩ := detection_margin ha ha' hs he hK (add_pos hK hH)
  obtain ⟨J,hJ,hr⟩ := detection_round hs hχ (hA.trans hE)
  let D := klNats (dmcRow B true) (dmcRow B false)
  let V := binaryVariance B
  let c := D + |√V * gaussQinv (1-ε)| + 1
  have hc : 0 < c := by unfold c D; positivity
  refine ⟨c*J,by positivity,?_⟩
  filter_upwards [happ,hr,eventually_gt_atTop 0] with n hn hn' hnpos
  intro M hcode
  obtain ⟨w,hw1,hwn,hx,hwlo,hwhi,hE',hrs,hr'⟩ := hn'
  have hd : 0 < √(n:ℝ) := by positivity
  let r := (w:ℝ)*√(χ/n)
  let u := gaussQinv α + A/√n
  obtain ⟨hu,hnull,halt⟩ := hgap _ hd hE' r hrs hr'
  obtain ⟨hscore,happrox⟩ := hn w (by omega) (by positivity) hr'
  obtain ⟨h₀,h₁⟩ := happrox u hu
  have hsmall : log M < f w := by
    by_contra! hge
    have hup := hpow hcode hw1 hwn hge (r*u-r^2/2) hscore
      (h₀.trans (by linarith only [hnull]))
    rw [add_div] at halt
    linarith only [halt,hup,h₁]
  have hstep := binaryRate_add_le (D := D) (V := V) (ε := ε) hx (sub_nonneg.mpr hwlo)
  rw [show a*√n + ((w:ℝ) - a*√n) = w by ring] at hstep
  exact hsmall.le.trans (hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (show (w:ℝ) - a*√n ≤ J by change (w:ℝ) ≤ a*√n + J at hwhi; linarith) hc.le)))


run_cmd do
  for result in #[``testing_converse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DigitSeparation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DigitCounting
import Mathlib.Tactic.FunProp

/-! The simultaneous choices of depth, digit range and contraction for
the interior-edge case of Proposition 2. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Filter Set MeasureTheory Module
open scoped Topology Classical

theorem good_depth {r : ℕ} (e : Fin r → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l : ℕ, (gainDimension e (l+1) : ℝ) ≤ (1+δ) * gainDimension e l := by
  have h := gainDimension_ratio_liminf e
  rw [liminf_eq] at h
  by_contra! hn
  have he : ∀ᶠ l : ℕ in atTop, 1 + δ ≤ (gainDimension e (l+1) : ℝ) / gainDimension e l :=
    Eventually.of_forall fun l => (le_div_iff₀ (by exact_mod_cast gainDimension_pos e l)).mpr
      (hn l).le
  by_cases hb : BddAbove {a : ℝ | ∀ᶠ l : ℕ in atTop,
      a ≤ (gainDimension e (l+1) : ℝ) / gainDimension e l}
  · have hh : 1 + δ ≤ 1 := (le_csSup hb he).trans_eq h
    linarith
  · rw [Real.sSup_of_not_bddAbove hb] at h
    exact zero_ne_one h

theorem good_digit_range (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℕ, 2 ≤ Q ∧
      Real.log (2 * (C:ℝ) * Q + 1) ≤ (1 + δ) * Real.log Q := by
  obtain ⟨Q,hQ,hlog⟩ := ((eventually_ge_atTop (2:ℕ)).and
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (Real.log (2*(C:ℝ)+1) / δ))).exists
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hh : Real.log (2*(C:ℝ)+1) ≤ Real.log Q * δ := (div_le_iff₀ hδ).mp hlog
  refine ⟨Q,hQ,?_⟩
  calc
    _ ≤ Real.log ((2*(C:ℝ)+1)*Q) := Real.log_le_log (by positivity) (by linarith)
    _ ≤ _ := by rw [Real.log_mul (by positivity) (by linarith)]; linarith

/-- Choose a point of any full-measure set inside the required open window.
The parameter t in the paper is L / log(1/ρ). -/
theorem choose_contraction {L θ ε u v κ : ℝ}
    (hL : 0 < L)
    (hε : 0 < ε) (he : ε < θ)
    (hw : (θ - ε/2) * (u + v * κ) < θ * (u + v))
    {P : ℝ → Prop} (hp : ∀ᵐ ρ : ℝ, P ρ) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, P ρ ∧ θ - ε < L / Real.log (1/ρ) ∧
      L / Real.log (1/ρ) < θ ∧ L / Real.log (1/ρ) * (u + v * κ) < θ * (u+v) := by
  let t := θ - ε/2
  have ht : 0 < t := by unfold t; linarith
  let x := Real.exp (-(L/t))
  have hx : x ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hL ht))⟩
  have heq : Real.log (1/x) = L/t := by simp [x,Real.log_inv]
  let f := fun y : ℝ => L / Real.log (1/y)
  have hfx : f x = t := by unfold f; rw [heq]; field_simp
  have hf : ContinuousAt f x := by
    have hn : x ≠ 0 := hx.1.ne'
    have hln : Real.log (1/x) ≠ 0 := heq.symm ▸ (div_pos hL ht).ne'
    unfold f
    fun_prop (disch := positivity)
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ Ioo (0:ℝ) 1 ∧ θ - ε < f y ∧ f y < θ ∧
      f y * (u + v * κ) < θ * (u+v) := by
    have hft : f x ∈ Ioo (θ-ε) θ := by rw [hfx]; unfold t; constructor <;> linarith
    have hlt : f x * (u + v * κ) < θ * (u+v) := by rwa [hfx]
    filter_upwards [Ioo_mem_nhds hx.1 hx.2,hf (Ioo_mem_nhds hft.1 hft.2),
      (hf.mul continuousAt_const) (gt_mem_nhds hlt)] with y hy hb hc
    exact ⟨hy,hb.1,hb.2,hc⟩
  by_contra! hn
  have hz := Measure.measure_pos_of_mem_nhds volume hnear
  apply hz.ne'
  rw [ae_iff] at hp
  apply measure_mono_null _ hp
  intro y hy hpy
  exact (hn y hy.1 hpy hy.2.1 hy.2.2.1).not_gt hy.2.2.2


theorem edge_window {θ ε u v : ℝ} (hε : 0 < ε) (hu : 0 < u) (hv : 0 ≤ v) :
    ∃ δ : ℝ, 0 < δ ∧ (θ - ε/2) * (u + v * (1+δ)^2) < θ * (u+v) := by
  let g (δ : ℝ) := (θ - ε/2) * (u + v * (1+δ)^2)
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have h0 : g 0 < θ * (u+v) := by
    simp only [g,add_zero,one_pow,mul_one]
    exact mul_lt_mul_of_pos_right (sub_lt_self _ (by positivity)) (by positivity)
  have ht : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg.continuousWithinAt
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  exact (hpos.and (ht.eventually (gt_mem_nhds h0))).exists

def alphabetLaw (s : Finset ℝ) (ρ : ℝ) : Measure ℝ :=
  digitLaw (Measure.uniformOfFinset (Finset.univ : Finset ↥s)) ρ Subtype.val

theorem alphabet_dimension {s : Finset ℝ} (hs : 1 < s.card)
    (h : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A) :
    ∀ᵐ ρ : ℝ, ρ ∈ Ioo (0:ℝ) 1 → lowerHausdorffDim (alphabetLaw s ρ) =
      ENNReal.ofReal (min 1 (Real.log s.card / Real.log (1/ρ))) := by
  let : Nonempty ↥s := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by omega))
  simpa only [alphabetLaw,Fintype.card_coe] using
    hochman_specialization (h s) Subtype.val Subtype.val_injective

theorem gain_log_slack {p p' C Q : ℕ} {δ : ℝ} (hδ : 0 < δ) (hQ : 2 ≤ Q)
    (hp : (p':ℝ) ≤ (1+δ)*p)
    (hq : Real.log (2*(C:ℝ)*Q+1) ≤ (1+δ)*Real.log Q) :
    p' * Real.log (2*(C:ℝ)*Q+1) ≤ (1+δ)^2 * ((p:ℝ)*Real.log Q) := by
  have hpos := Real.log_nonneg (show (1:ℝ) ≤ 2*(C:ℝ)*Q+1 by
    exact le_add_of_nonneg_left (by positivity))
  exact (mul_le_mul hp hq hpos (by positivity)).trans_eq (by ring)

theorem edge_load_bound {u v θ t κ L D A : ℝ} (hv : 0 ≤ v) (hD : 0 < D)
    (ht : t = L / D) (hA : A ≤ κ * L)
    (hw : t * (u + v * κ) < θ * (u+v)) :
    u * t + v * A / D < θ * (u+v) := by
  apply lt_of_le_of_lt _ hw
  rw [ht]
  calc
    _ ≤ u * (L / D) + v * (κ * L) / D := by gcongr
    _ = _ := by ring


/-- Proposition 2, Case E, parameter selection. Simultaneously obtain the
uniform input dimension t, the interference digit count and strict slack
below the projected dimension for every admissible interference dimension. -/
theorem edge_parameters {r : ℕ} (e : Fin r → ℝ) (n₀ : ℕ)
    {u v a θ ε : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hθ : θ < 1)
    (hε : 0 < ε) (he : ε < θ)
    (h : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A) :
    ∃ (l Q C : ℕ) (b : Basis (Fin (gainDimension e l)) ℚ (gainSpan e l))
        (ρ t : ℝ), 2 ≤ Q ∧ (∀ i, (b i : ℝ) ∈ gainMonomials e l) ∧
      (signedGainDigitSums e b n₀ Q).card ≤ (2*C*Q+1)^(gainDimension e (l+1)) ∧
      ρ ∈ Ioo (0:ℝ) 1 ∧ θ - ε < t ∧ t < θ ∧
      t = gainDimension e l * Real.log Q / Real.log (1/ρ) ∧
      lowerHausdorffDim (alphabetLaw (gainDigits b Q) ρ) = ENNReal.ofReal t ∧
      ∀ β : ℝ, β ≤ 2*v*gainDimension e (l+1)*Real.log (2*(C:ℝ)*Q+1) / Real.log (1/ρ) →
        2*a + 2*u*t + β < 2*(a + θ*(u+v)) := by
  obtain ⟨δ,hδ,hw⟩ := edge_window (θ := θ) hε hu hv
  obtain ⟨l,hl⟩ := good_depth e hδ
  obtain ⟨b,hb⟩ := exists_gainMonomialBasis e l
  obtain ⟨C,hC⟩ := ((digitCounting e).2 l b hb).2 n₀
  obtain ⟨Q,hQ,hq⟩ := good_digit_range C hδ
  have hs : 1 < (gainDigits b Q).card := by
    rw [gainDigits_card]
    exact one_lt_pow₀ (by omega) (gainDimension_pos e l).ne'
  have hL : 0 < Real.log (gainDigits b Q).card := Real.log_pos (by exact_mod_cast hs)
  have hlog : Real.log (gainDigits b Q).card = gainDimension e l * Real.log Q := by
    rw [gainDigits_card,Nat.cast_pow,Real.log_pow]
  obtain ⟨ρ,hρ,hd,ht,ht',hwin⟩ := choose_contraction hL hε he hw (alphabet_dimension hs h)
  let t := Real.log (gainDigits b Q).card / Real.log (1/ρ)
  refine ⟨l,Q,C,b,ρ,t,hQ,hb,hC Q hQ,hρ,ht,ht',by unfold t; rw [hlog],?_,?_⟩
  · exact (hd hρ).trans (congrArg ENNReal.ofReal (min_eq_right (ht'.trans hθ).le))
  · intro β hβ
    have hD : 0 < Real.log (1/ρ) := Real.log_pos ((one_lt_div hρ.1).mpr hρ.2)
    have hA := gain_log_slack hδ hQ hl hq
    rw [← hlog] at hA
    have hh := edge_load_bound (t := t) hv hD rfl hA hwin
    simp only [div_eq_mul_inv] at hh hβ
    linarith only [hh,hβ]


run_cmd do
  for result in #[``good_depth, ``good_digit_range, ``choose_contraction, ``edge_window, ``alphabet_dimension, ``gain_log_slack, ``edge_load_bound, ``edge_parameters] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof

import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DimensionEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LocalDimension
import Mathlib.Data.Int.Interval

/-! The exact entropy growth of a compactly supported exact-dimensional law. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Set Finset Filter MeasureTheory
open scoped Topology ENNReal

/-- A bounded real-coordinate law occupies finitely many floor cells. -/
theorem latticeEntropy_bounded_support_cells {n : ℕ}
    (μ : Measure (Fin n → ℝ)) {R scale : ℝ}
    (hR : 0 ≤ R) (hscale : 1 ≤ scale) (hbound : ∀ᵐ x ∂μ, ∀ i, |x i| ≤ R) :
    ∃ cells : Finset (Fin n → ℤ), cells.Nonempty ∧ (∀ᵐ x ∂μ, latticeFloor scale x ∈ cells) ∧
      (cells.card : ℝ) ≤ ((2*R+5)*scale)^n := by
  classical
  let B := ⌈scale*R+1⌉₊
  let val (z : Fin n → QuantizerBox B) : Fin n → ℤ := fun i => (z i).val
  let cells := (univ : Finset (Fin n → QuantizerBox B)).image val
  have hB : scale*R+1 ≤ (B : ℝ) := Nat.le_ceil _
  have hB' : (B : ℝ) < scale*R+2 := by
    have hs := Nat.ceil_lt_add_one (show 0 ≤ scale*R+1 by positivity)
    linarith only [show (B : ℝ) < scale*R+1+1 from hs]
  have hinside (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ R) (i : Fin n) :
      latticeFloor scale x i ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
    have hcoord : |scale*x i| ≤ scale*R := by
      rw [abs_mul,abs_of_nonneg (zero_le_one.trans hscale)]
      exact mul_le_mul_of_nonneg_left (hx i) (zero_le_one.trans hscale)
    obtain ⟨hlo,hhi⟩ := abs_le.mp hcoord
    have hf := Int.floor_le (scale*x i)
    have hf' := Int.lt_floor_add_one (scale*x i)
    apply Finset.mem_Icc.mpr
    constructor
    · change -(B : ℤ) ≤ ⌊scale*x i⌋
      have hh : -(B : ℝ) ≤ (⌊scale*x i⌋ : ℝ) := by linarith only [hB,hlo,hf']
      exact_mod_cast hh
    · change ⌊scale*x i⌋ ≤ (B : ℤ)
      have hh : (⌊scale*x i⌋ : ℝ) ≤ (B : ℝ) := by linarith only [hB,hhi,hf]
      exact_mod_cast hh
  have hmem : ∀ᵐ x ∂μ, latticeFloor scale x ∈ cells := by
    filter_upwards [hbound] with x hx
    exact Finset.mem_image.mpr ⟨(fun i => ⟨latticeFloor scale x i,hinside x hx i⟩),mem_univ _,rfl⟩
  have hi : Function.Injective val := fun _ _ h =>
    funext (fun i => Subtype.ext (congrFun h i))
  have hcardB : Fintype.card (QuantizerBox B) = 2*B+1 := by
    rw [Fintype.card_coe]
    have hh := Int.card_Icc_of_le (a := -(B : ℤ)) (b := (B : ℤ)) (by omega)
    omega
  have hcard : cells.card = (2*B+1)^n := by
    rw [Finset.card_image_of_injective _ hi,card_univ,Fintype.card_fun,Fintype.card_fin,hcardB]
  have hne : cells.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  refine ⟨cells,hne,hmem,?_⟩
  rw [hcard]
  push_cast
  have hs : (2 : ℝ)*B+1 ≤ (2*R+5)*scale := by nlinarith only [hB',hscale]
  exact pow_le_pow_left₀ (by positivity) hs n

private theorem exactDimension_zero_coordinates {μ : Measure (Fin 0 → ℝ)}
    [IsProbabilityMeasure μ] {β : ℝ} (h : IsExactDimensional μ β) :
    β = 0 := by
  obtain ⟨x,hx⟩ := h.exists
  have hz : ∀ᶠ r : ℝ in 𝓝[>] 0,
      Real.log ((μ (dimensionBall x r)).toReal)/Real.log r = 0 := by
    filter_upwards [show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin] with r hr
    have hball : dimensionBall x r = Set.univ := by
      ext y
      have hxy : x = y := Subsingleton.elim _ _
      simp [dimensionBall,realCoordinateDistance,hxy,hr]
    rw [hball,measure_univ,ENNReal.toReal_one,Real.log_one,zero_div]
  exact tendsto_nhds_unique hx
    (tendsto_const_nhds.congr' (hz.mono (fun _ h => h.symm)))

/-- A compactly supported exact-dimensional law has both information
dimensions equal to its exact local dimension. The limit is over real
mesh scales, as in the manuscript. -/
theorem floorQuantizedEntropy_tendsto_exactDimension {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] {β : ℝ}
    (hμ : IsCompact μ.support) (hdim : IsExactDimensional μ β) :
    Tendsto (fun lam : ℝ => floorQuantizedEntropy lam μ/Real.log lam) atTop (𝓝 β) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [exactDimension_zero_coordinates hdim]
    have hh (lam : ℝ) : floorQuantizedEntropy lam μ = 0 := by
      let s := (univ : Finset (Fin 0 → ℤ))
      rw [floorQuantizedEntropy_eq_finite_sum μ lam s (Eventually.of_forall (fun _ => mem_univ _))]
      apply sum_eq_zero
      intro z _
      have hpre : latticeFloor lam ⁻¹' ({z} : Set (Fin 0 → ℤ)) = Set.univ := by
        ext x
        exact iff_of_true (Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)) (mem_univ _)
      rw [meshMass_eq_cell,hpre,measure_univ,ENNReal.toReal_one,Real.negMulLog_one]
    simpa only [hh,zero_div] using (tendsto_const_nhds (x := (0 : ℝ)))
  have hn₀ : 0 < n := Nat.pos_of_ne_zero hn
  have hβ : 0 ≤ β := exactDimension_nonneg hdim
  obtain ⟨R₀,hR₀⟩ := isBounded_iff_forall_norm_le.mp hμ.isBounded
  let R := max 1 R₀
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  have hbox : ∀ᵐ x ∂μ, ∀ i, |x i| ≤ R := by
    filter_upwards [μ.support_mem_ae] with x hx i
    exact (norm_le_pi_norm x i).trans ((hR₀ x hx).trans (le_max_right _ _))
  let C := 2*R+5
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith
  have hL := Real.tendsto_log_atTop
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha₀ : a < 0
    · filter_upwards [hL.eventually_ge_atTop 1] with lam hlam
      exact ha₀.trans_le (div_nonneg (floorQuantizedEntropy_nonneg μ lam) (zero_le_one.trans hlam))
    have ha₀' := le_of_not_gt ha₀
    obtain ⟨q,haq,hq⟩ := exists_between ha
    have hq₀ : 0 < q := ha₀'.trans_lt haq
    let η := (q-a)/(2*q)
    have hη : 0 < η := div_pos (sub_pos.mpr haq) (mul_pos two_pos hq₀)
    obtain ⟨A,r₀,_,hr₀,hA,hlocal⟩ :=
      exactDimension_large_power_set hdim (show 0 < β+1 by positivity) hq (lt_add_one β) hη
    let m := (μ A).toReal
    have hm₀ : 0 ≤ m := ENNReal.toReal_nonneg
    have hmq : a < m*q := by
      have h := mul_lt_mul_of_pos_right hA hq₀
      have he : (1-η)*q = (q+a)/2 := by dsimp [η]; field_simp; ring
      rw [he] at h
      linarith only [h,haq]
    let L0 := Real.log (Real.sqrt n)
    have ht : Tendsto (fun lam : ℝ => m*q-(m*q*L0)/Real.log lam) atTop (𝓝 (m*q)) := by
      simpa using (tendsto_const_nhds (x := m*q)).sub
        (tendsto_const_nhds (x := m*q*L0) |>.div_atTop hL)
    filter_upwards [ht.eventually_const_lt hmq,hL.eventually_ge_atTop 1,
      eventually_ge_atTop (max (max 1 (Real.sqrt n)) ((Real.sqrt n+1)/r₀))] with lam ht hlam hbig
    have hscale : 1 ≤ lam := (le_max_left _ _).trans ((le_max_left _ _).trans hbig)
    have hlam₀ : 0 < lam := zero_lt_one.trans_le hscale
    have hrad : Real.sqrt n/lam < r₀ := by
      have ht := (div_le_iff₀ hr₀).mp ((le_max_right _ _).trans hbig)
      exact (div_lt_iff₀ hlam₀).mpr (by linarith only [ht])
    have hrad₀ : 0 < Real.sqrt n/lam := by positivity
    have hrb : Real.sqrt n/lam ≤ 1 :=
      (div_le_one hlam₀).mpr ((le_max_right _ _).trans ((le_max_left _ _).trans hbig))
    obtain ⟨s,_,hs,_⟩ := latticeEntropy_bounded_support_cells μ hR hscale hbox
    have hqmass : (Real.sqrt n/lam)^q ∈ Ioc (0 : ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos hrad₀ _,Real.rpow_le_one hrad₀.le hrb hq₀.le⟩
    have hlow := floorQuantizedEntropy_lower_of_ball_mass hn₀ μ hlam₀ hqmass A hs
      (fun x hx => (hlocal x hx _ ⟨hrad₀,hrad⟩).2)
    have hL₀ := zero_lt_one.trans_le hlam
    apply ht.trans_le
    apply (le_div_iff₀ hL₀).mpr
    rw [Real.log_rpow hrad₀,Real.log_div (by positivity) hlam₀.ne'] at hlow
    convert hlow using 1
    dsimp [L0,m]
    field_simp [hL₀.ne']
    <;> ring
  · intro b hb
    let q := (β+b)/2
    have hq : β < q := by dsimp [q]; linarith
    have hq₀ : 0 < q := hβ.trans_lt hq
    have hqb : q < b := by dsimp [q]; linarith
    let η := min (1/2) ((b-q)/(2*((n : ℝ)+1)))
    have hη : 0 < η := lt_min (by norm_num) (div_pos (sub_pos.mpr hqb) (by positivity))
    have hη₁ : η ≤ (1/2 : ℝ) := min_le_left _ _
    have hnb : q+η*n < b := by
      have h := (le_div_iff₀ (show (0 : ℝ) < 2*((n : ℝ)+1) by positivity)).mp
        (min_le_right (1/2 : ℝ) ((b-q)/(2*((n : ℝ)+1))))
      nlinarith only [h,hη,hqb]
    obtain ⟨A,r₀,_,hr₀,hA,hlocal⟩ :=
      exactDimension_large_power_set hdim hq₀ (sub_lt_self β one_pos) hq hη
    have hA₀ : 0 < (μ A).toReal := by linarith only [hA,hη₁]
    let D := Real.log 2+n*Real.log 3+q*Real.log 2+η*n*Real.log C
    have hT : Tendsto (fun lam : ℝ => q+η*n+D/Real.log lam) atTop (𝓝 (q+η*n)) := by
      simpa using (tendsto_const_nhds (x := q+η*n)).add
        (tendsto_const_nhds (x := D) |>.div_atTop hL)
    filter_upwards [hT.eventually_lt_const hnb,hL.eventually_ge_atTop 1,
      eventually_ge_atTop (max 1 (1/r₀))] with lam hT hLog hlam
    have hscale : 1 ≤ lam := (le_max_left _ _).trans hlam
    have hlam₀ : 0 < lam := zero_lt_one.trans_le hscale
    have hr : 1/(2*lam) ∈ Ioo (0 : ℝ) r₀ := by
      refine ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr ?_⟩
      have h := (div_le_iff₀ hr₀).mp ((le_max_right _ _).trans hlam)
      nlinarith only [h]
    obtain ⟨s,hs₀,hs,hcard⟩ := latticeEntropy_bounded_support_cells μ hR hscale hbox
    have hU := floorQuantizedEntropy_upper_of_ball_mass μ hlam₀ (Real.rpow_pos_of_pos hr.1 q)
      A hA₀ hs (fun x hx => (hlocal x hx _ hr).1)
    have hlogS := Real.log_le_log (show 0 < (s.card : ℝ) by exact_mod_cast hs₀.card_pos) hcard
    rw [Real.log_pow,Real.log_mul (by linarith only [hC₁]) hlam₀.ne'] at hlogS
    have hlogS₀ : 0 ≤ Real.log (s.card : ℝ) := Real.log_nonneg (by exact_mod_cast hs₀.card_pos)
    have hrest : (1-(μ A).toReal)*Real.log s.card ≤ η*(n*(Real.log C+Real.log lam)) :=
      (mul_le_mul_of_nonneg_right (by linarith only [hA]) hlogS₀).trans
        (mul_le_mul_of_nonneg_left hlogS hη.le)
    rw [Real.log_div (by positivity) (Real.rpow_pos_of_pos hr.1 _).ne',Real.log_pow,
      Real.log_rpow hr.1,Real.log_div (by norm_num) (by positivity),Real.log_one,
      Real.log_mul (by norm_num) hlam₀.ne'] at hU
    have hL₀ : 0 < Real.log lam := zero_lt_one.trans_le hLog
    apply lt_of_le_of_lt _ hT
    apply (div_le_iff₀ hL₀).mpr
    have hEq : (q+η*n+D/Real.log lam)*Real.log lam =
      (q+η*n)*Real.log lam+D := by rw [add_mul,div_mul_cancel₀ _ hL₀.ne']
    rw [hEq]
    dsimp [D]
    nlinarith only [hU,hrest]

/-- The lower and upper quantized information dimensions in Lemma 7
both equal the exact local dimension. -/
theorem floorQuantizedEntropy_informationDimensions_eq {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] {β : ℝ}
    (hμ : IsCompact μ.support) (hdim : IsExactDimensional μ β) :
    liminf (fun scale : ℝ => floorQuantizedEntropy scale μ/Real.log scale) atTop = β ∧
      limsup (fun scale : ℝ => floorQuantizedEntropy scale μ/Real.log scale) atTop = β := by
  have h := floorQuantizedEntropy_tendsto_exactDimension μ hμ hdim
  exact ⟨h.liminf_eq,h.limsup_eq⟩

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``floorQuantizedEntropy_informationDimensions_eq).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do
    throwError "floorQuantizedEntropy_informationDimensions_eq depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof

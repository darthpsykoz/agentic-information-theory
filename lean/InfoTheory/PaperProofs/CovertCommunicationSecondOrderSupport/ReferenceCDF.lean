import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceMoments
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceTesting

/-! The two sparse-product Gaussian CDFs, conditional on the classical quantitative CLT. -/

open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u

private abbrev normalCDF := InfoTheory.Problems.CovertCommunicationSecondOrder.stdNormalCDF

/-- The finite i.i.d. specialization of Petrov, *Sums of Independent Random
Variables* (Springer, 1975), Chapter V, Theorem 3, p. 111. The strict CDF and
uniform Lyapunov-fraction bound are also given explicitly in Ivanenko,
Knopova and Platonov (2025), Theorem B.1, equations (B.1)–(B.3),
doi:10.17713/ajs.v54i1.1991. The finite product law gives independence and
identical marginals and ensures that all third absolute moments are finite. -/
def PetrovBerryEsseenBound (C : ℝ) : Prop :=
  ∀ {Z : Type u} [Fintype Z] (P : ProbDist Z) (f : Z → ℝ), finiteMean P f = 0 →
    ∀ (n : ℕ), 0 < n → 0 < finiteMean P (fun z => f z ^ 2) →
      ∀ x : ℝ,
        let σ := Real.sqrt ((n : ℝ) * finiteMean P (fun z => f z ^ 2))
        |scoreCDFLeft (iidDist P n) (fun w => (∑ j, f (w j)) / σ) x - normalCDF x| ≤
          C * ((n : ℝ) * finiteMean P (fun z => |f z| ^ 3)) / σ ^ 3

/-- The Berry–Esseen constant is universal across the finite rows and
blocklengths used in the sparse product argument. -/
def PetrovBerryEsseenFiniteIID : Prop := ∃ C > 0, PetrovBerryEsseenBound.{u} C

private theorem normalCDF_error_le_abs {x y : ℝ} : |normalCDF x - normalCDF y| ≤ |x-y| := by
  rcases le_total x y with hxy | hyx
  · have h := normalCDF_increment_bounds hxy (K := |x|+|y|)
      (by linarith [neg_abs_le x, abs_nonneg y]) (by linarith [le_abs_self y, abs_nonneg x])
    have hn := (mul_nonneg (gaussianPdf1D_nonneg (by norm_num) (|x|+|y|)) (sub_nonneg.mpr hxy)).trans h.1
    rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hn)), abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub]
    exact h.2
  · have h := normalCDF_increment_bounds hyx (K := |x|+|y|)
      (by linarith [neg_abs_le y, abs_nonneg x]) (by linarith [le_abs_self x, abs_nonneg y])
    have hn := (mul_nonneg (gaussianPdf1D_nonneg (by norm_num) (|x|+|y|)) (sub_nonneg.mpr hyx)).trans h.1
    rw [abs_of_nonneg hn, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h.2

private theorem scoreCDFLeft_le_closed {Z : Type*} [Fintype Z] (P : ProbDist Z) (f : Z → ℝ) (b : ℝ) :
    scoreCDFLeft P f b ≤ scoreCDF P f b := by
  apply Finset.sum_le_sum
  intro z _
  by_cases h : f z < b
  · simp [h, h.le]
  · simp [h]
    split_ifs <;> simp [P.nonneg z]

private theorem scoreCDF_le_left {Z : Type*} [Fintype Z] (P : ProbDist Z) (f : Z → ℝ)
    {a b : ℝ} (hab : a < b) : scoreCDF P f a ≤ scoreCDFLeft P f b := by
  apply Finset.sum_le_sum
  intro z _
  by_cases h : f z ≤ a
  · simp [h, h.trans_lt hab]
  · simp [h]
    split_ifs <;> simp [P.nonneg z]

private theorem abs_cdf_closed_of_left {Z : Type*} [Fintype Z] (P : ProbDist Z) (f : Z → ℝ)
    {M s B : ℝ} (hs : 0 < s)
    (h : ∀ b, |scoreCDFLeft P f b - normalCDF ((b-M)/s)| ≤ B) (b : ℝ) :
    |scoreCDF P f b - normalCDF ((b-M)/s)| ≤ B := by
  rw [abs_le]
  constructor
  · have h₁ := (abs_le.mp (h b)).1
    have h₂ := scoreCDFLeft_le_closed P f b
    linarith
  · apply le_of_forall_pos_le_add
    intro δ hδ
    have hc : b < b + δ*s := by linarith [mul_pos hδ hs]
    have h₁ := scoreCDF_le_left P f hc
    have h₂ := (abs_le.mp (h (b+δ*s))).2
    have he : ((b+δ*s-M)/s) - ((b-M)/s) = δ := by field_simp [hs.ne']; ring
    have h₃ := (abs_le.mp (normalCDF_error_le_abs (x := (b+δ*s-M)/s) (y := (b-M)/s))).2
    rw [he, abs_of_pos hδ] at h₃
    linarith

private theorem centeredMean_eq_zero {Z : Type*} [Fintype Z] (P : ProbDist Z) (f : Z → ℝ) :
    finiteMean P (fun z => f z - finiteMean P f) = 0 := by
  simp only [finiteMean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul, sub_self]

private theorem iidCDF_berryEsseen {Z : Type u} [Fintype Z]
    {C : ℝ} (hBE : PetrovBerryEsseenBound.{u} C)
    (P : ProbDist Z) (f : Z → ℝ) (n : ℕ) (hn : 0 < n)
    (hvar : 0 < finiteVariance P f) :
    let M := (n : ℝ) * finiteMean P f
    let s := Real.sqrt ((n : ℝ) * finiteVariance P f)
    let B := C * ((n : ℝ) * finiteThirdCentered P f) / s^3
    let score (w : Fin n → Z) := ∑ j, f (w j)
    ∀ b, |scoreCDFLeft (iidDist P n) score b - normalCDF ((b-M)/s)| ≤ B ∧
      |scoreCDF (iidDist P n) score b - normalCDF ((b-M)/s)| ≤ B := by
  intro M s B score
  let g (z : Z) := f z - finiteMean P f
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hvar)
  have hcenter : finiteMean P g = 0 := centeredMean_eq_zero P f
  have hvar' : 0 < finiteMean P (fun z => (g z)^2) := hvar
  have he (w : Fin n → Z) : (∑ j, g (w j)) = score w - M := by
    simp [g, score, M, Finset.sum_sub_distrib, nsmul_eq_mul]
  have hleft (b : ℝ) : |scoreCDFLeft (iidDist P n) score b - normalCDF ((b-M)/s)| ≤ B := by
    have h := hBE P g hcenter n hn hvar' ((b-M)/s)
    change |scoreCDFLeft (iidDist P n) (fun w => (∑ j, g (w j))/s) ((b-M)/s) -
      normalCDF ((b-M)/s)| ≤ B at h
    have hcdf : scoreCDFLeft (iidDist P n) (fun w => (∑ j, g (w j))/s) ((b-M)/s) =
        scoreCDFLeft (iidDist P n) score b := by
      unfold scoreCDFLeft
      apply Finset.sum_congr rfl
      intro w _
      have hh : (∑ j, g (w j))/s < (b-M)/s ↔ score w < b := by rw [he, div_lt_div_iff_of_pos_right hs, sub_lt_sub_iff_right]
      simp only [hh]
    rwa [hcdf] at h
  exact fun b => ⟨hleft b, abs_cdf_closed_of_left _ _ hs hleft b⟩

private theorem reference_stddev_bounds {r s e : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (he : e ≤ 1 / 32) (hv : |s^2-r^2| ≤ 16*e*r^2) : r/2 ≤ s ∧ |s-r| ≤ 16*e*r := by
  have hb := abs_le.mp hv
  have hL : r^2/2 ≤ s^2 := by
    have hh := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr he)
    nlinarith only [hb.1, hh]
  have hS : r/2 ≤ s := by
    apply (sq_le_sq₀ (by positivity) hs).mp
    nlinarith only [hL, sq_nonneg r]
  have hfac : |s-r| * (s+r) ≤ 16*e*r^2 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ s+r), ← abs_mul,
      show (s-r)*(s+r) = s^2-r^2 by ring]
    exact hv
  have hm := mul_nonneg (abs_nonneg (s-r)) hs
  have h : |s-r| * r ≤ (16*e*r) * r := by nlinarith only [hfac, hm]
  exact ⟨hS, le_of_mul_le_mul_right h hr⟩

private theorem standardized_reference_argument {r s e c M u : ℝ} (hr : 0 < r) (hs : 0 < s) (he₀ : 0 ≤ e)
    (hS : r/2 ≤ s) (hD : |s-r| ≤ 16*e*r) (hm : |M - c| ≤ 4*e*r^2) :
    |(r*u+c-M)/s - u| ≤ 32*e * |u| + 8*e*r := by
  have heq : (r*u+c-M)/s - u = ((r-s)*u + (c-M))/s := by field_simp [hs.ne']; ring
  rw [heq, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  calc
    _ ≤ |r-s| * |u| + |c-M| := by simpa only [abs_mul] using abs_add_le ((r-s)*u) (c-M)
    _ ≤ (16*e*r) * |u| + 4*e*r^2 := by
      rw [abs_sub_comm r s, abs_sub_comm c M]
      exact add_le_add (mul_le_mul_of_nonneg_right hD (abs_nonneg u)) hm
    _ = (32*e * |u|+8*e*r)*(r/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)

private theorem normalized_third_error {C r s e ρ : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hs : 0 < s)
    (he₀ : 0 ≤ e) (hS : r/2 ≤ s) (hρ : ρ ≤ 24*e*r^2) :
    C*ρ/s^3 ≤ 192*C*e/r := by
  have hsp : 0 < s^3 := by positivity
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ r/2) hS 3
  rw [div_le_iff₀ hsp]
  calc
    _ ≤ C*(24*e*r^2) := mul_le_mul_of_nonneg_left hρ hC
    _ = (192*C*e/r)*(r/2)^3 := by field_simp [hr.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

private theorem referenceCDF_errors_of_moments {Z : Type u} [Fintype Z]
    {C : ℝ} (hC : 0 ≤ C) (hBE : PetrovBerryEsseenBound.{u} C)
    (P : ProbDist Z) (f : Z → ℝ) {n : ℕ} (hn : 0 < n) {r e c : ℝ} (hr : 0 < r)
    (he₀ : 0 ≤ e) (he : e ≤ 1/32)
    (hm : |(n : ℝ)*finiteMean P f - c| ≤ 4*e*r^2)
    (hv : |(n : ℝ)*finiteVariance P f-r^2| ≤ 16*e*r^2)
    (hρ : (n : ℝ)*finiteThirdCentered P f ≤ 24*e*r^2) (u : ℝ) :
    let S (x : Fin n → Z) := ∑ i, f (x i)
    let B := 192*C*e/r + 32*e * |u| + 8*e*r
    |scoreCDFLeft (iidDist P n) S (r*u+c) - normalCDF u| ≤ B ∧
      |scoreCDF (iidDist P n) S (r*u+c) - normalCDF u| ≤ B := by
  intro S B
  let s := Real.sqrt ((n : ℝ) * finiteVariance P f)
  let M := (n : ℝ)*finiteMean P f
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvar₀ := mul_nonneg hn'.le (finiteVariance_nonneg P f)
  have hs2 : s^2 = (n : ℝ)*finiteVariance P f := Real.sq_sqrt hvar₀
  have hv' : |s^2-r^2| ≤ 16*e*r^2 := by rwa [hs2]
  obtain ⟨hS, hD⟩ := reference_stddev_bounds hr (Real.sqrt_nonneg _) he hv'
  have hs : 0 < s := (by positivity : 0 < r/2).trans_le hS
  have hvar : 0 < finiteVariance P f := by
    have h := sq_pos_of_pos hs
    rw [hs2] at h
    exact pos_of_mul_pos_right h hn'.le
  obtain ⟨hL, hR⟩ := iidCDF_berryEsseen hBE P f n hn hvar (r*u+c)
  have hStd := standardized_reference_argument hr hs he₀ hS hD hm (u := u)
  have hNorm := (normalCDF_error_le_abs (x := (r*u+c-M)/s) (y := u)).trans hStd
  have hThird := normalized_third_error hC hr hs he₀ hS hρ
  have hB : C*((n : ℝ)*finiteThirdCentered P f)/s^3 + (32*e * |u| + 8*e*r) ≤ B := by
    dsimp only [B]
    linarith only [hThird]
  refine ⟨?_, ?_⟩
  · change |scoreCDFLeft (iidDist P n) S (r*u+c) - normalCDF ((r*u+c-M)/s)| ≤ _ at hL
    exact (abs_sub_le _ _ _).trans ((add_le_add hL hNorm).trans hB)
  · change |scoreCDF (iidDist P n) S (r*u+c) - normalCDF ((r*u+c-M)/s)| ≤ _ at hR
    exact (abs_sub_le _ _ _).trans ((add_le_add hR hNorm).trans hB)

set_option maxHeartbeats 800000 in
/-- The two product-reference likelihood CDF estimates, with both endpoint
conventions. The constant is uniform up to a fixed upper bound on the radius,
with no lower bound away from zero. The hypothesis on `u` is the product bound
`|u| r = O(1)` in Appendix A(3), which is enough for the manuscript's inversion. -/
theorem referenceCDF_uniform {Z : Type u} {I : Type*} [Fintype Z] [Fintype I]
    (hBE : PetrovBerryEsseenFiniteIID.{u}) (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (hQ₀ : ∀ z, 0 < Q₀.pmf z) {R U : ℝ} (hR : 0 < R) (hU : 0 ≤ U) :
    ∃ C > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ n ≥ N₀, ∀ m : I → ℕ,
      let r := referenceRadius Q₀ Q n m
      0 < r → r ≤ R →
      ∃ hs : ∀ z, |referenceScore Q₀ Q n m z| ≤ 1 / 2,
        let N := iidDist Q₀ n
        let G := iidDist (referenceMarginal Q₀ Q hQ₀ n m hs) n
        let L (x : Fin n → Z) := ∑ i, Real.log (1 + referenceScore Q₀ Q n m (x i))
        ∀ u, |u| * r ≤ U →
          |scoreCDF N L (r*u-r^2/2) - normalCDF u| ≤ C/Real.sqrt n ∧
          |scoreCDFLeft N L (r*u-r^2/2) - normalCDF u| ≤ C/Real.sqrt n ∧
          |scoreCDF G L (r*u-r^2/2) - normalCDF (u-r)| ≤ C/Real.sqrt n ∧
          |scoreCDFLeft G L (r*u-r^2/2) - normalCDF (u-r)| ≤ C/Real.sqrt n := by
  obtain ⟨B, hB, hBEs⟩ := hBE
  obtain ⟨K, hK, hTilt⟩ := referenceTilt_bound_by_radius (I := I) Q₀ hQ₀
  let C := 192*B*K + 32*K*(U+R^2) + 8*K*R^2
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 ((32*K*R)^2))
  have hNpos : 0 < N₀ := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ((le_max_left _ _).trans hN₀))
  refine ⟨C, hC, N₀, hNpos, fun n hn m => ?_⟩
  intro r hr hrR
  have hn' : 0 < n := hNpos.trans_le hn
  have hnr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn')
  have hroot : 32*K*R ≤ Real.sqrt (n : ℝ) := by
    have hN : (32*K*R)^2 ≤ (n : ℝ) := ((le_max_right _ _).trans hN₀).trans (by exact_mod_cast hn)
    have hh := Real.sqrt_le_sqrt hN
    rwa [Real.sqrt_sq (by positivity)] at hh
  let e := K*r/Real.sqrt n
  have he₀ : 0 ≤ e := by dsimp [e]; positivity
  have he : e ≤ 1/32 := by
    apply (div_le_iff₀ hnr).mpr
    have hh := mul_le_mul_of_nonneg_left hrR hK.le
    linarith only [hroot, hh]
  have ht (z : Z) : |referenceScore Q₀ Q n m z| ≤ e := hTilt Q n hn' m z
  have hsmall : ∀ z, |referenceScore Q₀ Q n m z| ≤ 1/2 := fun z => (ht z).trans (he.trans (by norm_num))
  refine ⟨hsmall, ?_⟩
  intro N G L u hUu
  let P := referenceMarginal Q₀ Q hQ₀ n m hsmall
  let f (z : Z) := Real.log (1 + referenceScore Q₀ Q n m z)
  obtain ⟨hm₀, hm₁, hv₀, hv₁, hρ₀, hρ₁⟩ := referenceLogLikelihood_moments Q₀ Q hQ₀ hn' m he₀
    (he.trans (by norm_num)) ht
  change |finiteMean (iidDist Q₀ n) (fun x => ∑ i, f (x i)) + r^2/2| ≤ 2*e*r^2 at hm₀
  change |finiteMean (iidDist P n) (fun x => ∑ i, f (x i)) - r^2/2| ≤ 4*e*r^2 at hm₁
  change |finiteVariance (iidDist Q₀ n) (fun x => ∑ i, f (x i)) - r^2| ≤ 16*e*r^2 at hv₀
  change |finiteVariance (iidDist P n) (fun x => ∑ i, f (x i)) - r^2| ≤ 16*e*r^2 at hv₁
  rw [finiteMean_iid_sum] at hm₀ hm₁
  rw [finiteVariance_iid_sum] at hv₀ hv₁
  have hm₀' : |(n : ℝ)*finiteMean Q₀ f - (-(r^2/2))| ≤ 4*e*r^2 := by
    rw [sub_neg_eq_add]
    exact hm₀.trans (by nlinarith only [mul_nonneg he₀ (sq_nonneg r)])
  have h₀ := referenceCDF_errors_of_moments hB.le hBEs Q₀ f hn' hr he₀ he hm₀' hv₀ hρ₀ u
  have h₁ := referenceCDF_errors_of_moments hB.le hBEs P f hn' hr he₀ he hm₁ hv₁ hρ₁ (u-r)
  have hEq0 : r*u + (-(r^2/2)) = r*u-r^2/2 := by ring
  have hEq1 : r*(u-r) + r^2/2 = r*u-r^2/2 := by ring
  rw [hEq0] at h₀
  rw [hEq1] at h₁
  have hr₂ : r^2 ≤ R^2 := pow_le_pow_left₀ hr.le hrR 2
  have hAlt : |u-r| * r ≤ U+R^2 := by
    have ha : |u-r| ≤ |u| + r := by simpa only [abs_of_pos hr] using abs_sub u r
    have h := mul_le_mul_of_nonneg_right ha hr.le
    linarith only [h, hUu, hr₂]
  have hbound (x : ℝ) (hx : |x| * r ≤ U+R^2) : 192*B*e/r + 32*e*|x| + 8*e*r ≤ C/Real.sqrt n := by
    have hterm : 192*B*e/r + 32*e*|x| + 8*e*r =
        (192*B*K+32*K*(|x| * r)+8*K*r^2)/Real.sqrt n := by
      dsimp only [e]
      field_simp [hnr.ne', hr.ne']
    rw [hterm]
    refine div_le_div_of_nonneg_right ?_ hnr.le
    dsimp only [C]
    have hX := mul_le_mul_of_nonneg_left hx (show 0 ≤ 32*K by positivity)
    have hR2 := mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ 8*K by positivity)
    exact add_le_add (add_le_add (le_refl _) hX) hR2
  have hNullBound := hbound u (hUu.trans (by nlinarith only [sq_nonneg R]))
  have hAltBound := hbound (u-r) hAlt
  exact ⟨h₀.2.trans hNullBound, h₀.1.trans hNullBound, h₁.2.trans hAltBound, h₁.1.trans hAltBound⟩

/-- The Gaussian TV and missed-detection reference estimates in Appendix A(2),
conditional only on the stated Berry–Esseen theorem. The radius may approach
zero through positive values. The same uniform error works for deterministic
and randomized missed detection. -/
theorem referenceTesting_uniform {Z : Type u} {I : Type*} [Fintype Z] [Fintype I]
    (hBE : PetrovBerryEsseenFiniteIID.{u}) (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (hQ₀ : ∀ z, 0 < Q₀.pmf z) {R α : ℝ} (hR : 0 < R) (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ n ≥ N₀, ∀ m : I → ℕ,
      let r := referenceRadius Q₀ Q n m
      let t := InfoTheory.Problems.CovertCommunicationSecondOrder.gaussQinv α
      0 < r → r ≤ R →
      ∃ hs : ∀ z, |referenceScore Q₀ Q n m z| ≤ 1 / 2,
        let N := iidDist Q₀ n
        let G := iidDist (referenceMarginal Q₀ Q hQ₀ n m hs) n
        |finiteTV G.pmf N.pmf - (2*normalCDF (r/2)-1)| ≤ C/Real.sqrt n ∧
        |randomizedBeta α N G - normalCDF (t-r)| ≤ C/Real.sqrt n ∧
        |InfoTheory.Problems.CovertCommunicationSecondOrder.betaAlpha α N.pmf G.pmf - normalCDF (t-r)| ≤
          C/Real.sqrt n := by
  let t := InfoTheory.Problems.CovertCommunicationSecondOrder.gaussQinv α
  let p := gaussianPdf1D 1 (|t|+1)
  let U := (|t|+1)*R + R^2
  have hp : 0 < p := gaussianPdf1D_pos (by norm_num) _
  have hU : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨K, hK, N₁, hN₁pos, hCDF⟩ := referenceCDF_uniform hBE Q₀ Q hQ₀ hR hU
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((2*K/p)^2)
  refine ⟨(3+2/p)*K, by positivity, max N₁ N₂, hN₁pos.trans_le (le_max_left _ _), fun n hn m => ?_⟩
  intro r t' hr hrR
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hnpos := hN₁pos.trans_le hn₁
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnpos)
  have hNbound : 2*K/p ≤ Real.sqrt (n : ℝ) := by
    have he : (2*K/p)^2 ≤ (n : ℝ) := hN₂.trans (by exact_mod_cast hn₂)
    have hh := Real.sqrt_le_sqrt he
    rwa [Real.sqrt_sq (by positivity)] at hh
  let η := K/Real.sqrt n
  have hη : 0 < η := div_pos hK hsqrt
  let d := 2*η/p
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have hsmall : 2*η ≤ p := by
    have hh := (div_le_iff₀ hp).mp hNbound
    dsimp only [η]
    rw [← mul_div_assoc, div_le_iff₀ hsqrt]
    simpa only [mul_comm] using hh
  have hd : d ≤ 1 := (div_le_iff₀ hp).2 (by simpa using hsmall)
  obtain ⟨hs, h⟩ := hCDF n hn₁ m hr hrR
  refine ⟨hs, ?_⟩
  intro N G
  let score (x : Fin n → Z) := ∑ j, Real.log (1 + referenceScore Q₀ Q n m (x j))
  have hr₂ : r^2 ≤ R^2 := pow_le_pow_left₀ hr.le hrR 2
  have hTVu : |r/2| * r ≤ U := by
    rw [abs_of_nonneg (by positivity : 0 ≤ r/2)]
    have hh : 0 ≤ (|t|+1)*R := by positivity
    dsimp [U]
    nlinarith only [hr₂, hh, sq_nonneg r]
  have hT := h (r/2) hTVu
  have hnT : |scoreCDF N score 0 - normalCDF (r/2)| ≤ η := by
    have hh := hT.1
    change |scoreCDF N score (r*(r/2)-r^2/2) - normalCDF (r/2)| ≤ η at hh
    rwa [show r*(r/2)-r^2/2 = 0 by ring] at hh
  have hgT : |scoreCDF G score 0 - normalCDF (-(r/2))| ≤ η := by
    have hh := hT.2.2.1
    change |scoreCDF G score (r*(r/2)-r^2/2) - normalCDF (r/2-r)| ≤ η at hh
    rwa [show r*(r/2)-r^2/2 = 0 by ring, show r/2-r = -(r/2) by ring] at hh
  have hTV := referenceTV_gaussian_error Q₀ Q hQ₀ n m hs r η hnT hgT
  have hLt : |t-d| * r ≤ U := by
    have hAbs : |t-d| ≤ |t|+1 := (abs_sub _ _).trans (by rw [abs_of_nonneg hd₀]; linarith)
    have hb := mul_le_mul hAbs hrR hr.le (by positivity : 0 ≤ |t|+1)
    dsimp [U]
    linarith only [hb, sq_nonneg R]
  have hRt : |t+d| * r ≤ U := by
    have hAbs : |t+d| ≤ |t|+1 := (abs_add_le _ _).trans (by rw [abs_of_nonneg hd₀]; linarith)
    have hb := mul_le_mul hAbs hrR hr.le (by positivity : 0 ≤ |t|+1)
    dsimp [U]
    linarith only [hb, sq_nonneg R]
  have hl := h (t-d) hLt
  have hu := h (t+d) hRt
  have hsmall' : 2*η ≤ gaussianPdf1D 1 (|t|+1) := hsmall
  have hMD := referenceBeta_gaussian_error Q₀ Q hQ₀ n m hs hα₀.le hα₁.le t
    (gaussQinv_cdf hα₀ hα₁) hr hη hsmall' hl.1 hu.2.1 hl.2.2.1 hu.2.2.2
  have hE : η+d ≤ (3+2/p)*K/Real.sqrt n := by
    have h1 : η+d = (1+2/p)*K/Real.sqrt n := by dsimp [d, η]; field_simp [hp.ne', hsqrt.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hK.le) hsqrt.le
  have hET : 2*η ≤ (3+2/p)*K/Real.sqrt n := by
    dsimp [η]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp.le] : 2 ≤ 3+2/p) hK.le) hsqrt.le
  exact ⟨hTV.trans hET, hMD.1.trans hE, hMD.2.trans hE⟩

end
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

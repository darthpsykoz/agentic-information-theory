import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-value simplex lemma for the entropy–collision objective. -/

open scoped BigOperators Topology
open Filter Set

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

private noncomputable def coordScore (a x : ℝ) : ℝ := Real.negMulLog x + a * x ^ 2

/-- The natural-log entropy plus `a` times the squared Euclidean norm. -/
noncomputable def simplexScore {k : ℕ} (a : ℝ) (u : Fin k → ℝ) : ℝ :=
  ∑ i, coordScore a (u i)

theorem simplexScore_eq {k : ℕ} (a : ℝ) (u : Fin k → ℝ) :
    simplexScore a u = (∑ i, -(u i) * Real.log (u i)) + a * (∑ i, u i ^ 2) := by
  simp only [simplexScore, coordScore, Real.negMulLog_def, Finset.sum_add_distrib, Finset.mul_sum]

private theorem coordScore_continuous (a : ℝ) : Continuous (coordScore a) :=
  Real.continuous_negMulLog.add (continuous_const.mul (continuous_id.pow 2))

private theorem coordScore_hasDerivAt (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (coordScore a) (-Real.log x - 1 + 2 * a * x) x := by
  have h := (Real.hasDerivAt_negMulLog hx).add (((hasDerivAt_id x).pow 2).const_mul a)
  convert h using 1
  · rfl
  · norm_num [id]
    ring

private theorem coordScore_deriv2 (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (deriv^[2] (coordScore a)) x = -x⁻¹ + 2 * a := by
  have hfun : ∀ᶠ y in 𝓝 x, deriv (coordScore a) y = -Real.log y - 1 + 2 * a * y := by
    have hne : ∀ᶠ y in 𝓝 x, y ≠ 0 :=
      isOpen_ne.mem_nhds hx
    exact hne.mono fun y hy => (coordScore_hasDerivAt a hy).deriv
  have h := (((Real.hasDerivAt_log hx).neg).sub_const 1).add
    ((hasDerivAt_id x).const_mul (2 * a))
  have h' : HasDerivAt (fun y : ℝ => -Real.log y - 1 + 2 * a * y) (-x⁻¹ + 2 * a) x := by
    convert h using 1
    · rfl
    · simp
  change deriv (deriv (coordScore a)) x = _
  exact (h'.congr_of_eventuallyEq hfun).deriv

private theorem coordScore_strictConcave {a : ℝ} (ha : 0 < a) :
    StrictConcaveOn ℝ (Ioc 0 (1 / (2 * a))) (coordScore a) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioc _ _) (coordScore_continuous a).continuousOn ?_
  intro x hx
  rw [interior_Ioc] at hx
  have h := (lt_div_iff₀ (show 0 < 2 * a by positivity)).mp hx.2
  have h' : 2 * a < 1 / x := (lt_div_iff₀ hx.1).mpr (by simpa [mul_comm] using h)
  rw [coordScore_deriv2 a hx.1.ne', ← one_div]
  linarith

private theorem coordScore_strictConvex {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Ioi (1 / (2 * a))) (coordScore a) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi _) (coordScore_continuous a).continuousOn ?_
  intro x hx
  rw [interior_Ioi] at hx
  have hx₀ := (show 0 < 1 / (2 * a) by positivity).trans hx
  have h : (1 : ℝ) < x * (2 * a) := (div_lt_iff₀ (show 0 < 2 * a by positivity)).mp hx
  have h' : 1 / x < 2 * a := (div_lt_iff₀ hx₀).mpr (h.trans_eq (mul_comm _ _))
  rw [coordScore_deriv2 a hx₀.ne', ← one_div]
  linarith

private theorem coordScore_moveFromZero {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ∃ ε, 0 < ε ∧ ε < x ∧ coordScore a 0 + coordScore a x <
      coordScore a ε + coordScore a (x - ε) := by
  let ε := x * Real.exp (-(2 * a * x + 1))
  have hε : 0 < ε := mul_pos hx (Real.exp_pos _)
  have hεx : ε < x := by
    apply mul_lt_of_lt_one_right hx
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hlogε : Real.log ε = Real.log x - (2 * a * x + 1) := by
    dsimp [ε]
    rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hdiff : 0 < x - ε := sub_pos.mpr hεx
  have hlog := Real.log_le_log hdiff (sub_le_self x hε.le)
  have hprod := mul_le_mul_of_nonneg_left hlog hdiff.le
  refine ⟨ε, hε, hεx, ?_⟩
  simp only [coordScore, Real.negMulLog_def, hlogε, neg_zero, zero_mul,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  nlinarith only [hprod, hε, mul_nonneg ha.le (sq_nonneg ε)]

private theorem sum_erase_pair_add {k : ℕ} (i j : Fin k) (hij : i ≠ j) (g : Fin k → ℝ) :
    (∑ l ∈ (Finset.univ.erase i).erase j, g l) + g j + g i = ∑ l, g l := by
  rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.sum_erase_add _ _ (Finset.mem_univ i)]

private theorem maximizing_pair {k : ℕ} (a : ℝ) {u : Fin k → ℝ}
    (hu : u ∈ stdSimplex ℝ (Fin k)) (hmax : IsMaxOn (simplexScore a) (stdSimplex ℝ (Fin k)) u)
    {i j : Fin k} (hij : i ≠ j) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y = u i + u j) :
    coordScore a x + coordScore a y ≤ coordScore a (u i) + coordScore a (u j) := by
  classical
  let v := Function.update (Function.update u i x) j y
  have hvi : v i = x := by simp [v, Function.update_of_ne hij]
  have hvj : v j = y := by simp [v]
  have hv_other (l : Fin k) (hli : l ≠ i) (hlj : l ≠ j) : v l = u l := by
    simp [v, Function.update_of_ne hli, Function.update_of_ne hlj]
  have hrest (f : ℝ → ℝ) :
      (∑ l ∈ (Finset.univ.erase i).erase j, f (v l)) =
        ∑ l ∈ (Finset.univ.erase i).erase j, f (u l) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [hv_other l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1]
  have hv : v ∈ stdSimplex ℝ (Fin k) := by
    constructor
    · intro l
      by_cases hli : l = i
      · simpa [hli, hvi] using hx
      by_cases hlj : l = j
      · simpa [hlj, hvj] using hy
      · exact (hv_other l hli hlj).symm ▸ hu.1 l
    · rw [← sum_erase_pair_add i j hij v, hrest (fun z => z), hvi, hvj]
      have hsum := (sum_erase_pair_add i j hij u).trans hu.2
      linarith
  have h : simplexScore a v ≤ simplexScore a u := hmax hv
  unfold simplexScore at h
  rw [← sum_erase_pair_add i j hij (fun l => coordScore a (v l)),
    ← sum_erase_pair_add i j hij (fun l => coordScore a (u l)),
    hrest (coordScore a), hvi, hvj] at h
  linarith

private theorem maximizer_fullSupport {k : ℕ} {a : ℝ} (ha : 0 < a) {u : Fin k → ℝ}
    (hu : u ∈ stdSimplex ℝ (Fin k)) (hmax : IsMaxOn (simplexScore a) (stdSimplex ℝ (Fin k)) u)
    (i : Fin k) : 0 < u i := by
  by_contra! hn
  have hzero : u i = 0 := le_antisymm hn (hu.1 i)
  have hj : ∃ j, 0 < u j := by
    by_contra! h
    have hz (j : Fin k) : u j = 0 := le_antisymm (h j) (hu.1 j)
    have hsum := hu.2
    simp [hz] at hsum
  obtain ⟨j, hj⟩ := hj
  have hij : i ≠ j := by
    rintro rfl
    linarith
  obtain ⟨ε, hε, hεj, himprove⟩ := coordScore_moveFromZero ha hj
  have hpair := maximizing_pair a hu hmax hij hε.le (sub_nonneg.mpr hεj.le)
    (by linarith : ε + (u j - ε) = u i + u j)
  rw [hzero] at hpair
  exact (not_le_of_gt himprove) hpair

private theorem maximizer_small_equal {k : ℕ} {a : ℝ} (ha : 0 < a) {u : Fin k → ℝ}
    (hu : u ∈ stdSimplex ℝ (Fin k)) (hmax : IsMaxOn (simplexScore a) (stdSimplex ℝ (Fin k)) u)
    (i j : Fin k) (hi : u i ≤ 1 / (2 * a)) (hj : u j ≤ 1 / (2 * a)) :
    u i = u j := by
  by_contra hne
  have hij : i ≠ j := fun h => hne (congrArg u h)
  have hmi := maximizer_fullSupport ha hu hmax i
  have hmj := maximizer_fullSupport ha hu hmax j
  have hstrict := (coordScore_strictConcave ha).2
    (show u i ∈ Ioc 0 (1 / (2 * a)) from ⟨hmi, hi⟩)
    (show u j ∈ Ioc 0 (1 / (2 * a)) from ⟨hmj, hj⟩)
    hne (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  let m := (1/2 : ℝ) * u i + (1/2 : ℝ) * u j
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hpair := maximizing_pair a hu hmax hij hm hm (by dsimp [m]; ring)
  change _ < coordScore a m at hstrict
  linarith

private theorem maximizer_large_unique {k : ℕ} {a : ℝ} (ha : 0 < a) {u : Fin k → ℝ}
    (hu : u ∈ stdSimplex ℝ (Fin k)) (hmax : IsMaxOn (simplexScore a) (stdSimplex ℝ (Fin k)) u)
    (i j : Fin k) (hi : 1 / (2 * a) < u i) (hj : 1 / (2 * a) < u j) : i = j := by
  by_contra hij
  let c : ℝ := 1 / (2 * a)
  let ε : ℝ := min (u i - c) (u j - c) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr hi) (sub_pos.mpr hj))
  have hεi : ε < u i - c := (half_lt_self (lt_min (sub_pos.mpr hi)
    (sub_pos.mpr hj))).trans_le (min_le_left ..)
  have hεj : ε < u j - c := (half_lt_self (lt_min (sub_pos.mpr hi)
    (sub_pos.mpr hj))).trans_le (min_le_right ..)
  have hmid (x : ℝ) (hx : ε < x - c) :
      2 * coordScore a x < coordScore a (x - ε) + coordScore a (x + ε) := by
    have h := (coordScore_strictConvex ha).2
      (show x - ε ∈ Ioi c from by change c < x - ε; linarith)
      (show x + ε ∈ Ioi c from by change c < x + ε; linarith)
      (show x - ε ≠ x + ε by intro he; linarith)
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show 1/2 * (x - ε) + 1/2 * (x + ε) = x by ring] at h
    linarith
  have hp₁ := maximizing_pair a hu hmax hij (by linarith : 0 ≤ u i - ε)
    (by linarith : 0 ≤ u j + ε) (by ring : (u i - ε) + (u j + ε) = u i + u j)
  have hp₂ := maximizing_pair a hu hmax hij (by linarith : 0 ≤ u i + ε)
    (by linarith : 0 ≤ u j - ε) (by ring : (u i + ε) + (u j - ε) = u i + u j)
  linarith [hmid (u i) hεi, hmid (u j) hεj]

private theorem maximizer_twoValueForm {k : ℕ} {a : ℝ} (ha : 0 < a) {u : Fin k → ℝ}
    (hu : u ∈ stdSimplex ℝ (Fin k)) (hmax : IsMaxOn (simplexScore a) (stdSimplex ℝ (Fin k)) u)
    (hk : 2 ≤ k) :
    ∃ i : Fin k, (1 / (k : ℝ) ≤ u i ∧ u i < 1) ∧
      ∀ j, j ≠ i → u j = (1 - u i) / ((k : ℝ) - 1) := by
  classical
  let i₀ : Fin k := ⟨0, by omega⟩
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (H := hne) u
  have himax (l : Fin k) : u l ≤ u i := hi ▸ Finset.le_sup' u (Finset.mem_univ l)
  have hsmall (l : Fin k) (hl : l ≠ i) : u l ≤ 1 / (2 * a) := by
    by_contra! hh
    exact hl (maximizer_large_unique ha hu hmax l i hh (hh.trans_le (himax l)))
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card
    (by simpa [Fintype.card_fin] using (show 1 < k by omega)) i
  have hall (l : Fin k) (hl : l ≠ i) : u l = u j :=
    maximizer_small_equal ha hu hmax l j (hsmall l hl) (hsmall j hj)
  have htailCard : ((Finset.univ : Finset (Fin k)).erase i).card = k - 1 := by
    simp
  have hkreal : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have htailSum : ((k : ℝ) - 1) * u j + u i = 1 := by
    have hh := (Finset.sum_erase_add (Finset.univ : Finset (Fin k)) u (Finset.mem_univ i)).trans hu.2
    simp_rw [Finset.sum_congr rfl (fun l hl => hall l (Finset.mem_erase.mp hl).1),
      Finset.sum_const, htailCard, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hh
    exact hh
  refine ⟨i, ⟨?_, ?_⟩, fun l hl => ?_⟩
  · apply (div_le_iff₀ (show 0 < (k : ℝ) by linarith)).2
    have h := (Finset.sum_le_sum (s := Finset.univ) (fun l _ => himax l))
    simpa [hu.2, nsmul_eq_mul, Fintype.card_fin, mul_comm] using h
  · have hp := mul_pos (sub_pos.mpr hkreal) (maximizer_fullSupport ha hu hmax j)
    linarith
  · rw [hall l hl, eq_div_iff (sub_pos.mpr hkreal).ne']
    linarith [mul_comm (((k : ℝ) - 1)) (u j)]

/-- Lemma 3. The entropy–collision objective attains its maximum, and every
maximizer is fully supported with the stated shape. Choosing the distinguished
index `i` is equivalent to permuting its coordinate to the front. -/
theorem twoValueSimplexLemma (k : ℕ) (hk : 1 ≤ k) (a : ℝ) (ha : 0 < a) :
    (∃ u ∈ stdSimplex ℝ (Fin k), IsMaxOn (simplexScore a) (stdSimplex ℝ (Fin k)) u) ∧
    ∀ u ∈ stdSimplex ℝ (Fin k), IsMaxOn (simplexScore a) (stdSimplex ℝ (Fin k)) u →
      (∀ i, 0 < u i) ∧
      (∀ i j, u i ≤ 1 / (2 * a) → u j ≤ 1 / (2 * a) → u i = u j) ∧
      (∀ i j, 1 / (2 * a) < u i → 1 / (2 * a) < u j → i = j) ∧
      (k = 1 → ∀ i, u i = 1) ∧
      (2 ≤ k → ∃ i : Fin k, (1 / (k : ℝ) ≤ u i ∧ u i < 1) ∧
        ∀ j, j ≠ i → u j = (1 - u i) / ((k : ℝ) - 1)) := by
  constructor
  · refine (isCompact_stdSimplex ℝ (Fin k)).exists_isMaxOn ?_ ?_
    · exact ⟨_, single_mem_stdSimplex ℝ (⟨0, by omega⟩ : Fin k)⟩
    · exact (continuous_finsetSum _ (fun i _ =>
        (coordScore_continuous a).comp (continuous_apply i))).continuousOn
  · intro u hu hmax
    refine ⟨maximizer_fullSupport ha hu hmax, maximizer_small_equal ha hu hmax,
      maximizer_large_unique ha hu hmax, ?_, maximizer_twoValueForm ha hu hmax⟩
    intro h i
    subst k
    have he : i = 0 := Subsingleton.elim _ _
    simpa [he, Fin.sum_univ_one] using hu.2

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41

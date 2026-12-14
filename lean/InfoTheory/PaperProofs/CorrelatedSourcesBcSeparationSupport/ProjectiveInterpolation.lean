import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.EntropyAffinity
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphChannelConverse
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.ProjectivePlane
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.SpectralLimits
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Basic.Complex.BigOperators

/-! Finite bilinear interpolation for the projective-plane entropy bound. -/

open scoped BigOperators Classical
open Complex.HadamardThreeLines

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private noncomputable def interpolateMass (p : ℝ) (z : ℂ) : ℂ :=
  if p = 0 then 0 else Complex.exp ((1 - z / 2) * (Real.log p : ℂ))

private theorem interpolateMass_differentiable (p : ℝ) :
    Differentiable ℂ (interpolateMass p) := by
  by_cases hp : p = 0
  · have he : interpolateMass p = fun _ => 0 := funext (fun z => by simp [interpolateMass, hp])
    rw [he]
    exact differentiable_const _
  · have he : interpolateMass p = fun z => Complex.exp ((1 - z / 2) * (Real.log p : ℂ)) :=
      funext (fun z => by simp [interpolateMass, hp])
    rw [he]
    fun_prop

private theorem interpolateMass_norm {p : ℝ} (hp : 0 ≤ p) (z : ℂ)
    (hz : z.re < 2) : ‖interpolateMass p z‖ = p ^ (1 - z.re / 2) := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · rw [interpolateMass, ite_eq_left rfl, norm_zero, Real.zero_rpow (by linarith)]
  · rw [interpolateMass, ite_eq_right hp'.ne', Complex.norm_exp, Real.rpow_def_of_pos hp']
    congr 1
    simp [Complex.mul_re]
    ring

private theorem interpolateMass_real {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c) :
    interpolateMass p ((2 * (1-c) : ℝ) : ℂ) = (p ^ c : ℝ) := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · simp [interpolateMass, Real.zero_rpow hc.ne']
  · rw [interpolateMass, ite_eq_right hp'.ne', Real.rpow_def_of_pos hp', Complex.ofReal_exp]
    congr 2
    push_cast
    ring

noncomputable def complexBilinear {U V : Type*} [Fintype U] [Fintype V]
    (R : U → V → ℝ) (x : U → ℂ) (y : V → ℂ) : ℂ :=
  ∑ u, ∑ v, (R u v : ℂ) * x u * y v

/-- The bilinear interpolation from the entry bound and the complex unit
Euclidean bound, specialized to probability masses on the two vertex sets. -/
theorem probability_bilinear_interpolation {U V : Type*} [Fintype U] [Fintype V]
    (R : U → V → ℝ) (P : ProbDist U) (Q : ProbDist V) {c q : ℝ}
    (hc : c ∈ Set.Icc (1/2 : ℝ) 1) (hq : 0 < q)
    (hR₁ : ∀ u v, |R u v| ≤ 1)
    (hR₂ : ∀ (x : U → ℂ) (y : V → ℂ), (∑ u, ‖x u‖^2) = 1 → (∑ v, ‖y v‖^2) = 1 →
      ‖complexBilinear R x y‖ ≤ Real.sqrt q) :
    |∑ u, ∑ v, R u v * (P.pmf u)^c * (Q.pmf v)^c| ≤ q ^ (1-c) := by
  let f (z : ℂ) := complexBilinear R (fun u => interpolateMass (P.pmf u) z)
    (fun v => interpolateMass (Q.pmf v) z)
  have hdiff : Differentiable ℂ f := by
    dsimp only [f, complexBilinear]
    exact Differentiable.fun_sum (fun u _ => Differentiable.fun_sum (fun v _ =>
      ((differentiable_const _).mul (interpolateMass_differentiable _)).mul
        (interpolateMass_differentiable _)))
  have hnorm (z : ℂ) : ‖f z‖ ≤
      ∑ u, ∑ v, |R u v| * ‖interpolateMass (P.pmf u) z‖ *
        ‖interpolateMass (Q.pmf v) z‖ := by
    calc
      _ ≤ ∑ u, ‖∑ v, (R u v : ℂ) * interpolateMass (P.pmf u) z *
            interpolateMass (Q.pmf v) z‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum (fun u _ => by
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
          norm_sum_le (Finset.univ : Finset V)
            (fun v => (R u v : ℂ) * interpolateMass (P.pmf u) z *
              interpolateMass (Q.pmf v) z))
  have hbound : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨∑ u : U, ∑ v : V, |R u v|, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have hz' : z.re ≤ 1 := hz.2
    have hpos : 0 ≤ 1 - z.re / 2 := by linarith
    refine (hnorm z).trans (Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_)))
    rw [interpolateMass_norm (P.nonneg u) _ (by linarith),
      interpolateMass_norm (Q.nonneg v) _ (by linarith)]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (P.nonneg _) _))
      (Real.rpow_le_one (Q.nonneg _) (InfoTheory.Bridge.pmf_le_one Q _) hpos)).trans
        (mul_le_of_le_one_right (abs_nonneg _)
          (Real.rpow_le_one (P.nonneg _) (InfoTheory.Bridge.pmf_le_one P _) hpos))
  have hzero (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {0}) : ‖f z‖ ≤ 1 := by
    have hz' : z.re = 0 := hz
    refine (hnorm z).trans ?_
    simp_rw [interpolateMass_norm (P.nonneg _) _ (by linarith), interpolateMass_norm
      (Q.nonneg _) _ (by linarith), hz']
    norm_num
    calc
      _ ≤ ∑ u, ∑ v, 1 * P.pmf u * Q.pmf v :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hR₁ u v) (P.nonneg u)) (Q.nonneg v)))
      _ = 1 := by simp [← Finset.mul_sum, Q.sum_one, P.sum_one]
  have hone (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {1}) : ‖f z‖ ≤ Real.sqrt q := by
    have hz' : z.re = 1 := hz
    have hsq (p : ℝ) (hp : 0 ≤ p) : ‖interpolateMass p z‖ ^ 2 = p := by
      rw [interpolateMass_norm hp _ (by linarith), hz', show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow, Real.sq_sqrt hp]
    exact hR₂ _ _ (by simpa only [hsq _ (P.nonneg _)] using P.sum_one)
      (by simpa only [hsq _ (Q.nonneg _)] using Q.sum_one)
  let a : ℝ := 2*(1-c)
  have hac : 0 ≤ a ∧ a ≤ 1 := ⟨by dsimp [a]; linarith [hc.2], by dsimp [a]; linarith [hc.1]⟩
  have hs : (a : ℂ) ∈ verticalClosedStrip 0 1 := by
    simpa only [verticalClosedStrip, Set.mem_preimage, Set.mem_Icc, Complex.ofReal_re] using hac
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' f hs
    ⟨hdiff.differentiableOn, hdiff.continuous.continuousOn⟩ hbound hzero hone
  have hf : f (a : ℂ) = ((∑ u, ∑ v, R u v * (P.pmf u)^c * (Q.pmf v)^c : ℝ) : ℂ) := by
    unfold f complexBilinear
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    have hc' : 0 < c := by linarith [hc.1]
    rw [show interpolateMass (P.pmf u) (a : ℂ) = (P.pmf u ^ c : ℝ) from
      interpolateMass_real (P.nonneg u) hc',
      show interpolateMass (Q.pmf v) (a : ℂ) = (Q.pmf v ^ c : ℝ) from
        interpolateMass_real (Q.nonneg v) hc']
    push_cast
    rfl
  rw [hf, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, Real.one_rpow, one_mul] at h
  refine h.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le]
  congr 1
  dsimp [a]
  ring

private theorem real_gram_l2 {U V : Type*} [Fintype U] [Fintype V]
    (R : U → V → ℝ) (x : U → ℝ) (q a : ℝ) (ha : 0 ≤ a)
    (hR : ∀ u u', ∑ v, R u v * R u' v = (if u = u' then q else 0) - a) :
    ∑ v, (∑ u, R u v * x u)^2 ≤ q * ∑ u, (x u)^2 := by
  calc
    (∑ v, (∑ u, R u v * x u)^2) = ∑ v, ∑ u, ∑ t, R u v * R t v * (x u * x t) := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t _ => by ring)
    _ = ∑ u, ∑ t, ∑ v, R u v * R t v * (x u * x t) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
    _ = ∑ u, ∑ t, ((if u = t then q else 0) - a) * (x u * x t) := by
      simp only [← Finset.sum_mul, hR]
    _ = q * (∑ u, x u ^ 2) - a * (∑ u, x u)^2 := by
      have hd (u : U) : (∑ t : U, (if u = t then q else 0) * (x u * x t)) = q * x u ^ 2 := by
        rw [Finset.sum_eq_single u]
        · simp [pow_two]
        · intro t _ ht
          simp [Ne.symm ht]
        · simp
      simp only [sub_mul, Finset.sum_sub_distrib, hd, ← Finset.mul_sum]
      rw [pow_two, Finset.sum_mul]
    _ ≤ _ := sub_le_self _ (mul_nonneg ha (sq_nonneg _))

private theorem complex_gram_l2 {U V : Type*} [Fintype U] [Fintype V]
    (R : U → V → ℝ) (x : U → ℂ) (q a : ℝ) (ha : 0 ≤ a)
    (hR : ∀ u u', ∑ v, R u v * R u' v = (if u = u' then q else 0) - a) :
    ∑ v, ‖∑ u, (R u v : ℂ) * x u‖^2 ≤ q * ∑ u, ‖x u‖^2 := by
  have hre (v : V) : (∑ u, (R u v : ℂ) * x u).re = ∑ u, R u v * (x u).re := by
    simp [Complex.re_sum, Complex.mul_re]
  have him (v : V) : (∑ u, (R u v : ℂ) * x u).im = ∑ u, R u v * (x u).im := by
    simp [Complex.im_sum, Complex.mul_im]
  simp only [Complex.sq_norm, Complex.normSq_apply, hre, him, Finset.sum_add_distrib, mul_add]
  exact add_le_add (by simpa only [pow_two] using real_gram_l2 R (fun u => (x u).re) q a ha hR)
    (by simpa only [pow_two] using real_gram_l2 R (fun u => (x u).im) q a ha hR)

private theorem bilinear_le_sqrt_of_gram {U V : Type*} [Fintype U] [Fintype V]
    (R : U → V → ℝ) (q a : ℝ) (ha : 0 ≤ a)
    (hR : ∀ u u', ∑ v, R u v * R u' v = (if u = u' then q else 0) - a)
    (x : U → ℂ) (y : V → ℂ) (hx : ∑ u, ‖x u‖^2 = 1) (hy : ∑ v, ‖y v‖^2 = 1) :
    ‖complexBilinear R x y‖ ≤ Real.sqrt q := by
  let vout (v : V) := ∑ u, (R u v : ℂ) * x u
  have he : complexBilinear R x y = ∑ v, vout v * y v := by
    unfold complexBilinear
    rw [Finset.sum_comm]
    simp only [vout, Finset.sum_mul]
  have hsq : ∑ v, ‖vout v‖ ^ 2 ≤ q := by
    simpa only [hx, mul_one] using complex_gram_l2 R x q a ha hR
  calc
    _ = ‖∑ v, vout v * y v‖ := congrArg norm he
    _ ≤ ∑ v, ‖vout v‖ * ‖y v‖ := by
      simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset V) (fun v => vout v * y v)
    _ ≤ Real.sqrt (∑ v, ‖vout v‖^2) * Real.sqrt (∑ v, ‖y v‖^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt q := by
      rw [hy, Real.sqrt_one, mul_one]
      exact Real.sqrt_le_sqrt hsq

private theorem sum_probability_rpow_le {A : Type*} [Fintype A] [Nonempty A]
    (P : ProbDist A) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∑ a, (P.pmf a)^c ≤ (Fintype.card A : ℝ) ^ (1-c) := by
  let N : ℝ := Fintype.card A
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hw : (∑ _a : A, 1 / N) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * (1 / N) = 1
    exact mul_one_div_cancel hN.ne'
  have h := (Real.concaveOn_rpow hc.1 hc.2).le_map_sum
    (t := (Finset.univ : Finset A)) (w := fun _ => 1 / N) (p := P.pmf)
    (fun _ _ => by positivity) hw (fun a _ => P.nonneg a)
  simp only [smul_eq_mul, ← Finset.mul_sum, P.sum_one, mul_one] at h
  rw [one_div, inv_mul_eq_div] at h
  have h' := (div_le_iff₀ hN).mp h
  calc
    _ ≤ N⁻¹ ^ c * N := h'
    _ = N ^ (-c) * N ^ (1 : ℝ) := by
      rw [← Real.rpow_neg_one N, ← Real.rpow_mul hN.le, neg_one_mul, Real.rpow_one]
    _ = N ^ (1-c) := by rw [← Real.rpow_add hN]; congr 1; ring

namespace ProjectivePlane

variable (F : Type*) [Field F] [Fintype F]

/-- The point-by-line incidence matrix with its constant component removed. -/
noncomputable def centeredIncidence (p : Point F) (l : Line F) : ℝ :=
  (if incident p l then 1 else 0) - ((Fintype.card F : ℝ) + 1) / planeOrder (Fintype.card F)

private theorem sum_incidence (p : Point F) :
    ∑ l : Line F, (if incident p l then (1 : ℝ) else 0) = (Fintype.card F : ℝ) + 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_linesAtPoint p

/-- The centered incidence Gram is the scalar `q` times the projection
orthogonal to the constant vector. -/
theorem centered_incidence_gram (p p' : Point F) :
    ∑ l : Line F, centeredIncidence F p l * centeredIncidence F p' l =
      (if p = p' then (Fintype.card F : ℝ) else 0) -
        (Fintype.card F : ℝ) / planeOrder (Fintype.card F) := by
  let q : ℝ := Fintype.card F
  let M := planeOrder q
  let d := (q+1)/M
  let A (u : Point F) (v : Line F) := if incident u v then (1 : ℝ) else 0
  have hM : 0 < M := by dsimp [M, planeOrder, q]; positivity
  have hcard : (Fintype.card (Line F) : ℝ) = M := by
    rw [card_line]
    push_cast
    rfl
  have hrewrite (v : Line F) :
      centeredIncidence F p v * centeredIncidence F p' v =
      A p v * A p' v - d * A p v - d * A p' v + d ^ 2 := by
    change (A p v - d) * (A p' v - d) = _
    ring
  simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show (∑ v, A p v * A p' v) = (if p = p' then q else 0) + 1 from incidence_gram p p',
    show (∑ v, A p v) = q + 1 from sum_incidence F p,
    show (∑ v, A p' v) = q + 1 from sum_incidence F p',
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  change _ = (if p = p' then q else 0) - q/M
  dsimp only [d]
  field_simp
  dsimp only [M, planeOrder]
  ring

private theorem centered_incidence_entry_bound (p : Point F) (l : Line F) :
    |centeredIncidence F p l| ≤ 1 := by
  have hq : 0 ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  have hM : 0 < planeOrder (Fintype.card F : ℝ) := by
    unfold planeOrder
    positivity
  have hd : ((Fintype.card F : ℝ) + 1) / planeOrder (Fintype.card F) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one hM).mpr ?_⟩
    unfold planeOrder
    linarith [sq_nonneg (Fintype.card F : ℝ)]
  unfold centeredIncidence
  apply abs_le.mpr
  split_ifs <;> constructor <;> linarith [hd.1, hd.2]

/-- The interpolated remainder for the actual projective-plane incidence
matrix and arbitrary probability marginals. -/
theorem centered_incidence_affinity_bound (P : ProbDist (Point F)) (Q : ProbDist (Line F))
    {c : ℝ} (hc : c ∈ Set.Icc (1 / 2 : ℝ) 1) :
    |∑ u, ∑ v, centeredIncidence F u v * (P.pmf u)^c * (Q.pmf v)^c| ≤
      (Fintype.card F : ℝ) ^ (1-c) := by
  have hq : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply probability_bilinear_interpolation (centeredIncidence F) P Q hc hq
    (centered_incidence_entry_bound F)
  refine bilinear_le_sqrt_of_gram _ _ ((Fintype.card F : ℝ) / planeOrder (Fintype.card F)) ?_ ?_
  · unfold planeOrder
    positivity
  · intro u u'
    by_cases h : u = u' <;> simpa only [h, ite_true, ite_false] using centered_incidence_gram F u u'

/-- The exact projective-plane edge-affinity estimate at every coefficient
between one half and one. -/
theorem edge_affinity_le_spectral_term (P : ProbDist (Point F × Line F))
    {c : ℝ} (hc : c ∈ Set.Icc (1 / 2 : ℝ) 1) :
    edgeAffinity (edges F) P c ≤ spectralTerm (Fintype.card F) c := by
  let q : ℝ := Fintype.card F
  let M := planeOrder q
  let d := q + 1
  let x (u : Point F) := (P.fst.pmf u)^c
  let y (v : Line F) := (P.snd.pmf v)^c
  have hM : 0 < M := by dsimp [M, planeOrder, q]; positivity
  have hd : 0 ≤ d/M := by dsimp [d, q]; positivity
  have hc' : c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩
  have hX : 0 ≤ ∑ u, x u := Finset.sum_nonneg (fun u _ => Real.rpow_nonneg (P.fst.nonneg u) _)
  have hY : 0 ≤ ∑ v, y v := Finset.sum_nonneg (fun v _ => Real.rpow_nonneg (P.snd.nonneg v) _)
  have hcardX : (Fintype.card (Point F) : ℝ) = M := by rw [card_point]; push_cast; rfl
  have hcardY : (Fintype.card (Line F) : ℝ) = M := by rw [card_line]; push_cast; rfl
  have hsumX := sum_probability_rpow_le P.fst hc'
  have hsumY := sum_probability_rpow_le P.snd hc'
  rw [hcardX] at hsumX
  rw [hcardY] at hsumY
  have hR := (le_abs_self _).trans (centered_incidence_affinity_bound F P.fst P.snd hc)
  have he : edgeAffinity (edges F) P c = ∑ u, ∑ v,
      ((d/M) * x u * y v + centeredIncidence F u v * x u * y v) := by
    unfold edgeAffinity edges
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    change (if incident u v then x u * y v else 0) =
      d / M * x u * y v + ((if incident u v then 1 else 0) - d/M) * x u * y v
    split_ifs <;> ring
  rw [he]
  simp only [Finset.sum_add_distrib]
  have hfac : (∑ u, ∑ v, d / M * x u * y v) = d/M * ((∑ u, x u) * ∑ v, y v) := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hfac]
  have hmain : d/M * ((∑ u, x u) * ∑ v, y v) ≤ d * M^(1-2*c) := by
    calc
      _ ≤ d/M * (M^(1-c) * M^(1-c)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsumX hsumY hY (Real.rpow_nonneg hM.le _)) hd
      _ = d * (M ^ (-1 : ℝ) * (M ^ (1-c) * M ^ (1-c))) := by
        rw [Real.rpow_neg_one, div_eq_mul_inv]
        ring
      _ = _ := by
        rw [← Real.rpow_add hM, ← Real.rpow_add hM]
        congr 2
        ring
  exact add_le_add hmain hR

/-- Theorem 3, equation (pg2q-entropy), for every edge-supported law on the
actual projective plane. -/
theorem entropy_penalty_le_spectral_term (P : ProbDist (Point F × Line F))
    (hP : ∀ z, 0 < P.pmf z → z ∈ edges F) {c : ℝ} (hc : c ∈ Set.Icc (1/2 : ℝ) 1) :
    shannonEntropy P - c * (shannonEntropy P.fst + shannonEntropy P.snd) ≤
      log2 (spectralTerm (Fintype.card F) c) := by
  have hpos : 0 < edgeAffinity (edges F) P c := by
    obtain ⟨z, hz⟩ : ∃ z, 0 < P.pmf z := by
      by_contra! h
      have hz (z : Point F × Line F) : P.pmf z = 0 := (h z).antisymm (P.nonneg z)
      simpa only [hz, Finset.sum_const_zero, zero_ne_one] using P.sum_one
    have hfst : 0 < P.fst.pmf z.1 :=
      hz.trans_le (Finset.single_le_sum (fun v _ => P.nonneg (z.1,v)) (Finset.mem_univ z.2))
    have hsnd : 0 < P.snd.pmf z.2 :=
      hz.trans_le (Finset.single_le_sum (fun u _ => P.nonneg (u,z.2)) (Finset.mem_univ z.1))
    exact (mul_pos (Real.rpow_pos_of_pos hfst _) (Real.rpow_pos_of_pos hsnd _)).trans_le
      (Finset.single_le_sum (fun a _ => mul_nonneg (Real.rpow_nonneg (P.fst.nonneg a.1) _)
        (Real.rpow_nonneg (P.snd.nonneg a.2) _)) (hP z hz))
  apply (entropy_deficit_le_log_edgeAffinity (edges F) P c hP).trans
  exact div_le_div_of_nonneg_right (Real.log_le_log hpos (edge_affinity_le_spectral_term F P hc))
    (Real.log_nonneg (by norm_num))

/-- Theorem 3, exact operational finite-`q` spectral upper bound. The scalar
expression uses natural logarithms, whose common factor cancels in the ratio. -/
theorem separation_le_spectral_bound [DecidableEq F] (hG : (edges F).Nonempty)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hD : 0 < spectralDenominator (Fintype.card F) l) :
    separationRatio (edgeSource (edges F) hG) (graphChannel (edges F)) ≤
      spectralBound (Fintype.card F) l := by
  let : Nonempty ↥(edges F) := ⟨⟨hG.choose,hG.choose_spec⟩⟩
  let q : ℝ := Fintype.card F
  let M := Fintype.card F ^ 2 + Fintype.card F + 1
  let c := (1 + l) / 2
  let c' := 1 / (1 + l)
  let D := spectralDenominator q l / Real.log 2
  let N := ((1 + l) * Real.log (planeOrder q) + Real.log (spectralTerm q c)) / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD' : 0 < D := div_pos hD hlog
  have hc : c ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    constructor <;> dsimp only [c] <;> linarith [hl.1, hl.2]
  have hpos : 0 < 1+l := by linarith [hl.1]
  have hc' : c' ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith [hl.2]), (div_le_one hpos).mpr (by linarith [hl.1])⟩
  have hB (a : ℝ) (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (μ : ProbDist (Point F × Line F))
      (hμ : ∀ z, 0 < μ.pmf z → z ∈ edges F) :
      shannonEntropy μ - a * (shannonEntropy μ.fst + shannonEntropy μ.snd) ≤ log2 (spectralTerm q a) :=
    entropy_penalty_le_spectral_term F μ hμ ha
  have he : (((edges F).card : ℕ) : ℝ) = planeOrder q * (q+1) := by
    rw [card_edges]
    push_cast
    rfl
  have hM : (M : ℝ) = planeOrder q := by
    dsimp only [M, planeOrder, q]
    push_cast
    rfl
  have hDN : N / D = spectralBound q l := by
    dsimp only [N, D, c, spectralBound]
    rw [div_div_div_cancel_right₀ hlog.ne']
  rw [← hDN]
  refine separationRatio_le_weighted _ _ (l := l) hD' (fun r hr => ?_) (fun r hr => ?_)
  · have heD : D = (1 + l) *
        (log2 ((edges F).card : ℝ) - log2 (spectralTerm q c')) := by
      dsimp only [D, spectralDenominator, c', log2]
      rw [he]
      ring
    rw [heD]
    exact graph_grayWyner_weighted_bound (edges F) hG hl.1 (hB c' hc') hr
  · have h := graph_channel_weighted_bound (edges F) hG M card_point card_line l _ hl.1
      (hB c hc) hr
    refine h.trans_eq ?_
    dsimp only [N,log2]
    rw [hM]
    ring

/-- The operational upper bound with an explicit reciprocal-logarithmic error
term, at the coefficient used for the limit in Theorem 3. -/
theorem separation_le_thirteen_sixteen_remainder [DecidableEq F] (hG : (edges F).Nonempty)
    (hq : 2 ≤ Fintype.card F) :
    separationRatio (edgeSource (edges F) hG) (graphChannel (edges F)) ≤
      13/16 + ((119/32) * Real.log 3) / Real.log (Fintype.card F : ℝ) := by
  obtain ⟨hD, hB⟩ := spectralBound_half_remainder (show (2 : ℝ) ≤ Fintype.card F by exact_mod_cast hq)
  exact (separation_le_spectral_bound F hG (by norm_num : (1/2 : ℝ) ∈ Set.Icc 0 1) hD).trans hB

/-- The first projective-plane channel upper bound in Table II. -/
theorem separation_table_upper_seven [DecidableEq F] (hG : (edges F).Nonempty)
    (hq : Fintype.card F = 7) :
    separationRatio (edgeSource (edges F) hG) (graphChannel (edges F)) ≤ 992301 / 10^6 := by
  have h := separation_le_spectral_bound F hG (by norm_num : (1/2 : ℝ) ∈ Set.Icc 0 1)
    (by simpa only [hq, Nat.cast_ofNat] using spectralTableUpper_seven.1)
  rw [hq] at h
  exact h.trans spectralTableUpper_seven.2

/-- Both operational upper evaluations for the order-128 plane in Table II. -/
theorem separation_table_upper_128 [DecidableEq F] (hG : (edges F).Nonempty)
    (hq : Fintype.card F = 128) :
    separationRatio (edgeSource (edges F) hG) (graphChannel (edges F)) ≤ 872421 / 10^6 ∧
      separationRatio (edgeSource (edges F) hG) (graphChannel (edges F)) ≤ 867977 / 10^6 := by
  have ha := separation_le_spectral_bound F hG (by norm_num : (1/2 : ℝ) ∈ Set.Icc 0 1)
    (by simpa only [hq, Nat.cast_ofNat] using spectralTableUpper_128_half.1)
  have hb := separation_le_spectral_bound F hG (by norm_num : (21/50 : ℝ) ∈ Set.Icc 0 1)
    (by simpa only [hq, Nat.cast_ofNat] using spectralTableUpper_128.1)
  rw [hq] at ha hb
  exact ⟨ha.trans spectralTableUpper_128_half.2, hb.trans spectralTableUpper_128.2⟩

/-- The operational upper evaluation for the order-65536 plane in Table II. -/
theorem separation_table_upper_65536 [DecidableEq F] (hG : (edges F).Nonempty)
    (hq : Fintype.card F = 65536) :
    separationRatio (edgeSource (edges F) hG) (graphChannel (edges F)) ≤ 833400 / 10^6 := by
  have h := separation_le_spectral_bound F hG (by norm_num : (1/2 : ℝ) ∈ Set.Icc 0 1)
    (by simpa only [hq, Nat.cast_ofNat] using spectralTableUpper_65536.1)
  rw [hq] at h
  exact h.trans spectralTableUpper_65536.2

end ProjectivePlane

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

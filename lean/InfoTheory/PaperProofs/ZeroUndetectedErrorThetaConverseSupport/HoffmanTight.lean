import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.CapacityGap

/-! Lovász's spectral upper bound and the equality case of the Hoffman ratio bound. -/

open InfoTheory InfoTheory.Known InfoTheory.Problems.ZeroUndetectedErrorCapacity
open scoped BigOperators Classical Matrix

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {V : Type*} [Fintype V]

/-- The adjacency matrix of `G` minus `τ I`. When `τ` is the least adjacency
eigenvalue, this shifted matrix is positive semidefinite. -/
noncomputable def spectralShift (G : SimpleGraph V) (τ : ℝ) : Matrix V V ℝ :=
  fun x y => (if G.Adj x y then 1 else 0) - (if x = y then τ else 0)

omit [Fintype V] in
/-- A simple graph's real adjacency matrix is Hermitian. -/
theorem adjacency_isHermitian (G : SimpleGraph V) : (G.adjMatrix ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix

/-- A lower bound on the actual adjacency eigenvalues is a lower bound on
the adjacency matrix in positive-semidefinite order. -/
theorem spectralShift_posSemidef_of_eigenvalues (G : SimpleGraph V) (τ : ℝ)
    (hτ : ∀ i, τ ≤ (adjacency_isHermitian G).eigenvalues i) :
    (spectralShift G τ).PosSemidef := by
  let hA := adjacency_isHermitian G
  let U := hA.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => hA.eigenvalues i - τ)
  have hD : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hτ i)
  have hshift : spectralShift G τ = G.adjMatrix ℝ - algebraMap ℝ (Matrix V V ℝ) τ := by
    ext i j
    simp [spectralShift, Matrix.algebraMap_matrix_apply]
  have hdiag : D = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) -
      algebraMap ℝ (Matrix V V ℝ) τ := by
    ext i j
    by_cases h : i = j <;> simp [D, Matrix.algebraMap_matrix_apply, h]
  have hspec : G.adjMatrix ℝ =
      Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) :=
    hA.spectral_theorem
  have heq : spectralShift G τ = Unitary.conjStarAlgAut ℝ _ U D := by
    rw [hshift, hdiag, map_sub, AlgHomClass.commutes, ← hspec]
  rw [heq, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  exact hD.mul_mul_conjTranspose_same (U : Matrix V V ℝ)

/-- A positive semidefinite shift bounds every real adjacency eigenvalue. -/
theorem eigenvalue_ge_of_spectralShift_posSemidef (G : SimpleGraph V) (τ μ : ℝ)
    (hpsd : (spectralShift G τ).PosSemidef) {v : V → ℝ} (hv : v ≠ 0)
    (hEigen : (G.adjMatrix ℝ) *ᵥ v = μ • v) : τ ≤ μ := by
  have hShifted : spectralShift G τ = G.adjMatrix ℝ - Matrix.diagonal (fun _ => τ) := by
    ext i j
    by_cases hij : i = j <;> simp [spectralShift, hij]
  have hDiag : Matrix.diagonal (fun _ : V => τ) *ᵥ v = τ • v := by
    funext i
    exact Matrix.mulVec_diagonal _ _ _
  have hVector : (spectralShift G τ) *ᵥ v = (μ-τ) • v := by
    rw [hShifted, Matrix.sub_mulVec, hEigen, hDiag, sub_smul]
  have hQ := hpsd.dotProduct_mulVec_nonneg v
  rw [hVector, dotProduct_smul] at hQ
  have hw : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := hw
  have hNorm : 0 < star v ⬝ᵥ v := by
    change 0 < ∑ j, star (v j) * v j
    simp only [star_trivial]
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
      ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hQ hNorm)

private theorem spectralShift_row_sum (G : SimpleGraph V) (τ : ℝ) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (x : V) :
    ∑ y, spectralShift G τ x y = d - τ := by
  simp only [spectralShift, Finset.sum_sub_distrib]
  rw [Finset.sum_ite, ← hreg x]
  simp

private theorem spectralShift_col_sum (G : SimpleGraph V) (τ : ℝ) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hpsd : (spectralShift G τ).PosSemidef) (x : V) :
    ∑ y, spectralShift G τ y x = d - τ := by
  simpa only [psd_comm hpsd _ x] using spectralShift_row_sum G τ d hreg x

variable [Nonempty V]

/-- The spectral upper bound used in Theorem 4(c). The hypothesis that the
shifted adjacency matrix is PSD expresses that `τ` is a spectral lower bound. -/
theorem lovaszTheta_le_hoffmanRatio (G : SimpleGraph V) (d : ℕ) (τ : ℝ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hτ : τ < 0)
    (hpsd : (spectralShift G τ).PosSemidef) :
    lovaszTheta G ≤ (Fintype.card V : ℝ) * (-τ) / (d - τ) := by
  let N : ℝ := Fintype.card V
  let r : ℝ := d - τ
  let D := Real.sqrt (N * r)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < r := by dsimp [r]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hd : 0 < D := Real.sqrt_pos.mpr (mul_pos hN hr)
  have hd2 : D^2 = N * r := Real.sq_sqrt (mul_nonneg hN.le hr.le)
  have hnτ : 0 < -τ := neg_pos.mpr hτ
  obtain ⟨b, hb⟩ := exists_gram hpsd
  let g (k : V) := ∑ v, b v k
  have hgb (v : V) : ∑ k, g k * b v k = r := by
    simp only [g, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [← hb]
    exact spectralShift_col_sum G τ d hreg hpsd v
  have hgg : ∑ k, g k * g k = N * r := by
    change ∑ k, g k * (∑ v, b v k) = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [hgb, N, nsmul_eq_mul]
  let w : Option V → V → ℝ := fun v k =>
    v.elim (D⁻¹ * g k) (fun v => (r / (-τ * D)) * b v k)
  let A : Matrix (Option V) (Option V) ℝ := fun i j => ∑ k, w i k * w j k
  let z := r / (N * (-τ))
  have hz : 0 < z := div_pos hr (mul_pos hN hnτ)
  have h00 : A none none = 1 := by
    change ∑ k, (D⁻¹ * g k) * (D⁻¹ * g k) = _
    simp_rw [show ∀ x : ℝ, (D⁻¹ * x) * (D⁻¹ * x) = (D⁻¹ * D⁻¹) * (x * x) by
      intro x; ring]
    rw [← Finset.mul_sum, hgg, ← hd2]
    field_simp
  have h0 (v : V) : A none (some v) = z := by
    change ∑ k, (D⁻¹ * g k) * ((r / (-τ * D)) * b v k) = _
    simp_rw [show ∀ x y : ℝ, (D⁻¹ * x) * ((r / (-τ * D)) * y) =
        (D⁻¹ * (r / (-τ * D))) * (x * y) by intro x y; ring]
    rw [← Finset.mul_sum, hgb]
    dsimp [z]
    rw [show D⁻¹ * (r / (-τ * D)) * r =
        r^2 / (-τ * D^2) by field_simp, hd2]
    field_simp
  have hB (i j : V) : A (some i) (some j) = (r / (-τ * D))^2 * spectralShift G τ i j := by
    change ∑ k, ((r / (-τ * D)) * b i k) * ((r / (-τ * D)) * b j k) = _
    simp_rw [show ∀ x y : ℝ, ((r / (-τ * D)) * x) * ((r / (-τ * D)) * y) =
        (r / (-τ * D))^2 * (x * y) by intro x y; ring]
    rw [← Finset.mul_sum, hb]
  have hdiag (v : V) : A (some v) (some v) = z := by
    rw [hB, show spectralShift G τ v v = -τ by simp [spectralShift]]
    dsimp [z]
    rw [div_pow, mul_pow, hd2]
    field_simp
  have hfeas : InThetaBody Gᶜ (fun _ => z) := by
    refine ⟨A, ⟨posSemidef_gram w, h00, fun v => (h0 v).trans (hdiag v).symm, ?_⟩, hdiag⟩
    intro i j hij
    have h := (G.compl_adj i j).mp hij
    simp [hB, spectralShift, h.1, h.2]
  obtain ⟨s, hs, _, heq, hmax⟩ := lovaszTheta_constant G
  rw [heq]
  calc
    s⁻¹ ≤ z⁻¹ := inv_anti₀ hz (hmax _ hfeas)
    _ = _ := inv_div _ _

/-- At Hoffman equality, every maximum independent set has exactly `-τ`
neighbors at each outside vertex. -/
theorem hoffman_tight_outsideNeighborCount (G : SimpleGraph V) (d : ℕ) (τ : ℝ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hτ : τ < 0)
    (hpsd : (spectralShift G τ).PosSemidef)
    (I : Finset V) (hI : InfoTheory.IsIndepSet G I)
    (hcard : (I.card : ℝ) = (Fintype.card V : ℝ) * (-τ) / (d - τ))
    {y : V} (hy : y ∉ I) :
    (outsideNeighborCount G I y : ℝ) = -τ := by
  let N : ℝ := Fintype.card V
  let r : ℝ := d - τ
  let c : ℝ := (I.card : ℝ) / N
  let B := spectralShift G τ
  let q (x : V) := ∑ t ∈ I, B x t
  let v (x : V) : ℝ := (if x ∈ I then 1 else 0) - c
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < r := by dsimp [r]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hc : c * r = -τ := by
    change (I.card : ℝ) / N * r = _
    rw [hcard]
    change (N * (-τ) / r) / N * r = _
    field_simp
  have hqi (x : V) (hx : x ∈ I) : q x = -τ := by
    change ∑ t ∈ I, B x t = _
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp [B, spectralShift]
    · intro t ht htx
      simp [B, spectralShift, htx.symm, hI x hx t ht]
  have hq : ∑ x, q x = (I.card : ℝ) * r := by
    change ∑ x : V, ∑ t ∈ I, spectralShift G τ x t = _
    calc
      (∑ x : V, ∑ t ∈ I, spectralShift G τ x t) =
          ∑ t ∈ I, ∑ x : V, spectralShift G τ x t :=
        Finset.sum_comm (f := fun x t => spectralShift G τ x t)
      _ = _ := by simp [spectralShift_col_sum G τ d hreg hpsd, r, nsmul_eq_mul, mul_sub]
  have hv (x : V) : (B *ᵥ v) x = q x - c * r := by
    change ∑ t, B x t * ((if t ∈ I then 1 else 0) - c) = _
    simp_rw [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
    rw [← Finset.sum_filter, ← Finset.sum_mul, spectralShift_row_sum G τ d hreg]
    simp [q, B, r, mul_comm]
  have hzero : star v ⬝ᵥ B *ᵥ v = 0 := by
    change ∑ x, star (v x) * (B *ᵥ v) x = _
    simp_rw [star_trivial, hv, v, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have h1 : ∑ x ∈ I, (q x - c * r) = 0 := by
      exact Finset.sum_eq_zero fun x hx => by rw [hqi x hx, hc, sub_self]
    have h2 : ∑ x, (q x - c * r) = 0 := by
      rw [Finset.sum_sub_distrib, hq]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (I.card : ℝ) * r - N * ((I.card : ℝ) / N * r) = _
      field_simp
      simp
    simp [h1, h2]
  have hz := hpsd.dotProduct_mulVec_zero_iff.mp hzero
  have hqy : q y = -τ := by
    have hvy := congrFun hz y
    change (B *ᵥ v) y = 0 at hvy
    rw [hv, hc, sub_eq_zero] at hvy
    exact hvy
  have hcount : q y = (outsideNeighborCount G I y : ℝ) := by
    change ∑ t ∈ I, spectralShift G τ y t = _
    simp only [spectralShift, Finset.sum_sub_distrib]
    have hdg : ∑ t ∈ I, (if y = t then τ else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => ite_eq_right (fun hyt : y = t => hy (hyt.symm ▸ ht))
    rw [hdg, sub_zero]
    simp [outsideNeighborCount]
  exact hcount.symm.trans hqy

/-- The general Hoffman-tight clause of Theorem 4(c). Its only operational
premise is the already named one-letter Forney lower bound. -/
theorem graphNoise_hoffmanTightCapacity {V : Type} [Fintype V] [Nonempty V]
    (hForney : ForneyOneLetterLowerBound) (G : SimpleGraph V) (d : ℕ) (τ : ℝ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    (hτ : τ < 0) (hlower : ∀ i, τ ≤ (adjacency_isHermitian G).eigenvalues i)
    (hα : (indepNumber G : ℝ) = (Fintype.card V : ℝ) * (-τ) / (d - τ))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hsmall : ε ≤ 1 - (indepNumber G : ℝ) / (Fintype.card V : ℝ)) :
    let W := graphNoise G d hreg hd ε hε hε₁
    let L := log2 (indepNumber G) - ε * log2 (-τ)
    lovaszTheta G = indepNumber G ∧
      (∀ I, InfoTheory.IsIndepSet G I → I.card = indepNumber G →
        ∀ y ∉ I, (outsideNeighborCount G I y : ℝ) = -τ) ∧
      zeroUndetectedErrorCapacity W = L ∧ thetaCirc W = L := by
  intro W L
  have hpsd := spectralShift_posSemidef_of_eigenvalues G τ hlower
  let N : ℝ := Fintype.card V
  let a : ℝ := indepNumber G
  have hθ : lovaszTheta G = a :=
    ((lovaszTheta_le_hoffmanRatio G d τ hreg hτ hpsd).trans_eq hα.symm).antisymm
      (indepNumber_le_lovaszTheta G)
  have hneigh (I : Finset V) (hI : InfoTheory.IsIndepSet G I)
      (hc : I.card = indepNumber G) (y : V) (hy : y ∉ I) :
      (outsideNeighborCount G I y : ℝ) = -τ :=
    hoffman_tight_outsideNeighborCount G d τ hreg hτ hpsd I hI (by rw [hc, hα]) hy
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ha : 0 < a := by
    dsimp [a]
    rw [hα]
    exact div_pos (mul_pos hN (neg_pos.mpr hτ)) (by linarith)
  have hNa : 0 < N - a := by
    have h := (div_lt_one hN).mp (by linarith : a / N < 1)
    linarith
  have hratio : (d : ℝ) * a / (N - a) = -τ := by
    rw [div_eq_iff hNa.ne']
    have h := (div_eq_iff (by linarith : (d : ℝ) - τ ≠ 0)).mp hα.symm
    change N * (-τ) = a * ((d : ℝ) - τ) at h
    linarith only [h]
  obtain ⟨I, hI, hc⟩ := exists_indepSet_card_eq_indepNumber G
  have hIc : (I.card : ℝ) = a := by simp [hc, a]
  have hIpos : (0 : ℝ) < I.card := hIc.symm ▸ ha
  have hIne : I.Nonempty := Finset.card_pos.mp (by exact_mod_cast hIpos)
  have hresult := graphNoise_equitableCapacity hForney G d hreg hd ε hε hε₁
    (by simpa only [hθ] using hsmall) I hIne hI (hIc.trans hθ.symm)
    (fun y hy => by rw [hIc, hratio]; exact hneigh I hI hc y hy)
  have hl : log2 ((N - a) / d) = log2 a - log2 (-τ) := by
    have heq : (N - a) / d = a / (-τ) := by
      apply (div_eq_div_iff hd'.ne' (neg_pos.mpr hτ).ne').mpr
      linarith only [(div_eq_iff hNa.ne').mp hratio]
    rw [heq]
    unfold log2
    rw [Real.log_div ha.ne' (neg_pos.mpr hτ).ne']
    ring
  have hL : (1 - ε) * log2 a + ε * log2 ((N - a) / d) = L := by
    dsimp [L]
    rw [hl]
    ring
  change _ = (1 - ε) * log2 I.card + ε * log2 ((N - I.card) / d) ∧
      _ = (1 - ε) * log2 I.card + ε * log2 ((N - I.card) / d) at hresult
  rw [hIc, hL] at hresult
  exact ⟨hθ, hneigh, hresult⟩

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

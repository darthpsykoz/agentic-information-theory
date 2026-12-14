import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.SchurRecurrence
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Sum

/-! The finite trace and rank certificate for the Schur-product code bound. -/

open scoped BigOperators Matrix Kronecker
open Matrix

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem trace_square_eigenvalues {G : Matrix α α ℝ} (hG : G.IsHermitian) :
    (G^2).trace = ∑ i, hG.eigenvalues i ^ 2 := by
  let U := hG.eigenvectorUnitary
  let D := Matrix.diagonal hG.eigenvalues
  have he : G = (U.val * D) * star U.val := by
    simpa only [U, D, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      Unitary.conjStarAlgAut_apply, Unitary.coe_star] using hG.spectral_theorem
  conv_lhs =>
    rw [he, Matrix.trace_mul_pow_comm, ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem U.prop, one_mul]
  simp [D, Matrix.diagonal_pow]

/-- Cauchy–Schwarz applied to the nonzero eigenvalues of a real symmetric
matrix, the trace inequality used in the paper's rank argument. -/
theorem trace_sq_le_rank_mul_trace_square {G : Matrix α α ℝ} (hG : G.IsHermitian) :
    G.trace ^ 2 ≤ (G.rank : ℝ) * (G^2).trace := by
  classical
  let s := Finset.univ.filter (fun i => hG.eigenvalues i ≠ 0)
  have hcard : G.rank = s.card := by
    rw [hG.rank_eq_card_non_zero_eigs]
    simp [s, Fintype.card_subtype]
  have hsum : (∑ i ∈ s, hG.eigenvalues i) = ∑ i, hG.eigenvalues i := by
    rw [show s = Finset.univ.filter (fun i => hG.eigenvalues i ≠ 0) from rfl, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : hG.eigenvalues i = 0 <;> simp [hi]
  have hsum₂ : (∑ i ∈ s, hG.eigenvalues i ^ 2) = ∑ i, hG.eigenvalues i ^ 2 := by
    rw [show s = Finset.univ.filter (fun i => hG.eigenvalues i ≠ 0) from rfl, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : hG.eigenvalues i = 0 <;> simp [hi]
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := hG.eigenvalues)
  rw [hsum, hsum₂, ← hcard] at h
  rw [hG.trace_eq_sum_eigenvalues, trace_square_eigenvalues hG]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using h

private theorem trace_square_entries {G : Matrix α α ℝ} (hG : G.IsHermitian) :
    (G^2).trace = ∑ i, ∑ j, G i j ^ 2 := by
  have he (i j) : G j i = G i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrArg (fun A : Matrix α α ℝ => A i j) hG
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, he]

/-- A finite rank lower bound from a normalized Schur inequality and uniform
upper bounds on the diagonal and off-diagonal coefficients. -/
theorem rank_bound_of_schur {T G : Matrix α α ℝ} {s d δ : ℝ} (hδ : 0 < δ)
    (hG : G.PosSemidef) (hdiag : ∀ i, G i i = 1)
    (hineq : (Matrix.hadamard T G - s • G).PosSemidef)
    (hTdiag : ∀ i, T i i-s ≤ d) (hToff : ∀ i j, i ≠ j → T i j-s ≤ -δ) :
    (Fintype.card α : ℝ) ≤ (1+d/δ) * G.rank := by
  classical
  let N : ℝ := Fintype.card α
  let Off : ℝ := ∑ i : α, ∑ j ∈ Finset.univ.erase i, G i j ^ 2
  let Gap := Matrix.hadamard T G - s • G
  have hP := (hineq.kronecker hG).submatrix (fun i => (i,i))
  change (Matrix.hadamard Gap G).PosSemidef at hP
  have hsum : 0 ≤ ∑ i, ∑ j, (T i j-s)*G i j^2 := by
    have h := hP.dotProduct_mulVec_nonneg (fun _ => 1)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Gap,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_one, one_mul] at h
    have he : (∑ i, ∑ j, (T i j-s)*G i j^2) = ∑ i, ∑ j, (T i j*G i j-s*G i j)*G i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rwa [he]
  have hrow (i : α) :
      (∑ j, (T i j-s)*G i j^2) ≤ d - δ*(∑ j ∈ Finset.univ.erase i, G i j ^ 2) := by
    have hoff : (∑ j ∈ Finset.univ.erase i, (T i j-s)*G i j^2) ≤
        ∑ j ∈ Finset.univ.erase i, (-δ)*G i j^2 :=
      Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hToff i j (Finset.mem_erase.mp hj).1.symm) (sq_nonneg _)
    rw [← Finset.mul_sum] at hoff
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag i, one_pow, mul_one]
    linarith only [hoff, hTdiag i]
  have hupper := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset α)) => hrow i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hupper
  have hOff : δ*Off ≤ N*d := by linarith only [hsum, hupper]
  have htrace : (G^2).trace = N+Off := by
    rw [trace_square_entries hG.isHermitian]
    have he (i : α) : (∑ j, G i j ^ 2) = (∑ j ∈ Finset.univ.erase i, G i j ^ 2) + 1 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag i, one_pow]
    simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact add_comm _ _
  have hT : (G^2).trace ≤ (1+d/δ)*N := by
    have hd : Off ≤ N*d/δ := (le_div_iff₀ hδ).2 (by simpa [mul_comm] using hOff)
    rw [htrace]
    calc
      _ ≤ N + N*d/δ := add_le_add_right hd N
      _ = _ := by ring
  have htraceG : G.trace = N := by simp [Matrix.trace, Matrix.diag, hdiag, N, nsmul_eq_mul]
  have hr := (trace_sq_le_rank_mul_trace_square hG.isHermitian).trans
    (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg G.rank))
  rw [htraceG] at hr
  change N ≤ (1+d/δ) * (G.rank : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  rcases hN.eq_or_lt with hzero | hpos
  · have hcard : Fintype.card α = 0 := by
      change (0 : ℝ) = (Fintype.card α : ℝ) at hzero
      exact_mod_cast hzero.symm
    have hrank : G.rank = 0 := Nat.eq_zero_of_le_zero (by simpa only [hcard] using G.rank_le_card_width)
    simp [hzero.symm, hrank]
  · apply (mul_le_mul_iff_of_pos_right hpos).mp
    calc
      _ = N^2 := by ring
      _ ≤ _ := hr
      _ = _ := by ring


/-- Normalize the strictly positive diagonal of F to ones. Schur
multiplication by T commutes with this diagonal conjugation. -/
theorem rank_bound_for_schur_witness {T F : Matrix α α ℝ} {s d δ : ℝ}
    (hδ : 0 < δ) (hF : F.PosSemidef) (hdiag : ∀ i, 0 < F i i)
    (hineq : (Matrix.hadamard T F - s • F).PosSemidef)
    (hTdiag : ∀ i, T i i-s ≤ d) (hToff : ∀ i j, i ≠ j → T i j-s ≤ -δ) :
    (Fintype.card α : ℝ) ≤ (1+d/δ) * F.rank := by
  let k (i : α) := (Real.sqrt (F i i))⁻¹
  let D := Matrix.diagonal k
  let G := D * F * D
  have hD : Dᴴ = D := by simp [D]
  have hG : G.PosSemidef := by
    have h := hF.conjTranspose_mul_mul_same D
    rwa [hD] at h
  have hsqrt (i : α) : 0 < Real.sqrt (F i i) := Real.sqrt_pos.mpr (hdiag i)
  have hGdiag (i : α) : G i i = 1 := by
    simp only [G, D, Matrix.mul_diagonal, Matrix.diagonal_mul, k]
    have hh : (Real.sqrt (F i i))^2 = F i i := Real.sq_sqrt (hdiag i).le
    field_simp [(hsqrt i).ne']
    exact hh.symm
  have he : Matrix.hadamard T G - s • G = D * (Matrix.hadamard T F - s • F) * D := by
    ext i j
    simp only [G, D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.hadamard_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
    ring
  have hineqG : (Matrix.hadamard T G - s • G).PosSemidef := by
    have h := hineq.conjTranspose_mul_mul_same D
    rwa [hD, ← he] at h
  have hdet : D.det ≠ 0 := by
    rw [show D = Matrix.diagonal k from rfl, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    exact fun i _ => inv_ne_zero (hsqrt i).ne'
  have hrank : G.rank = F.rank := by
    dsimp [G]
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hdet, Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hdet]
  rw [← hrank]
  exact rank_bound_of_schur hδ hG hGdiag hineqG hTdiag hToff


/-- The four-letter Hamming-ball volume bound in Step 6, from the binomial
theorem with τ = x/(3(1-x)). -/
theorem four_hash_ball_rank_bound {n κ : ℕ} {x : ℝ} (hx₀ : 0 < x) (hx : x < 3/4)
    (hκ : (κ : ℝ) ≤ x * n) :
    (∑ j ∈ Finset.range (κ+1), (n.choose j : ℝ)*3^j) ≤
      (2 : ℝ) ^ ((n : ℝ) * (InfoTheory.binaryEntropy x + x * InfoTheory.log2 3)) := by
  let t := x/(3*(1-x))
  have hx₁ : 0 < 1-x := by linarith
  have ht₀ : 0 < t := div_pos hx₀ (mul_pos (by norm_num) hx₁)
  have ht : t ≤ 1 := (div_le_one (mul_pos (by norm_num) hx₁)).mpr (by linarith)
  have hκn : κ ≤ n := by
    have h : (κ : ℝ) ≤ n := hκ.trans (by nlinarith only [mul_nonneg hx₁.le (Nat.cast_nonneg n)])
    exact_mod_cast h
  have hmul :
      (∑ j ∈ Finset.range (κ+1), (n.choose j : ℝ)*3^j) * t^(x*n) ≤ (1+3*t)^n := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ j ∈ Finset.range (κ+1), (n.choose j : ℝ)*(3*t)^j := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [mul_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        have hjκ : j ≤ κ := by have := Finset.mem_range.mp hj; omega
        have hjn : (j : ℝ) ≤ x*n := (by exact_mod_cast hjκ : (j : ℝ) ≤ κ).trans hκ
        have he := Real.rpow_le_rpow_of_exponent_ge ht₀ ht hjn
        rwa [Real.rpow_natCast] at he
      _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*(3*t)^j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hκn))
          (fun j _ _ => by positivity)
      _ = _ := by
        rw [add_comm (1 : ℝ) (3*t), add_pow]
        simp [mul_comm]
  refine ((le_div_iff₀ (Real.rpow_pos_of_pos ht₀ _)).2 hmul).trans_eq ?_
  have htform : 1+3*t = (1-x)⁻¹ := by dsimp [t]; field_simp [hx₁.ne']; ring
  have hbase : 0 < 1+3*t := by positivity
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
  rw [Real.log_div (by positivity) (Real.rpow_pos_of_pos ht₀ _).ne', Real.log_pow,
    Real.log_rpow ht₀, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    htform, Real.log_inv]
  have hlogt : Real.log t = Real.log x - (Real.log 3 + Real.log (1-x)) := by
    unfold t
    rw [Real.log_div hx₀.ne' (by positivity), Real.log_mul (by norm_num) hx₁.ne']
  rw [hlogt]
  unfold InfoTheory.binaryEntropy InfoTheory.negPLogP InfoTheory.log2
  simp only [ite_eq_right hx₀.not_ge, ite_eq_right hx₁.not_ge]
  field_simp [(Real.log_pos one_lt_two).ne']
  <;> ring


/-- The finite size bound from Steps 5–6, given a window witness and the
coefficient bounds at the chosen codewords. -/
theorem four_hash_rank_certificate {n κ : ℕ} (hn : 0 < n) {x lam δ : ℝ}
    (hx₀ : 0 < x) (hx : x < 3/4) (hκ : (κ : ℝ) ≤ x*n) (hδ : 0 < δ)
    {T F : Matrix α α ℝ} (hF : F.PosSemidef) (hdiag : ∀ i, 0 < F i i)
    (hwindow : (Matrix.hadamard T F - ((n : ℝ)*lam) • F).PosSemidef)
    (hTdiag : ∀ i, T i i-(n : ℝ)*lam ≤ 4*(n : ℝ))
    (hToff : ∀ i j, i ≠ j → T i j-(n : ℝ)*lam ≤ -((n : ℝ)*δ/2))
    (hRank : (F.rank : ℝ) ≤ ∑ j ∈ Finset.range (κ+1), (n.choose j : ℝ)*3^j) :
    (Fintype.card α : ℝ) ≤
      (1+8/δ) * (2 : ℝ) ^ ((n : ℝ) * (InfoTheory.binaryEntropy x + x*InfoTheory.log2 3)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := rank_bound_for_schur_witness (half_pos (mul_pos hn' hδ))
    hF hdiag hwindow hTdiag hToff
  have he : 1 + 4*(n : ℝ)/((n : ℝ)*δ/2) = 1+8/δ := by
    field_simp [hn'.ne', hδ.ne']
    <;> ring
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (hRank.trans (four_hash_ball_rank_bound hx₀ hx hκ)) (by positivity))

end InfoTheory.PaperProofs.PerfectHashingSphericalBound

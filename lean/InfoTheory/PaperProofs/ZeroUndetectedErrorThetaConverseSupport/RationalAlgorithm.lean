import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.RationalComparisons
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.RationalFeasibility
import Mathlib.Data.Rat.Encodable

/-! A terminating search for two rational certificates bounding the theta converse. -/

open InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y : Type*} [Fintype X] [Fintype Y] [Encodable X] [Encodable Y]
variable [DecidableEq X] [DecidableEq Y]

/-- Two bounds in bits, a primal matrix, a dual matrix, and rational dual row lower bounds. -/
abbrev RationalDMC.Bracket (Q : RationalDMC X Y) :=
  (ℚ × ℚ) × Q.CertificateMatrix × Q.CertificateMatrix × (X → ℚ)

/-- Every comparison in the certificate search is a finite rational comparison. -/
def RationalDMC.checkBracket (Q : RationalDMC X Y) (ε : ℚ) (B : Q.Bracket) : Bool :=
  let ((L, U), P, D, b) := B
  Q.checkTheta true P && Q.checkTheta false D && decide (U - L < ε) &&
    decide (∀ x, (∏ y, (if 0 < Q.table x y then Q.table x y / Q.weight P x y else 1) ^
      transitionNumerator Q.table x y) ^ U.den ≤ (2 : ℚ) ^ (U.num * (transitionDenominator Q.table : ℤ))) &&
    decide (∀ x, 0 ≤ b x ∧ b x ^ transitionDenominator Q.table ≤
      ∏ y, Q.weight D x y ^ transitionNumerator Q.table x y) &&
    decide (0 < ∑ x, b x) && decide ((2 : ℚ) ^ L.num ≤ (∑ x, b x) ^ L.den)

private theorem witnessCost_le_of_forall_rowCost [Nonempty X] (W : DMC X Y) (w : Supp W → ℝ)
    {u : ℝ} (h : ∀ x, rowCost W w x ≤ u) : witnessCost W w ≤ u :=
  csSup_le (Set.range_nonempty _) (fun _ ⟨x, hx⟩ => hx ▸ h x)

/-- An accepted certificate brackets the actual theta converse. -/
theorem RationalDMC.checkBracket_bounds [Nonempty X] (Q : RationalDMC X Y) (ε : ℚ)
    (B : Q.Bracket) (hB : Q.checkBracket ε B = true) :
    (B.1.1 : ℝ) ≤ thetaCirc Q.toDMC ∧ thetaCirc Q.toDMC ≤ (B.1.2 : ℝ) ∧ B.1.2 - B.1.1 < ε := by
  rcases B with ⟨⟨L, U⟩, P, D, b⟩
  simp only [RationalDMC.checkBracket, Bool.and_eq_true, decide_eq_true_eq] at hB
  rcases hB with ⟨⟨⟨⟨⟨⟨hP, hD⟩, hε⟩, hUp⟩, hLow⟩, hbpos⟩, hL⟩
  simp only
  obtain ⟨hPbody, hPpos⟩ := (Q.checkTheta_iff true P).mp hP
  obtain ⟨hDbody, hDpos⟩ := (Q.checkTheta_iff false D).mp hD
  let wP (s : Supp Q.toDMC) : ℝ := Q.realMatrix P (some s) (some s)
  let wD (s : Supp Q.toDMC) : ℝ := Q.realMatrix D (some s) (some s)
  have hwp (s : Supp Q.toDMC) : 0 < wP s := hPpos.diag_pos
  have hwd (s : Supp Q.toDMC) : 0 < wD s := hDpos.diag_pos
  have hprimal : ∀ x, rowCost Q.toDMC wP x ≤ (U : ℝ) := fun x =>
    (rowCost_le_iff_rational Q.toDMC Q.table (fun _ _ => rfl) wP x (Q.weight P x)
      (Q.cast_weight P x) hwp U).mpr (hUp x)
  have hdual : ∀ x, (b x : ℝ) ≤ rowGeom Q.toDMC wD x := fun x =>
    (rowGeom_ge_iff_rational Q.toDMC Q.table (fun _ _ => rfl) wD x (Q.weight D x)
      (Q.cast_weight D x) hwd (b x) (hLow x).1).mpr (hLow x).2
  have hsum : (↑(∑ x, b x) : ℝ) ≤ ∑ x, rowGeom Q.toDMC wD x := by
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum fun x _ => hdual x
  have hLf := (log2_rational_ge_iff (∑ x, b x) L hbpos).mpr hL
  have hbpos' : (0 : ℝ) < ↑(∑ x, b x) := by exact_mod_cast hbpos
  have hlog := div_le_div_of_nonneg_right (Real.log_le_log hbpos' hsum) (Real.log_nonneg one_le_two)
  obtain ⟨u, _, humax, huval⟩ := thetaCircDual_attained Q.toDMC
  have hmax := humax wD ⟨_,hDbody,fun _ => rfl⟩
  have hlogmax := div_le_div_of_nonneg_right
    (Real.log_le_log (hbpos'.trans_le hsum) hmax) (Real.log_nonneg one_le_two)
  refine ⟨?_, ?_, hε⟩
  · rw [thetaCirc_eq_thetaCircDual, huval]
    exact hLf.trans (hlog.trans hlogmax)
  · exact (thetaCirc_le_witnessCost Q.toDMC ⟨_,hPbody,fun _ => rfl⟩ hwp).trans
      (witnessCost_le_of_forall_rowCost _ _ hprimal)

private theorem log2_pow_inverse {a : ℝ} (ha : 0 < a) : (2 : ℝ) ^ log2 a = a := by
  rw [log2, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', Real.exp_log ha]

private theorem exists_rational_row_bounds [Nonempty X] (g : X → ℝ) (hg : ∀ x, 0 < g x)
    {a : ℝ} (h : a < ∑ x, g x) :
    ∃ b : X → ℚ, (∀ x, 0 < b x ∧ (b x : ℝ) ≤ g x) ∧ a < ((∑ x, b x : ℚ) : ℝ) := by
  let N : ℝ := Fintype.card X
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let δ := ((∑ x, g x) - a) / (2 * N)
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by positivity)
  have hi (x : X) : max 0 (g x - δ) < g x := max_lt (hg x) (sub_lt_self _ hδ)
  choose b hb₁ hb₂ using fun x => exists_rat_btwn (hi x)
  refine ⟨b, fun x => ⟨?_, (hb₂ x).le⟩, ?_⟩
  · exact_mod_cast (le_max_left 0 (g x - δ)).trans_lt (hb₁ x)
  · rw [Rat.cast_sum]
    have hc := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset X)) Finset.univ_nonempty
      (fun x _ => (le_max_right 0 (g x - δ)).trans_lt (hb₁ x))
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hc
    change (∑ x, g x) - N * δ < ∑ x, (b x : ℝ) at hc
    have hrel : N * δ = ((∑ x, g x) - a) / 2 := by dsimp [δ]; field_simp
    rw [hrel] at hc
    linarith

/-- The rational certificate search succeeds at any positive rational precision. -/
theorem RationalDMC.exists_bracket [Nonempty X] (Q : RationalDMC X Y) (ε : ℚ) (hε : 0 < ε) :
    ∃ B, Q.checkBracket ε B = true := by
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨L₀,U,P₀,D₀,hPbody,hPpos,hDbody,hDpos,hL₀,_,_,hU,hgap⟩ :=
    rational_thetaCirc_brackets Q.toDMC (half_pos hε')
  obtain ⟨L,hLlo,hLhi⟩ := exists_rat_btwn
    (show (U:ℝ) - ε < L₀ by linarith)
  let P := Q.rationalMatrix P₀
  let D := Q.rationalMatrix D₀
  let wP (s : Supp Q.toDMC) : ℝ := Q.realMatrix P (some s) (some s)
  let wD (s : Supp Q.toDMC) : ℝ := Q.realMatrix D (some s) (some s)
  have hPeq : Q.realMatrix P = P₀.map fun q => (q : ℝ) := Q.real_rationalMatrix P₀
  have hDeq : Q.realMatrix D = D₀.map fun q => (q : ℝ) := Q.real_rationalMatrix D₀
  have hwP : wP = rationalThetaDiagonal P₀ := by funext s; simp [wP, hPeq, rationalThetaDiagonal]
  have hwD : wD = rationalThetaDiagonal D₀ := by funext s; simp [wD, hDeq, rationalThetaDiagonal]
  have hwp (s : Supp Q.toDMC) : 0 < wP s := by rw [hwP]; exact hPpos.diag_pos
  have hwd (s : Supp Q.toDMC) : 0 < wD s := by rw [hwD]; exact hDpos.diag_pos
  have hpowpos : 0 < (2 : ℝ) ^ (L : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow : (2 : ℝ) ^ (L : ℝ) < ∑ x, rowGeom Q.toDMC wD x := by
    have hg : 0 < ∑ x, rowGeom Q.toDMC wD x :=
      Finset.sum_pos (fun x _ => rowGeom_pos _ hwd x) Finset.univ_nonempty
    have hLt : (L : ℝ) < log2 (∑ x, rowGeom Q.toDMC wD x) := by
      rw [hwD]
      exact hLhi.trans_le hL₀
    simpa only [log2_pow_inverse hg] using
      (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)) hLt
  obtain ⟨b, hb, hbsum⟩ := exists_rational_row_bounds _ (rowGeom_pos _ hwd) hpow
  have hbsumPos : 0 < ∑ x, b x := by exact_mod_cast hpowpos.trans hbsum
  have hlogs : (L : ℝ) ≤ log2 ((∑ x, b x : ℚ) : ℝ) := by
    apply (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).le_iff_le.mp
    rw [log2_pow_inverse (by exact_mod_cast hbsumPos)]
    exact hbsum.le
  refine ⟨⟨⟨L,U⟩,P,D,b⟩, ?_⟩
  simp only [RationalDMC.checkBracket, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hbsumPos⟩,
    (log2_rational_ge_iff _ _ hbsumPos).mp hlogs⟩
  · exact (Q.checkTheta_iff true P).mpr (by simpa [hPeq] using And.intro hPbody hPpos)
  · exact (Q.checkTheta_iff false D).mpr (by simpa [hDeq] using And.intro hDbody hDpos)
  · exact_mod_cast (show (U:ℝ) - L < ε by linarith)
  · intro x
    apply (rowCost_le_iff_rational Q.toDMC Q.table (fun _ _ => rfl) wP x (Q.weight P x)
      (Q.cast_weight P x) hwp U).mp
    rw [hwP]
    exact (rowCost_le_witnessCost _ _ _).trans hU
  · intro x
    exact ⟨(hb x).1.le, (rowGeom_ge_iff_rational Q.toDMC Q.table (fun _ _ => rfl) wD x
      (Q.weight D x) (Q.cast_weight D x) hwd (b x) (hb x).1.le).mp (hb x).2⟩

private instance (Q : RationalDMC X Y) : Encodable Q.CertificateMatrix :=
  inferInstanceAs (Encodable (Option Q.Support → Option Q.Support → ℚ))

private def RationalDMC.checkIndex (Q : RationalDMC X Y) (ε : ℚ) (i : ℕ) : Bool :=
  match Encodable.decode (α := Q.Bracket) i with
  | some B => Q.checkBracket ε B
  | none => false

private theorem RationalDMC.exists_index [Nonempty X] (Q : RationalDMC X Y) (ε : ℚ) (hε : 0 < ε) :
    ∃ i, Q.checkIndex ε i = true := by
  obtain ⟨B,hB⟩ := Q.exists_bracket ε hε
  exact ⟨Encodable.encode B, by simpa [RationalDMC.checkIndex] using hB⟩

/-- Uniform rational approximation by enumerating certificates and stopping at a valid bracket. -/
def RationalDMC.thetaCircRationalBounds [Nonempty X] (Q : RationalDMC X Y) (ε : ℚ)
    (hε : 0 < ε) : ℚ × ℚ :=
  let i := Nat.find (Q.exists_index ε hε)
  ((Encodable.decode (α := Q.Bracket) i).map Prod.fst).getD (0, 0)

/-- The output contains the actual SDP value in a rational interval of the requested width. -/
theorem RationalDMC.thetaCircRationalBounds_spec [Nonempty X] (Q : RationalDMC X Y) (ε : ℚ)
    (hε : 0 < ε) :
    let (L, U) := Q.thetaCircRationalBounds ε hε
    (L : ℝ) ≤ thetaCirc Q.toDMC ∧ thetaCirc Q.toDMC ≤ (U : ℝ) ∧ U - L < ε := by
  let i := Nat.find (Q.exists_index ε hε)
  have hi : Q.checkIndex ε i = true := Nat.find_spec (Q.exists_index ε hε)
  cases h : Encodable.decode (α := Q.Bracket) i with
  | none => simp [RationalDMC.checkIndex, h] at hi
  | some B =>
    have hB : Q.checkBracket ε B = true := by simpa [RationalDMC.checkIndex, h] using hi
    simpa [RationalDMC.thetaCircRationalBounds, ← show i = Nat.find (Q.exists_index ε hε) from rfl, h]
      using Q.checkBracket_bounds ε B hB

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

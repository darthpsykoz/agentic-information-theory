import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalReconstruction

/-! The finite weight-enumerator bound from compression and majority reconstruction. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Word (m : ℕ) := Point m → ZMod 2

/-- The number of actual Reed–Muller codewords with Hamming weight at most `w`. -/
noncomputable def rmLowWeightCount (m r w : ℕ) : ℕ :=
  Nat.card {f : reedMullerCode m r // rmWordWeight f.val ≤ w}

/-- The low-weight set is nonempty because it always contains the zero word. -/
theorem rmLowWeightCount_pos (m r w : ℕ) : 0 < rmLowWeightCount m r w := by
  classical
  letI : Nonempty {f : reedMullerCode m r // rmWordWeight f.val ≤ w} := ⟨⟨0, by simp [rmWordWeight]⟩⟩
  exact Nat.card_pos

private theorem rm_code_card_le_pow_binomial (m r : ℕ) :
    Nat.card (reedMullerCode m r) ≤ 2 ^ (∑ j ∈ range (r + 1), m.choose j) := by
  classical
  let B := (Module.finBasis (ZMod 2) (reedMullerCode m r)).equivFun.toEquiv
  rw [Nat.card_congr B, Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card, Nat.card_fin]
  exact Nat.pow_le_pow_right (by decide) (rm_finrank_le_binomial_sum m r)

/-- The finite directional encoding bound with `4m+1` frames. Each frame is
specified by at most `m*t` bits and its compressed derivative by at most the
binomial number of monomials of the smaller code. -/
theorem rm_low_weight_card_le_directional {d t s : ℕ} (hd : 3 ≤ d) :
    rmLowWeightCount (d+t) (s+t) (2 ^ (d-3)) ≤
      2 ^ ((4*(d+t)+1) * ((d+t)*t + ∑ j ∈ range (s+1), d.choose j)) := by
  classical
  let m := d+t
  let M := 4*m+1
  let A := DirectionalFrame m t × reedMullerCode d s
  let L := {f : reedMullerCode m (s+t) // rmWordWeight f.val ≤ 2 ^ (d-3)}
  let dec (a : Fin M → A) : Word m :=
    derivativeMajority (fun i x => (a i).2.val (derivativeQuotient (a i).1 x))
  have hSurj (f : L) : ∃ a : Fin M → A, dec a = f.val.val := by
    have hM : t+3 ≤ m := by dsimp [m]; omega
    have hw : rmWordWeight f.val.val ≤ 2 ^ (m-(t+3)) := by
      have h : m - (t + 3) = d - 3 := by dsimp [m]; omega
      rw [h]
      exact f.property
    obtain ⟨a,ha⟩ := low_weight_derivative_majority f.val.val hM hw
    have hSmall (i : Fin M) := sampledDerivative_compress (a i) f.val
    let enc (i : Fin M) : A := (a i, (hSmall i).choose)
    refine ⟨enc, ?_⟩
    have he (i : Fin M) : sampledDerivative (a i) f.val.val = fun x => (enc i).2.val (derivativeQuotient (enc i).1 x) :=
      (hSmall i).choose_spec
    unfold dec
    rw [show (fun i x => (enc i).2.val (derivativeQuotient (enc i).1 x)) =
      (fun i => sampledDerivative (a i) f.val.val) from funext (fun i => (he i).symm)]
    exact ha
  let enc (f : L) := (hSurj f).choose
  have hEnc : Function.Injective enc := by
    intro a b h
    have ha := (hSurj a).choose_spec
    have hb := (hSurj b).choose_spec
    change dec (enc a) = a.val.val at ha
    change dec (enc b) = b.val.val at hb
    rw [h] at ha
    exact Subtype.ext (Subtype.ext (ha.symm.trans hb))
  have hCard : Nat.card L ≤ Nat.card A ^ M := by
    simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective enc hEnc
  have hA : Nat.card A ≤ 2 ^ (m*t + ∑ j ∈ range (s+1), d.choose j) := by
    rw [Nat.card_prod, pow_add, Nat.card_eq_fintype_card (α := DirectionalFrame m t)]
    exact Nat.mul_le_mul (directionalFrame_card_le m t) (rm_code_card_le_pow_binomial d s)
  change Nat.card L ≤ 2 ^ (M * (m*t + ∑ j ∈ range (s+1), d.choose j))
  exact hCard.trans ((Nat.pow_le_pow_left hA M).trans_eq (by rw [← pow_mul, Nat.mul_comm]))

/-- The finite logarithmic form of the paper's counting argument, before
estimating the binomial sum. -/
theorem rm_low_weight_log_le_directional {m r ell : ℕ} (hEll₀ : 3 ≤ ell) (hEll₁ : ell ≤ r) (hr : r ≤ m) :
    log2 (rmLowWeightCount m r (2 ^ (m-ell)) : ℝ) ≤
      (4*(m : ℝ)+1) * ((m : ℝ)^2 + ∑ j ∈ range (r-(ell-3)+1), ((m-(ell-3)).choose j : ℝ)) := by
  classical
  let t := ell-3
  let d := m-t
  let s := r-t
  have ht : t ≤ m := by dsimp [t]; omega
  have hd : 3 ≤ d := by dsimp [d,t]; omega
  have hdt : d+t = m := Nat.sub_add_cancel ht
  have hst : s+t = r := Nat.sub_add_cancel (by dsimp [t]; omega)
  have hD : d-3 = m-ell := by dsimp [d,t]; omega
  have hC := rm_low_weight_card_le_directional (d := d) (t := t) (s := s) hd
  rw [hdt, hst, hD] at hC
  have hPos : 0 < (rmLowWeightCount m r (2 ^ (m-ell)) : ℝ) := by exact_mod_cast rmLowWeightCount_pos m r _
  have hLog := Real.log_le_log hPos (show (rmLowWeightCount m r (2 ^ (m-ell)) : ℝ) ≤
      (2 : ℝ) ^ ((4*m+1) * (m*t + ∑ j ∈ range (s+1), d.choose j)) by exact_mod_cast hC)
  rw [Real.log_pow] at hLog
  have hh : log2 (rmLowWeightCount m r (2 ^ (m-ell)) : ℝ) ≤
      (((4*m+1) * (m*t + ∑ j ∈ range (s+1), d.choose j) : ℕ) : ℝ) := by
    unfold log2
    exact (div_le_iff₀ (Real.log_pos (by norm_num))).mpr hLog
  push_cast at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine add_le_add ?_ le_rfl
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)

run_cmd do
  for result in #[``rmLowWeightCount_pos, ``rm_low_weight_card_le_directional, ``rm_low_weight_log_le_directional] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc

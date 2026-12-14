import InfoTheory.Known.Entropy
import InfoTheory.PaperProofs.QubitRepetition
import InfoTheory.PaperProofs.DsbsBergerTungSumRateGap

/-! The repetition-code coherent information and rate for the biased Pauli family. -/

open scoped BigOperators Matrix ComplexOrder
open Matrix
open InfoTheory

namespace InfoTheory.PaperProofs.QubitUniformHorizonSharp

open QubitRepetition
open Known.Certificates.QuantumCapacitySingleLetter

/-- The Hadamard transformation from computational coordinates to the X basis. -/
noncomputable def hadamardQubit : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ)

private theorem hadamardQubit_star : hadamardQubitᴴ = hadamardQubit := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamardQubit, Matrix.conjTranspose_apply]

private theorem hadamard_coefficient_sq : (((Real.sqrt 2 : ℝ) : ℂ)^2)⁻¹ * 2 = 1 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem hadamardQubit_sq : hadamardQubit * hadamardQubit = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamardQubit, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul] <;>
    ring_nf <;> norm_num [hadamard_coefficient_sq]

/-- Tensor power of the Hadamard basis transformation. -/
noncomputable def hadamardWords (n : ℕ) : Matrix (Fin (2^n)) (Fin (2^n)) ℂ :=
  kronPowerMat n (fun _ => hadamardQubit)

private theorem hadamardWords_star (n : ℕ) : (hadamardWords n)ᴴ = hadamardWords n := by
  simp [hadamardWords, kronPowerMat_conjTranspose, hadamardQubit_star]

private theorem hadamardWords_sq (n : ℕ) : hadamardWords n * hadamardWords n = 1 := by
  simp [hadamardWords, kronPowerMat_mul, hadamardQubit_sq, kronPowerMat_one]

private theorem conjugated_product {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : U * U = 1)
    (A M B : Matrix (Fin n) (Fin n) ℂ) :
    (U*A*U) * (U*M*U) * (U*B*U) = U*(A*M*B)*U := by
  calc
    _ = U*A*(U*U)*M*(U*U)*B*U := by noncomm_ring
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_one]; noncomm_ring

/-- The manuscript's repetition state in computational coordinates. The
Hadamard basis maps the two constant words to the all-plus and all-minus words. -/
noncomputable def xRepetitionState (n : ℕ) : DensityMatrix (2^n) where
  mat := hadamardWords n * (repetitionState n).mat * hadamardWords n
  posSemidef := by
    simpa only [hadamardWords_star] using
      (repetitionState n).posSemidef.mul_mul_conjTranspose_same (hadamardWords n)
  trace_one := by
    rw [Matrix.trace_mul_cycle, hadamardWords_sq, Matrix.one_mul, (repetitionState n).trace_one]

/-- Tensor product of the one-qubit plus or minus ket, indexed by binary words. -/
noncomputable def constantXWord (n : ℕ) (b : Bool) (i : Fin (2^n)) : ℂ :=
  hadamardWords n i (wordIndex n (fun _ => b))

theorem constantXWord_apply (n : ℕ) (b : Bool) (w : Fin n → Bool) :
    constantXWord n b (wordIndex n w) =
      ∏ k, hadamardQubit (finTwoEquiv.symm (w k)) (finTwoEquiv.symm b) :=
  kronPower_entry n _ _ _

/-- The X-basis repetition input is the fair mixture of the two product kets. -/
theorem xRepetitionState_mat (n : ℕ) (i j : Fin (2^n)) :
    (xRepetitionState n).mat i j =
      ∑ b : Bool, (1/2 : ℂ) * constantXWord n b i * star (constantXWord n b j) := by
  change (hadamardWords n * (repetitionState n).mat * hadamardWords n) i j = _
  nth_rw 2 [← hadamardWords_star n]
  rw [Matrix.mul_apply]
  simp only [repetitionState, mul_diagonal, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, constantXWord]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Conjugating every Kraus matrix by H changes both input and output coordinates. -/
noncomputable def hadamardConjugate (N : QuantumChannel 2 2) : QuantumChannel 2 2 where
  numKraus := N.numKraus
  kraus a := hadamardQubit * N.kraus a * hadamardQubit
  tracePreserving := by
    have he (a : Fin N.numKraus) :
        (hadamardQubit * N.kraus a * hadamardQubit)ᴴ *
          (hadamardQubit * N.kraus a * hadamardQubit) =
        hadamardQubit * ((N.kraus a)ᴴ * N.kraus a) * hadamardQubit := by
      simp only [conjTranspose_mul, hadamardQubit_star]
      calc
        _ = hadamardQubit * (N.kraus a)ᴴ * (hadamardQubit * hadamardQubit) *
            N.kraus a * hadamardQubit := by noncomm_ring
        _ = _ := by rw [hadamardQubit_sq]; noncomm_ring
    simp_rw [he, ← Matrix.sum_mul, ← Matrix.mul_sum, N.tracePreserving, Matrix.mul_one,
      hadamardQubit_sq]

private theorem hadamard_kraus_words (N : QuantumChannel 2 2) (n : ℕ)
    (a : Fin n → Fin N.numKraus) :
    kronPowerMat n (fun i => (hadamardConjugate N).kraus (a i)) =
      hadamardWords n * kronPowerMat n (fun i => N.kraus (a i)) * hadamardWords n := by
  simp [hadamardWords, hadamardConjugate, kronPowerMat_mul]

private theorem hadamard_power_apply (N : QuantumChannel 2 2) (n : ℕ)
    (R : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) :
    channelPowerApply (hadamardConjugate N) n (hadamardWords n * R * hadamardWords n) =
      hadamardWords n * channelPowerApply N n R * hadamardWords n := by
  unfold channelPowerApply
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  let a' : Fin n → Fin N.numKraus := a
  let K := kronPowerMat n (fun i => N.kraus (a' i))
  change (kronPowerMat n (fun i => (hadamardConjugate N).kraus (a' i))) *
    (hadamardWords n * R * hadamardWords n) *
      (kronPowerMat n (fun i => (hadamardConjugate N).kraus (a' i)))ᴴ =
        hadamardWords n * (K*R*Kᴴ) * hadamardWords n
  rw [hadamard_kraus_words N n a', conjTranspose_mul, conjTranspose_mul, hadamardWords_star]
  have he (B : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) :
      hadamardWords n * (B * hadamardWords n) = (hadamardWords n * B) * hadamardWords n :=
    (Matrix.mul_assoc _ _ _).symm
  rw [he]
  exact conjugated_product (hadamardWords_sq n) _ _ _

private theorem hadamard_power_compApply (N : QuantumChannel 2 2) (n : ℕ)
    (R : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) :
    channelPowerCompApply (hadamardConjugate N) n (hadamardWords n * R * hadamardWords n) =
      channelPowerCompApply N n R := by
  ext a b
  let digit (x : Fin (N.numKraus^n)) (i : Fin n) : Fin N.numKraus :=
    ⟨(x.1 / N.numKraus ^ i.1) % N.numKraus, by
      by_cases h : N.numKraus = 0
      · have h0 : N.numKraus^n = 0 := by
          cases n with
          | zero => exact Fin.elim0 i
          | succ m => rw [h, zero_pow (Nat.succ_ne_zero m)]
        exact absurd (lt_of_lt_of_eq x.2 h0) (Nat.not_lt_zero _)
      · exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
  let a' : Fin (N.numKraus^n) := a
  let b' : Fin (N.numKraus^n) := b
  let A := kronPowerMat n (fun i => N.kraus (digit a' i))
  let B := kronPowerMat n (fun i => N.kraus (digit b' i))
  change (kronPowerMat n (fun i => (hadamardConjugate N).kraus (digit a' i)) *
    (hadamardWords n * R * hadamardWords n) *
    (kronPowerMat n (fun i => (hadamardConjugate N).kraus (digit b' i)))ᴴ).trace =
    (A * R * Bᴴ).trace
  rw [hadamard_kraus_words N n (digit a'), hadamard_kraus_words N n (digit b'),
    conjTranspose_mul, conjTranspose_mul, hadamardWords_star]
  change ((hadamardWords n*A*hadamardWords n) *
    (hadamardWords n*R*hadamardWords n) *
    (hadamardWords n * (Bᴴ * hadamardWords n))).trace = _
  rw [← Matrix.mul_assoc (hadamardWords n) Bᴴ (hadamardWords n),
    conjugated_product (hadamardWords_sq n), Matrix.trace_mul_cycle, hadamardWords_sq, Matrix.one_mul]

/-- The coherent information of the X-basis witness is the coherent information
of the constant-word witness in the conjugated representation. -/
theorem coherentInfo_xRepetition (N : QuantumChannel 2 2) (n : ℕ) :
    coherentInfoN (hadamardConjugate N) n (xRepetitionState n) =
      coherentInfoN N n (repetitionState n) := by
  unfold coherentInfoN
  rw [show (xRepetitionState n).mat = hadamardWords n * (repetitionState n).mat * hadamardWords n from rfl,
    hadamard_power_apply, hadamard_power_compApply]
  have hu : (hadamardWords n)ᴴ * hadamardWords n = 1 := by rw [hadamardWords_star, hadamardWords_sq]
  have he := Bridge.matEntropy_unitary_conj _ hu (channelPowerApply N n (repetitionState n).mat)
  rw [hadamardWords_star] at he
  rw [he]
  rfl

/-- The channel with physical bit-flip probability q and dephasing probability p. -/
noncomputable def biasedPauli (p q : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : QuantumChannel 2 2 :=
  hadamardConjugate (independentFlipChannel p q hp₀ hp₁ hq₀ hq₁)


private def pauliPower (P : Matrix (Fin 2) (Fin 2) ℂ) (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b then P else 1

private theorem hadamard_swaps_X : hadamardQubit * pauliX * hadamardQubit = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamardQubit, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul] <;>
    ring_nf <;> norm_num [hadamard_coefficient_sq]

private theorem hadamard_swaps_Z : hadamardQubit * pauliZ * hadamardQubit = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamardQubit, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul] <;>
    ring_nf <;> norm_num [hadamard_coefficient_sq]

private theorem flipKraus_factor (p q : ℝ) (a b : Bool) :
    flipKraus p q (a,b) =
      ((Real.sqrt (noiseBit p a) * Real.sqrt (noiseBit q b) : ℝ) : ℂ) •
        (pauliPower pauliX a * pauliPower pauliZ b) := by
  cases a <;> cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [flipKraus, noiseBit, finTwoEquiv, pauliPower, pauliX, pauliZ, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]

private theorem rotatedKraus_factor (p q : ℝ) (a b : Bool) :
    hadamardQubit * flipKraus p q (a,b) * hadamardQubit =
      ((Real.sqrt (noiseBit p a) * Real.sqrt (noiseBit q b) : ℝ) : ℂ) •
        (pauliPower pauliZ a * pauliPower pauliX b) := by
  rw [flipKraus_factor, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hA : hadamardQubit * pauliPower pauliX a * hadamardQubit = pauliPower pauliZ a := by
    cases a <;> simp [pauliPower, hadamardQubit_sq, hadamard_swaps_X]
  have hB : hadamardQubit * pauliPower pauliZ b * hadamardQubit = pauliPower pauliX b := by
    cases b <;> simp [pauliPower, hadamardQubit_sq, hadamard_swaps_Z]
  rw [← hA, ← hB]
  calc
    _ = hadamardQubit * pauliPower pauliX a * 1 * pauliPower pauliZ b * hadamardQubit := by
      noncomm_ring
    _ = _ := by rw [← hadamardQubit_sq]; noncomm_ring

private theorem conjugate_by_rotatedKraus {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (a b : Bool)
    (R : Matrix (Fin 2) (Fin 2) ℂ) :
    let K := hadamardQubit * flipKraus p q (a,b) * hadamardQubit
    let P := pauliPower pauliZ a * pauliPower pauliX b
    K * R * Kᴴ = ((noiseBit p a * noiseBit q b : ℝ) : ℂ) • (P * R * Pᴴ) := by
  dsimp only
  rw [rotatedKraus_factor, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hp : 0 ≤ noiseBit p a := by cases a <;> simp [noiseBit] <;> linarith
  have hq : 0 ≤ noiseBit q b := by cases b <;> simp [noiseBit] <;> linarith
  have he : (Real.sqrt (noiseBit p a) * Real.sqrt (noiseBit q b)) *
      (Real.sqrt (noiseBit p a) * Real.sqrt (noiseBit q b)) = noiseBit p a * noiseBit q b := by
    rw [← pow_two, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq]
  have hs (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal _
  rw [hs, ← Complex.ofReal_mul, he]

/-- In computational coordinates the channel is dephasing after independent
bit flips, as in the manuscript. -/
theorem biasedPauli_apply (p q : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (R : Matrix (Fin 2) (Fin 2) ℂ) :
    let Xq := ((1-q : ℝ) : ℂ) • R + (q : ℂ) • (pauliX * R * pauliX)
    (biasedPauli p q hp₀ hp₁ hq₀ hq₁).applyMat R =
      ((1-p : ℝ) : ℂ) • Xq + (p : ℂ) • (pauliZ * Xq * pauliZ) := by
  have hX : pauliXᴴ = pauliX := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
  have hZ : pauliZᴴ = pauliZ := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
  dsimp only
  unfold QuantumChannel.applyMat
  change (∑ a : Fin 4, (hadamardQubit * flipKraus p q (krausBits.symm a) * hadamardQubit) * R *
    (hadamardQubit * flipKraus p q (krausBits.symm a) * hadamardQubit)ᴴ) = _
  rw [← krausBits.sum_comp]
  have sum_bool_false_first (f : Bool → Matrix (Fin 2) (Fin 2) ℂ) :
      ∑ b, f b = f false + f true := by rw [Fintype.sum_bool, add_comm]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, sum_bool_false_first]
  simp_rw [conjugate_by_rotatedKraus hp₀ hp₁ hq₀ hq₁]
  simp only [pauliPower, noiseBit, Bool.false_eq_true, ite_false, ite_true,
    Matrix.one_mul, Matrix.mul_one, conjTranspose_mul, conjTranspose_one, hX, hZ,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul,
    Complex.ofReal_mul, Matrix.mul_assoc]

/-- The prescribed length ceil(A/δ²). -/
noncomputable def repetitionBlock (A δ : ℝ) : ℕ := ⌈A / δ^2⌉₊

private theorem repetitionBlock_mul_sq {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    A ≤ (repetitionBlock A δ : ℝ)*δ^2 ∧
      (repetitionBlock A δ : ℝ)*δ^2 ≤ A + δ^2 := by
  have hd : 0 < δ^2 := sq_pos_of_pos hδ
  have h₁ := Nat.le_ceil (A/δ^2)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ A/δ^2 by positivity)
  exact ⟨(div_le_iff₀ hd).mp h₁,
    by
      have h := mul_le_mul_of_nonneg_right h₂.le hd.le
      have he : (A/δ^2+1)*δ^2 = A+δ^2 := by field_simp
      exact h.trans_eq he⟩

private theorem repetitionBlock_pos {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    0 < repetitionBlock A δ :=
  Nat.one_le_ceil_iff.mpr (div_pos hA (sq_pos_of_pos hδ))

/-- Theorem 2's coherent information numerator in bits. -/
noncomputable def repetitionNumerator (γ δ A : ℝ) : ℝ :=
  1 - binaryEntropy (Real.exp (-2*A)) - binaryEntropy ((A+δ^2)/γ)

/-- The exact repetition-code coherent information inequality. The
Bhattacharyya bound on the binary decision error even retains a factor of 1/2. -/
theorem repetition_coherentInfo_lower {γ δ A : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/4) (hq : δ^2/γ < 1/2) (hA : 0 < A)
    (hA₀ : Real.exp (-2*A) ≤ 1/2) (hA₁ : (A+δ^2)/γ ≤ 1/2) :
    let j := repetitionBlock A δ
    let N := biasedPauli (1/2-δ) (δ^2/γ) (by linarith) (by linarith) (by positivity) (by linarith)
    repetitionNumerator γ δ A ≤ coherentInfoN N j (xRepetitionState j) := by
  let p := 1/2-δ
  let q := δ^2/γ
  let j := repetitionBlock A δ
  have hp : 0 < p := by dsimp [p]; linarith
  have hp' : p < 1 := by dsimp [p]; linarith
  have hq₀ : 0 ≤ q := by positivity
  have herr₀ : 0 ≤ ∑ w : Fin j → Bool, errorMass p w := by
    apply Finset.sum_nonneg
    intro w _
    exact div_nonneg (le_min (noiseWord_pos hp hp' w).le
      (noiseWord_pos hp hp' (flipWord w)).le) (by norm_num)
  have herr : (∑ w : Fin j → Bool, errorMass p w) ≤ Real.exp (-2*A) := by
    refine (repetition_error_le hδ.le (by linarith) j).trans ?_
    have h := Real.exp_monotone
      (show -2*(j : ℝ)*δ^2 ≤ -2*A by linarith only [(repetitionBlock_mul_sq hA hδ).1])
    linarith only [h, Real.exp_pos (-2*(j : ℝ)*δ^2)]
  have hcond := (conditionalEntropy_le hp hp' j).trans
    (DsbsBergerTungSumRateGap.binEntropy_mono herr₀ herr hA₀)
  have hphase : phaseError q j ≤ (A+δ^2)/γ := by
    refine (phaseError_le hq₀ hq.le j).trans ?_
    dsimp only [q]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (repetitionBlock_mul_sq hA hδ).2 hγ.le
  have hpenalty := DsbsBergerTungSumRateGap.binEntropy_mono (phaseError_nonneg hq₀ hq.le j) hphase hA₁
  dsimp only
  rw [biasedPauli, coherentInfo_xRepetition,
    coherentInfo_repetition_eq hp.le hp'.le hq₀ hq.le, spectralInformation_eq hp hp']
  unfold repetitionNumerator
  rw [Known.binaryEntropy_eq_binEntropy (Real.exp_pos _).le (hA₀.trans (by norm_num)),
    Known.binaryEntropy_eq_binEntropy (by positivity) (hA₁.trans (by norm_num))]
  have hl := Real.log_pos one_lt_two
  apply (le_div_iff₀ hl).2
  rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hl.ne', div_mul_cancel₀ _ hl.ne']
  linarith only [hcond, hpenalty]

/-- The capacity and block-rate conclusions of the general repetition-code bound. -/
theorem repetition_rate_lower {γ δ A : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/4) (hq : δ^2/γ < 1/2) (hA : 0 < A)
    (hA₀ : Real.exp (-2*A) ≤ 1/2) (hA₁ : (A+δ^2)/γ ≤ 1/2)
    (hgood : 0 ≤ repetitionNumerator γ δ A) :
    let j := repetitionBlock A δ
    let N := biasedPauli (1/2-δ) (δ^2/γ) (by linarith) (by linarith) (by positivity) (by linarith)
    repetitionNumerator γ δ A / (A+δ^2) * δ^2 ≤ coherentInfoRegN N j ∧
      coherentInfoRegN N j ≤ quantumCapacity N := by
  dsimp only
  let j := repetitionBlock A δ
  let N := biasedPauli (1/2-δ) (δ^2/γ) (by linarith) (by linarith) (by positivity) (by linarith)
  let L := repetitionNumerator γ δ A
  have hj := repetitionBlock_pos hA hδ
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hn := repetition_coherentInfo_lower hγ hδ hδ' hq hA hA₀ hA₁
  refine ⟨?_, coherentInfoRegN_le_quantumCapacity N hj⟩
  calc
    _ ≤ L / (j : ℝ) := by
      rw [le_div_iff₀ hj']
      calc
        _ = (L/(A+δ^2))*((j : ℝ)*δ^2) := by ring
        _ ≤ (L/(A+δ^2))*(A+δ^2) := mul_le_mul_of_nonneg_left (repetitionBlock_mul_sq hA hδ).2
          (div_nonneg hgood (by positivity))
        _ = L := div_mul_cancel₀ _ (by positivity)
    _ ≤ coherentInfoN N j (xRepetitionState j)/(j : ℝ) :=
      div_le_div_of_nonneg_right hn hj'.le
    _ ≤ _ := le_coherentInfoRegN N hj _


private theorem exp_neg_four_le : Real.exp (-4) ≤ 0.01832 := by
  calc
    Real.exp (-4) = Real.exp (-1)^4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ (0.3678794412 : ℝ)^4 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_neg_one_lt_d9.le _
    _ ≤ _ := by norm_num

private theorem exp_neg_four_entropy_le : binaryEntropy (Real.exp (-4)) ≤ 0.1324 := by
  let x := Real.exp (-4)
  have hx₀ : 0 < x := Real.exp_pos _
  have hx : x ≤ 0.01832 := exp_neg_four_le
  have h₁ : 0 < 1-x := by linarith
  have he : Real.binEntropy x ≤ 5*x := by
    unfold Real.binEntropy
    rw [Real.log_inv, Real.log_inv, show Real.log x = -4 from Real.log_exp _]
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h₁) h₁.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ h₁.ne'] at h
    linarith only [h]
  change binaryEntropy x ≤ _
  rw [Known.binaryEntropy_eq_binEntropy hx₀.le (by linarith)]
  exact (div_le_iff₀ (Real.log_pos one_lt_two)).mpr
    (by linarith only [he, hx, Real.log_two_gt_d9])

private theorem tuned_entropy_penalty_le {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 0.250001) :
    binaryEntropy x ≤ 0.8113 := by
  have h₁ : x ≤ 1 := by linarith
  have h := DsbsBergerTungSumRateGap.binEntropy_le_tangent
    (p := 1/4) (by norm_num) (by norm_num) hx₀ h₁
  have hl₀ : Real.log (1/4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hl₁ : Real.log (1-(1/4 : ℝ)) = Real.log 3 - 2 * Real.log 2 := by
    rw [show 1-(1/4 : ℝ) = 3/2^2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have he : Real.binEntropy (1/4 : ℝ) = 2*Real.log 2 - (3/4)*Real.log 3 := by
    unfold Real.binEntropy
    rw [Real.log_inv, Real.log_inv, hl₀, hl₁]
    ring
  rw [he, hl₀, hl₁, show Real.log 3 - 2*Real.log 2 - (-2*Real.log 2) = Real.log 3 by ring] at h
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hp : (x-1/4)*Real.log 3 ≤ 0.000001 * Real.log 3 :=
    mul_le_mul_of_nonneg_right (by linarith) hlog3
  rw [Known.binaryEntropy_eq_binEntropy hx₀ h₁]
  exact (div_le_iff₀ (Real.log_pos one_lt_two)).mpr
    (by linarith only [h, hp, Real.log_three_gt_d9, Real.log_two_lt_d9])

/-- The actual biased channel at the tuned parameter, in the computational basis. -/
noncomputable def tunedPauli (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ (2^10 : ℝ)⁻¹) :
    QuantumChannel 2 2 :=
  biasedPauli (1/2-δ) (δ^2/8)
    (by linarith [show (2^10 : ℝ)⁻¹ ≤ 1/2 by norm_num])
    (by linarith) (by positivity)
    (by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ'), hδ',
      show (2^10 : ℝ)⁻¹ = 1/1024 by norm_num])

/-- The sharp operating point in Theorem 2(1), witnessed at ceil(2/δ²). -/
theorem tuned_repetition_rate {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ (2^10 : ℝ)⁻¹) :
    let j := repetitionBlock 2 δ
    (7/250 : ℝ)*δ^2 ≤ coherentInfoRegN (tunedPauli δ hδ hδ') j ∧
      coherentInfoRegN (tunedPauli δ hδ hδ') j ≤ quantumCapacity (tunedPauli δ hδ hδ') := by
  have hδ₁ : δ ≤ 1/4 := hδ'.trans (by norm_num)
  have hd : δ^2 ≤ (2^20 : ℝ)⁻¹ := by
    have he := pow_le_pow_left₀ hδ.le hδ' 2
    norm_num at he ⊢
    exact he
  have hq : δ^2/8 < 1/2 := by norm_num at hd; linarith
  have hh : (2+δ^2)/8 ≤ 0.250001 := by norm_num at hd; linarith
  have hright := tuned_entropy_penalty_le (by positivity : 0 ≤ (2+δ^2)/8) hh
  have hnum : 0.0563 ≤ repetitionNumerator 8 δ 2 := by
    unfold repetitionNumerator
    rw [show -2*(2:ℝ) = -4 by norm_num]
    linarith only [exp_neg_four_entropy_le, hright]
  have hnon : 0 ≤ repetitionNumerator 8 δ 2 := by linarith only [hnum]
  have h := repetition_rate_lower (γ := 8) (A := 2) (by norm_num) hδ hδ₁ hq (by norm_num)
    (by norm_num; linarith only [exp_neg_four_le]) (hh.trans (by norm_num)) hnon
  dsimp only
  refine ⟨?_, h.2⟩
  refine le_trans ?_ h.1
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg δ)
  apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)+δ^2)).mpr
  norm_num at hd
  linarith only [hd, hnum]

/-- The baseline operating point in Theorem 2(2), as a lower bound for the
block rate and the regularized quantum capacity. -/
theorem baseline_repetition_rate {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    let j := repetitionBlock 2 δ
    let N := biasedPauli (1/2-δ) (δ^2/20) (by linarith) (by linarith) (by positivity)
      (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ')])
    δ^2/9 ≤ coherentInfoRegN N j ∧ coherentInfoRegN N j ≤ quantumCapacity N := by
  have hj := repetitionBlock_pos (A := 2) (by norm_num) hδ
  have hq : δ^2/20 ≤ 1/2 := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ')]
  dsimp only
  refine ⟨?_, coherentInfoRegN_le_quantumCapacity _ hj⟩
  refine le_trans ?_ (le_coherentInfoRegN _ hj (xRepetitionState _))
  rw [biasedPauli, coherentInfo_xRepetition, coherentInfo_repetition_eq (by linarith) (by linarith)
    (by positivity) hq]
  exact spectralInformation_repetition_rate hδ hδ'

end InfoTheory.PaperProofs.QubitUniformHorizonSharp

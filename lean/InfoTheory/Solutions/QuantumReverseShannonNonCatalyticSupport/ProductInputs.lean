import InfoTheory.Bridge.Quantum
import InfoTheory.Known.Certificates.QuantumReverseShannonNonCatalytic
import InfoTheory.Known.Certificates.QuantumCapacitySingleLetter

/-! Product test inputs for the frozen regularized channel cost. -/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory.Bridge
open InfoTheory.Problems.QuantumReverseShannonNonCatalytic

namespace InfoTheory.Solutions.QuantumReverseShannonNonCatalyticSupport

/-- Convert grouped indices `((r,s),(a,b))` to `((r,a),(s,b))`. -/
private def interleave (r s a b : ℕ) : Fin ((r * s) * (a * b)) ≃ Fin ((r * a) * (s * b)) :=
  finProdFinEquiv.symm.trans <|
    (finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans <|
    (Equiv.prodProdProdComm (Fin r) (Fin s) (Fin a) (Fin b)).trans <|
    (finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv

private theorem kronMat_pair {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ)
    (i : Fin m) (j : Fin n) (k : Fin p) (l : Fin q) :
    kronMat A B (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
      A i j * B k l := by
  change A (finProdFinEquiv.symm (finProdFinEquiv (i, k))).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, l))).1 *
    B (finProdFinEquiv.symm (finProdFinEquiv (i, k))).2
      (finProdFinEquiv.symm (finProdFinEquiv (j, l))).2 = _
  simp

/-- Tensor two bipartite matrices with the references grouped on the left. -/
def groupedTensor {r s a b c d e f : ℕ}
    (X : Matrix (Fin (r * a)) (Fin (s * b)) ℂ)
    (Y : Matrix (Fin (c * e)) (Fin (d * f)) ℂ) :
    Matrix (Fin ((r * c) * (a * e))) (Fin ((s * d) * (b * f))) ℂ :=
  (kronMat X Y).submatrix (interleave r c a e) (interleave s d b f)

private theorem groupedTensor_mul {r s t a b c u v w d e f : ℕ}
    (X : Matrix (Fin (r * a)) (Fin (s * b)) ℂ)
    (X' : Matrix (Fin (s * b)) (Fin (t * c)) ℂ)
    (Y : Matrix (Fin (u * d)) (Fin (v * e)) ℂ)
    (Y' : Matrix (Fin (v * e)) (Fin (w * f)) ℂ) :
    groupedTensor X Y * groupedTensor X' Y' = groupedTensor (X * X') (Y * Y') := by
  unfold groupedTensor
  rw [Matrix.submatrix_mul_equiv, kronMat_mul]

private theorem groupedTensor_conjTranspose {r s a b c d e f : ℕ}
    (X : Matrix (Fin (r * a)) (Fin (s * b)) ℂ)
    (Y : Matrix (Fin (c * e)) (Fin (d * f)) ℂ) :
    (groupedTensor X Y)ᴴ = groupedTensor Xᴴ Yᴴ := by
  simp only [groupedTensor, Matrix.conjTranspose_submatrix, kronMat_conjTranspose]

private theorem groupedTensor_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r s a b c d e f : ℕ}
    (X : ι → Matrix (Fin (r * a)) (Fin (s * b)) ℂ)
    (Y : κ → Matrix (Fin (c * e)) (Fin (d * f)) ℂ) :
    ∑ i, ∑ j, groupedTensor (X i) (Y j) = groupedTensor (∑ i, X i) (∑ j, Y j) := by
  ext i j
  simp only [Matrix.sum_apply, groupedTensor, Matrix.submatrix_apply, kronMat, Matrix.of_apply]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm

private theorem groupedTensor_idKraus {r s a b c d : ℕ}
    (K : Matrix (Fin a) (Fin b) ℂ) (L : Matrix (Fin c) (Fin d) ℂ) :
    groupedTensor (kronMat (1 : Matrix (Fin r) (Fin r) ℂ) K)
      (kronMat (1 : Matrix (Fin s) (Fin s) ℂ) L) =
      kronMat (1 : Matrix (Fin (r * s)) (Fin (r * s)) ℂ) (kronMat K L) := by
  rw [← kronMat_one r s]
  ext i j
  let E (a c : ℕ) : ((Fin r × Fin s) × (Fin a × Fin c)) ≃ Fin ((r*s)*(a*c)) :=
    (finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv
  obtain ⟨⟨⟨xr, xs⟩, xa, xc⟩, rfl⟩ := (E a c).surjective i
  obtain ⟨⟨⟨yr, ys⟩, yb, yd⟩, rfl⟩ := (E b d).surjective j
  simp only [E, groupedTensor, Matrix.submatrix_apply, interleave, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.prodProdProdComm_apply, kronMat_pair]
  ring

/-- The grouped product of two density matrices is a density matrix. -/
def groupedDensity {r a s b : ℕ}
    (ρ : DensityMatrix (r * a)) (σ : DensityMatrix (s * b)) :
    DensityMatrix ((r * s) * (a * b)) where
  mat := groupedTensor ρ.mat σ.mat
  posSemidef := (kronMat_posSemidef ρ.posSemidef σ.posSemidef).submatrix _
  trace_one := by
    change ∑ i, kronMat ρ.mat σ.mat (interleave r s a b i) (interleave r s a b i) = 1
    rw [(interleave r s a b).sum_comp (fun i => kronMat ρ.mat σ.mat i i)]
    change (kronMat ρ.mat σ.mat).trace = 1
    rw [kronMat_trace, ρ.trace_one, σ.trace_one, mul_one]

/-- Appending an independent input commutes with the frozen Kraus action, with matching
reference and channel orderings on both sides. -/
theorem idTensorPowerApply_groupedTensor {d₁ d₂ r s : ℕ} (N : QuantumChannel d₁ d₂)
    (n : ℕ) (ρ : Matrix (Fin (r * d₁ ^ n)) (Fin (r * d₁ ^ n)) ℂ)
    (σ : Matrix (Fin (s * d₁)) (Fin (s * d₁)) ℂ) :
    idTensorPowerApply (r * s) N (n + 1) (groupedTensor ρ σ) =
      groupedTensor (idTensorPowerApply r N n ρ) (idTensorChannelApply s N σ) := by
  classical
  unfold idTensorPowerApply idTensorChannelApply
  let E := (Equiv.prodComm (Fin n → Fin N.numKraus) (Fin N.numKraus)).trans
    (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin N.numKraus))
  rw [← E.sum_comp, Fintype.sum_prod_type, ← groupedTensor_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [E, Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply, kronPowerMat,
    Fin.snoc_castSucc, Fin.snoc_last, Prod.swap_prod_mk]
  let K := kronPowerMat n (fun i => N.kraus (f i))
  let L := N.kraus a
  let A := kronMat (1 : Matrix (Fin (r * s)) (Fin (r * s)) ℂ) (kronMat K L)
  change A * groupedTensor ρ σ * Aᴴ = _
  have hA : A = groupedTensor (kronMat (1 : Matrix (Fin r) (Fin r) ℂ) K)
      (kronMat (1 : Matrix (Fin s) (Fin s) ℂ) L) := (groupedTensor_idKraus K L).symm
  rw [hA, groupedTensor_conjTranspose, groupedTensor_mul, groupedTensor_mul]

open InfoTheory.Known.Certificates.QuantumReverseShannonNonCatalytic
  (pureMat_posSemidef pureMat_trace channelEntanglementCost_le_one_letter)
open InfoTheory.Known.Certificates.QuantumCapacitySingleLetter
  (kronMat_sum_right matEntropy_le_log2_of_state)
open InfoTheory.Known.Certificates.ClassicalCapacityAdditivityThreshold
  (matEntropy_nonneg_of_state)

/-- The one-use output on a bipartite input is a state. -/
def outputDensity {r d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (ρ : DensityMatrix (r * d₁)) :
    DensityMatrix (r * d₂) where
  mat := idTensorChannelApply r N ρ.mat
  posSemidef := Matrix.posSemidef_sum _ fun _ _ => ρ.posSemidef.mul_mul_conjTranspose_same _
  trace_one := by
    unfold idTensorChannelApply
    simp_rw [Matrix.trace_sum, Matrix.trace_mul_cycle _ ρ.mat, ← Matrix.trace_sum,
      ← Finset.sum_mul, kronMat_conjTranspose, kronMat_mul, Matrix.conjTranspose_one,
      Matrix.one_mul]
    rw [← kronMat_sum_right, N.tracePreserving, kronMat_one, Matrix.one_mul, ρ.trace_one]

private theorem powerApply_one (N : QuantumChannel 2 2) (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    idTensorPowerApply 2 N 1 ρ = idTensorChannelApply 2 N ρ := by
  classical
  unfold idTensorPowerApply idTensorChannelApply
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N.numKraus)) _ _ ?_
  intro s
  have h : kronPowerMat 1 (fun i => N.kraus (s i)) = N.kraus (s 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kronPowerMat, kronMat]
  simp [h]

/-- The product of repeated two-qubit states, ordered as all references followed
by all channel systems. -/
noncomputable def groupedPower (ρ : DensityMatrix 4) :
    (n : ℕ) → DensityMatrix (2 ^ n * 2 ^ n)
  | 0 => maxMixedState 1 Nat.one_pos
  | 1 => ρ
  | n + 2 => groupedDensity (groupedPower ρ (n + 1)) ρ

/-- Repeating any mixed or pure input gives the grouped product of its one-use output. -/
theorem idTensorPowerApply_groupedPower (N : QuantumChannel 2 2) (ρ : DensityMatrix 4) :
    ∀ n : ℕ, 0 < n →
      idTensorPowerApply (2 ^ n) N n (groupedPower ρ n).mat =
      (groupedPower (outputDensity (r := 2) N ρ) n).mat
  | 1, _ => powerApply_one N ρ.mat
  | n + 2, _ => by
    change idTensorPowerApply (2 ^ (n + 1) * 2) N (n + 1 + 1)
      (groupedTensor (groupedPower ρ (n + 1)).mat ρ.mat) =
      groupedTensor (groupedPower (outputDensity (r := 2) N ρ) (n + 1)).mat (outputDensity (r := 2) N ρ).mat
    rw [idTensorPowerApply_groupedTensor, idTensorPowerApply_groupedPower N ρ (n + 1) (by omega)]
    rfl

/-- Uniform entropy bound for the finite convex roof. -/
theorem formation_le_log2 {a b : ℕ} (ha : 0 < a)
    (σ : Matrix (Fin (a * b)) (Fin (a * b)) ℂ) :
    entanglementOfFormation σ ≤ log2 a := by
  unfold entanglementOfFormation
  let vals : Set ℝ := {r : ℝ | ∃ (m : ℕ) (P : ProbDist (Fin m))
    (ψ : Fin m → Fin (a * b) → ℂ), (∀ k, ∑ i, ‖ψ k i‖ ^ 2 = 1) ∧
    (σ = ∑ k : Fin m, (P.pmf k : ℂ) • Matrix.of (fun i j => ψ k i * star (ψ k j))) ∧
    r = ∑ k : Fin m, P.pmf k *
      matEntropy (@partialTraceB a b (Matrix.of (fun i j => ψ k i * star (ψ k j))))}
  change sInf vals ≤ log2 a
  have hnorm (m : ℕ) (ψ : Fin m → Fin (a * b) → ℂ)
      (hn : ∀ k, ∑ i, ‖ψ k i‖ ^ 2 = 1) (k : Fin m) :
      (@partialTraceB a b (Matrix.of (fun i j => ψ k i * star (ψ k j)))).trace = 1 := by
    rw [partialTraceB_trace, pureMat_trace _ (hn k)]
  by_cases h : vals.Nonempty
  · obtain ⟨r, hr⟩ := h
    have hbelow : BddBelow vals := by
      refine ⟨0, ?_⟩
      rintro r' ⟨m, P, ψ, hψ, -, rfl⟩
      exact Finset.sum_nonneg fun k _ => mul_nonneg (P.nonneg k)
        (matEntropy_nonneg_of_state (partialTraceB_posSemidef (pureMat_posSemidef (ψ k)))
          (hnorm m ψ hψ k))
    refine (csInf_le hbelow hr).trans ?_
    obtain ⟨m, P, ψ, hψ, -, rfl⟩ := hr
    calc
      _ ≤ ∑ k : Fin m, P.pmf k * log2 a := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg k)
        exact matEntropy_le_log2_of_state
          (partialTraceB_posSemidef (pureMat_posSemidef (ψ k))) (hnorm m ψ hψ k)
      _ = log2 a := by rw [← Finset.sum_mul, P.sum_one, one_mul]
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast ha)) (Real.log_nonneg (by norm_num))

/-- The unnormalized block objective of the frozen cost. -/
noncomputable def blockEF (N : QuantumChannel 2 2) (n : ℕ) : ℝ :=
  sSup {e : ℝ | ∃ ρ : DensityMatrix (2 ^ n * 2 ^ n),
    e = entanglementOfFormation (idTensorPowerApply (2 ^ n) N n ρ.mat)}

/-- The one-use block recovers the separately defined one-letter supremum. -/
theorem blockEF_one (N : QuantumChannel 2 2) : blockEF N 1 = channelEF N := by
  unfold blockEF channelEF
  change sSup {e : ℝ | ∃ ρ : DensityMatrix 4,
    e = @entanglementOfFormation 2 2 (idTensorPowerApply 2 N 1 ρ.mat)} = _
  simp only [powerApply_one]

/-- Product-state superadditivity with a two-qubit factor suffices for the frozen identity.
The finite-dimensional product inequality is the sole analytic hypothesis. -/
theorem statement_of_product_superadditivity
    (hprod : ∀ (a b : ℕ) (ρ : DensityMatrix (a * b)) (σ : DensityMatrix 4),
      @entanglementOfFormation a b ρ.mat + @entanglementOfFormation 2 2 σ.mat ≤
        @entanglementOfFormation (a * 2) (b * 2) (groupedTensor ρ.mat σ.mat)) :
    Statement := by
  let rec hpow (σ : DensityMatrix 4) : ∀ n : ℕ, 0 < n →
      (n : ℝ) * @entanglementOfFormation 2 2 σ.mat ≤
        entanglementOfFormation (groupedPower σ n).mat
    | 1, _ => by simp [groupedPower]
    | n + 2, _ => by
      calc
        _ = ((n + 1 : ℕ) : ℝ) * @entanglementOfFormation 2 2 σ.mat +
            @entanglementOfFormation 2 2 σ.mat := by push_cast; ring
        _ ≤ entanglementOfFormation (groupedPower σ (n + 1)).mat +
            @entanglementOfFormation 2 2 σ.mat :=
          add_le_add (hpow σ (n + 1) (by omega)) le_rfl
        _ ≤ _ := hprod (2 ^ (n + 1)) (2 ^ (n + 1)) (groupedPower σ (n + 1)) σ
  intro N
  apply le_antisymm
  · have h := channelEntanglementCost_le_one_letter N
    change channelEntanglementCost N ≤ blockEF N 1 / (1 : ℝ) at h
    simpa only [blockEF_one, div_one] using h
  · unfold channelEntanglementCost
    apply le_csInf
    · exact ⟨blockEF N 1 / 1, 1, Nat.one_pos, rfl⟩
    · rintro r ⟨n, hn, rfl⟩
      change channelEF N ≤ blockEF N n / (n : ℝ)
      apply csSup_le
      · exact ⟨_, maxMixedState 4 (by decide), rfl⟩
      · rintro e ⟨ρ, rfl⟩
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        apply (le_div_iff₀ hn').2
        rw [mul_comm]
        refine (hpow (outputDensity (r := 2) N ρ) n hn).trans ?_
        rw [← idTensorPowerApply_groupedPower N ρ n hn]
        apply le_csSup
        · refine ⟨log2 ((2 ^ n : ℕ) : ℝ), ?_⟩
          rintro r ⟨τ, rfl⟩
          exact @formation_le_log2 (2 ^ n) (2 ^ n) (by positivity) _
        · exact ⟨groupedPower ρ n, rfl⟩

run_cmd
  for decl in [``groupedDensity, ``idTensorPowerApply_groupedTensor, ``outputDensity,
      ``idTensorPowerApply_groupedPower, ``formation_le_log2, ``blockEF_one,
      ``statement_of_product_superadditivity] do
    let extra := (← Lean.collectAxioms decl).filter
      (fun ax => ax ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "Unexpected axioms in {decl}: {extra}"

end InfoTheory.Solutions.QuantumReverseShannonNonCatalyticSupport

import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellML
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellRatio
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WardenMarginal
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.InjectionMean

/-! Unlimited-key achievability in Theorem 2. The key moves each active
position i to σ i. Bob undoes the permutation before decoding. -/

open InfoTheory InfoTheory.Bridge Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {n w M : ℕ} {A Y Z : Type*} [Fintype Y] [Fintype Z]

private def permutedSupport (σ : Equiv.Perm (Fin n)) (S : ShellWord n w) :
    ShellWord n w :=
  ⟨S.val.map σ.toEmbedding, mem_powersetCard.mpr
    ⟨subset_univ _, (card_map _).trans (mem_powersetCard.mp S.property).2⟩⟩

private theorem permutedSupport_inv (σ : Equiv.Perm (Fin n)) (S : ShellWord n w) :
    permutedSupport σ.symm (permutedSupport σ S) = S := by
  apply Subtype.ext
  ext i
  simp only [permutedSupport, mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]

private theorem permutedSupport_transitive (S T : ShellWord n w) :
    ∃ σ : Equiv.Perm (Fin n), permutedSupport σ S = T := by
  have hc : S.val.card = T.val.card :=
    (mem_powersetCard.mp S.property).2.trans (mem_powersetCard.mp T.property).2.symm
  let e : ↥S.val ≃ ↥T.val := Fintype.equivOfCardEq (by simpa using hc)
  refine ⟨e.extendSubtype, Subtype.ext (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    exact e.extendSubtype_mem i hi
  · simp only [permutedSupport, card_map, hc, le_refl]

/-- Each individual support is uniform on the shell after averaging over
the full permutation key, even for weights zero and n. -/
theorem permutationKey_mean (S : ShellWord n w) (f : Finset (Fin n) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), f (S.val.map σ.toEmbedding)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = shellMean w f := by
  let L (T : ShellWord n w) (σ : Equiv.Perm (Fin n)) := f (permutedSupport σ T).val
  have horbit (T : ShellWord n w) : (∑ σ, L T σ) = ∑ σ, L S σ := by
    obtain ⟨τ, rfl⟩ := permutedSupport_transitive S T
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    apply congrArg f
    rw [show (permutedSupport σ (permutedSupport τ S)).val =
      (S.val.map τ.toEmbedding).map σ.toEmbedding from rfl, map_map]
    rfl
  have hinv (σ : Equiv.Perm (Fin n)) :
      (∑ T, L T σ) = ∑ T ∈ binarySupports n w, f T := by
    let e : Equiv.Perm (ShellWord n w) :=
      ⟨permutedSupport σ, permutedSupport σ.symm, permutedSupport_inv σ,
        permutedSupport_inv σ.symm⟩
    exact (Equiv.sum_comp e (fun T => f T.val)).trans (sum_finset_coe f _)
  have h₁ : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h₂ : ((binarySupports n w).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (show (binarySupports n w).Nonempty from ⟨S.val, S.property⟩)).ne'
  rw [shellMean, div_eq_div_iff h₁ h₂]
  calc
    _ = ∑ T : ShellWord n w, ∑ σ, L T σ := by
      simp_rw [horbit, sum_const, card_univ, nsmul_eq_mul, Fintype.card_coe]
      exact mul_comm _ _
    _ = _ := by
      rw [sum_comm]
      simp_rw [hinv, sum_const, card_univ, nsmul_eq_mul]
      exact mul_comm _ _

/-- Key-message encoder for an arbitrary fixed shell codebook. -/
def permutationKeyEncoder (X : A → ShellWord n w) (p : Equiv.Perm (Fin n) × A)
    (i : Fin n) : Bool := decide (p.1.symm i ∈ (X p.2).val)

/-- Row identity at each received word, including words of zero probability. -/
theorem permutationKey_row (B : DMC Bool Y) (X : A → ShellWord n w)
    (σ : Equiv.Perm (Fin n)) (m : A) (y : Fin n → Y) :
    (B.power n).trans (permutationKeyEncoder X (σ, m)) y =
      shellMLLaw B (X m) (y ∘ σ) := by
  symm
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp only [permutationKeyEncoder, Equiv.symm_apply_apply, Function.comp_apply]

/-- Conditional decoding error is preserved for every key and message. -/
theorem permutationKey_error [DecidableEq A] (B : DMC Bool Y) (X : A → ShellWord n w)
    (d : (Fin n → Y) → A) (σ : Equiv.Perm (Fin n)) (m : A) :
    (∑ y, if d (y ∘ σ) ≠ m then (B.power n).trans (permutationKeyEncoder X (σ,m)) y
      else 0) = ∑ y, if d y ≠ m then shellMLLaw B (X m) y else 0 := by
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl Y)) _ _ fun y => ?_
  rw [permutationKey_row]
  rfl

/-- Uniform permutation produces the exact binary shell output for each
fixed message separately, with no assumptions on the channel support. -/
theorem permutationKey_single (W : DMC Bool Z) (hw : w ≤ n) (X : A → ShellWord n w)
    (m : A) (z : Fin n → Z) :
    (∑ σ : Equiv.Perm (Fin n), (W.power n).trans (permutationKeyEncoder X (σ, m)) z) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (binaryShell (dmcRow W false) (dmcRow W true) hw).pmf z := by
  let f (T : Finset (Fin n)) := ∏ i, (if i ∈ T then dmcRow W true else dmcRow W false).pmf (z i)
  refine Eq.trans ?_ ((permutationKey_mean (X m) f).trans ?_)
  · apply congrArg (fun x : ℝ => x / Fintype.card (Equiv.Perm (Fin n)))
    refine sum_congr rfl fun σ _ => ?_
    dsimp only [DMC.power, f]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : σ.symm i ∈ (X m).val <;> simp [permutationKeyEncoder, mem_map_equiv, hi, dmcRow]
  · rw [shellMean, binarySupports_card]
    rfl

/-- Exact induced warden distribution under uniform independent key and
message. The same identity applies to any nonempty survivor set. -/
theorem permutationKey_warden [Fintype A] [Nonempty A] (W : DMC Bool Z) (hw : w ≤ n)
    (X : A → ShellWord n w) :
    codebookWardenLaw W ProbDist.uniform (permutationKeyEncoder X) =
      binaryShell (dmcRow W false) (dmcRow W true) hw := by
  have hext (P Q : ProbDist (Fin n → Z)) (he : P.pmf = Q.pmf) : P = Q := by
    cases P; cases Q; congr
  apply hext
  funext z
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hσ : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum (m : A) := (div_eq_iff hσ).mp (permutationKey_single W hw X m z)
  simp only [codebookWardenLaw, mixtureDist, ProbDist.uniform, dmcRow,
    Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  rw [sum_comm]
  simp_rw [← mul_sum, hsum, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  rfl

/-- The finite permutation-key construction in Theorem 2(1). Expurgation
retains at least M - √M messages. The deterministic decoder is ML at
every key, and each conditional error is at most ε. -/
theorem permutationKey_MLGood (B : DMC Bool Y) (W : DMC Bool Z) (hw : w ≤ n)
    {ε : ℝ} {X : Fin M → ShellWord n w} (h : MLGood B ε X) :
    ∃ (K : Finset (Fin M)) (hK : K.Nonempty),
      letI : Nonempty ↥K := hK.to_subtype
      let enc := permutationKeyEncoder (fun m : ↥K => X m.val)
      (M : ℝ) - Real.sqrt M ≤ K.card ∧
      ∃ d : Equiv.Perm (Fin n) → (Fin n → Y) → ↥K,
        (∀ σ y m, (B.power n).trans (enc (σ, m)) y ≤ (B.power n).trans (enc (σ, d σ y)) y) ∧
        (∀ σ m, (∑ y, if d σ y ≠ m then (B.power n).trans (enc (σ, m)) y else 0) ≤ ε) ∧
        codebookWardenLaw W ProbDist.uniform enc = binaryShell (dmcRow W false) (dmcRow W true) hw := by
  obtain ⟨K, hK, hsize, d, hml, herr⟩ := h
  let : Nonempty ↥K := hK.to_subtype
  let X' (m : ↥K) := X m.val
  refine ⟨K, hK, hsize, fun σ y => d (y ∘ σ), ?_, ?_, permutationKey_warden W hw X'⟩
  · intro σ y m
    rw [permutationKey_row, permutationKey_row]
    exact hml (y ∘ σ) m
  · intro σ m
    exact (permutationKey_error B X' d σ m).trans_le (herr m)

end

run_cmd do
  for result in #[``permutedSupport, ``permutedSupport_inv, ``permutedSupport_transitive,
      ``permutationKey_mean, ``permutationKeyEncoder, ``permutationKey_row, ``permutationKey_error,
      ``permutationKey_single, ``permutationKey_warden, ``permutationKey_MLGood] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

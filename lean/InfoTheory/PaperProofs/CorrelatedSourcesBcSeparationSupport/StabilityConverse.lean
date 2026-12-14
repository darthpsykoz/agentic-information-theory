import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.MoreCapableTensorization
import InfoTheory.Known.Certificates.BroadcastChannel
import InfoTheory.Problems.CorrelatedSourcesOverBc
import InfoTheory.Bridge.UniversalCoding

/-! The joint-entropy cut for actual finite-block JSCC codes near the more-capable class. -/

open InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel (joint_eq_map_of_comp)
open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private theorem splitAugmentedInfo {A Z Y : Type*} [Fintype A] [Fintype Z] [Fintype Y]
    (J : ProbDist ((A × Z) × Y)) :
    mutualInfo (J.map (fun q => (q.1.2, q.2))) +
      condMutualInfo (J.map (fun q => (q.1.1, q.2, q.1.2))) = mutualInfo J := by
  let e : ((A × Z) × Y) ≃ A × Y × Z :=
    (Equiv.prodAssoc A Z Y).trans (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm Z Y))
  let R := J.map e
  let K := J.map (fun q => (q.1.2, q.2))
  change mutualInfo K + condMutualInfo R = mutualInfo J
  have hR : R.map (fun q => (q.1, q.2.2)) = J.fst := by
    dsimp only [R]
    rw [map_comp_eq]
    exact map_fst_eq_fst J
  have hRK : R.map (fun q => (q.2.1, q.2.2)) = K.map (Equiv.prodComm Z Y) := by
    dsimp only [R,K]
    rw [map_comp_eq, map_comp_eq]
    rfl
  have hZ : R.map (fun q => q.2.2) = K.fst := by
    dsimp only [R,K]
    rw [← map_fst_eq_fst, map_comp_eq, map_comp_eq]
    rfl
  have hY : K.snd = J.snd := by
    dsimp only [K]
    rw [← map_snd_eq_snd, map_comp_eq]
    exact map_snd_eq_snd J
  unfold mutualInfo condMutualInfo
  dsimp only
  rw [hR, hRK, hZ, hY, shannonEntropy_map_equiv, show shannonEntropy R = shannonEntropy J from
    shannonEntropy_map_equiv e J]
  ring

private theorem splitPrecompInfo {S A Z Y : Type*} [Fintype S] [Fintype A] [Fintype Z] [Fintype Y]
    (W : DMC A Y) (P : ProbDist S) (enc : S → A) (u : S → Z) :
    mutualInfo (((dmcPrecomp W enc).joint P).map (fun q => (u q.1, q.2))) +
      condMutualInfo (channelJointWithSide W (P.map (fun s => (enc s, u s)))) =
      W.mutualInfo (P.map enc) := by
  let R : ProbDist (A × Z) := P.map (fun s => (enc s, u s))
  let J := (dmcPrecomp W Prod.fst).joint R
  have hJ : J = ((dmcPrecomp W enc).joint P).map (fun q => ((enc q.1, u q.1), q.2)) :=
    joint_eq_map_of_comp W P enc (fun s => (enc s, u s)) Prod.fst (fun _ => rfl)
      J (fun _ => rfl) ((dmcPrecomp W enc).joint P) (fun _ => rfl)
  have hK : J.map (fun q => (q.1.2, q.2)) =
      ((dmcPrecomp W enc).joint P).map (fun q => (u q.1, q.2)) := by
    rw [hJ, map_comp_eq]
    rfl
  have hR : J.map (fun q => (q.1.1, q.2, q.1.2)) = channelJointWithSide W R := rfl
  have hMI : mutualInfo J = W.mutualInfo (P.map enc) := by
    unfold J
    rw [dmcPrecomp_mutualInfo_eq]
    unfold R
    rw [map_comp_eq]
    rfl
  simpa only [hK, hR, hMI] using splitAugmentedInfo J

private theorem jointCond_le_sum {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
    (J : ProbDist ((A × B) × Y)) : condEntropy J ≤
      condEntropy (J.map (fun q => (q.1.1, q.2))) + condEntropy (J.map (fun q => (q.1.2, q.2))) := by
  let P := J.map (Equiv.prodAssoc A B Y)
  have h := condMutualInfo_nonneg P
  unfold condMutualInfo at h
  dsimp only at h
  simp only [P, map_comp_eq, shannonEntropy_map_equiv] at h
  have h₁ : (J.map (fun q => (q.1.1, q.2))).snd = J.snd := by
    rw [← map_snd_eq_snd, map_comp_eq]
    exact map_snd_eq_snd J
  have h₂ : (J.map (fun q => (q.1.2, q.2))).snd = J.snd := by
    rw [← map_snd_eq_snd, map_comp_eq]
    exact map_snd_eq_snd J
  have h' : 0 ≤ shannonEntropy (J.map (fun q => (q.1.1, q.2))) +
      shannonEntropy (J.map (fun q => (q.1.2, q.2))) - shannonEntropy J - shannonEntropy J.snd := by
    change 0 ≤ shannonEntropy (J.map (fun q => (q.1.1, q.2))) +
      shannonEntropy (J.map (fun q => (q.1.2, q.2))) - shannonEntropy J -
        shannonEntropy (J.map Prod.snd) at h
    rwa [map_snd_eq_snd] at h
  unfold condEntropy
  rw [h₁, h₂]
  linarith

private def wordSplit {A B : Type*} (k : ℕ) :
    (Fin k → A × B) ≃ (Fin k → A) × (Fin k → B) where
  toFun s := (fun i => (s i).1, fun i => (s i).2)
  invFun z i := (z.1 i, z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem wordCond_le_sum {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
    {k : ℕ} (J : ProbDist ((Fin k → A × B) × Y)) : condEntropy J ≤
      condEntropy (J.map (fun q => (fun i => (q.1 i).1, q.2))) +
        condEntropy (J.map (fun q => (fun i => (q.1 i).2, q.2))) := by
  let e := Equiv.prodCongr (wordSplit (A := A) (B := B) k) (Equiv.refl Y)
  have hs : (J.map e).snd = J.snd := by
    rw [← map_snd_eq_snd, map_comp_eq]
    exact map_snd_eq_snd J
  have hce : condEntropy (J.map e) = condEntropy J := by
    rw [condEntropy, hs, shannonEntropy_map_equiv]
    rfl
  have h := jointCond_le_sum (J.map e)
  rw [hce, map_comp_eq, map_comp_eq] at h
  exact h

section FiniteBlock

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable [DecidableEq U] [DecidableEq V]

/-- The actual law of the target source word and first marginal output at a deterministic encoder. -/
noncomputable def jsccFirstJoint (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) : ProbDist ((Fin k → U) × (Fin n → Y₁)) :=
  ((dmcPrecomp ((marginalFst W).power n) enc).joint (iidDist P k)).map
    (fun z => (fun i => (z.1 i).1, z.2))

/-- The actual law of the target source word and second marginal output at a deterministic encoder. -/
noncomputable def jsccSecondJoint (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) : ProbDist ((Fin k → V) × (Fin n → Y₂)) :=
  ((dmcPrecomp ((marginalSnd W).power n) enc).joint (iidDist P k)).map
    (fun z => (fun i => (z.1 i).2, z.2))

private theorem estErrorProb_targetMap {S A Y : Type*} [Fintype S] [Fintype A] [Fintype Y]
    (J : ProbDist (S × Y)) (target : S → A) (dec : Y → A) :
    estErrorProb (J.map (fun z => (target z.1, z.2))) dec =
      ∑ z, if dec z.2 ≠ target z.1 then J.pmf z else 0 := by
  classical
  have h := sum_pmf_mul_comp J (fun z => (target z.1, z.2))
    (fun p : A × Y => if dec p.2 ≠ p.1 then (1 : ℝ) else 0)
  simpa only [estErrorProb, mul_ite, mul_zero, mul_one] using h.symm

/-- The marginal decoding errors are bounded by the frozen joint block error. -/
theorem jscc_marginal_errors_le (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin k → U)
    (dec₂ : (Fin n → Y₂) → Fin k → V) :
    estErrorProb (jsccFirstJoint P W enc) dec₁ ≤ bcJsccError P W k n enc dec₁ dec₂ ∧
    estErrorProb (jsccSecondJoint P W enc) dec₂ ≤ bcJsccError P W k n enc dec₁ dec₂ := by
  classical
  constructor
  · rw [jsccFirstJoint, estErrorProb_targetMap ((dmcPrecomp ((marginalFst W).power n) enc).joint (iidDist P k))
      (fun (s : Fin k → U × V) i => (s i).1) dec₁,
      Fintype.sum_prod_type]
    unfold bcJsccError
    refine Finset.sum_le_sum fun s _ => ?_
    calc
      _ = (iidDist P k).pmf s * ∑ a, if dec₁ a ≠ fun i => (s i).1 then
          ((marginalFst W).power n).trans (enc s) a else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : dec₁ a = fun i => (s i).1 <;>
          simp [ha, DMC.joint, dmcPrecomp]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ ((iidDist P k).nonneg s)
        rw [← sum_ite_fst_power W (enc s) (fun a => dec₁ a ≠ fun i => (s i).1)]
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases ha : dec₁ (fun i => (y i).1) ≠ (fun i => (s i).1) <;>
          by_cases hb : dec₂ (fun i => (y i).2) ≠ (fun i => (s i).2) <;>
          simp [ha, hb, (W.power n).nonneg (enc s) y]
  · rw [jsccSecondJoint, estErrorProb_targetMap ((dmcPrecomp ((marginalSnd W).power n) enc).joint (iidDist P k))
      (fun (s : Fin k → U × V) i => (s i).2) dec₂,
      Fintype.sum_prod_type]
    unfold bcJsccError
    refine Finset.sum_le_sum fun s _ => ?_
    calc
      _ = (iidDist P k).pmf s * ∑ b, if dec₂ b ≠ fun i => (s i).2 then
          ((marginalSnd W).power n).trans (enc s) b else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : dec₂ b = fun i => (s i).2 <;>
          simp [hb, DMC.joint, dmcPrecomp]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ ((iidDist P k).nonneg s)
        rw [← sum_ite_snd_power W (enc s) (fun b => dec₂ b ≠ fun i => (s i).2)]
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases ha : dec₁ (fun i => (y i).1) ≠ (fun i => (s i).1) <;>
          by_cases hb : dec₂ (fun i => (y i).2) ≠ (fun i => (s i).2) <;>
          simp [ha, hb, (W.power n).nonneg (enc s) y]

omit [DecidableEq U] [DecidableEq V] in
/-- Theorem 5(3)(c), with both actual source decoding entropy residues. -/
theorem jscc_moreCapable_joint_entropy_cut (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (V₁ : DMC X Y₁) (V₂ : DMC X Y₂) (h : MoreCapable V₁ V₂) {k n : ℕ}
    (enc : (Fin k → U × V) → Fin n → X) :
    let Δ := fanoModulus (Fintype.card Y₁) (channelTVDistance (marginalFst W) V₁) +
      fanoModulus (Fintype.card Y₂) (channelTVDistance (marginalSnd W) V₂)
    (k : ℝ) * shannonEntropy P ≤
      (∑ i : Fin n, (marginalFst W).mutualInfo ((iidDist P k).map (fun s => enc s i))) +
        n * Δ + condEntropy (jsccFirstJoint P W enc) + condEntropy (jsccSecondJoint P W enc) := by
  dsimp only
  let Q := iidDist P k
  let u (s : Fin k → U × V) : Fin k → U := fun i => (s i).1
  let v (s : Fin k → U × V) : Fin k → V := fun i => (s i).2
  let W₁ := (marginalFst W).power n
  let W₂ := (marginalSnd W).power n
  let J₁ := (dmcPrecomp W₁ enc).joint Q
  let J₂ := (dmcPrecomp W₂ enc).joint Q
  let R := Q.map (fun s => (enc s, u s))
  have hu₁ : (J₁.map (fun q => (u q.1, q.2))).fst = Q.map u := by
    calc
      _ = J₁.fst.map u := by
        rw [← map_fst_eq_fst, ← map_fst_eq_fst, map_comp_eq, map_comp_eq]
        rfl
      _ = _ := by simp only [J₁,dmc_joint_fst]
  have hu₂ : (J₂.map (fun q => (u q.1, q.2))).fst = Q.map u := by
    calc
      _ = J₂.fst.map u := by
        rw [← map_fst_eq_fst, ← map_fst_eq_fst, map_comp_eq, map_comp_eq]
        rfl
      _ = _ := by simp only [J₂,dmc_joint_fst]
  have hS := wordCond_le_sum J₂
  have hm₁ : mutualInfo (J₁.map (fun q => (u q.1, q.2))) +
      condMutualInfo (channelJointWithSide W₁ R) = W₁.mutualInfo (Q.map enc) :=
    splitPrecompInfo W₁ Q enc u
  have hm₂ : mutualInfo (J₂.map (fun q => (u q.1, q.2))) +
      condMutualInfo (channelJointWithSide W₂ R) = mutualInfo J₂ := by
    rw [show mutualInfo J₂ = W₂.mutualInfo (Q.map enc) from dmcPrecomp_mutualInfo_eq W₂ Q enc]
    exact splitPrecompInfo W₂ Q enc u
  have hcut : shannonEntropy Q ≤ mutualInfo (J₁.map (fun q => (u q.1, q.2))) +
        condMutualInfo (channelJointWithSide W₂ R) + condEntropy (jsccFirstJoint P W enc) +
        condEntropy (jsccSecondJoint P W enc) := by
    change condEntropy J₂ ≤ condEntropy (J₂.map (fun q => (u q.1, q.2))) +
      condEntropy (J₂.map (fun q => (v q.1, q.2))) at hS
    change _ ≤ _ + _ + condEntropy (J₁.map (fun q => (u q.1, q.2))) +
      condEntropy (J₂.map (fun q => (v q.1, q.2)))
    unfold mutualInfo at hm₂ ⊢
    rw [hu₁]
    rw [hu₂, show J₂.fst = Q from dmc_joint_fst _ _] at hm₂
    unfold condEntropy at hS ⊢
    linarith
  have hshift := conditional_moreCapable_tv_shift (marginalFst W) V₁ (marginalSnd W) V₂ h n R
  have hsingle := dmcPower_mutualInfo_le_sum (marginalFst W) n (Q.map enc)
  simp_rw [map_comp_eq] at hsingle
  change W₁.mutualInfo (Q.map enc) ≤
    (∑ i : Fin n, (marginalFst W).mutualInfo (Q.map (fun s => enc s i))) at hsingle
  rw [show (k : ℝ) * shannonEntropy P = shannonEntropy Q from (shannonEntropy_iidDist P k).symm]
  linarith

private theorem fano_le_one_add {A Y : Type*} [Fintype A] [Fintype Y] [Nonempty A]
    (J : ProbDist (A × Y)) (dec : Y → A) {ε : ℝ} (hε : estErrorProb J dec ≤ ε) :
    condEntropy J ≤ 1 + ε * log2 (Fintype.card A : ℝ) := by
  have hcard : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hl : 0 ≤ log2 (Fintype.card A : ℝ) :=
    div_nonneg (Real.log_nonneg hcard) (Real.log_nonneg (by norm_num))
  have hb := binaryEntropy_le_one (estErrorProb_nonneg J dec) (estErrorProb_le_one J dec)
  exact (fano_inequality_card J dec).trans (add_le_add hb (mul_le_mul_of_nonneg_right hε hl))

private theorem log2_word_card (A : Type*) [Fintype A] (k : ℕ) :
    log2 (Fintype.card (Fin k → A) : ℝ) = (k : ℝ) * log2 (Fintype.card A : ℝ) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log2, Real.log_pow, mul_div_assoc]

/-- Both finite-block decoding entropy bounds used in Theorem 5(3).
The same bound on the operational joint error applies to both marginals. -/
theorem jscc_decoding_entropy_bounds [Nonempty U] [Nonempty V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) {k n : ℕ}
    (enc : (Fin k → U × V) → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin k → U)
    (dec₂ : (Fin n → Y₂) → Fin k → V) {ε : ℝ} (hε : bcJsccError P W k n enc dec₁ dec₂ ≤ ε) :
    condEntropy (jsccFirstJoint P W enc) ≤ 1 + k * ε * log2 (Fintype.card U : ℝ) ∧
      condEntropy (jsccSecondJoint P W enc) ≤ 1 + k * ε * log2 (Fintype.card V : ℝ) := by
  obtain ⟨he₁, he₂⟩ := jscc_marginal_errors_le P W enc dec₁ dec₂
  have hf₁ := fano_le_one_add (jsccFirstJoint P W enc) dec₁ (he₁.trans hε)
  have hf₂ := fano_le_one_add (jsccSecondJoint P W enc) dec₂ (he₂.trans hε)
  rw [log2_word_card] at hf₁ hf₂
  exact ⟨by linarith only [hf₁], by linarith only [hf₂]⟩

/-- Theorem 5(3)(c) for the decoded source words, with the actual joint error
and an explicit Fano remainder that vanishes per source symbol. -/
theorem jscc_moreCapable_joint_entropy_cut_fano [Nonempty U] [Nonempty V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (V₁ : DMC X Y₁) (V₂ : DMC X Y₂) (h : MoreCapable V₁ V₂) {k n : ℕ}
    (enc : (Fin k → U × V) → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin k → U)
    (dec₂ : (Fin n → Y₂) → Fin k → V) {ε : ℝ} (hε : bcJsccError P W k n enc dec₁ dec₂ ≤ ε) :
    let Δ := fanoModulus (Fintype.card Y₁) (channelTVDistance (marginalFst W) V₁) +
      fanoModulus (Fintype.card Y₂) (channelTVDistance (marginalSnd W) V₂)
    (k : ℝ) * shannonEntropy P ≤
      (∑ i : Fin n, (marginalFst W).mutualInfo ((iidDist P k).map (fun s => enc s i))) +
        n * Δ + 2 + k * ε * (log2 (Fintype.card U : ℝ) + log2 (Fintype.card V : ℝ)) := by
  dsimp only
  obtain ⟨hf₁, hf₂⟩ := jscc_decoding_entropy_bounds P W enc dec₁ dec₂ hε
  nlinarith [jscc_moreCapable_joint_entropy_cut P W V₁ V₂ h enc]

/-- Remove the floor and a vanishing linear error from a uniformly bounded sequence of code rates. -/
theorem rate_le_of_floor_bound {ρ H B F : ℝ} (hρ : 0 ≤ ρ) (hH : 0 < H) (hF : 0 ≤ F)
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      (Nat.floor (ρ * n) : ℝ) * H ≤ n * B + 2 + (Nat.floor (ρ * n) : ℝ) * ε * F) :
    ρ * H ≤ B := by
  by_contra! hb
  let gap := ρ * H - B
  have hg : 0 < gap := sub_pos.mpr hb
  have hden : 0 < 2 * (ρ * F + 1) := by positivity
  let ε := gap / (2 * (ρ * F + 1))
  have he : 0 < ε := div_pos hg hden
  have heq : ε * (2 * (ρ * F + 1)) = gap := div_mul_cancel₀ _ hden.ne'
  have hleft : 0 < gap - ρ * ε * F := by
    nlinarith [mul_nonneg (mul_nonneg hρ he.le) hF]
  obtain ⟨N, hN⟩ := h ε he
  obtain ⟨m, hm⟩ := exists_nat_gt ((H + 2) / (gap - ρ * ε * F))
  let n := max N m
  have hn : (H + 2) / (gap - ρ * ε * F) < n :=
    hm.trans_le (by exact_mod_cast (le_max_right N m))
  have hn' := (div_lt_iff₀ hleft).mp hn
  have hk₁ := Nat.floor_le (mul_nonneg hρ (Nat.cast_nonneg n))
  have hk₂ := Nat.lt_floor_add_one (ρ * (n : ℝ))
  have hfloor := hN n (le_max_left N m)
  have hprod₁ := mul_le_mul_of_nonneg_right hk₁ (mul_nonneg he.le hF)
  have hprod₂ := mul_lt_mul_of_pos_right hk₂ hH
  dsimp only [gap] at hn'
  nlinarith

/-- The logarithmic size of a nonempty finite alphabet is nonnegative. -/
theorem logCardNonnegative (A : Type*) [Fintype A] [Nonempty A] :
    0 ≤ log2 (Fintype.card A : ℝ) :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := A))))
    (Real.log_nonneg (by norm_num))

/-- An operational consequence of the third single-letter constraint in Theorem 5.
It retains the manuscript's two Fano costs and the actual vanishing joint block error. -/
theorem transmissibleRate_mul_entropy_le_moreCapable_capacity [Nonempty U] [Nonempty V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (V₁ : DMC X Y₁) (V₂ : DMC X Y₂) (h : MoreCapable V₁ V₂)
    {ρ : ℝ} (hr : IsBcTransmissibleAtRatio P W ρ) (hH : 0 < shannonEntropy P) :
    ρ * shannonEntropy P ≤ (marginalFst W).capacity +
      fanoModulus (Fintype.card Y₁) (channelTVDistance (marginalFst W) V₁) +
      fanoModulus (Fintype.card Y₂) (channelTVDistance (marginalSnd W) V₂) := by
  let Δ := fanoModulus (Fintype.card Y₁) (channelTVDistance (marginalFst W) V₁) +
      fanoModulus (Fintype.card Y₂) (channelTVDistance (marginalSnd W) V₂)
  let B := (marginalFst W).capacity + Δ
  let F := log2 (Fintype.card U : ℝ) + log2 (Fintype.card V : ℝ)
  have hF : 0 ≤ F := add_nonneg (logCardNonnegative U) (logCardNonnegative V)
  have hbulk : ρ * shannonEntropy P ≤ B := by
    apply rate_le_of_floor_bound hr.1 hH hF
    intro ε hε
    obtain ⟨N,hN⟩ := hr.2 ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨enc, dec₁, dec₂, hcode⟩ := hN n hn
    have hcut := jscc_moreCapable_joint_entropy_cut_fano P W V₁ V₂ h enc dec₁ dec₂ hcode
    have hcapacity : (∑ i : Fin n, (marginalFst W).mutualInfo
        ((iidDist P (Nat.floor (ρ*n))).map (fun s => enc s i))) ≤ n * (marginalFst W).capacity := by
      exact (Finset.sum_le_sum fun i _ => mutualInfo_le_capacity _ _).trans_eq (by simp [nsmul_eq_mul])
    let k := Nat.floor (ρ*n)
    have haux := add_le_add (add_le_add (add_le_add hcapacity (le_refl ((n : ℝ)*Δ))) (le_refl 2))
      (le_refl ((k : ℝ)*ε*F))
    exact hcut.trans (haux.trans_eq (by dsimp only [B,k]; ring))
  dsimp only [B,Δ] at hbulk
  linarith only [hbulk]

/-- Zero source symbols can be transmitted with zero error. -/
theorem zero_transmissible [Nonempty X] (P : ProbDist (U × V))
    (W : BroadcastChannel X Y₁ Y₂) : IsBcTransmissibleAtRatio P W 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hk : Nat.floor ((0 : ℝ) * n) = 0 := by simp
  rw [hk]
  let enc : (Fin 0 → U × V) → Fin n → X := fun _ _ => Classical.choice ‹Nonempty X›
  let dec₁ : (Fin n → Y₁) → Fin 0 → U := fun _ i => Fin.elim0 i
  let dec₂ : (Fin n → Y₂) → Fin 0 → V := fun _ i => Fin.elim0 i
  refine ⟨enc, dec₁, dec₂, ?_⟩
  have h₁ (s : Fin 0 → U × V) (y : Fin n → Y₁ × Y₂) : dec₁ (fun i => (y i).1) = (fun i => (s i).1) :=
    funext fun i => Fin.elim0 i
  have h₂ (s : Fin 0 → U × V) (y : Fin n → Y₁ × Y₂) : dec₂ (fun i => (y i).2) = (fun i => (s i).2) :=
    funext fun i => Fin.elim0 i
  apply le_trans _ hε.le
  apply le_of_eq
  unfold bcJsccError
  refine Finset.sum_eq_zero fun s _ => ?_
  apply mul_eq_zero_of_right
  exact Finset.sum_eq_zero fun y _ => by simp [h₁ s y, h₂ s y]

/-- The operational optimum obeys the capacity bound obtained by retaining
only the third constraint of the manuscript's superposition functional. -/
theorem optimalBcTransmissionRatio_le_moreCapable_capacity [Nonempty X] [Nonempty U] [Nonempty V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (V₁ : DMC X Y₁) (V₂ : DMC X Y₂) (h : MoreCapable V₁ V₂) (hH : 0 < shannonEntropy P) :
    optimalBcTransmissionRatio P W ≤ ((marginalFst W).capacity +
      fanoModulus (Fintype.card Y₁) (channelTVDistance (marginalFst W) V₁) +
      fanoModulus (Fintype.card Y₂) (channelTVDistance (marginalSnd W) V₂)) / shannonEntropy P := by
  apply csSup_le ⟨0, zero_transmissible P W⟩
  intro ρ hρ
  exact (le_div_iff₀ hH).mpr (transmissibleRate_mul_entropy_le_moreCapable_capacity P W V₁ V₂ h hρ hH)

private theorem exists_moreCapable_approximation [Nonempty X] (W₁ : DMC X Y₁) (W₂ : DMC X Y₂) :
    ∃ V₂ : DMC X Y₂, MoreCapable W₁ V₂ := by
  let R := dmcRow W₂ (Classical.choice ‹Nonempty X›)
  let C : DMC X Y₂ := ⟨fun _ => R.pmf, fun _ => R.nonneg, fun _ => R.sum_one⟩
  refine ⟨C, fun Q => ?_⟩
  have hzero : C.mutualInfo Q = 0 := by
    change mutualInfo (Q.prod R) = 0
    have hfst : (Q.prod R).fst = Q := by
      unfold ProbDist.fst ProbDist.prod
      congr
      funext x
      change (∑ b, Q.pmf x * R.pmf b) = Q.pmf x
      rw [← Finset.mul_sum, R.sum_one, mul_one]
    have hsnd : (Q.prod R).snd = R := by
      unfold ProbDist.snd ProbDist.prod
      congr
      funext y
      change (∑ a, Q.pmf a * R.pmf y) = R.pmf y
      rw [← Finset.sum_mul, Q.sum_one, one_mul]
    rw [mutualInfo, hfst, hsnd, shannonEntropy_prod, sub_self]
  rw [hzero]
  exact mutualInfo_nonneg (W₁.joint Q)

/-- The set of operational broadcast ratios is bounded for a source with
positive joint entropy. -/
theorem bcTransmissibleRates_bddAbove [Nonempty X] [Nonempty U] [Nonempty V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P) :
    BddAbove {ρ : ℝ | IsBcTransmissibleAtRatio P W ρ} := by
  obtain ⟨V₂,hm⟩ := exists_moreCapable_approximation (marginalFst W) (marginalSnd W)
  let B := (marginalFst W).capacity +
    fanoModulus (Fintype.card Y₁) (channelTVDistance (marginalFst W) (marginalFst W)) +
      fanoModulus (Fintype.card Y₂) (channelTVDistance (marginalSnd W) V₂)
  refine ⟨B / shannonEntropy P,fun ρ hρ => ?_⟩
  exact (le_div_iff₀ hH).mpr
    (transmissibleRate_mul_entropy_le_moreCapable_capacity P W (marginalFst W) V₂ hm hρ hH)

/-- Any uniform lower bound on the costs of approximating pairs also bounds the
infimum, since a pair with constant second output is always available. -/
theorem le_moreCapableDefect_of_le_cost [Nonempty X] (W₁ : DMC X Y₁) (W₂ : DMC X Y₂) {d : ℝ}
    (h : ∀ (V₁ : DMC X Y₁) (V₂ : DMC X Y₂), MoreCapable V₁ V₂ →
      d ≤ fanoModulus (Fintype.card Y₁) (channelTVDistance W₁ V₁) +
        fanoModulus (Fintype.card Y₂) (channelTVDistance W₂ V₂)) :
    d ≤ moreCapableDefect W₁ W₂ := by
  unfold moreCapableDefect
  refine le_csInf ?_ ?_
  · obtain ⟨V₂,hV₂⟩ := exists_moreCapable_approximation W₁ W₂
    exact ⟨_,W₁,V₂,hV₂,rfl⟩
  · rintro _ ⟨V₁,V₂,hm,rfl⟩
    exact h V₁ V₂ hm

/-- Taking the infimum over the actual same-alphabet approximants gives a
capacity-based operational upper bound with the directional defect. -/
theorem optimalBcTransmissionRatio_le_capacity_add_defect [Nonempty X] [Nonempty U] [Nonempty V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P) :
    optimalBcTransmissionRatio P W ≤
      ((marginalFst W).capacity + moreCapableDefect (marginalFst W) (marginalSnd W)) / shannonEntropy P := by
  apply (le_div_iff₀ hH).mpr
  have hdef : optimalBcTransmissionRatio P W * shannonEntropy P - (marginalFst W).capacity ≤
      moreCapableDefect (marginalFst W) (marginalSnd W) := by
    apply le_moreCapableDefect_of_le_cost
    intro V₁ V₂ h
    have hb := (le_div_iff₀ hH).mp (optimalBcTransmissionRatio_le_moreCapable_capacity P W V₁ V₂ h hH)
    linarith only [hb]
  linarith only [hdef]

end FiniteBlock

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

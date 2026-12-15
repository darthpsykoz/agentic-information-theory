import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairSignatureClassActual
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.OperationalRate
import Mathlib.Algebra.Order.Archimedean.Basic

/-! The manuscript's two-ended large binary family theorem. -/

open Filter

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

set_option maxHeartbeats 2500000 in
/-- Theorem 2. Every sufficiently large binary family has two distinct words
with the stated common-subsequence length. -/
theorem adversarial_deletion_twoEnded_witness (ε : ℝ) (hε : 0<ε) :
    ∃ A n₀ : ℕ, ∀ n ≥ n₀, ∀ (C : Finset (List Bool)), (∀ w∈C,w.length=n) →
      (2 : ℝ)^((Real.logb 2 n)^A) < (C.card : ℝ) →
      ∃ x∈C, ∃ y∈C, x≠y ∧ ∃ z : List Bool,
        ((1+pairGain)/2-ε)*(n : ℝ) ≤ (z.length : ℝ) ∧ z.Sublist x ∧ z.Sublist y := by
  classical
  obtain ⟨η,hη,hη'⟩ := exists_rat_btwn (show (0 : ℝ) < min ε (1/100) by positivity)
  have hη₁ : (η : ℝ) < ε := hη'.trans_le (min_le_left _ _)
  have hη₂ : (η : ℝ) ∈ Set.Ioc (0 : ℝ) (1/100) := ⟨hη,hη'.le.trans (min_le_right _ _)⟩
  obtain ⟨l₀,hClass⟩ := pairDistinct_of_actual_signatureClass η hη₂
  let l := max l₀ (max 2 ⌈8/(η : ℝ)⌉₊)
  have hl₀ : l₀≤l := le_max_left _ _
  have hl : 2≤l := (le_max_left _ _).trans (le_max_right _ _)
  have hL : 8/(η : ℝ) ≤ (l : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨n₁,hWord⟩ := pairWord_exists_regular_depth l hl
  let p := pairThresholdNumerator (l:=l)
  let χ := densityLossConstant l
  have hh := exists_pairSignatureClass_eventually l hl p χ
  obtain ⟨n₂,hn₂⟩ := eventually_atTop.mp hh
  refine ⟨pairSignatureSlotExponent l + 3,max n₁ (max 1 n₂),?_⟩
  intro n hn C hlen hsize
  have hn₁ : n₁≤n := (le_max_left _ _).trans hn
  have hn₂' : n₂≤n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn' : 0<n := (le_max_left 1 n₂).trans ((le_max_right _ _).trans hn)
  choose s hS hData using fun w : ↥C => hWord w.val (by rw [hlen w.val w.property]; exact hn₁)
  let d (w : ↥C) := s w*l
  have hDepth (w : ↥C) : d w≤pairWordPaddedLogLength w := by
    have h := (hData w).1
    change d w+l≤pairWordPaddedLogLength w at h
    omega
  let record (w : ↥C) := pairActualSignature n l w.val (d w) (hDepth w)
  let sg (w : List Bool) : PairSignatureRecords n p :=
    if h : w∈C then record ⟨w,h⟩ else (⟨false,0,0,0,0⟩,[])
  have hsg (w : ↥C) : sg w.val = record w := by simp [sg,w.property]
  have hDepthSlots (w : List Bool) (hw : w∈C) :
      ∃ P : ℕ, 1≤P ∧ P≤2*n ∧ (sg w).2.length≤pairSignatureDepthSlots l P χ := by
    let w' : ↥C := ⟨w,hw⟩
    have hM : 0<pairWordMajorityCount w := by
      have h := (pairWordMajorityCount_bounds w).1
      rw [hlen w hw] at h
      omega
    refine ⟨2^pairWordPaddedLogLength w,Nat.one_le_of_lt (by positivity),?_ ,?_⟩
    · have hP := (pairPadExtent_bounds _ hM).2.le
      exact hP.trans (Nat.mul_le_mul_left _ ((pairWordMajorityCount_bounds w).2.trans_eq (hlen w hw)))
    · rw [hsg w']
      exact pairActualSignature_depthSlots n l w (s w') (Finset.mem_Icc.mp (hS w')).2 (hDepth w')
  obtain ⟨r,hr,hcard⟩ := hn₂ n hn₂' C sg hDepthSlots hsize
  let C' := C.filter fun w => sg w=r
  have hC : C'.Nonempty := Finset.card_pos.mp ((by omega : 0<l).trans_le hcard)
  have hC₀ := hC
  obtain ⟨w₀,hw₀⟩ := hC₀
  have hw₀' : w₀∈C := (Finset.mem_filter.mp hw₀).1
  let w₀' : ↥C := ⟨w₀,hw₀'⟩
  let D := d w₀'
  have hD : l≤D := by
    have hs := (Finset.mem_Icc.mp (hS w₀')).1
    dsimp only [D,d]
    simpa only [one_mul] using Nat.mul_le_mul_right l hs
  have hmem (w : List Bool) (hw : w∈C') : w∈C := (Finset.mem_filter.mp hw).1
  have hraw (w : List Bool) (hw : w∈C') : record ⟨w,hmem w hw⟩ = r := by
    rw [← hsg ⟨w,hmem w hw⟩]
    exact (Finset.mem_filter.mp hw).2
  have hcommonD (w : List Bool) (hw : w∈C') : d ⟨w,hmem w hw⟩=D := by
    have hE := (hraw w hw).trans (hraw w₀ hw₀).symm
    exact (pairActualSignature_common_header w w₀ (hlen w (hmem w hw)) (hlen w₀ hw₀')
      (hDepth ⟨w,hmem w hw⟩) (hDepth w₀') hE).2.2.2.1
  have hD' (w : List Bool) (hw : w∈C') : D≤pairWordPaddedLogLength w :=
    by simpa only [hcommonD w hw] using hDepth ⟨w,hmem w hw⟩
  have hsignature (w : List Bool) (hw : w∈C') (hDw : D≤pairWordPaddedLogLength w) :
      record ⟨w,hmem w hw⟩ = pairActualSignature n l w D hDw := by
    have htransport (a b : ℕ) (he : a=b)
        (ha : a≤pairWordPaddedLogLength w) (hb : b≤pairWordPaddedLogLength w) :
        pairActualSignature n l w a ha = pairActualSignature n l w b hb := by
      subst b
      rfl
    exact htransport _ _ (hcommonD w hw) _ hDw
  have hEqual (x : List Bool) (hx : x∈C') (y : List Bool) (hy : y∈C')
      (hDx : D≤pairWordPaddedLogLength x) (hDy : D≤pairWordPaddedLogLength y) :
      pairActualSignature n l x D hDx=pairActualSignature n l y D hDy := by
    exact (hsignature x hx hDx).symm.trans ((hraw x hx).trans
      ((hraw y hy).symm.trans (hsignature y hy hDy)))
  obtain ⟨x,hx,y,hy,hxy,z,hz,hzx,hzy⟩ := hClass l hl₀ hl hL hn' C' hC hcard
    (fun w hw => hlen w (hmem w hw)) D hD hD' hEqual (by
      intro w hw
      have h := hData ⟨w,hmem w hw⟩
      have he := hcommonD w hw
      dsimp only [d] at he
      rw [he] at h
      exact ⟨h.1,h.2.2⟩)
  have hcoef : (1+pairGain)/2-ε ≤ (1+pairGain)/2-(η : ℝ) := by linarith only [hη₁]
  exact ⟨x,hmem x hx,y,hmem y hy,hxy,z,(mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n)).trans hz,hzx,hzy⟩

/-- The printed LCS form of the two-ended common-subsequence theorem. -/
theorem adversarial_deletion_twoEnded_pair (ε : ℝ) (hε : 0<ε) :
    ∃ A n₀ : ℕ, ∀ n ≥ n₀, ∀ (C : Finset (List Bool)), (∀ w∈C,w.length=n) →
      (2 : ℝ)^((Real.logb 2 n)^A) < (C.card : ℝ) →
      ∃ x∈C, ∃ y∈C, x≠y ∧ ((1+pairGain)/2-ε)*(n : ℝ) ≤ (pairLcsLength x y : ℝ) := by
  obtain ⟨A,n₀,h⟩ := adversarial_deletion_twoEnded_witness ε hε
  refine ⟨A,n₀,fun n hn C hw hC => ?_⟩
  obtain ⟨x,hx,y,hy,hxy,z,hz,hzx,hzy⟩ := h n hn C hw hC
  exact ⟨x,hx,y,hy,hxy,hz.trans (Nat.cast_le.mpr (le_pairLcsLength hzx hzy))⟩

/-- The two-ended result supplies the common-subsequence input to the exact
binary unique-decoding rate reduction. -/
theorem adversarial_deletion_pairCommonSubsequence : PairCommonSubsequenceBound := by
  intro ε hε
  obtain ⟨A,n₀,h⟩ := adversarial_deletion_twoEnded_witness ε hε
  refine ⟨(A : ℝ),eventually_atTop.mpr ⟨n₀,?_⟩⟩
  intro n hn C hw hC
  exact h n hn C hw (by simpa only [Real.rpow_natCast,InfoTheory.log2,Real.logb] using hC)

/-- Theorem 3(2), including the exact scalar threshold and strict printed
decimal upper bound for binary unique decoding. -/
theorem adversarial_deletion_binary_unique_threshold :
    (∀ δ ∈ Set.Ioc ((1-pairGain)/2) 1,
      ∃ A : ℝ, (∀ᶠ n in atTop,
        (maxDeletionListSize Bool n ⌊δ*(n : ℝ)⌋₊ 1 : ℝ) ≤ 2^(InfoTheory.log2 (n : ℝ)^A)) ∧
        deletionListRate Bool 1 δ=0) ∧
    deletionListThreshold Bool 1 ≤ (165+4*Real.sqrt 5)/356 ∧
    deletionListThreshold Bool 1 < 0.488608 ∧
    (1-pairGain)/2 = (165+4*Real.sqrt 5)/356 ∧
    pairGain/2 = (13-4*Real.sqrt 5)/356 ∧ 0.01139 < pairGain/2 := by
  obtain ⟨hM,hδ,hcut⟩ := binaryPair_operationalConsequence adversarial_deletion_pairCommonSubsequence
  refine ⟨hM,hδ,hcut,pairCutoffBounds.1,?_,pairCutoffBounds.2.2.1⟩
  rw [pairGain_exact.2]
  ring

end InfoTheory.PaperProofs.AdversarialDeletionThreshold

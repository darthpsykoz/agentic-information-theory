import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.RowDeletion
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! The finite change-of-measure bound for deleting one defective. -/

open Finset Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

noncomputable section

variable {Item Obs Test : Type*} [Fintype Item] [DecidableEq Item]

/-- All defective supports of cardinality `k`. -/
def supports (k : ℕ) : Finset (Finset Item) :=
  (univ : Finset Item).powersetCard k

private theorem mem_supports {k : ℕ} {S : Finset Item} :
    S ∈ supports k ↔ S.card = k := by
  simp [supports]

private theorem sum_support_extensions (k : ℕ) (f : Finset Item → Item → ℝ) :
    (∑ S ∈ supports (k + 1), ∑ i ∈ S, f S i) =
      ∑ R ∈ supports k, ∑ i ∈ univ \ R, f (insert i R) i := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ => ⟨a.1.erase a.2, a.2⟩)
    (fun a _ => ⟨insert a.2 a.1, a.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, i⟩ h
    have hs := Finset.mem_sigma.mp h
    apply Finset.mem_sigma.mpr
    exact ⟨mem_supports.mpr (by
      rw [Finset.card_erase_of_mem hs.2, mem_supports.mp hs.1]
      omega), by simp⟩
  · rintro ⟨R, i⟩ h
    have hs := Finset.mem_sigma.mp h
    have hi := (Finset.mem_sdiff.mp hs.2).2
    apply Finset.mem_sigma.mpr
    exact ⟨mem_supports.mpr (by rw [Finset.card_insert_of_notMem hi, mem_supports.mp hs.1]), by simp⟩
  · rintro ⟨S, i⟩ h
    simp [Finset.insert_erase (Finset.mem_sigma.mp h).2]
  · rintro ⟨R, i⟩ h
    have hi := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h).2).2
    simp [Finset.erase_insert hi]
  · rintro ⟨S, i⟩ h
    rw [Finset.insert_erase (Finset.mem_sigma.mp h).2]

/-- Under a uniform `k`-support prior, bound the probability of successful
decoding and any threshold-weak deletion. The likelihood comparison is
written without logs so common zero-probability observations do not require
a convention for a log likelihood ratio. -/
theorem weakDeletion_probability_le [Fintype Obs]
    (H : Finset Item) {k : ℕ} (hk : 0 < k) (hkn : k ≤ Fintype.card Item)
    (P D : Finset Item → Obs → ℝ)
    (hP : ∀ S o, 0 ≤ P S o) (hPsum : ∀ S, ∑ o, P S o = 1)
    (hD : ∀ S o, 0 ≤ D S o) (hDsum : ∀ o, ∑ S ∈ supports k, D S o ≤ 1)
    (t : ℝ) :
    (∑ S ∈ supports k, ∑ o, if ∃ i ∈ S \ H,
      P S o ≤ Real.exp t * P (S.erase i) o then P S o * D S o else 0) /
        (Nat.choose (Fintype.card Item) k : ℝ) ≤
      Real.exp t * (Nat.choose (Fintype.card Item) (k - 1) : ℝ) /
        (Nat.choose (Fintype.card Item) k : ℝ) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply div_le_div_of_nonneg_right _ (Nat.cast_pos.mpr (Nat.choose_pos hkn)).le
  let f : Finset Item → Item → ℝ := fun S i => ∑ o, P (S.erase i) o * D S o
  have hrow (S : Finset Item) :
      (∑ o, if ∃ i ∈ S \ H, P S o ≤ Real.exp t * P (S.erase i) o
        then P S o * D S o else 0) ≤ Real.exp t * ∑ i ∈ S, f S i := by
    rw [Finset.mul_sum]
    simp only [f, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro o _
    split_ifs with h
    · obtain ⟨i, hi, htest⟩ := h
      calc
        _ ≤ Real.exp t * (P (S.erase i) o * D S o) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right htest (hD _ _)
        _ ≤ _ := Finset.single_le_sum
          (f := fun j => Real.exp t * (P (S.erase j) o * D S o))
          (fun j _ => mul_nonneg (Real.exp_nonneg t) (mul_nonneg (hP (S.erase j) o) (hD S o)))
          (Finset.mem_sdiff.mp hi).1
    · exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (Real.exp_nonneg t) (mul_nonneg (hP (S.erase j) o) (hD S o))
  have hcol (R : Finset Item) (hR : R ∈ supports m) :
      (∑ i ∈ (univ \ R), f (insert i R) i) ≤ 1 := by
    have he :
        (∑ i ∈ univ \ R, f (insert i R) i) =
          ∑ o, ∑ i ∈ univ \ R, P R o * D (insert i R) o := by
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [f, Finset.erase_insert (Finset.mem_sdiff.mp hi).2]
    rw [he]
    have hdecoder (o : Obs) : (∑ i ∈ univ \ R, D (insert i R) o) ≤ 1 := by
      have hinj : Set.InjOn (fun i => insert i R) ((univ \ R : Finset Item) : Set Item) := by
        intro i hi j _ heq
        change insert i R = insert j R at heq
        have hmem : i ∈ insert j R := by rw [← heq]; exact Finset.mem_insert_self i R
        exact (Finset.mem_insert.mp hmem).resolve_right (Finset.mem_sdiff.mp hi).2
      have himage : ((univ \ R).image (fun i => insert i R)) ⊆ supports (m + 1) := by
        intro S hS
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
        exact mem_supports.mpr (by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2, mem_supports.mp hR])
      calc
        _ = ∑ S ∈ (univ \ R).image (fun i => insert i R), D S o := (Finset.sum_image hinj).symm
        _ ≤ ∑ S ∈ supports (m + 1), D S o :=
          Finset.sum_le_sum_of_subset_of_nonneg himage (fun S _ _ => hD S o)
        _ ≤ _ := hDsum o
    calc
      _ = ∑ o, P R o * ∑ i ∈ univ \ R, D (insert i R) o := by
        simp only [Finset.mul_sum]
      _ ≤ ∑ o, P R o * 1 := Finset.sum_le_sum fun o _ =>
        mul_le_mul_of_nonneg_left (hdecoder o) (hP R o)
      _ = 1 := by simpa using hPsum R
  calc
    _ ≤ ∑ S ∈ supports (m + 1), Real.exp t * ∑ i ∈ S, f S i :=
      Finset.sum_le_sum fun S _ => hrow S
    _ = Real.exp t * ∑ R ∈ supports m, ∑ i ∈ univ \ R, f (insert i R) i := by
      rw [← Finset.mul_sum, sum_support_extensions]
    _ ≤ Real.exp t * ∑ _R ∈ (supports m : Finset (Finset Item)), 1 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcol) (Real.exp_nonneg t)
    _ = _ := by simp [supports, Finset.card_powersetCard]

/-- The law of the noisy bit from a single nonadaptive pool. -/
def noisyRowMass (p : ℝ) (pool S : Finset Item) (y : Bool) : ℝ :=
  if y = decide (pool ∩ S).Nonempty then 1 - p else p

/-- The modified observation consists of the revealed defective subset in
`H` and the independent noisy bits of the modified design. -/
def modifiedObservationMass [Fintype Test] [DecidableEq Test] (p : ℝ) (H : Finset Item)
    (pool : Test → Finset Item) (S : Finset Item) (o : Finset Item × (Test → Bool)) : ℝ :=
  if o.1 = S ∩ H then ∏ j, noisyRowMass p (pool j) S (o.2 j) else 0

private theorem noisyRowMass_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (pool S : Finset Item) (y : Bool) : 0 < noisyRowMass p pool S y := by
  unfold noisyRowMass
  split <;> linarith

private theorem modifiedObservationMass_pos [Fintype Test] [DecidableEq Test] {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1) (H S : Finset Item) (pool : Test → Finset Item)
    (o : Finset Item × (Test → Bool)) (ho : o.1 = S ∩ H) :
    0 < modifiedObservationMass p H pool S o := by
  rw [modifiedObservationMass, if_pos ho]
  exact Finset.prod_pos fun j _ => noisyRowMass_pos hp hp1 (pool j) S (o.2 j)

private theorem modifiedObservationMass_nonneg [Fintype Test] [DecidableEq Test] {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1) (H S : Finset Item) (pool : Test → Finset Item)
    (o : Finset Item × (Test → Bool)) : 0 ≤ modifiedObservationMass p H pool S o := by
  by_cases ho : o.1 = S ∩ H
  · exact (modifiedObservationMass_pos hp hp1 H S pool o ho).le
  · simp [modifiedObservationMass, ho]

private theorem modifiedObservationMass_sum [Fintype Test] [DecidableEq Test] (p : ℝ) (H S : Finset Item)
    (pool : Test → Finset Item) : ∑ o, modifiedObservationMass p H pool S o = 1 := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (S ∩ H)]
  · simp only [modifiedObservationMass, if_true]
    rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
    apply Finset.prod_eq_one
    intro j _
    rw [Fintype.sum_bool]
    have hb (b : Bool) :
        (if true = b then 1 - p else p) + (if false = b then 1 - p else p) = 1 := by
      cases b <;> simp
    exact hb (decide (pool j ∩ S).Nonempty)
  · intro U _ hU
    simp [modifiedObservationMass, hU]
  · simp

private theorem erase_inter_eq {S H : Finset Item} {i : Item} (hi : i ∉ H) :
    S.erase i ∩ H = S ∩ H := by
  ext j
  simp only [Finset.mem_inter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hs⟩, hh⟩
    exact ⟨hs, hh⟩
  · rintro ⟨hs, hh⟩
    exact ⟨⟨fun h => hi (h ▸ hh), hs⟩, hh⟩

/-- The deletion log likelihood ratio of the manuscript. The only
observations contributing to the event probability have positive mass
under both supports. -/
def deletionLogLikelihood [Fintype Test] [DecidableEq Test] (p : ℝ) (H : Finset Item)
    (pool : Test → Finset Item) (S : Finset Item) (i : Item)
    (o : Finset Item × (Test → Bool)) : ℝ :=
  Real.log (modifiedObservationMass p H pool S o / modifiedObservationMass p H pool (S.erase i) o)

/-- Lemma 2(1)'s sharp finite bound for the actual modified Bernoulli
observation law and every randomized decoder. -/
theorem modifiedObservation_weakDeletion_probability_le [Fintype Test] [DecidableEq Test]
    (H : Finset Item) (pool : Test → Finset Item) {k : ℕ} (hk : 0 < k)
    (hkn : k ≤ Fintype.card Item) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (D : Finset Item → (Finset Item × (Test → Bool)) → ℝ)
    (hD : ∀ S o, 0 ≤ D S o) (hDsum : ∀ o, ∑ S ∈ supports k, D S o ≤ 1) (t : ℝ) :
    (∑ S ∈ supports k, ∑ o, if ∃ i ∈ S \ H, deletionLogLikelihood p H pool S i o ≤ t
      then modifiedObservationMass p H pool S o * D S o else 0) /
        (Nat.choose (Fintype.card Item) k : ℝ) ≤
      Real.exp t * (Nat.choose (Fintype.card Item) (k - 1) : ℝ) /
        (Nat.choose (Fintype.card Item) k : ℝ) := by
  let P := modifiedObservationMass p H pool
  have h := weakDeletion_probability_le H hk hkn P D
    (fun S o => modifiedObservationMass_nonneg hp hp1 H S pool o)
    (fun S => modifiedObservationMass_sum p H S pool) hD hDsum t
  convert h using 2
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro o _
  by_cases ho : o.1 = S ∩ H
  · have hevent :
        (∃ i ∈ S \ H, deletionLogLikelihood p H pool S i o ≤ t) ↔
          ∃ i ∈ S \ H, P S o ≤ Real.exp t * P (S.erase i) o := by
      apply exists_congr
      intro i
      apply and_congr_right
      intro hi
      have herase : o.1 = S.erase i ∩ H := by rwa [erase_inter_eq (Finset.mem_sdiff.mp hi).2]
      have hden : 0 < P (S.erase i) o := modifiedObservationMass_pos hp hp1 H _ pool o herase
      have hnum : 0 < P S o := modifiedObservationMass_pos hp hp1 H S pool o ho
      change Real.log (P S o / P (S.erase i) o) ≤ t ↔ _
      rw [Real.log_le_iff_le_exp (div_pos hnum hden), div_le_iff₀ hden]
    simp only [hevent, P]
  · have hz : P S o = 0 := by simp [P, modifiedObservationMass, ho]
    simp [show modifiedObservationMass p H pool S o = 0 from hz, hz]

/-- Tests in which the indicated item is the unique defective. -/
def uniqueDefectiveTests [Fintype Test] [DecidableEq Test] (pool : Test → Finset Item) (S : Finset Item) (i : Item) :
    Finset Test := univ.filter fun j => pool j ∩ S = {i}

/-- Repeated rows still have distinct test indices, and each test belongs
to at most one unique-defective set. -/
theorem uniqueDefectiveTests_disjoint [Fintype Test] [DecidableEq Test] (pool : Test → Finset Item)
    (S : Finset Item) {i i' : Item} (hii : i ≠ i') :
    Disjoint (uniqueDefectiveTests pool S i) (uniqueDefectiveTests pool S i') := by
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  simp only [uniqueDefectiveTests, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
  exact hii (Finset.singleton_inj.mp (hj.symm.trans hj'))

private theorem nonempty_inter_erase {row S : Finset Item} {i : Item} :
    (row ∩ S.erase i).Nonempty ↔ (row ∩ S).Nonempty ∧ row ∩ S ≠ {i} := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨hr, hjne, hs⟩ := by simpa only [Finset.mem_inter, Finset.mem_erase] using hj
    have hj' : j ∈ row ∩ S := Finset.mem_inter.mpr ⟨hr, hs⟩
    exact ⟨⟨j, hj'⟩, fun h => hjne (Finset.mem_singleton.mp (h ▸ hj'))⟩
  · rintro ⟨hne, hns⟩
    by_contra hn
    have hunique : ∀ j ∈ row ∩ S, j = i := by
      intro j hj
      by_contra hji
      obtain ⟨hr, hs⟩ := Finset.mem_inter.mp hj
      exact hn ⟨j, Finset.mem_inter.mpr ⟨hr, Finset.mem_erase.mpr ⟨hji, hs⟩⟩⟩
    exact hns (Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, hunique⟩)

/-- The likelihood ratio cancels all tests except those in which the
deleted item is the unique defective. This is the pointwise score used
for the conditional-independence part of Lemma 2. -/
theorem deletionLogLikelihood_eq_uniqueSum [Fintype Test] [DecidableEq Test] {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1) (H S : Finset Item) (pool : Test → Finset Item) {i : Item} (hi : i ∉ H)
    (o : Finset Item × (Test → Bool)) (ho : o.1 = S ∩ H) :
    deletionLogLikelihood p H pool S i o =
      ∑ j ∈ uniqueDefectiveTests pool S i, if o.2 j then logLikelihoodStep p else -logLikelihoodStep p := by
  have herase : o.1 = S.erase i ∩ H := by rwa [erase_inter_eq hi]
  unfold deletionLogLikelihood
  rw [modifiedObservationMass, modifiedObservationMass, if_pos ho, if_pos herase,
    ← Finset.prod_div_distrib, Real.log_prod]
  · rw [uniqueDefectiveTests, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : pool j ∩ S = {i}
    · have hn : (pool j ∩ S).Nonempty := by simp [hj]
      have he : ¬ (pool j ∩ S.erase i).Nonempty := by simp [nonempty_inter_erase, hj]
      simp only [if_pos hj, noisyRowMass, decide_eq_true hn, decide_eq_false he]
      cases hbit : o.2 j
      · simpa [logLikelihoodStep, hbit] using (Real.log_inv ((1 - p) / p))
      · simp [logLikelihoodStep, hbit]
    · have he : (pool j ∩ S.erase i).Nonempty ↔ (pool j ∩ S).Nonempty := by
        simp [nonempty_inter_erase, hj]
      simp only [if_neg hj, noisyRowMass, he]
      rw [div_self]
      · exact Real.log_one
      · split <;> linarith
  · intro j _
    exact (div_pos (noisyRowMass_pos hp hp1 (pool j) S (o.2 j))
      (noisyRowMass_pos hp hp1 (pool j) (S.erase i) (o.2 j))).ne'

/-- The combinatorial likelihood factor is at most `2 n^(-η)` once the
defective count is at most both `n^θ` and half the population. -/
theorem deletionFactor_power_bound {n k : ℕ} (hk : 0 < k) (hhalf : 2 * k ≤ n)
    {θ η : ℝ} (hfloor : (k : ℝ) ≤ (n : ℝ) ^ θ) :
    Real.exp ((1 - θ - η) * Real.log n) * (n.choose (k - 1) : ℝ) / (n.choose k : ℝ) ≤
      2 * (n : ℝ) ^ (-η) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hm : m + 1 ≤ n := by omega
  have hmn : m ≤ n := by omega
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm : 0 < (n - m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hch : 0 < (n.choose (m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hident := Nat.choose_succ_right_eq n m
  have heq : (n.choose m : ℝ) * ((n : ℝ) - m) = (m + 1 : ℝ) * (n.choose (m + 1) : ℝ) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hident
    push_cast [Nat.cast_sub hmn] at h
    linarith
  have hratio : (n.choose m : ℝ) / (n.choose (m + 1) : ℝ) = (m + 1 : ℝ) / ((n : ℝ) - m) :=
    (div_eq_div_iff hch.ne' hnm.ne').mpr heq
  have hratioLe : (m + 1 : ℝ) / ((n : ℝ) - m) ≤ 2 * (n : ℝ) ^ θ / n := by
    apply (div_le_div_iff₀ hnm hn).mpr
    have hh : 2 * (m + 1 : ℝ) ≤ n := by exact_mod_cast hhalf
    have hfloor' : (m + 1 : ℝ) ≤ (n : ℝ) ^ θ := by exact_mod_cast hfloor
    calc
      _ ≤ (n : ℝ) ^ θ * n := mul_le_mul_of_nonneg_right hfloor' hn.le
      _ ≤ (n : ℝ) ^ θ * (2 * (n - m)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hn.le _)
      _ = _ := by ring
  rw [mul_div_assoc, Nat.succ_sub_one, hratio]
  calc
    _ ≤ Real.exp ((1 - θ - η) * Real.log n) * (2 * (n : ℝ) ^ θ / n) :=
      mul_le_mul_of_nonneg_left hratioLe (Real.exp_nonneg _)
    _ = 2 * ((n : ℝ) ^ (1 - θ - η) * (n : ℝ) ^ θ / n) := by
      rw [Real.rpow_def_of_pos hn (1 - θ - η), mul_comm (Real.log n) (1 - θ - η)]
      ring
    _ = _ := by
      rw [← Real.rpow_add hn, ← Real.rpow_sub_one hn.ne']
      congr 2
      ring

/-- The exact likelihood bound tends to zero at the power asserted in
Lemma 2(1), with the paper's floor sparsity and threshold. -/
theorem deletionFactor_eventually_power_bound (θ η : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ n : ℕ in atTop,
      let k := ⌊(n : ℝ) ^ θ⌋₊
      Real.exp ((1 - θ - η) * Real.log n) * (n.choose (k - 1) : ℝ) / (n.choose k : ℝ) ≤
        2 * (n : ℝ) ^ (-η) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge := (tendsto_rpow_atTop hθ).comp hNat
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ) ^ θ / n) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hθ1)).comp hNat).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change (n : ℝ) ^ (-(1 - θ)) = (n : ℝ) ^ θ / n
    rw [show -(1 - θ) = θ - 1 by ring, Real.rpow_sub (Nat.cast_pos.mpr hn), Real.rpow_one]
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlarge.eventually_ge_atTop (1 : ℝ),
    hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hnlarge hnsmall
  have hfloor : (⌊(n : ℝ) ^ θ⌋₊ : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hk : 0 < ⌊(n : ℝ) ^ θ⌋₊ := by
    have h := Nat.le_floor (a := (n : ℝ) ^ θ) (n := 1) (by simpa using hnlarge)
    omega
  have hsmall' := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hnsmall
  have hhalf : 2 * ⌊(n : ℝ) ^ θ⌋₊ ≤ n := by
    exact_mod_cast (show 2 * (⌊(n : ℝ) ^ θ⌋₊ : ℝ) ≤ n by linarith)
  exact deletionFactor_power_bound hk hhalf hfloor

/-- The likelihood bound vanishes for every positive margin `η`. -/
theorem deletionFactor_tendsto_zero (θ η : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η) :
    Tendsto (fun n : ℕ =>
      let k := ⌊(n : ℝ) ^ θ⌋₊
      Real.exp ((1 - θ - η) * Real.log n) * (n.choose (k - 1) : ℝ) / (n.choose k : ℝ))
      atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity)
    (deletionFactor_eventually_power_bound θ η hθ hθ1)
  simpa using ((tendsto_rpow_neg_atTop hη).comp hNat).const_mul (2 : ℝ)

end
end InfoTheory.PaperProofs.NoisyGroupTestingThreshold

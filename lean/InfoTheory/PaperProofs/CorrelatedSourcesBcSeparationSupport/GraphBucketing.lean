import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphRelaxation
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.AsymmetricDominance
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.AsymmetricEqualization
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphChannel
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GrayWynerLaws
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.Channel
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Dyadic entropy bucketing for finite bipartite graph channels. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers (map_pair_snd)
open InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport
  (condDist condDist_pmf_of_ne_zero condDist_map condEntropy_eq_sum_condDist)
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private theorem log2_two_rpow_bucket (x : ℝ) : log2 ((2 : ℝ) ^ x) = x :=
  Real.logb_rpow (by norm_num) (by norm_num)

private theorem two_rpow_log2_bucket {p : ℝ} (hp : 0 < p) : (2 : ℝ) ^ log2 p = p :=
  Real.rpow_logb (by norm_num) (by norm_num) hp

private theorem log2_bucket_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_nonneg (by norm_num))

private noncomputable def dyadicBucket (L : ℕ) {p : ℝ} (hp : p ≤ 1) : Fin (L + 1) :=
  if h : (2 : ℝ) ^ (-(L : ℝ)) < p then
    ⟨⌊-log2 p⌋₊ + 1, by
      have hp₀ := (Real.rpow_pos_of_pos (by norm_num) (-(L : ℝ))).trans h
      have hl : -(L : ℝ) < log2 p := by
        rw [← log2_two_rpow_bucket (-(L : ℝ))]
        exact div_lt_div_of_pos_right
          (Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _) h) (Real.log_pos (by norm_num))
      have hp₁ : log2 p ≤ 0 := by simpa [log2] using log2_bucket_mono hp₀ hp
      have hf : ⌊-log2 p⌋₊ < L := by
        rw [Nat.floor_lt (neg_nonneg.mpr hp₁)]
        linarith
      omega⟩
  else 0

private theorem dyadicBucket_eq_zero_iff (L : ℕ) {p : ℝ} (hp : p ≤ 1) :
    dyadicBucket L hp = 0 ↔ p ≤ (2 : ℝ) ^ (-(L : ℝ)) := by
  unfold dyadicBucket
  split_ifs with h
  · have hn : (⌊-log2 p⌋₊ + 1 : ℕ) ≠ 0 := by omega
    exact iff_of_false (fun h => hn (congrArg Fin.val h)) (not_le.mpr h)
  · exact iff_of_true rfl (le_of_not_gt h)

private theorem dyadicBucket_bounds (L : ℕ) {p : ℝ} (hp : p ≤ 1)
    (h : dyadicBucket L hp ≠ 0) :
    (2 : ℝ) ^ (-((dyadicBucket L hp).val : ℝ)) < p ∧
      ((dyadicBucket L hp).val : ℝ) - 1 ≤ -log2 p := by
  have hcut := lt_of_not_ge (fun hcut => h ((dyadicBucket_eq_zero_iff L hp).mpr hcut))
  have hp₀ := (Real.rpow_pos_of_pos (by norm_num) (-(L : ℝ))).trans hcut
  have hnonneg : 0 ≤ -log2 p := by
    apply neg_nonneg.mpr
    simpa [log2] using log2_bucket_mono hp₀ hp
  unfold dyadicBucket
  rw [dite_eq_left hcut]
  push_cast
  constructor
  · calc
      (2 : ℝ) ^ (-((⌊-log2 p⌋₊ : ℕ) + 1 : ℝ)) < 2 ^ log2 p := by
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        have hf := Nat.lt_floor_add_one (-log2 p)
        linarith
      _ = p := two_rpow_log2_bucket hp₀
  · simpa using Nat.floor_le hnonneg

private theorem supportEntropy_le {A : Type*} [Fintype A] (P : ProbDist A) (S : Finset A)
    (hS : ∀ a, 0 < P.pmf a → a ∈ S) : shannonEntropy P ≤ log2 (S.card : ℝ) := by
  classical
  have hz (a : A) (ha : a ∉ S) : P.pmf a = 0 :=
    le_antisymm (le_of_not_gt (fun h => ha (hS a h))) (P.nonneg a)
  have hsum : ∑ a ∈ S, P.pmf a = 1 := by
    rw [← P.sum_one]
    exact Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => hz a ha)
  have hne : S.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he] at hsum
  have : Nonempty ↥S := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let Q : ProbDist ↥S :=
    ⟨fun a => P.pmf a.1, fun a => P.nonneg a.1, by rwa [Finset.sum_coe_sort]⟩
  have he : shannonEntropy P = shannonEntropy Q := by
    unfold shannonEntropy
    change (∑ a, negPLogP (P.pmf a)) = ∑ a : ↥S, negPLogP (P.pmf a.1)
    rw [Finset.sum_coe_sort S (fun a => negPLogP (P.pmf a))]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (by intro a _ ha; simp [hz a ha, negPLogP])
  rw [he]
  simpa only [Fintype.card_coe] using shannonEntropy_le_log2_card Q

private theorem log2_bucket_card {A : Type*} [Fintype A] (P : ProbDist A) (L : ℕ)
    (i : Fin (L + 1)) (hi : i ≠ 0) :
    let b := fun a => dyadicBucket L (pmf_le_one P a)
    let S := Finset.univ.filter (fun a => b a = i)
    S.Nonempty → log2 (S.card : ℝ) ≤ min (i.val : ℝ) (log2 (Fintype.card A : ℝ)) := by
  intro b S hS
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  apply le_min
  · have hsum : (S.card : ℝ) * 2 ^ (-(i.val : ℝ)) ≤ 1 := by
      calc
        (S.card : ℝ) * 2 ^ (-(i.val : ℝ)) =
            ∑ _a ∈ S, (2 : ℝ) ^ (-(i.val : ℝ)) := by simp
        _ ≤ ∑ a ∈ S, P.pmf a := by
          refine Finset.sum_le_sum (fun a ha => ?_)
          have hb : b a = i := (Finset.mem_filter.mp ha).2
          have hnonzero : b a ≠ 0 := hb.symm ▸ hi
          have h := (dyadicBucket_bounds L (pmf_le_one P a) hnonzero).1.le
          change (2 : ℝ) ^ (-((b a).val : ℝ)) ≤ P.pmf a at h
          rwa [hb] at h
        _ ≤ 1 := by
          rw [← P.sum_one]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => P.nonneg a)
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), ← div_eq_mul_inv,
      div_le_one (Real.rpow_pos_of_pos (by norm_num) _)] at hsum
    exact (log2_bucket_mono hSpos hsum).trans_eq (log2_two_rpow_bucket _)
  · exact log2_bucket_mono hSpos (by exact_mod_cast Finset.card_le_univ S)

private theorem bucket_tail_rpow (M : ℕ) (hM : 2 ≤ M) :
    (2 : ℝ) ^ (-((⌈2 * log2 (M : ℝ)⌉₊ : ℕ) : ℝ)) ≤ 1 / (M : ℝ)^2 := by
  have hpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hceil := Nat.le_ceil (2 * log2 (M : ℝ))
  calc
    (2 : ℝ) ^ (-((⌈2 * log2 (M : ℝ)⌉₊ : ℕ) : ℝ)) ≤ 2 ^ (-(2 * log2 (M : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hceil)
    _ = 1 / (M : ℝ)^2 := by
      rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), mul_comm (2 : ℝ), Real.rpow_mul
        (by norm_num : 0 ≤ (2 : ℝ)), two_rpow_log2_bucket hpos, Real.rpow_two, one_div]

private theorem bucket_tail_mass {A : Type*} [Fintype A] (P : ProbDist A)
    (M : ℕ) (hA : Fintype.card A = M) (hM : 2 ≤ M) :
    let L := ⌈2 * log2 (M : ℝ)⌉₊
    ∑ a, P.pmf a * (if dyadicBucket L (pmf_le_one P a) = 0 then 1 else 0) ≤ 1 / (M : ℝ) := by
  intro L
  have hpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  calc
    _ ≤ ∑ _a : A, 1 / (M : ℝ)^2 := by
      refine Finset.sum_le_sum (fun a _ => ?_)
      split_ifs with h
      · rw [mul_one]
        exact ((dyadicBucket_eq_zero_iff L (pmf_le_one P a)).mp h).trans (bucket_tail_rpow M hM)
      · simp only [mul_zero]
        positivity
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hA]
      field_simp

private theorem bucket_score_le_entropy {A : Type*} [Fintype A] (P : ProbDist A)
    (M L : ℕ) :
    let score (i : Fin (L + 1)) := if i = 0 then 0 else min (i.val : ℝ) (log2 (M : ℝ)) - 1
    ∑ a, P.pmf a * score (dyadicBucket L (pmf_le_one P a)) ≤ shannonEntropy P := by
  intro score
  unfold shannonEntropy
  refine Finset.sum_le_sum (fun a _ => ?_)
  rw [InfoTheory.Known.negPLogP_eq_negMulLog (P.nonneg a)]
  by_cases h : dyadicBucket L (pmf_le_one P a) = 0
  · rw [show score (dyadicBucket L (pmf_le_one P a)) = 0 by simp [score, h], mul_zero]
    rw [← InfoTheory.Known.negPLogP_eq_negMulLog (P.nonneg a)]
    exact negPLogP_nonneg (pmf_le_one P a)
  · have hscore : score (dyadicBucket L (pmf_le_one P a)) =
        min ((dyadicBucket L (pmf_le_one P a)).val : ℝ) (log2 (M : ℝ)) - 1 := ite_eq_right h
    rw [hscore]
    change P.pmf a * _ ≤ Real.negMulLog (P.pmf a) / Real.log 2
    have he : Real.negMulLog (P.pmf a) / Real.log 2 = P.pmf a * (-log2 (P.pmf a)) := by
      unfold Real.negMulLog log2
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left
      ((sub_le_sub_right (min_le_left _ _) _).trans
        (dyadicBucket_bounds L (pmf_le_one P a) h).2) (P.nonneg a)

private theorem graph_bucket_joint_entropy {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (b : A → B) (S : B → Finset A) (cost : B → ℝ)
    (hs : ∀ x, 0 < P.pmf x → x ∈ S (b x))
    (hc : ∀ i, 0 < (P.map b).pmf i → log2 ((S i).card : ℝ) ≤ cost i) :
    shannonEntropy P ≤ shannonEntropy (P.map b) + ∑ i, (P.map b).pmf i * cost i := by
  classical
  let Q := P.map (fun x => (x, b x))
  have hQ : shannonEntropy Q = shannonEntropy P :=
    shannonEntropy_map_of_injective _ (fun _ _ h => congrArg Prod.fst h) P
  have hQsnd : Q.snd = P.map b := map_pair_snd P id b
  have hQpmf (x : A) (i : B) :
      Q.pmf (x,i) = if b x = i then P.pmf x else 0 := by
    simp only [Q, ProbDist.map]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  have hcond : condEntropy Q ≤ ∑ i, (P.map b).pmf i * cost i := by
    rw [condEntropy_eq_sum_condDist, ← hQsnd]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rcases eq_or_lt_of_le (Q.snd.nonneg i) with hi | hi
    · simp [← hi]
    apply mul_le_mul_of_nonneg_left _ hi.le
    refine (supportEntropy_le (condDist Q i) (S i) (fun x hx => ?_)).trans (hc i (hQsnd ▸ hi))
    rw [condDist_pmf_of_ne_zero Q hi.ne', hQpmf, lt_div_iff₀ hi, zero_mul] at hx
    split_ifs at hx with hx'
    · exact hx' ▸ hs x hx
    · exact (lt_irrefl _ hx).elim
  unfold condEntropy at hcond
  rw [hQ, hQsnd] at hcond
  linarith

/-- The edge set inside the Cartesian product of a left and a right vertex set. -/
def edgeRectangle {U V : Type*} [DecidableEq U] [DecidableEq V]
    (G : Finset (U × V)) (S : Finset U) (T : Finset V) : Finset (U × V) :=
  G.filter (fun x => x.1 ∈ S ∧ x.2 ∈ T)

/-- The supremum of the entropy profile penalty has the bounds in Proposition 2. -/
theorem profilePenalty_bounds {g : ℝ → ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h₁ : ∀ b, Monotone (fun a => g a b)) (h₂ : ∀ a, Monotone (g a)) (h₀ : g 0 0 = 0) :
    0 ≤ profilePenalty g c ∧ profilePenalty g c ≤ g 1 1 := by
  have hunit : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨by simpa [h₀] using profilePenalty_ge hc h₁ h₂ hunit hunit, ?_⟩
  unfold profilePenalty
  apply csSup_le
  · refine ⟨0, 0, hunit, 0, hunit, ?_⟩
    simp [h₀]
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact (sub_le_self _ (mul_nonneg hc (add_nonneg hx.1 hy.1))).trans
    ((h₁ y hx.2).trans (h₂ 1 hy.2))

private theorem pmf_map_pos_exists {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (f : A → B) {b : B} (hb : 0 < (P.map f).pmf b) :
    ∃ a, f a = b ∧ 0 < P.pmf a := by
  classical
  by_contra! h
  have hz (a : A) : (if f a = b then P.pmf a else 0) = 0 := by
    split_ifs with he
    · exact le_antisymm (h a he) (P.nonneg a)
    · rfl
  have hzero : (P.map f).pmf b = 0 := by
    simp [ProbDist.map, hz]
  exact hb.ne' hzero

section Dyadic

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

set_option maxHeartbeats 1200000 in
/-- Proposition 2, equation (star-entropy), for the actual edge-supported joint law.
The two sides may use different types of the same finite cardinality. -/
theorem graph_dyadic_entropy_bound (G : Finset (U × V)) (μ : ProbDist (U × V))
    (hμ : ∀ z, 0 < μ.pmf z → z ∈ G) (M : ℕ)
    (hU : Fintype.card U = M) (hV : Fintype.card V = M) (hM : 2 ≤ M)
    (g : ℝ → ℝ → ℝ) (hg₁ : ∀ b, Monotone (fun a => g a b))
    (hg₂ : ∀ a, Monotone (g a)) (hg₀ : g 0 0 = 0) (K c : ℝ) (hK : 0 ≤ K)
    (hc : c ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hprofile : ∀ (S : Finset U) (T : Finset V), (edgeRectangle G S T).Nonempty →
      log2 ((edgeRectangle G S T).card : ℝ) ≤
        g (log2 (S.card : ℝ) / log2 (M : ℝ)) (log2 (T.card : ℝ) / log2 (M : ℝ)) *
          log2 (M : ℝ) + K) :
    shannonEntropy μ - c * (shannonEntropy μ.fst + shannonEntropy μ.snd) ≤
      profilePenalty g c * log2 (M : ℝ) + bucketingOverhead M K c := by
  let D := log2 (M : ℝ)
  have hM₂ : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hD₁ : 1 ≤ D := (log2_two_rpow_bucket 1).ge.trans
    (by simpa using log2_bucket_mono (show (0 : ℝ) < 2 by norm_num) hM₂)
  have hD : 0 < D := by linarith
  have hc₀ : 0 ≤ c := by linarith [hc.1]
  let L := ⌈2 * D⌉₊
  let b₁ (u : U) := dyadicBucket L (pmf_le_one μ.fst u)
  let b₂ (v : V) := dyadicBucket L (pmf_le_one μ.snd v)
  let b (x : U × V) := (b₁ x.1, b₂ x.2)
  let P := μ.map b
  let S (i : Fin (L + 1)) := Finset.univ.filter (fun u => b₁ u = i)
  let T (j : Fin (L + 1)) := Finset.univ.filter (fun v => b₂ v = j)
  let R (z : Fin (L + 1) × Fin (L + 1)) := edgeRectangle G (S z.1) (T z.2)
  let cap (i : Fin (L + 1)) := min (i.val : ℝ) D
  let score (i : Fin (L + 1)) := if i = 0 then 0 else cap i - 1
  let C := profilePenalty g c * D + K
  let tail (z : Fin (L + 1) × Fin (L + 1)) := if z.1 = 0 ∨ z.2 = 0 then (1 : ℝ) else 0
  let cost (z : Fin (L + 1) × Fin (L + 1)) :=
    C + 2 * c + c * (score z.1 + score z.2) + (2 * D) * tail z
  have hC : 0 ≤ C :=
    add_nonneg (mul_nonneg (profilePenalty_bounds hc₀ hg₁ hg₂ hg₀).1 hD.le) hK
  have hscore (i : Fin (L + 1)) : 0 ≤ score i := by
    dsimp only [score, cap]
    split_ifs with hi
    · rfl
    apply sub_nonneg.mpr
    apply le_min _ hD₁
    exact_mod_cast (show 1 ≤ i.val by
      by_contra! hz
      exact hi (Fin.val_eq_zero_iff.mp (by omega)))
  have hR (x : U × V) (hx : 0 < μ.pmf x) : x ∈ R (b x) := by
    simp [R, b, edgeRectangle, S, T, hμ x hx]
  have hcost (z : Fin (L + 1) × Fin (L + 1)) (hz : 0 < P.pmf z) :
      log2 ((R z).card : ℝ) ≤ cost z := by
    obtain ⟨x, hx, hpos⟩ := pmf_map_pos_exists μ b hz
    have hmem : x ∈ R z := hx ▸ hR x hpos
    have hRne : (R z).Nonempty := ⟨x, hmem⟩
    by_cases ht : z.1 = 0 ∨ z.2 = 0
    · have hcard : (R z).card ≤ M * M := by
        simpa only [Fintype.card_prod, hU, hV] using Finset.card_le_univ (R z)
      have hcast : (0 : ℝ) < (R z).card := by exact_mod_cast hRne.card_pos
      calc
        _ ≤ log2 ((M : ℝ) * M) := log2_bucket_mono hcast (by exact_mod_cast hcard)
        _ = 2 * D := by
          change Real.logb 2 ((M : ℝ) * M) = 2 * Real.logb 2 M
          rw [Real.logb_mul (by positivity) (by positivity)]
          ring
        _ ≤ cost z := by
          have h := mul_nonneg hc₀ (add_nonneg (hscore z.1) (hscore z.2))
          dsimp only [cost, tail]
          rw [ite_eq_left ht, mul_one]
          linarith
    · obtain ⟨hzi,hzj⟩ := not_or.mp ht
      have hs : (S z.1).Nonempty :=
        ⟨x.1, (Finset.mem_filter.mp hmem).2.1⟩
      have ht' : (T z.2).Nonempty :=
        ⟨x.2, (Finset.mem_filter.mp hmem).2.2⟩
      have hS₁ : log2 ((S z.1).card : ℝ) ≤ cap z.1 := by
        simpa only [S, b₁, cap, D, hU] using log2_bucket_card μ.fst L z.1 hzi hs
      have hT₁ : log2 ((T z.2).card : ℝ) ≤ cap z.2 := by
        simpa only [T, b₂, cap, D, hV] using log2_bucket_card μ.snd L z.2 hzj ht'
      have hnorm (i : Fin (L + 1)) : cap i / D ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (le_min (Nat.cast_nonneg _) hD.le) hD.le, (div_le_one hD).mpr (min_le_right _ _)⟩
      have hpen := profilePenalty_ge hc₀ hg₁ hg₂ (hnorm z.1) (hnorm z.2)
      have hchanges := (hg₁ (log2 ((T z.2).card : ℝ) / D)
        (div_le_div_of_nonneg_right hS₁ hD.le)).trans
          (hg₂ (cap z.1 / D) (div_le_div_of_nonneg_right hT₁ hD.le))
      calc
        _ ≤ g (log2 ((S z.1).card : ℝ) / D) (log2 ((T z.2).card : ℝ) / D) * D + K :=
          hprofile (S z.1) (T z.2) hRne
        _ ≤ g (cap z.1 / D) (cap z.2 / D) * D + K :=
          add_le_add (mul_le_mul_of_nonneg_right hchanges hD.le) (le_refl K)
        _ ≤ (profilePenalty g c + c * (cap z.1 / D + cap z.2 / D)) * D + K :=
          add_le_add (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp hpen) hD.le) (le_refl K)
        _ = cost z := by
          dsimp only [cost, C, score, tail]
          rw [ite_eq_right hzi, ite_eq_right hzj, ite_eq_right ht]
          field_simp
          ring
  have hH := graph_bucket_joint_entropy μ b R cost hR hcost
  have hcardP : shannonEntropy P ≤ 2 * log2 (L + 1) := by
    refine (shannonEntropy_le_log2_card P).trans_eq ?_
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    change Real.logb 2 ((↑L + 1) * (↑L + 1)) = 2 * Real.logb 2 (↑L + 1)
    rw [Real.logb_mul (by positivity) (by positivity)]
    ring
  have hmap₁ : (μ.fst.map b₁) = P.map Prod.fst := by
    rw [← map_fst_eq_fst, map_comp_eq]
    change μ.map _ = (μ.map b).map Prod.fst
    rw [map_comp_eq]
    rfl
  have hmap₂ : (μ.snd.map b₂) = P.map Prod.snd := by
    rw [← map_snd_eq_snd, map_comp_eq]
    change μ.map _ = (μ.map b).map Prod.snd
    rw [map_comp_eq]
    rfl
  have hleft (f : Fin (L + 1) → ℝ) :
      (∑ z, P.pmf z * f z.1) = ∑ x, μ.fst.pmf x * f (b₁ x) := by
    exact (sum_pmf_mul_comp P Prod.fst f).trans
      (hmap₁ ▸ (sum_pmf_mul_comp μ.fst b₁ f).symm)
  have hright (f : Fin (L + 1) → ℝ) :
      (∑ z, P.pmf z * f z.2) = ∑ x, μ.snd.pmf x * f (b₂ x) := by
    exact (sum_pmf_mul_comp P Prod.snd f).trans
      (hmap₂ ▸ (sum_pmf_mul_comp μ.snd b₂ f).symm)
  have htail : (∑ z, P.pmf z * tail z) ≤ 2 / (M : ℝ) := by
    calc
      _ ≤ ∑ z, P.pmf z * ((if z.1 = 0 then (1 : ℝ) else 0) +
            (if z.2 = 0 then (1 : ℝ) else 0)) := by
        refine Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg z))
        dsimp only [tail]
        by_cases h₁ : z.1 = 0 <;> by_cases h₂ : z.2 = 0 <;> simp [h₁, h₂]
      _ ≤ (1 / M : ℝ) + (1 / M : ℝ) := by
        simp only [mul_add, Finset.sum_add_distrib]
        exact add_le_add
          ((hleft (fun i => if i = 0 then 1 else 0)).trans_le (bucket_tail_mass μ.fst M hU hM))
          ((hright (fun i => if i = 0 then 1 else 0)).trans_le (bucket_tail_mass μ.snd M hV hM))
      _ = 2 / (M : ℝ) := by ring
  have hsum : (∑ z, P.pmf z * cost z) ≤
      C + 2 * c + c * (shannonEntropy μ.fst + shannonEntropy μ.snd) + 4 * D / M := by
    have h₁ := (hleft score).trans_le (bucket_score_le_entropy μ.fst M L)
    have h₂ := (hright score).trans_le (bucket_score_le_entropy μ.snd M L)
    have he : (∑ z, P.pmf z * cost z) = C + 2 * c +
        c * ((∑ z, P.pmf z * score z.1) + ∑ z, P.pmf z * score z.2) +
        (2 * D) * ∑ z, P.pmf z * tail z := by
      simp only [cost, mul_add, Finset.sum_add_distrib]
      simp only [mul_left_comm _ c, mul_left_comm _ (2 * D), ← Finset.mul_sum]
      simp only [← Finset.sum_mul, P.sum_one, one_mul]
    rw [he]
    have hcscore := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc₀
    have hctail := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * D)
    have he' : 2 * D * (2 / (M : ℝ)) = 4 * D / M := by ring
    rw [he'] at hctail
    linarith
  change shannonEntropy μ ≤ shannonEntropy P + _ at hH
  change shannonEntropy μ - c * (shannonEntropy μ.fst + shannonEntropy μ.snd) ≤
    profilePenalty g c * D + bucketingOverhead M K c
  change _ ≤ profilePenalty g c * D + (K + 2 * log2 ((L : ℝ) + 1) + 4 * D / M + 2 * c)
  dsimp only [C] at hsum
  linarith

private theorem bucket_tail_mass_of_le {A : Type*} [Fintype A] (P : ProbDist A)
    (M : ℕ) (hA : Fintype.card A ≤ M) (hM : 2 ≤ M) :
    let L := ⌈2 * log2 (M : ℝ)⌉₊
    ∑ a, P.pmf a * (if dyadicBucket L (pmf_le_one P a) = 0 then 1 else 0) ≤ 1 / (M : ℝ) := by
  intro L
  have hpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  calc
    _ ≤ ∑ _a : A, 1 / (M : ℝ)^2 := by
      refine Finset.sum_le_sum (fun a _ => ?_)
      split_ifs with h
      · rw [mul_one]
        exact ((dyadicBucket_eq_zero_iff L (pmf_le_one P a)).mp h).trans (bucket_tail_rpow M hM)
      · rw [mul_zero]
        positivity
    _ ≤ (M : ℝ) * (1 / (M : ℝ)^2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)
    _ = _ := by field_simp

private theorem asymmetricEdgeProfile_mono_left (a b i y : ℝ) :
    Monotone (fun x => asymmetricEdgeProfile a b i x y) := by
  intro x x' hx
  dsimp [asymmetricEdgeProfile]
  gcongr

private theorem asymmetricEdgeProfile_mono_right (a b i x : ℝ) :
    Monotone (asymmetricEdgeProfile a b i x) := by
  intro y y' hy
  dsimp [asymmetricEdgeProfile]
  gcongr

private theorem asymmetric_profile_simplex {h : LPEntropies} (hh : h.InOpenCone)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 h.h₁) (hy : y ∈ Set.Icc 0 h.h₂) :
    ∃ ω : Fin 4 → ℝ, lpSimplex ω ∧ lpDemand1 h ω ≤ x ∧ lpDemand2 h ω ≤ y ∧
      asymmetricEdgeProfile h.a h.b h.i x y ≤ lpJoint h ω := by
  have h₁ : h.a+h.i = h.h₁ := by unfold LPEntropies.a LPEntropies.i; ring
  have h₂ : h.b+h.i = h.h₂ := by unfold LPEntropies.b LPEntropies.i; ring
  have h₁₂ : h.a+h.b+h.i = h.h₁₂ := by unfold LPEntropies.a LPEntropies.b LPEntropies.i; ring
  obtain ⟨f,A,B,O,hf,hA,hB,hO,hs,hx',hy',he⟩ := asymmetricConvexHullDominance hh.1 hh.2.1 hh.2.2
    (show x ∈ Set.Icc 0 (h.a+h.i) by rwa [h₁]) (show y ∈ Set.Icc 0 (h.b+h.i) by rwa [h₂])
  refine ⟨![f,B,A,O],⟨fun j => ?_,?_⟩,?_ ,?_,?_⟩
  · fin_cases j <;> assumption
  · unfold lpObjective
    change f+B+A+O = 1
    linarith
  · simpa [lpDemand1,h₁] using hx'
  · simpa [lpDemand2,h₂] using hy'
  · change _ ≤ f*h.h₁₂+B*h.b+A*h.a
    rw [← h₁₂]
    linarith only [he]

/-- The printed joint-entropy overhead for unequal alphabet sizes. -/
noncomputable def asymmetricBucketingOverhead (M : ℕ) (M₁ M₂ : ℕ) (K : ℝ) : ℝ :=
  K + 2*log2 ((⌈2*log2 (M : ℝ)⌉₊ : ℝ)+1) + 2*log2 ((M₁ : ℝ)*M₂)/M

theorem average_lpSimplex {A : Type*} [Fintype A] (P : ProbDist A)
    (w : A → Fin 4 → ℝ) (hw : ∀ a, lpSimplex (w a)) :
    lpSimplex (fun j => ∑ a, P.pmf a * w a j) := by
  refine ⟨fun j => Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) ((hw a).1 j),?_⟩
  simp only [lpObjective, ← Finset.sum_add_distrib, ← mul_add]
  have he (a : A) : w a 0+w a 1+w a 2+w a 3 = 1 := (hw a).2
  simp only [he, mul_one, P.sum_one]

theorem lpDemand1_average {A : Type*} [Fintype A] (P : ProbDist A)
    (h : LPEntropies) (w : A → Fin 4 → ℝ) :
    lpDemand1 h (fun j => ∑ a, P.pmf a * w a j) = ∑ a, P.pmf a * lpDemand1 h (w a) := by
  simp only [lpDemand1, Finset.sum_mul, mul_add, Finset.sum_add_distrib, mul_assoc]

theorem lpDemand2_average {A : Type*} [Fintype A] (P : ProbDist A)
    (h : LPEntropies) (w : A → Fin 4 → ℝ) :
    lpDemand2 h (fun j => ∑ a, P.pmf a * w a j) = ∑ a, P.pmf a * lpDemand2 h (w a) := by
  simp only [lpDemand2, Finset.sum_mul, mul_add, Finset.sum_add_distrib, mul_assoc]

theorem lpJoint_average {A : Type*} [Fintype A] (P : ProbDist A)
    (h : LPEntropies) (w : A → Fin 4 → ℝ) :
    lpJoint h (fun j => ∑ a, P.pmf a * w a j) = ∑ a, P.pmf a * lpJoint h (w a) := by
  simp only [lpJoint, Finset.sum_mul, mul_add, Finset.sum_add_distrib, mul_assoc]

set_option maxHeartbeats 1800000 in
/-- Theorem 4(2), equation (asym-bucket) on the actual edge-supported law.
The barycentric weights simultaneously witness both marginal entropy lower
bounds and the joint entropy upper bound. -/
theorem asymmetric_graph_dyadic_dominance (G : Finset (U × V)) (μ : ProbDist (U × V))
    (hμ : ∀ z, 0 < μ.pmf z → z ∈ G) (h : LPEntropies) (hh : h.InOpenCone)
    (M : ℕ) (hMU : Fintype.card U ≤ M) (hMV : Fintype.card V ≤ M) (hM : 2 ≤ M)
    (L K : ℝ) (hL : 0 < L) (hK : 0 ≤ K)
    (hU : log2 (Fintype.card U : ℝ) ≤ h.h₁*L) (hV : log2 (Fintype.card V : ℝ) ≤ h.h₂*L)
    (hprofile : ∀ (S : Finset U) (T : Finset V), (edgeRectangle G S T).Nonempty →
      log2 ((edgeRectangle G S T).card : ℝ) ≤
        L * asymmetricEdgeProfile h.a h.b h.i (log2 (S.card : ℝ)/L) (log2 (T.card : ℝ)/L) + K) :
    ∃ ω : Fin 4 → ℝ, lpSimplex ω ∧
      L * lpDemand1 h ω - 1 ≤ shannonEntropy μ.fst ∧
      L * lpDemand2 h ω - 1 ≤ shannonEntropy μ.snd ∧
      shannonEntropy μ ≤ L * lpJoint h ω + asymmetricBucketingOverhead M (Fintype.card U) (Fintype.card V) K := by
  let B := ⌈2 * log2 (M : ℝ)⌉₊
  let b₁ (u : U) := dyadicBucket B (pmf_le_one μ.fst u)
  let b₂ (v : V) := dyadicBucket B (pmf_le_one μ.snd v)
  let b (x : U × V) := (b₁ x.1,b₂ x.2)
  let P := μ.map b
  let J := Fin (B+1)
  let S (i : J) := Finset.univ.filter (fun u => b₁ u = i)
  let T (i : J) := Finset.univ.filter (fun v => b₂ v = i)
  let R (z : J × J) := edgeRectangle G (S z.1) (T z.2)
  let d₁ := log2 (Fintype.card U : ℝ)
  let d₂ := log2 (Fintype.card V : ℝ)
  let cap₁ (i : J) := min (i.val : ℝ) d₁
  let cap₂ (i : J) := min (i.val : ℝ) d₂
  let score₁ (i : J) := if i = 0 then 0 else cap₁ i-1
  let score₂ (i : J) := if i = 0 then 0 else cap₂ i-1
  let tail (z : J × J) : ℝ := if z.1 = 0 ∨ z.2 = 0 then 1 else 0
  let D := log2 ((Fintype.card U : ℝ) * Fintype.card V)
  have : Nonempty U := by
    by_contra h
    let : IsEmpty U := not_nonempty_iff.mp h
    simpa using μ.fst.sum_one
  have : Nonempty V := by
    by_contra h
    let : IsEmpty V := not_nonempty_iff.mp h
    simpa using μ.snd.sum_one
  have hucard : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast (Fintype.card_pos (α := U))
  have hvcard : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  have hd₁ : 0 ≤ d₁ := div_nonneg (Real.log_nonneg hucard) (Real.log_nonneg (by norm_num))
  have hd₂ : 0 ≤ d₂ := div_nonneg (Real.log_nonneg hvcard) (Real.log_nonneg (by norm_num))
  have hD : 0 ≤ D := by
    exact div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hucard hvcard)) (Real.log_nonneg (by norm_num))
  have hR (x : U × V) (hx : 0 < μ.pmf x) : x ∈ R (b x) := by
    simp [R,b,edgeRectangle,S,T,hμ x hx]
  have hscore₁ (i : J) : -1 ≤ score₁ i := by
    by_cases hi : i = 0
    · simp [score₁,hi]
    · rw [show score₁ i = cap₁ i-1 from ite_eq_right hi]
      have hc : 0 ≤ cap₁ i := le_min (Nat.cast_nonneg _) hd₁
      linarith only [hc]
  have hscore₂ (i : J) : -1 ≤ score₂ i := by
    by_cases hi : i = 0
    · simp [score₂,hi]
    · rw [show score₂ i = cap₂ i-1 from ite_eq_right hi]
      have hc : 0 ≤ cap₂ i := le_min (Nat.cast_nonneg _) hd₂
      linarith only [hc]
  have hw (z : J × J) : ∃ w : Fin 4 → ℝ, lpSimplex w ∧
      L*lpDemand1 h w ≤ score₁ z.1+1 ∧ L*lpDemand2 h w ≤ score₂ z.2+1 ∧
      (0 < P.pmf z → log2 ((R z).card : ℝ) ≤ L*lpJoint h w + K + D*tail z) := by
    by_cases hz : 0 < P.pmf z ∧ ¬ (z.1 = 0 ∨ z.2 = 0)
    · obtain ⟨x,hx,hxp⟩ := pmf_map_pos_exists μ b hz.1
      have hmem : x ∈ R z := hx ▸ hR x hxp
      have hne : (R z).Nonempty := ⟨x,hmem⟩
      obtain ⟨hzi,hzj⟩ := not_or.mp hz.2
      have hs : (S z.1).Nonempty := ⟨x.1,(Finset.mem_filter.mp hmem).2.1⟩
      have ht : (T z.2).Nonempty := ⟨x.2,(Finset.mem_filter.mp hmem).2.2⟩
      have hSc : log2 ((S z.1).card : ℝ) ≤ cap₁ z.1 := log2_bucket_card μ.fst B z.1 hzi hs
      have hTc : log2 ((T z.2).card : ℝ) ≤ cap₂ z.2 := log2_bucket_card μ.snd B z.2 hzj ht
      have hx' : cap₁ z.1 / L ∈ Set.Icc 0 h.h₁ := ⟨div_nonneg (le_min (Nat.cast_nonneg _) hd₁) hL.le,
        (div_le_iff₀ hL).mpr ((min_le_right _ _).trans hU)⟩
      have hy' : cap₂ z.2 / L ∈ Set.Icc 0 h.h₂ := ⟨div_nonneg (le_min (Nat.cast_nonneg _) hd₂) hL.le,
        (div_le_iff₀ hL).mpr ((min_le_right _ _).trans hV)⟩
      obtain ⟨w,hw₀,hxle,hyle,hele⟩ := asymmetric_profile_simplex hh hx' hy'
      refine ⟨w,hw₀,?_ ,?_,fun _ => ?_⟩
      · rw [show score₁ z.1 = cap₁ z.1-1 from ite_eq_right hzi,sub_add_cancel,mul_comm]
        exact (le_div_iff₀ hL).mp hxle
      · rw [show score₂ z.2 = cap₂ z.2-1 from ite_eq_right hzj,sub_add_cancel,mul_comm]
        exact (le_div_iff₀ hL).mp hyle
      · have hh₁ := asymmetricEdgeProfile_mono_left h.a h.b h.i (log2 ((T z.2).card : ℝ)/L)
          (div_le_div_of_nonneg_right hSc hL.le)
        have hh₂ := asymmetricEdgeProfile_mono_right h.a h.b h.i (cap₁ z.1/L)
          (div_le_div_of_nonneg_right hTc hL.le)
        rw [show tail z = 0 from ite_eq_right hz.2,mul_zero,add_zero]
        exact (hprofile _ _ hne).trans (add_le_add_left
          (mul_le_mul_of_nonneg_left (hh₁.trans (hh₂.trans hele)) hL.le) _)
    · let w : Fin 4 → ℝ := ![0,0,0,1]
      have hxw : lpDemand1 h w = 0 := by simp [w,lpDemand1]
      have hyw : lpDemand2 h w = 0 := by simp [w,lpDemand2]
      have hew : lpJoint h w = 0 := by simp [w,lpJoint]
      refine ⟨w,⟨?_,by norm_num [w,lpObjective]⟩,?_ ,?_,?_⟩
      · intro j
        fin_cases j <;> norm_num [w]
      · rw [hxw,mul_zero]; linarith [hscore₁ z.1]
      · rw [hyw,mul_zero]; linarith [hscore₂ z.2]
      · intro hzpos
        have ht : z.1 = 0 ∨ z.2 = 0 := Classical.not_not.mp (not_and.mp hz hzpos)
        obtain ⟨x,hx,hxp⟩ := pmf_map_pos_exists μ b hzpos
        have hne : (R z).Nonempty := ⟨x,hx ▸ hR x hxp⟩
        have hcard : (R z).card ≤ Fintype.card U * Fintype.card V := by
          simpa only [Fintype.card_prod] using Finset.card_le_univ (R z)
        have hle : log2 ((R z).card : ℝ) ≤ D := log2_bucket_mono
          (by exact_mod_cast hne.card_pos) (by exact_mod_cast hcard)
        rw [hew,show tail z = 1 from ite_eq_left ht,mul_zero,zero_add,mul_one]
        linarith
  choose w hw₀ hw₁ hw₂ hw₃ using hw
  let ω (j : Fin 4) := ∑ z, P.pmf z*w z j
  have hmap₁ : (μ.fst.map b₁) = P.map Prod.fst := by
    rw [← map_fst_eq_fst, map_comp_eq]
    change μ.map _ = (μ.map b).map Prod.fst
    rw [map_comp_eq]
    rfl
  have hmap₂ : (μ.snd.map b₂) = P.map Prod.snd := by
    rw [← map_snd_eq_snd, map_comp_eq]
    change μ.map _ = (μ.map b).map Prod.snd
    rw [map_comp_eq]
    rfl
  have hleft (f : J → ℝ) : (∑ z, P.pmf z * f z.1) = ∑ x, μ.fst.pmf x * f (b₁ x) :=
    (sum_pmf_mul_comp P Prod.fst f).trans (hmap₁ ▸ (sum_pmf_mul_comp μ.fst b₁ f).symm)
  have hright (f : J → ℝ) : (∑ z, P.pmf z * f z.2) = ∑ x, μ.snd.pmf x * f (b₂ x) :=
    (sum_pmf_mul_comp P Prod.snd f).trans (hmap₂ ▸ (sum_pmf_mul_comp μ.snd b₂ f).symm)
  have htail : (∑ z, P.pmf z * tail z) ≤ 2 / (M : ℝ) := by
    calc
      _ ≤ ∑ z, P.pmf z * ((if z.1 = 0 then (1 : ℝ) else 0) +
            (if z.2 = 0 then (1 : ℝ) else 0)) := by
        refine Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg z))
        dsimp only [tail]
        by_cases h₁ : z.1 = 0 <;> by_cases h₂ : z.2 = 0 <;> simp [h₁,h₂]
      _ ≤ (1 / M : ℝ) + (1 / M : ℝ) := by
        simp only [mul_add, Finset.sum_add_distrib]
        exact add_le_add
          ((hleft (fun i => if i = 0 then 1 else 0)).trans_le (bucket_tail_mass_of_le μ.fst M hMU hM))
          ((hright (fun i => if i = 0 then 1 else 0)).trans_le (bucket_tail_mass_of_le μ.snd M hMV hM))
      _ = _ := by ring
  refine ⟨ω,average_lpSimplex P w hw₀,?_ ,?_,?_⟩
  · have hscore := (hleft score₁).trans_le (bucket_score_le_entropy μ.fst (Fintype.card U) B)
    have hsum : (∑ z, P.pmf z * (L*lpDemand1 h (w z))) ≤ ∑ z, P.pmf z * (score₁ z.1+1) :=
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hw₁ z) (P.nonneg z))
    simp only [mul_left_comm _ L, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_one, P.sum_one] at hsum
    rw [show lpDemand1 h ω = _ from lpDemand1_average P h w]
    linarith
  · have hscore := (hright score₂).trans_le (bucket_score_le_entropy μ.snd (Fintype.card V) B)
    have hsum : (∑ z, P.pmf z * (L*lpDemand2 h (w z))) ≤ ∑ z, P.pmf z * (score₂ z.2+1) :=
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hw₂ z) (P.nonneg z))
    simp only [mul_left_comm _ L, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_one, P.sum_one] at hsum
    rw [show lpDemand2 h ω = _ from lpDemand2_average P h w]
    linarith
  · let cost (z : J × J) := L*lpJoint h (w z)+K+D*tail z
    have hH := graph_bucket_joint_entropy μ b R cost hR hw₃
    have hcardP : shannonEntropy P ≤ 2 * log2 (B + 1) := by
      refine (shannonEntropy_le_log2_card P).trans_eq ?_
      simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      change Real.logb 2 ((↑B + 1) * (↑B + 1)) = 2 * Real.logb 2 (↑B + 1)
      rw [Real.logb_mul (by positivity) (by positivity)]
      ring
    have hsum : (∑ z, P.pmf z * cost z) = L*lpJoint h ω+K+D*(∑ z, P.pmf z * tail z) := by
      rw [show lpJoint h ω = _ from lpJoint_average P h w]
      simp only [cost,mul_add,Finset.sum_add_distrib,mul_left_comm _ L,mul_left_comm _ D,
        ← Finset.mul_sum,← Finset.sum_mul,P.sum_one,one_mul]
    change shannonEntropy μ ≤ shannonEntropy P + _ at hH
    rw [hsum] at hH
    have hd := mul_le_mul_of_nonneg_left htail hD
    change _ ≤ L*lpJoint h ω+(K+2*log2 ((B : ℝ)+1)+2*D/M)
    rw [show D*(2/(M : ℝ)) = 2*D/M by ring] at hd
    linarith only [hH,hcardP,hd]

omit [DecidableEq U] [DecidableEq V] in
/-- A single-letter entropy penalty on edge-supported laws persists upon
conditioning on an arbitrary finite auxiliary. -/
theorem graph_conditional_entropy_penalty_le {A : Type*} [Fintype A]
    (G : Finset (U × V)) (Q : ProbDist ((U × V) × A))
    (hQ : ∀ x a, 0 < Q.pmf (x,a) → x ∈ G) (c B : ℝ)
    (hB : ∀ μ : ProbDist (U × V), (∀ z, 0 < μ.pmf z → z ∈ G) →
      shannonEntropy μ - c * (shannonEntropy μ.fst + shannonEntropy μ.snd) ≤ B) :
    condEntropy Q - c * (condEntropy (Q.map (fun z => (z.1.1,z.2))) +
      condEntropy (Q.map (fun z => (z.1.2,z.2)))) ≤ B := by
  let Q₁ := Q.map (fun z => (z.1.1,z.2))
  let Q₂ := Q.map (fun z => (z.1.2,z.2))
  have h₁ : Q₁.snd = Q.snd := by
    dsimp only [Q₁]
    rw [map_pair_snd, map_snd_eq_snd]
  have h₂ : Q₂.snd = Q.snd := by
    dsimp only [Q₂]
    rw [map_pair_snd, map_snd_eq_snd]
  change condEntropy Q - c * (condEntropy Q₁ + condEntropy Q₂) ≤ B
  rw [condEntropy_eq_sum_condDist Q, condEntropy_eq_sum_condDist Q₁,
    condEntropy_eq_sum_condDist Q₂, h₁, h₂]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [← mul_one B, ← Q.snd.sum_one, Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rcases eq_or_lt_of_le (Q.snd.nonneg a) with ha | ha
  · simp [← ha]
  have hQ₁ : condDist Q₁ a = (condDist Q a).fst :=
    (condDist_map Q Prod.fst ha.ne').trans (map_fst_eq_fst _)
  have hQ₂ : condDist Q₂ a = (condDist Q a).snd :=
    (condDist_map Q Prod.snd ha.ne').trans (map_snd_eq_snd _)
  rw [hQ₁, hQ₂, ← mul_add, mul_left_comm c, ← mul_sub, mul_comm B]
  apply mul_le_mul_of_nonneg_left _ ha.le
  refine hB _ (fun z hz => hQ z a ?_)
  rw [condDist_pmf_of_ne_zero Q ha.ne', lt_div_iff₀ ha, zero_mul] at hz
  exact hz

/-- All three asymmetric entropy bounds hold jointly for conditional laws,
with the barycentric point obtained by averaging the conditional weights. -/
theorem graph_conditional_dominance {A : Type*} [Fintype A]
    (G : Finset (U × V)) (Q : ProbDist ((U × V) × A))
    (hQ : ∀ x a, 0 < Q.pmf (x,a) → x ∈ G) (h : LPEntropies) (L η : ℝ)
    (hB : ∀ μ : ProbDist (U × V), (∀ z, 0 < μ.pmf z → z ∈ G) →
      ∃ ω : Fin 4 → ℝ, lpSimplex ω ∧ L * lpDemand1 h ω - 1 ≤ shannonEntropy μ.fst ∧
        L * lpDemand2 h ω - 1 ≤ shannonEntropy μ.snd ∧ shannonEntropy μ ≤ L * lpJoint h ω + η) :
    ∃ ω : Fin 4 → ℝ, lpSimplex ω ∧
      L * lpDemand1 h ω - 1 ≤ condEntropy (Q.map (fun z => (z.1.1,z.2))) ∧
      L * lpDemand2 h ω - 1 ≤ condEntropy (Q.map (fun z => (z.1.2,z.2))) ∧
      condEntropy Q ≤ L * lpJoint h ω + η := by
  let Q₁ := Q.map (fun z => (z.1.1,z.2))
  let Q₂ := Q.map (fun z => (z.1.2,z.2))
  have h₁ : Q₁.snd = Q.snd := by
    dsimp only [Q₁]
    rw [map_pair_snd, map_snd_eq_snd]
  have h₂ : Q₂.snd = Q.snd := by
    dsimp only [Q₂]
    rw [map_pair_snd, map_snd_eq_snd]
  have hex (a : A) : ∃ w : Fin 4 → ℝ, lpSimplex w ∧ (0 < Q.snd.pmf a →
      L * lpDemand1 h w - 1 ≤ shannonEntropy (condDist Q₁ a) ∧
      L * lpDemand2 h w - 1 ≤ shannonEntropy (condDist Q₂ a) ∧
      shannonEntropy (condDist Q a) ≤ L * lpJoint h w + η) := by
    by_cases ha : 0 < Q.snd.pmf a
    · have hQ₁ : condDist Q₁ a = (condDist Q a).fst :=
        (condDist_map Q Prod.fst ha.ne').trans (map_fst_eq_fst _)
      have hQ₂ : condDist Q₂ a = (condDist Q a).snd :=
        (condDist_map Q Prod.snd ha.ne').trans (map_snd_eq_snd _)
      obtain ⟨w,hw,hwa,hwb,hwc⟩ := hB (condDist Q a) (fun x hx => hQ x a (by
        rwa [condDist_pmf_of_ne_zero Q ha.ne', lt_div_iff₀ ha, zero_mul] at hx))
      exact ⟨w,hw,fun _ => ⟨hQ₁ ▸ hwa,hQ₂ ▸ hwb,hwc⟩⟩
    · let w : Fin 4 → ℝ := ![0,0,0,1]
      refine ⟨w,⟨?_,by norm_num [w,lpObjective]⟩,fun h' => (ha h').elim⟩
      intro j
      fin_cases j <;> norm_num [w]
  choose w hw₀ hw using hex
  let ω (j : Fin 4) := ∑ a, Q.snd.pmf a*w a j
  refine ⟨ω,average_lpSimplex Q.snd w hw₀,?_ ,?_,?_⟩
  · change _ ≤ condEntropy Q₁
    rw [condEntropy_eq_sum_condDist, h₁,show lpDemand1 h ω = _ from lpDemand1_average Q.snd h w]
    have hs : (∑ a, Q.snd.pmf a * (L * lpDemand1 h (w a) - 1)) ≤
        ∑ a, Q.snd.pmf a * shannonEntropy (condDist Q₁ a) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rcases eq_or_lt_of_le (Q.snd.nonneg a) with ha | ha
      · simp [← ha]
      · exact mul_le_mul_of_nonneg_left (hw a ha).1 ha.le
    simpa only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ L, ← Finset.mul_sum, mul_one, Q.snd.sum_one] using hs
  · change _ ≤ condEntropy Q₂
    rw [condEntropy_eq_sum_condDist, h₂,show lpDemand2 h ω = _ from lpDemand2_average Q.snd h w]
    have hs : (∑ a, Q.snd.pmf a * (L * lpDemand2 h (w a) - 1)) ≤
        ∑ a, Q.snd.pmf a * shannonEntropy (condDist Q₂ a) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rcases eq_or_lt_of_le (Q.snd.nonneg a) with ha | ha
      · simp [← ha]
      · exact mul_le_mul_of_nonneg_left (hw a ha).2.1 ha.le
    simpa only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ L, ← Finset.mul_sum, mul_one, Q.snd.sum_one] using hs
  · rw [condEntropy_eq_sum_condDist,show lpJoint h ω = _ from lpJoint_average Q.snd h w]
    have hs : (∑ a, Q.snd.pmf a * shannonEntropy (condDist Q a)) ≤
        ∑ a, Q.snd.pmf a * (L * lpJoint h (w a) + η) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rcases eq_or_lt_of_le (Q.snd.nonneg a) with ha | ha
      · simp [← ha]
      · exact mul_le_mul_of_nonneg_left (hw a ha).2.2 ha.le
    simpa only [mul_add, Finset.sum_add_distrib, mul_left_comm _ L, ← Finset.mul_sum, ← Finset.sum_mul,
      Q.snd.sum_one,one_mul] using hs


/-- The uniform law on graph edges has entropy equal to the log edge count. -/
theorem shannonEntropy_edgeSource (G : Finset (U × V)) (hG : G.Nonempty) :
    shannonEntropy (edgeSource G hG) = log2 (G.card : ℝ) := by
  let : Nonempty ↥G := ⟨⟨hG.choose, hG.choose_spec⟩⟩
  have hQ : (ProbDist.uniform : ProbDist ↥G).map Subtype.val = edgeSource G hG := by
    apply probDist_eq_of_pmf
    intro x
    by_cases hx : x ∈ G
    · let z : ↥G := ⟨x,hx⟩
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single z]
      · simp [z, ProbDist.uniform, edgeSource, hx]
      · intro w _ hw
        have hne : w.val ≠ x := fun h => hw (Subtype.ext h)
        simp [hne]
      · simp
    · unfold ProbDist.map
      have hz (z : ↥G) : z.val ≠ x := fun h => hx (h ▸ z.property)
      simp [hz, edgeSource, hx]
  rw [← hQ, shannonEntropy_map_of_injective _ Subtype.val_injective]
  simpa only [Fintype.card_coe] using (InfoTheory.Known.shannonEntropy_uniform (α := ↥G))

/-- Appendix A's weighted Gray–Wyner converse for the uniform edge law. -/
theorem graph_grayWyner_weighted_bound (G : Finset (U × V)) (hG : G.Nonempty)
    {l B : ℝ} (hl : 0 ≤ l)
    (hB : ∀ μ : ProbDist (U × V), (∀ z, 0 < μ.pmf z → z ∈ G) →
      shannonEntropy μ - (1 / (1 + l)) * (shannonEntropy μ.fst + shannonEntropy μ.snd) ≤ B)
    {r : Rates} (hr : r ∈ grayWynerRegion (edgeSource G hG)) :
    (1 + l) * (log2 (G.card : ℝ) - B) ≤ weightedRate l r := by
  rw [grayWynerRegion_eq_closure] at hr
  obtain hclosed : IsClosed {r : Rates | (1 + l) * (log2 (G.card : ℝ) - B) ≤ weightedRate l r} :=
    isClosed_le continuous_const (by
      unfold weightedRate
      exact ((continuous_const.mul (continuous_apply 0)).add (continuous_apply 1)).add
        (continuous_apply 2))
  refine closure_minimal (fun s hs => ?_) hclosed hr
  obtain ⟨m,Q,hQ,h₀,h₁,h₂⟩ := hs
  have hGQ (x : U × V) (a : Fin m) (h : 0 < Q.pmf (x,a)) : x ∈ G := by
    have hle : Q.pmf (x,a) ≤ Q.fst.pmf x :=
      Finset.single_le_sum (fun a' _ => Q.nonneg (x,a')) (Finset.mem_univ a)
    rw [hQ] at hle
    by_contra hnot
    simp [edgeSource, hnot] at hle
    exact (not_lt_of_ge hle) h
  have hbound := graph_conditional_entropy_penalty_le G Q hGQ _ B hB
  have hpos : 0 < 1 + l := by linarith
  have hmult := mul_le_mul_of_nonneg_left hbound hpos.le
  unfold mutualInfo at h₀
  rw [hQ, shannonEntropy_edgeSource G hG] at h₀
  have h₀' := mul_le_mul_of_nonneg_left h₀ hpos.le
  have hcancel : (1 + l) * (1 / (1 + l)) = 1 := by field_simp
  rw [mul_sub, ← mul_assoc, hcancel, one_mul] at hmult
  change (1 + l) * (log2 (G.card : ℝ) - B) ≤ weightedRate l s
  unfold weightedRate
  unfold condEntropy at hmult h₁ h₂
  linarith only [hmult, h₀', h₁, h₂]

end Dyadic

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

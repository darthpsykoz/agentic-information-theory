module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Order.Compact

/-!
# Product-reference weights for the classical CMI continuity bound

The rational objective in the weight construction is maximized by a vector
uniform on its positive support. Holding the sum of two entries fixed makes
their contribution strictly convex in their product.
-/

namespace InfoTheory.Solutions.ConditionalEntropySharpContinuitySupport

open scoped BigOperators

private noncomputable def score (u T x : ℝ) : ℝ :=
  x ^ 2 * (T / (1 + u * x) - 1)

private noncomputable def pairScore (u T S z : ℝ) : ℝ :=
  T / u ^ 2 * (u * S - 2 + (2 + u * S) / (1 + u * S + u ^ 2 * z)) -
    S ^ 2 + 2 * z

private theorem pairScore_eq {u T a b : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    score u T a + score u T b = pairScore u T (a + b) (a * b) := by
  have h₁ : 0 < 1 + u * a := by positivity
  have h₂ : 0 < 1 + u * b := by positivity
  have hprod : 1 + u * (a + b) + u ^ 2 * (a * b) = (1 + u * a) * (1 + u * b) := by ring
  rw [pairScore, hprod]
  unfold score
  field_simp; ring

private theorem inv_strict_chord {p q θ : ℝ}
    (hp : 0 < p) (hq : p < q) (hθ : 0 < θ) (hθ' : θ < 1) :
    1 / ((1 - θ) * p + θ * q) < (1 - θ) * (1 / p) + θ * (1 / q) := by
  have hq₀ : 0 < q := hp.trans hq
  have hm : 0 < (1 - θ) * p + θ * q := by positivity
  have heq : (1 - θ) * (1 / p) + θ * (1 / q) - 1 / ((1 - θ) * p + θ * q) =
      θ * (1 - θ) * (q - p)^2 / (p * q * ((1 - θ) * p + θ * q)) := by
    field_simp; ring
  have hpos : 0 < θ * (1 - θ) * (q - p)^2 / (p * q * ((1 - θ) * p + θ * q)) := by
    exact div_pos (mul_pos (mul_pos hθ (sub_pos.mpr hθ')) (pow_pos (sub_pos.mpr hq) _))
      (by positivity)
  linarith

private theorem pair_improvement {u T a b : ℝ}
    (hu : 0 < u) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    score u T a + score u T b <
      max (score u T (a + b) + score u T 0)
        (score u T ((a + b) / 2) + score u T ((a + b) / 2)) := by
  let S := a + b
  let z := a * b
  let Z := (S / 2) * (S / 2)
  let θ := z / Z
  have hS : 0 < S := add_pos ha hb
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hz : 0 < z := mul_pos ha hb
  have hzZ : z < Z := by
    have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
    dsimp [z, Z, S]
    nlinarith
  have hθ : 0 < θ := div_pos hz hZ
  have hθ' : θ < 1 := (div_lt_one hZ).2 hzZ
  have hθZ : θ * Z = z := div_mul_cancel₀ _ hZ.ne'
  have hp : 0 < 1 + u * S := by positivity
  have hq : 1 + u * S < 1 + u * S + u ^ 2 * Z := lt_add_of_pos_right _ (by positivity)
  have hmix :
      (1 - θ) * (1 + u * S) + θ * (1 + u * S + u ^ 2 * Z) =
        1 + u * S + u ^ 2 * z := by
    rw [← hθZ]
    ring
  have hinv := inv_strict_chord hp hq hθ hθ'
  rw [hmix] at hinv
  have hc : 0 < T / u ^ 2 * (2 + u * S) := by positivity
  have hlt := mul_lt_mul_of_pos_left hinv hc
  have hchord : pairScore u T S z <
      (1 - θ) * pairScore u T S 0 + θ * pairScore u T S Z := by
    simp only [pairScore, div_eq_mul_inv] at hlt ⊢
    rw [← hθZ] at hlt ⊢
    ring_nf at hlt ⊢
    linarith only [hlt]
  have hle : (1 - θ) * pairScore u T S 0 + θ * pairScore u T S Z ≤
      max (pairScore u T S 0) (pairScore u T S Z) := by
    calc
      _ ≤ (1 - θ) * max (pairScore u T S 0) (pairScore u T S Z) +
          θ * max (pairScore u T S 0) (pairScore u T S Z) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ.le)
      _ = _ := by ring
  have hmerge := pairScore_eq (T := T) hu hS.le (le_refl (0 : ℝ))
  have hbalance := pairScore_eq (T := T) hu (le_of_lt (half_pos hS)) (le_of_lt (half_pos hS))
  rw [add_zero, mul_zero] at hmerge
  rw [show S / 2 + S / 2 = S by ring] at hbalance
  rw [pairScore_eq (T := T) hu ha.le hb.le]
  change pairScore u T S z <
    max (score u T S + score u T 0) (score u T (S / 2) + score u T (S / 2))
  rw [hmerge, hbalance]
  exact hchord.trans_le hle

private theorem sum_replace_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (f : ℝ → ℝ) {i j : ι} (hij : i ≠ j) (a b : ℝ) :
    (∑ k, f (Function.update (Function.update x i a) j b k)) + (f (x i) + f (x j)) =
      (∑ k, f (x k)) + (f a + f b) := by
  have hj : j ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  have hi : i ∈ (Finset.univ : Finset ι).erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hj]
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hi]
  simp only [Function.update_self, Function.update_of_ne hij]
  have hrest : (∑ k ∈ (Finset.univ.erase j).erase i,
      f (Function.update (Function.update x i a) j b k)) =
      ∑ k ∈ (Finset.univ.erase j).erase i, f (x k) := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hki, hk'⟩ := Finset.mem_erase.mp hk
    have hkj := (Finset.mem_erase.mp hk').1
    simp [Function.update_of_ne hki, Function.update_of_ne hkj]
  rw [hrest]
  ring

/-- The weighted rational sum is bounded by one of its values on a uniform support. -/
public theorem rational_sum_le_uniform_support {ι : Type*} [Fintype ι] {u T : ℝ}
    (hu : 0 < u) (hT : 0 < T) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card ι ∧
      ∑ i, (x i)^2 * (T / (1 + u * x i) - 1) ≤ T / ((k : ℝ) + u) - 1 / (k : ℝ) := by
  classical
  let Δ : Set (ι → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1}
  have hΔ : IsCompact Δ := by
    have heq : Δ = (Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1)) ∩
        {y | ∑ i, y i = (1 : ℝ)} := by
      ext y
      constructor
      · rintro ⟨hy, hy'⟩
        refine ⟨fun i _ => ⟨hy i, ?_⟩, hy'⟩
        rw [← hy']
        exact Finset.single_le_sum (fun j _ => hy j) (Finset.mem_univ i)
      · rintro ⟨hy, hy'⟩
        exact ⟨fun i => (hy i (Set.mem_univ i)).1, hy'⟩
    rw [heq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hcont : ContinuousOn (fun y : ι → ℝ => ∑ i, score u T (y i)) Δ := by
    apply continuousOn_finsetSum
    intro i _
    unfold score
    have hi : ContinuousOn (fun y : ι → ℝ => y i) Δ := (continuous_apply i).continuousOn
    exact (hi.pow 2).mul
      ((continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul hi))
        (fun y hy => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu.le (hy.1 i))))).sub
        continuousOn_const)
  obtain ⟨y, hy, hmax⟩ := hΔ.exists_isMaxOn ⟨x, hx, hsum⟩ hcont
  have hequal (i j : ι) (hi : 0 < y i) (hj : 0 < y j) : y i = y j := by
    by_contra hne
    have hij : i ≠ j := fun h => hne (congrArg y h)
    have hle (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = y i + y j) :
        score u T a + score u T b ≤ score u T (y i) + score u T (y j) := by
      let w := Function.update (Function.update y i a) j b
      have hw : w ∈ Δ := by
        refine ⟨fun l => ?_, ?_⟩
        · by_cases hlj : l = j
          · subst l; simpa [w] using hb
          by_cases hli : l = i
          · subst l; simpa [w, hij] using ha
          · simpa [w, Function.update_of_ne hli, Function.update_of_ne hlj] using hy.1 l
        · change ∑ l, w l = 1
          have h := sum_replace_two y id hij a b
          change (∑ l, w l) + (y i + y j) = (∑ l, y l) + (a + b) at h
          linarith [hy.2]
      have h := sum_replace_two y (score u T) hij a b
      have hwle := hmax hw
      change (∑ l, score u T (w l)) ≤ ∑ l, score u T (y l) at hwle
      linarith
    have hmerge := hle (y i + y j) 0 (add_nonneg hi.le hj.le) le_rfl (add_zero _)
    have hhalf := div_nonneg (add_nonneg hi.le hj.le) (by norm_num : (0 : ℝ) ≤ 2)
    have hbalance := hle ((y i + y j) / 2) ((y i + y j) / 2) hhalf hhalf (by ring)
    exact (not_lt_of_ge (max_le hmerge hbalance)) (pair_improvement hu hT hi hj hne)
  let support := Finset.univ.filter fun i => 0 < y i
  have hysum : ∑ i ∈ support, y i = 1 := by
    rw [← hy.2]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    exact le_antisymm (le_of_not_gt fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
      (hy.1 i)
  have hne : support.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hysum
  let k := support.card
  have hk : 0 < k := Finset.card_pos.mpr hne
  obtain ⟨j, hj⟩ := hne
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hcommon (i : ι) (hi : i ∈ support) : y i = y j :=
    hequal i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hval : y j = 1 / (k : ℝ) := by
    have h := calc
      (k : ℝ) * y j = ∑ i ∈ support, y j := by simp [k]
      _ = ∑ i ∈ support, y i := Finset.sum_congr rfl fun i hi => (hcommon i hi).symm
      _ = 1 := hysum
    exact (eq_div_iff hkR.ne').2 (by linarith)
  have hbest : (∑ i, score u T (y i)) = T / ((k : ℝ) + u) - 1 / (k : ℝ) := by
    calc
      _ = ∑ i ∈ support, score u T (y i) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have hz : y i = 0 :=
          le_antisymm (le_of_not_gt fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
            (hy.1 i)
        simp [hz, score]
      _ = ∑ i ∈ support, score u T (1 / (k : ℝ)) :=
        Finset.sum_congr rfl fun i hi => by rw [hcommon i hi, hval]
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, ← show k = support.card by rfl, score]
        have hku : 0 < (k : ℝ) + u := by positivity
        have hden : 0 < 1 + u * (1 / (k : ℝ)) := by positivity
        field_simp
  refine ⟨k, hk, Finset.card_le_univ _, ?_⟩
  change (∑ i, score u T (x i)) ≤ _
  rw [← hbest]
  exact hmax (show x ∈ Δ from ⟨hx, hsum⟩)

private theorem exists_fill_to_one {ι : Type*} [Fintype ι] {c : ℝ} (l : ι → ℝ)
    (hlc : ∀ i, l i ≤ c)
    (hlo : ∑ i, l i ≤ 1) (hhi : 1 ≤ (Fintype.card ι : ℝ) * c) :
    ∃ x : ι → ℝ, (∀ i, l i ≤ x i) ∧ (∀ i, x i ≤ c) ∧ ∑ i, x i = 1 := by
  by_cases heq : ∑ i, l i = 1
  · exact ⟨l, fun _ => le_rfl, hlc, heq⟩
  let S := ∑ i, l i
  let C := (Fintype.card ι : ℝ) * c
  have hgap : 0 < C - S := sub_pos.mpr ((lt_of_le_of_ne hlo heq).trans_le hhi)
  let θ := (1 - S) / (C - S)
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) hgap.le
  have hθ' : θ ≤ 1 := (div_le_one hgap).2 (sub_le_sub_right hhi S)
  refine ⟨fun i => l i + θ * (c - l i), ?_, ?_, ?_⟩
  · exact fun i => le_add_of_nonneg_right (mul_nonneg hθ (sub_nonneg.mpr (hlc i)))
  · intro i
    have h := mul_le_mul_of_nonneg_right hθ' (sub_nonneg.mpr (hlc i))
    linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change S + θ * (C - S) = 1
    rw [div_mul_cancel₀ _ hgap.ne']
    ring

/-- A diagonal tilt of a product law with controlled total mass. For the
classical CMI dual bound, take `T = minₖ (u+k)(v+1/k)`. The hypotheses
`hcap` and `hT` encode its lower bound and its upper bound at each support size. -/
public theorem exists_product_reference_weights {ι : Type*} [Fintype ι] [Nonempty ι]
    {u v T : ℝ} (hu : 0 ≤ u)
    (hcap : 1 + u / (Fintype.card ι : ℝ) ≤ T)
    (hT : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → T ≤ ((k : ℝ) + u) * (v + 1 / (k : ℝ)))
    (r s : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (hrsum : ∑ i, r i = 1) (hssum : ∑ i, s i = 1) :
    ∃ w : ι → ℝ, (∀ i, 1 ≤ w i) ∧ (∀ i, w i ≤ T) ∧
      ∑ i, w i = (Fintype.card ι : ℝ) + u ∧
      1 + ∑ i, r i * s i * (T / w i - 1) ≤ 1 + v := by
  classical
  have hd : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hT₁ : 1 ≤ T := (le_add_of_nonneg_right (div_nonneg hu hd.le)).trans hcap
  rcases hu.eq_or_lt with rfl | hu
  · refine ⟨fun _ => 1, fun _ => le_rfl, fun _ => hT₁, by simp, ?_⟩
    have hT' := hT 1 le_rfl (Nat.succ_le_of_lt (Fintype.card_pos (α := ι)))
    norm_num at hT'
    simp only [div_one]
    have hprod (i : ι) : r i * s i ≤ r i := by
      have hsi : s i ≤ 1 := by
        rw [← hssum]
        exact Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)
      simpa using mul_le_mul_of_nonneg_left hsi (hr i)
    have hle : ∑ i, r i * s i * (T - 1) ≤ T - 1 := calc
      _ ≤ ∑ i, r i * (T - 1) := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hprod i) (sub_nonneg.mpr hT₁)
      _ = T - 1 := by rw [← Finset.sum_mul, hrsum, one_mul]
    linarith
  · let c := (T - 1) / u
    have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hT₁) hu.le
    have huc : u * c = T - 1 := by
      rw [mul_comm u c]
      exact div_mul_cancel₀ _ hu.ne'
    have hcapacity : 1 ≤ (Fintype.card ι : ℝ) * c := by
      have h := (div_le_iff₀ hd).1 (show u / (Fintype.card ι : ℝ) ≤ T - 1 by linarith)
      dsimp [c]
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hu).2 (by simpa [one_mul, mul_comm] using h)
    let g (i : ι) := Real.sqrt (r i) * Real.sqrt (s i)
    let l (i : ι) := min c (g i)
    have hg : ∀ i, 0 ≤ g i := fun i => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hlsum : ∑ i, l i ≤ 1 := calc
      _ ≤ ∑ i, g i := Finset.sum_le_sum fun i _ => min_le_right _ _
      _ ≤ 1 := by simpa [g, hrsum, hssum] using Real.sum_sqrt_mul_sqrt_le Finset.univ hr hs
    obtain ⟨x, hlx, hxc, hxsum⟩ := exists_fill_to_one l
      (fun _ => min_le_left _ _) hlsum hcapacity
    have hx (i : ι) : 0 ≤ x i := (le_min hc (hg i)).trans (hlx i)
    let w (i : ι) := 1 + u * x i
    have hw₁ (i : ι) : 1 ≤ w i := le_add_of_nonneg_right (mul_nonneg hu.le (hx i))
    have hwT (i : ι) : w i ≤ T := by
      have h := mul_le_mul_of_nonneg_left (hxc i) hu.le
      rw [huc] at h
      dsimp [w]
      linarith
    refine ⟨w, hw₁, hwT, ?_, ?_⟩
    · simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hxsum, mul_one,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    · have hterm (i : ι) :
          r i * s i * (T / w i - 1) ≤
            (x i)^2 * (T / (1 + u * x i) - 1) := by
        by_cases hclip : c ≤ g i
        · have hxc' : x i = c := le_antisymm (hxc i) (by simpa [l, min_eq_left hclip] using hlx i)
          have hw : w i = T := by dsimp [w]; rw [hxc', huc]; ring
          have hT₀ : T ≠ 0 := by linarith
          change r i * s i * (T / w i - 1) ≤ (x i)^2 * (T / w i - 1)
          simp [hw, hT₀]
        · have hgx : g i ≤ x i := by simpa [l, min_eq_right (le_of_not_ge hclip)] using hlx i
          have hsq : (g i)^2 = r i * s i := by
            rw [show g i = Real.sqrt (r i) * Real.sqrt (s i) by rfl, mul_pow,
              Real.sq_sqrt (hr i), Real.sq_sqrt (hs i)]
          have hwpos : 0 < w i := zero_lt_one.trans_le (hw₁ i)
          have hfac : 0 ≤ T / w i - 1 := sub_nonneg.mpr ((le_div_iff₀ hwpos).2 (by simpa using hwT i))
          exact mul_le_mul_of_nonneg_right (hsq ▸ pow_le_pow_left₀ (hg i) hgx 2) hfac
      obtain ⟨k, hk, hkd, hbound⟩ :=
        rational_sum_le_uniform_support hu (zero_lt_one.trans_le hT₁) x hx hxsum
      have hku : 0 < (k : ℝ) + u := by positivity
      have hkv : T / ((k : ℝ) + u) - 1 / (k : ℝ) ≤ v := by
        have h : T / ((k : ℝ) + u) ≤ v + 1 / (k : ℝ) :=
          (div_le_iff₀ hku).2 (by simpa [mul_comm] using hT k hk hkd)
        linarith
      have hsum := (Finset.sum_le_sum fun i _ => hterm i).trans (hbound.trans hkv)
      linarith

open Lean in
run_cmd do
  for result in [``rational_sum_le_uniform_support, ``exists_product_reference_weights] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.ConditionalEntropySharpContinuitySupport

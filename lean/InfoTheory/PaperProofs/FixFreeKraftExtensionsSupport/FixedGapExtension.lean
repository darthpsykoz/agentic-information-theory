import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.FavorableEnds
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.TransitionDeficit
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.WindowSelection
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Uniform extensions at any fixed gap under the favorable-end condition. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset

private theorem cube_le_twoPow {t : ℕ} (ht : 10 ≤ t) : t ^ 3 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    have hnR : (10 : ℚ) ≤ n := by exact_mod_cast hn
    have hstep : ((n : ℚ) + 1) ^ 3 ≤ (5 / 4 * (n : ℚ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [mul_pow] at hstep
    have ht : ((n : ℚ) + 1) ^ 3 ≤ 2 * (n : ℚ) ^ 3 := hstep.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have ht' : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by exact_mod_cast ht
    calc
      _ ≤ 2 * n ^ 3 := ht'
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ ih
      _ = _ := Nat.mul_comm _ _

private theorem exists_small_window_loss (q d : ℕ) (hq : 2 ≤ q) {γ : ℚ} (hγ : 0 < γ) :
    ∃ h l : ℕ, 1 ≤ l ∧ d + l ≤ h ∧
      (h : ℚ) / (q : ℚ) ^ l + ((d + l - 1 : ℕ) : ℚ) / h ≤ γ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((3 : ℚ) / γ)
  let t := n + d + 10
  let h := q ^ t
  let l := 2 * t
  have ht : 10 ≤ t := by dsimp [t]; omega
  have hdt : d ≤ t := by dsimp [t]; omega
  have hCube : t ^ 3 ≤ h := (cube_le_twoPow ht).trans (Nat.pow_le_pow_left hq _)
  have hLen : d + l ≤ h := by
    have hSq : 3 ≤ t ^ 2 := (show 3 ≤ (10 : ℕ) ^ 2 by decide).trans (Nat.pow_le_pow_left ht _)
    calc
      d + l ≤ t * 3 := by dsimp [l]; omega
      _ ≤ t * t ^ 2 := Nat.mul_le_mul_left _ hSq
      _ = t ^ 3 := (pow_succ' t 2).symm
      _ ≤ h := hCube
  refine ⟨h, l, by dsimp [l]; omega, hLen, ?_⟩
  have hq' : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hh : (0 : ℚ) < h := by
    dsimp [h]
    push_cast
    positivity
  have hloss : (h : ℚ) / (q : ℚ) ^ l = 1 / (h : ℚ) := by
    have hc : (h : ℚ) = (q : ℚ) ^ t := by dsimp only [h]; push_cast; rfl
    rw [hc, show l = t + t by dsimp [l]; omega, pow_add (q : ℚ) t t,
      div_mul_eq_div_div, div_self (pow_ne_zero _ hq'.ne')]
  rw [hloss, ← add_div, div_le_iff₀ hh]
  have hnt : (n : ℚ) ≤ t := by exact_mod_cast (show n ≤ t by dsimp [t]; omega)
  have hγt := (div_le_iff₀ hγ).mp (hn.le.trans hnt)
  have htc : (10 : ℚ) ≤ t := by exact_mod_cast ht
  have hSq : (t : ℚ) ≤ (t : ℚ) ^ 2 := by nlinarith
  have hγt' : 3 ≤ (t : ℚ) ^ 2 * γ := hγt.trans (mul_le_mul_of_nonneg_right hSq hγ.le)
  have hγt'' : 3 * (t : ℚ) ≤ (t : ℚ) ^ 3 * γ := by
    have hc := mul_le_mul_of_nonneg_left hγt' (show 0 ≤ (t : ℚ) by positivity)
    nlinarith only [hc]
  have hCq : (t : ℚ) ^ 3 ≤ h := by exact_mod_cast hCube
  have hnum : 1 + ((d + l - 1 : ℕ) : ℚ) ≤ 3 * (t : ℚ) := by
    exact_mod_cast (show 1 + (d + l - 1) ≤ 3 * t by dsimp [l]; omega)
  have hγH : (t : ℚ) ^ 3 * γ ≤ γ * h := by
    rw [mul_comm γ (h : ℚ)]
    exact mul_le_mul_of_nonneg_right hCq hγ.le
  exact hnum.trans (hγt''.trans hγH)

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- At a fixed alphabet size, old maximum length and gap, the half-Kraft favorable-end
construction has a uniform lower threshold on the first new length. -/
theorem extendsBy_fixedGap_of_windowTests {m d : ℕ} (hq : 2 ≤ Fintype.card α)
    (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hTests : ∀ h l : ℕ, 1 ≤ l → d + l ≤ h → ∀ t : ℚ, 0 < t → t ≤ 1 →
      ∃ T : Finset (Word α h), t ≤ density T ∧
        density T ≤ t + (h : ℚ) / (Fintype.card α : ℚ) ^ l ∧
        density T - density (jointWindowTests d T) ≤ ((d + l - 1 : ℕ) : ℚ) / h) :
    ∃ k₀ : ℕ, ∀ C : List (List α), IsBifix C → (∀ w ∈ C, w.length ≤ m) →
      kraft C = 1 / 2 →
      (∃ x ∈ allowedLeft C m, ∃ y ∈ allowedRight C m,
        (allowedPrepends d (allowedLeft C m) x).card +
          (allowedAppends d (allowedRight C m) y).card ≤ Fintype.card α ^ d) →
      ∀ k ≥ k₀, ∀ r s : ℕ, kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
        (s : ℚ) / (Fintype.card α : ℚ) ^ (k + d) ≤ 3 / 4 →
        ExtendsBy C k (k + d) r s := by
  classical
  let q : ℚ := Fintype.card α
  let j := m ⌈/⌉ d
  let g : ℚ := (q ^ m)⁻¹ * (q ^ m)⁻¹
  have hj : 0 < j := by
    have hh : m ≤ d * j := by simpa only [j, smul_eq_mul] using le_smul_ceilDiv (b := m) (show 0 < d by omega)
    by_contra! h
    have h' : j = 0 := by omega
    simp [h'] at hh
    omega
  have hq' : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hg : 0 < g := by dsimp [g]; positivity
  obtain ⟨h, l, hl, hdl, hsmall⟩ :=
    exists_small_window_loss (Fintype.card α) d hq
      (show 0 < g / (j : ℚ) ^ 2 by positivity)
  refine ⟨2 * m + 2 * d + h, ?_⟩
  intro C hC hCm hHalf hEnds k hk r s hK
  let A := allowedLeft C m
  let B := allowedRight C m
  let a : ℚ := r / q ^ k
  let Δ := (1 / 2 - density (transitionPair d A)) * (1 / 2 - density (transitionPair d B))
  let ε₀ : ℚ := h / q ^ l
  let ε₁ : ℚ := (d + l - 1 : ℕ) / (h : ℚ)
  have hA : density A = 1 / 2 := by rw [density_allowedLeft hC hCm, hHalf]; norm_num
  have hB : density B = 1 / 2 := by rw [density_allowedRight hC hCm, hHalf]; norm_num
  obtain ⟨x, hx, y, hy, hfav⟩ := hEnds
  by_cases haSmall : a ≤ g
  · have hdens : density (endBlocks (by omega : m ≤ k) (by omega : m ≤ k) {x} {y}) = g := by
      rw [density_endBlocks (by omega)]
      simp [density, g, q, one_div]
    have hr := card_le_of_le_density (show a ≤ density
      (endBlocks (by omega : m ≤ k) (by omega : m ≤ k) {x} {y}) from by rw [hdens]; exact haSmall)
    exact extendsBy_of_favorableEnds hC hCm (by omega) (by omega) (by omega) {x} {y}
      (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
      (fun _ hx' _ hy' => by rw [mem_singleton.mp hx', mem_singleton.mp hy']; exact hfav) hr hK
  have haBig : g < a := lt_of_not_ge haSmall
  have hpos : 0 < a := hg.trans haBig
  have haFit : a / (1 / 2 : ℚ) ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num), one_mul]
    have hs : 0 ≤ (s : ℚ) / q ^ (k + d) := by positivity
    change kraft C + a + (s : ℚ) / q ^ (k + d) ≤ _ at hK
    rw [hHalf] at hK
    linarith only [hK, hs]
  obtain ⟨T, hLower, hUpper, hMismatch⟩ := hTests h l hl hdl (a / (1 / 2 : ℚ) ^ 2)
    (div_pos hpos (by norm_num)) haFit
  have hΔ : 1 / (16 * (j : ℚ) ^ 2) ≤ Δ := by
    have hT := transition_deficit_product hm hd A B (hA.trans hB.symm)
    rw [hA, hB] at hT
    change ((1 / 2 : ℚ) * (1 - 1 / 2) / j) ^ 2 ≤ Δ at hT
    refine le_trans ?_ hT
    apply le_of_eq
    have hj' : (j : ℚ) ≠ 0 := by positivity
    field_simp <;> ring
  have hEps : ε₀ + ε₁ ≤ g / (j : ℚ) ^ 2 := hsmall
  have hBud : (1 / 2 : ℚ) ^ 2 * (ε₀ + ε₁) ≤ Δ * a / (1 / 2 : ℚ) ^ 2 := by
    calc
      _ ≤ (1 / 2 : ℚ) ^ 2 * (g / (j : ℚ) ^ 2) := mul_le_mul_of_nonneg_left hEps (by norm_num)
      _ = (1 / (16 * (j : ℚ) ^ 2)) * g / (1 / 2 : ℚ) ^ 2 := by
        have hj' : (j : ℚ) ≠ 0 := by positivity
        field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul hΔ haBig.le hg.le ((by positivity : 0 ≤ 1 / (16 * (j : ℚ) ^ 2)).trans hΔ)) (by norm_num)
  apply extendsBy_of_windowTrial hC hCm hd hk T ε₀ ε₁ (by positivity) (by positivity) hK
  · dsimp only
    rw [hHalf, show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num]
    exact ⟨hLower, hUpper⟩
  · exact hMismatch
  · dsimp only
    rw [hHalf, sub_self, zero_pow (by decide), zero_add,
      show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num]
    exact hBud

private theorem kraft_grid {C : List (List α)} {m : ℕ} (hC : IsBifix C)
    (hCm : ∀ w ∈ C, w.length ≤ m) :
    1 / 2 - kraft C =
      (((2 * (allowedLeft C m).card : ℤ) - (Fintype.card α ^ m : ℕ) : ℤ) : ℚ) /
        (2 * (Fintype.card α : ℚ) ^ m) := by
  have h := density_allowedLeft hC hCm
  unfold density at h
  push_cast
  have hq : (Fintype.card α : ℚ) ≠ 0 := by positivity
  field_simp [hq] at h ⊢
  linarith only [h]

/-- The off-critical squared slack is uniformly bounded below on the Kraft grid. -/
theorem kraft_offCritical_slack {C : List (List α)} {m : ℕ} (hC : IsBifix C)
    (hCm : ∀ w ∈ C, w.length ≤ m) (hoff : kraft C ≠ 1 / 2) :
    1 / (4 * (Fintype.card α : ℚ) ^ (2 * m)) ≤ (1 / 2 - kraft C) ^ 2 := by
  let z : ℤ := (2 * (allowedLeft C m).card : ℤ) - (Fintype.card α ^ m : ℕ)
  have he : (1 : ℚ) / 2 - kraft C = (z : ℚ) / (2 * (Fintype.card α : ℚ) ^ m) := kraft_grid hC hCm
  have hz : z ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, zero_div, sub_eq_zero] at he
    exact hoff he.symm
  have hzq : (1 : ℚ) ≤ (z : ℚ)^2 := by
    have hz' : (1 : ℤ) ≤ z ^ 2 := by
      have h := (Int.ne_iff_lt_or_gt.mp hz)
      rcases h with h | h <;> nlinarith
    exact_mod_cast hz'
  rw [he, div_pow, mul_pow, ← pow_mul]
  norm_num only [show (2 : ℚ) ^ 2 = 4 by norm_num]
  rw [Nat.mul_comm m 2]
  exact div_le_div_of_nonneg_right hzq
    (show 0 ≤ (4 : ℚ) * (Fintype.card α : ℚ) ^ (2 * m) by positivity)

/-- An odd alphabet rules out the half-Kraft value for every code of bounded lengths. -/
theorem kraft_ne_half_of_odd_card {C : List (List α)} {m : ℕ} (hC : IsBifix C)
    (hCm : ∀ w ∈ C, w.length ≤ m) (hOdd : Odd (Fintype.card α)) :
    kraft C ≠ 1 / 2 := by
  intro hk
  have he := kraft_grid hC hCm
  rw [hk, sub_self] at he
  have hden : (2 * (Fintype.card α : ℚ) ^ m) ≠ 0 := by positivity
  have hzero := (div_eq_zero_iff.mp he.symm).resolve_right hden
  have hz : (2 * (allowedLeft C m).card : ℤ) - (Fintype.card α ^ m : ℕ) = 0 := by
    exact_mod_cast hzero
  have hn : (Fintype.card α ^ m : ℕ) = 2 * (allowedLeft C m).card := by
    exact_mod_cast (sub_eq_zero.mp hz).symm
  have hE : Even (Fintype.card α ^ m) := ⟨(allowedLeft C m).card, by rw [hn, two_mul]⟩
  exact (Nat.not_even_iff_odd.mpr hOdd.pow) hE

/-- Uniform fixed-gap extension away from half-Kraft once the cyclic tests are available. -/
theorem extendsBy_fixedGap_offCritical_of_windowTests {m d : ℕ} (hq : 2 ≤ Fintype.card α)
    (_hm : 1 ≤ m) (hd : 1 ≤ d)
    (hTests : ∀ h l : ℕ, 1 ≤ l → d + l ≤ h → ∀ t : ℚ, 0 ≤ t → t ≤ 1 →
      ∃ T : Finset (Word α h), t ≤ density T ∧
        density T ≤ t + (h : ℚ) / (Fintype.card α : ℚ) ^ l ∧
        density T - density (jointWindowTests d T) ≤ ((d + l - 1 : ℕ) : ℚ) / h) :
    ∃ k₀ : ℕ, ∀ C : List (List α), IsBifix C → (∀ w ∈ C, w.length ≤ m) →
      kraft C ≠ 1 / 2 →
      ∀ k ≥ k₀, ∀ r s : ℕ, kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
        (s : ℚ) / (Fintype.card α : ℚ) ^ (k + d) ≤ 3 / 4 →
        ExtendsBy C k (k + d) r s := by
  let q : ℚ := Fintype.card α
  let γ : ℚ := 1 / (4 * q ^ (2*m))
  obtain ⟨h,l,hl,hfit,hsmall⟩ := exists_small_window_loss (Fintype.card α) d hq
    (γ := γ) (by dsimp [γ,q]; positivity)
  refine ⟨2*m+2*d+h, ?_⟩
  intro C hC hCm hoff k hk r s hK
  let p := kraft C
  let u := 1 - p
  let a : ℚ := r / q ^ k
  let A := allowedLeft C m
  let B := allowedRight C m
  let Δ := (u - density (transitionPair d A)) * (u - density (transitionPair d B))
  let ε₀ : ℚ := h / q ^ l
  let ε₁ : ℚ := ((d + l - 1 : ℕ) : ℚ) / h
  have ha : 0 ≤ a := by dsimp [a,q]; positivity
  have hs : 0 ≤ (s : ℚ) / q ^ (k+d) := by dsimp [q]; positivity
  change p + a + _ ≤ _ at hK
  have hu : 0 < u := by dsimp [u]; linarith
  have hp₀ : 0 ≤ p := by
    unfold p kraft
    apply List.sum_nonneg
    intro t ht
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    positivity
  have hu₁ : u ≤ 1 := by dsimp [u]; linarith only [hp₀]
  have hu2 : u ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hu.le hu₁ 2
  have ht : a / u ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos hu), one_mul]
    dsimp [u]
    nlinarith only [hK, hs, sq_nonneg ((1/2 : ℚ) - p)]
  obtain ⟨T,hT₀,hT₁,hT₂⟩ := hTests h l hl hfit (a/u^2) (by positivity) ht
  have hΔ : 0 ≤ Δ := by
    apply mul_nonneg
    · have hA : density A = u := density_allowedLeft hC hCm
      rw [← hA]
      exact sub_nonneg.mpr (density_transitionPair_le A)
    · have hB : density B = u := density_allowedRight hC hCm
      rw [← hB]
      exact sub_nonneg.mpr (density_transitionPair_le B)
  have hε : ε₀ + ε₁ ≤ γ := hsmall
  have hε₀ : 0 ≤ ε₀ := by dsimp [ε₀,q]; positivity
  have hε₁ : 0 ≤ ε₁ := by dsimp [ε₁]; positivity
  have hBudget : u ^ 2 * (ε₀ + ε₁) ≤ (1/2-p)^2 + Δ*a/u^2 := calc
    _ ≤ ε₀ + ε₁ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hu2 (add_nonneg hε₀ hε₁)
    _ ≤ γ := hε
    _ ≤ (1/2-p)^2 := kraft_offCritical_slack hC hCm hoff
    _ ≤ _ := le_add_of_nonneg_right (by positivity)
  exact extendsBy_of_windowTrial hC hCm (by omega) hk T ε₀ ε₁ hε₀ hε₁ hK
    ⟨hT₀,hT₁⟩ hT₂ hBudget


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.FixFreeKraftExtensions
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"

end InfoTheory.PaperProofs.FixFreeKraftExtensions

import InfoTheory.Problems.ZeroErrorBroadcastChannel
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Lean.Util.CollectAxioms

/-! A weighted one-letter projection bound for zero-error broadcast clusters. -/

open scoped BigOperators

namespace InfoTheory.Solutions.ZeroErrorBroadcastChannelSupport

variable {V T J : Type*} [Fintype V] [Fintype T] [Fintype J]

private noncomputable def letters {n : ℕ} (S : Finset (Fin (n + 1) → V))
    (p : Fin n → V) : Finset V := by
  classical
  exact Finset.univ.filter fun a => Fin.cons a p ∈ S

private theorem mem_letters {n : ℕ} {S : Finset (Fin (n + 1) → V)}
    {p : Fin n → V} {a : V} : a ∈ letters S p ↔ Fin.cons a p ∈ S := by
  classical
  simp [letters]

private theorem sum_card_letters {n : ℕ} (S : Finset (Fin (n + 1) → V)) :
    (∑ p : Fin n → V, (letters S p).card) = S.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Fin.tail)
    (t := Finset.univ) (s := S) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.card_bij' (fun a _ => Fin.cons a p) (fun x _ => x 0) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨mem_letters.mp ha, Fin.tail_cons _ _⟩
  · intro x hx
    obtain ⟨hxS, hxp⟩ := Finset.mem_filter.mp hx
    exact mem_letters.mpr (by simpa [← hxp] using hxS)
  · intro a _
    exact Fin.cons_zero _ _
  · intro x hx
    obtain ⟨_, hxp⟩ := Finset.mem_filter.mp hx
    rw [← hxp, Fin.cons_self_tail]

private noncomputable def project {n : ℕ} (S : Finset (Fin (n + 1) → V))
    (accept : Finset V → Prop) : Finset (Fin n → V) := by
  classical
  exact Finset.univ.filter fun p => (letters S p).Nonempty ∧ accept (letters S p)

private theorem mem_project {n : ℕ} {S : Finset (Fin (n + 1) → V)}
    {accept : Finset V → Prop} {p : Fin n → V} :
    p ∈ project S accept ↔ (letters S p).Nonempty ∧ accept (letters S p) := by
  classical
  simp [project]

private theorem card_rpow_le_weighted_projections {n : ℕ}
    (S : Finset (Fin (n + 1) → V)) (accept : T → Finset V → Prop)
    [∀ t A, Decidable (accept t A)] (w : T → ℝ)
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hw : ∀ t, 0 ≤ w t)
    (hcover : ∀ A : Finset V, A.Nonempty →
      (A.card : ℝ) ^ s ≤ ∑ t : T, if accept t A then w t else 0) :
    (S.card : ℝ) ^ s ≤ ∑ t : T, w t * ((project S (accept t)).card : ℝ) ^ s := by
  classical
  by_cases hS : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow hs.ne']
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (Real.rpow_nonneg (by positivity) _)
  let N : ℝ := S.card
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hS.card_pos
  let c : (Fin n → V) → ℝ := fun p => (letters S p).card
  have hc (p) : 0 ≤ c p := by dsimp [c]; positivity
  have hcN : ∑ p, c p = N := by
    dsimp [c, N]
    exact_mod_cast sum_card_letters S
  -- Under sampling proportional to the fibre size, each passing fibre
  -- contributes exactly 1 / N to the mean.
  let b (t : T) (p : Fin n → V) : ℝ := if p ∈ project S (accept t) then (c p)⁻¹ else 0
  have hJ (t : T) :
      (∑ p, (c p / N) * (b t p) ^ s) ≤
        (((project S (accept t)).card : ℝ) / N) ^ s := by
    have hnorm : ∑ p, c p / N = 1 := by rw [← Finset.sum_div, hcN, div_self hN.ne']
    have hmean : (∑ p, (c p / N) * b t p) = ((project S (accept t)).card : ℝ) / N := by
      calc
        _ = ∑ p, if p ∈ project S (accept t) then (1 : ℝ) / N else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : p ∈ project S (accept t)
          · have hcp : c p ≠ 0 := by
              dsimp [c]
              exact_mod_cast (mem_project.mp hp).1.card_pos.ne'
            simp only [b, hp, ite_true]
            field_simp
          · simp [b, hp]
        _ = _ := by
          rw [← Finset.sum_filter]
          simp [div_eq_mul_inv]
    have h :=
      (Real.concaveOn_rpow hs.le hs₁).le_map_sum
        (t := (Finset.univ : Finset (Fin n → V))) (w := fun p => c p / N) (p := b t)
        (fun p _ => div_nonneg (hc p) hN.le) hnorm
        (fun p _ => show 0 ≤ b t p by
          dsimp [b]
          split
          · exact inv_nonneg.mpr (hc p)
          · exact le_rfl)
    simpa only [smul_eq_mul, hmean] using h
  -- The coverage hypothesis pays for the Jensen contribution of each fibre.
  have hlocal (p : Fin n → V) : 1 * (c p / N) ≤
      ∑ t, w t * ((c p / N) * (b t p) ^ s) := by
    by_cases hp : (letters S p).Nonempty
    · have hcp : 0 < c p := by
        dsimp [c]
        exact_mod_cast hp.card_pos
      have hcover' := hcover _ hp
      calc
        _ = ((c p / N) * ((c p)⁻¹) ^ s) * (c p) ^ s := by
          rw [mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr (hc p)) (hc p),
            inv_mul_cancel₀ hcp.ne', Real.one_rpow, mul_one, one_mul]
        _ ≤ ((c p / N) * ((c p)⁻¹) ^ s) *
              (∑ t, if accept t (letters S p) then w t else 0) :=
          mul_le_mul_of_nonneg_left hcover' (by positivity)
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : accept t (letters S p)
          · have hpt : p ∈ project S (accept t) := mem_project.mpr ⟨hp, ht⟩
            simp only [ht, hpt, ite_true, b]
            ring
          · have hpt : p ∉ project S (accept t) := fun hm => ht (mem_project.mp hm).2
            simp [ht, hpt, b, Real.zero_rpow hs.ne']
    · have hcp : c p = 0 := by simp [c, Finset.not_nonempty_iff_eq_empty.mp hp]
      simp [hcp]
  have hscaled : 1 ≤ ∑ t, w t * (((project S (accept t)).card : ℝ) / N) ^ s := by
    calc
      1 = ∑ p, 1 * (c p / N) := by simp [← Finset.sum_div, hcN, hN.ne']
      _ ≤ ∑ p, ∑ t, w t * ((c p / N) * (b t p) ^ s) :=
        Finset.sum_le_sum fun p _ => hlocal p
      _ = ∑ t, w t * (∑ p, (c p / N) * (b t p) ^ s) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hJ t) (hw t)
  have hNs : 0 < N ^ s := Real.rpow_pos_of_pos hN _
  simp only [Real.div_rpow (Nat.cast_nonneg _) hN.le, ← mul_div_assoc, ← Finset.sum_div] at hscaled
  simpa only [one_mul] using (le_div_iff₀ hNs).mp hscaled

/-- If each test accepts only mutually confusable letter sets and the accepted weight of
every nonempty letter set covers its size to exponent `s`, the weighted packing bound
holds at every blocklength. Empty clusters are allowed and have weight zero. -/
theorem weighted_projection_bound (G : SimpleGraph V)
    (accept : T → Finset V → Prop) [∀ t A, Decidable (accept t A)] (w : T → ℝ)
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hw : ∀ t, 0 ≤ w t)
    (hcompatible : ∀ t A B, A.Nonempty → B.Nonempty → accept t A → accept t B →
      ∃ a ∈ A, ∃ b ∈ B, a = b ∨ G.Adj a b)
    (hcover : ∀ A : Finset V, A.Nonempty →
      (A.card : ℝ) ^ s ≤ ∑ t : T, if accept t A then w t else 0)
    {n : ℕ} (S : J → Finset (Fin n → V))
    (hS : ∀ j k : J, j ≠ k → ∀ x ∈ S j, ∀ y ∈ S k,
      ∃ i, x i ≠ y i ∧ ¬ G.Adj (x i) (y i)) :
    (∑ j, ((S j).card : ℝ) ^ s) ≤ (∑ t, w t) ^ n := by
  classical
  induction n with
  | zero =>
    rw [pow_zero]
    by_cases h : ∃ j, (S j).Nonempty
    · obtain ⟨j, hj⟩ := h
      have hzero (k : J) (hk : k ≠ j) : S k = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := hj
        obtain ⟨i, _⟩ := hS k j hk x hx y hy
        exact Fin.elim0 i
      rw [Finset.sum_eq_single j]
      · have hcard : (S j).card = 1 := by
          obtain ⟨x, hx⟩ := hj
          have heq : S j = {x} := by
            ext y
            simp [Subsingleton.elim y x, hx]
          simp [heq]
        simp [hcard]
      · intro k _ hk
        simp [hzero k hk, Real.zero_rpow hs.ne']
      · simp
    · have he (j : J) : S j = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp (fun hj => h ⟨j, hj⟩)
      simp [he, Real.zero_rpow hs.ne']
  | succ n ih =>
    have hsep (t : T) (j k : J) (hjk : j ≠ k) (p : Fin n → V)
        (hp : p ∈ project (S j) (accept t)) (q : Fin n → V)
        (hq : q ∈ project (S k) (accept t)) :
        ∃ i, p i ≠ q i ∧ ¬ G.Adj (p i) (q i) := by
      obtain ⟨hp₁, hp₂⟩ := mem_project.mp hp
      obtain ⟨hq₁, hq₂⟩ := mem_project.mp hq
      obtain ⟨a, ha, b, hb, hab⟩ := hcompatible t _ _ hp₁ hq₁ hp₂ hq₂
      obtain ⟨i, hi⟩ := hS j k hjk _ (mem_letters.mp ha) _ (mem_letters.mp hb)
      refine Fin.cases ?_ (fun k hk => ?_) i hi
      · intro h
        rcases hab with hEq | hAdj
        · exact (h.1 (by simpa using hEq)).elim
        · exact (h.2 (by simpa using hAdj)).elim
      · exact ⟨k, by simpa using hk⟩
    calc
      _ ≤ ∑ j, ∑ t, w t * ((project (S j) (accept t)).card : ℝ) ^ s :=
        Finset.sum_le_sum fun j _ => card_rpow_le_weighted_projections (S j) accept w hs hs₁ hw hcover
      _ = ∑ t, w t * (∑ j, ((project (S j) (accept t)).card : ℝ) ^ s) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ t, w t * (∑ u, w u) ^ n := Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (ih (fun j => project (S j) (accept t)) (hsep t)) (hw t)
      _ = _ := by rw [← Finset.sum_mul, pow_succ']

section Pentagon

open InfoTheory.Problems.ZeroErrorBroadcastChannel

private def meetsEdge (t : ZMod 5) (A : Finset (ZMod 5)) : Prop :=
  (A ∩ {t, t + 1}).Nonempty

private instance (t : ZMod 5) (A : Finset (ZMod 5)) : Decidable (meetsEdge t A) :=
  inferInstanceAs (Decidable (A ∩ {t, t + 1}).Nonempty)

private theorem edge_confusable :
    ∀ t a b : ZMod 5, a ∈ ({t, t + 1} : Finset (ZMod 5)) →
      b ∈ ({t, t + 1} : Finset (ZMod 5)) → a = b ∨ (cycleGraph 5).Adj a b := by
  intro t a b ha hb
  by_cases hab : a = b
  · exact Or.inl hab
  right
  change a ≠ b ∧ (a - b = 1 ∨ b - a = 1)
  refine ⟨hab, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · right
    abel
  · left
    abel
  · exact (hab rfl).elim

private theorem proper_set_edge_count :
    ∀ A : Finset (ZMod 5), A.Nonempty → A.card < 5 →
      A.card + 1 ≤ (Finset.univ.filter fun t => meetsEdge t A).card := by
  decide

/-- The exponent `log₅(5/2)` in the pentagon edge projection bound. -/
noncomputable def pentagonProjectionExponent : ℝ := Real.log (5 / 2) / Real.log 5

private theorem exponent_pos : 0 < pentagonProjectionExponent := by
  unfold pentagonProjectionExponent
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

private theorem five_rpow_exponent : (5 : ℝ) ^ pentagonProjectionExponent = 5 / 2 := by
  rw [Real.rpow_def_of_pos (by norm_num : 0 < (5 : ℝ)), pentagonProjectionExponent]
  have hlog : Real.log 5 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show Real.log 5 * (Real.log (5 / 2) / Real.log 5) = Real.log (5 / 2) by field_simp]
  exact Real.exp_log (by norm_num)

private theorem rpow_four_sevenths_pow_seven {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (4 / 7 : ℝ)) ^ (7 : ℕ) = x ^ (4 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem exponent_le : pentagonProjectionExponent ≤ 4 / 7 := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num : 1 < (5 : ℝ))).mp
  rw [five_rpow_exponent]
  refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (by positivity) ?_
  rw [rpow_four_sevenths_pow_seven (by norm_num)]
  norm_num

private theorem small_set_rpow_le (r : ℕ) (hr₀ : 0 < r) (hr₅ : r < 5) :
    (r : ℝ) ^ (4 / 7 : ℝ) ≤ ((r : ℝ) + 1) / 2 := by
  refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (by positivity) ?_
  rw [rpow_four_sevenths_pow_seven (Nat.cast_nonneg r)]
  interval_cases r <;> norm_num

private theorem edge_cover (A : Finset (ZMod 5)) (hA : A.Nonempty) :
    (A.card : ℝ) ^ pentagonProjectionExponent ≤
      ∑ t : ZMod 5, if meetsEdge t A then (1 / 2 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hA₅ : A.card ≤ 5 := by
    simpa [ZMod.card] using Finset.card_le_univ A
  by_cases hfull : A.card = 5
  · have hAu : A = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa [ZMod.card] using hfull
    have hall (t : ZMod 5) : meetsEdge t Finset.univ :=
      ⟨t, by simp⟩
    norm_num [hAu, hall, ZMod.card, five_rpow_exponent]
  · have hproper : A.card < 5 := lt_of_le_of_ne hA₅ hfull
    have hcount := proper_set_edge_count A hA hproper
    have hcard₁ : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
    have hcount' : (A.card : ℝ) + 1 ≤
        ((Finset.univ.filter fun t => meetsEdge t A).card : ℝ) := by exact_mod_cast hcount
    calc
      _ ≤ (A.card : ℝ) ^ (4 / 7 : ℝ) := Real.rpow_le_rpow_of_exponent_le hcard₁ exponent_le
      _ ≤ ((A.card : ℝ) + 1) / 2 := small_set_rpow_le A.card hA.card_pos hproper
      _ ≤ _ := by linarith

/-- Unrestricted finite pentagon codes obey the edge projection bound. -/
theorem pentagon_projection_card_bound {n M₁ M₂ : ℕ}
    {enc : Fin M₁ → Fin M₂ → (Fin n → ZMod 5)} (h : IsPentagonBroadcastCode n M₁ M₂ enc) :
    (M₂ : ℝ) * (M₁ : ℝ) ^ pentagonProjectionExponent ≤ (5 / 2 : ℝ) ^ n := by
  classical
  let S (j : Fin M₂) := Finset.univ.image fun i : Fin M₁ => enc i j
  have hcard (j : Fin M₂) : (S j).card = M₁ := by
    rw [Finset.card_image_of_injective _ (fun i i' heq => h.1 i i' j j heq), Finset.card_univ,
      Fintype.card_fin]
  have hsep (j k : Fin M₂) (hjk : j ≠ k) (x : Fin n → ZMod 5) (hx : x ∈ S j)
      (y : Fin n → ZMod 5) (hy : y ∈ S k) :
      ∃ i, x i ≠ y i ∧ ¬ (cycleGraph 5).Adj (x i) (y i) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hne, hnot⟩ := h.2 i i' j k hjk
    by_contra! hall
    refine hnot ⟨hne, fun l => ?_⟩
    by_cases heq : enc i j l = enc i' k l
    · exact Or.inl heq
    · exact Or.inr (hall l heq)
  have hbound := weighted_projection_bound (cycleGraph 5) meetsEdge (fun _ => (1 / 2 : ℝ))
    exponent_pos (exponent_le.trans (by norm_num)) (fun _ => by norm_num)
    (fun t A B _ _ hA hB => by
      obtain ⟨a, ha⟩ := hA
      obtain ⟨b, hb⟩ := hB
      exact ⟨a, (Finset.mem_inter.mp ha).1, b, (Finset.mem_inter.mp hb).1,
        edge_confusable t a b (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2⟩)
    edge_cover S hsep
  simpa [hcard, Finset.sum_const, nsmul_eq_mul, ZMod.card, div_eq_mul_inv] using hbound

/-- The edge projection bound passes to the closed pentagon rate region. -/
theorem pentagon_projection_rate_bound {R₁ R₂ : ℝ} (h : InPentagonRegion R₁ R₂) :
    R₂ ≤ pentagonProjectionExponent * (log2 5 - R₁) := by
  let b := pentagonProjectionExponent
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbLog : b * Real.log 5 = Real.log (5 / 2) := by
    dsimp [b, pentagonProjectionExponent]
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 5)).ne']
  suffices hbound : ∀ δ : ℝ, 0 < δ →
      R₂ + b * R₁ ≤ b * log2 5 + (1 + b) * δ by
    by_contra! hg
    have hgap : 0 < R₂ + b * R₁ - b * log2 5 := by linarith
    have hb' : 0 < 1 + b := by linarith [exponent_pos]
    let δ := (R₂ + b * R₁ - b * log2 5) / (2 * (1 + b))
    have hδ : 0 < δ := div_pos hgap (by positivity)
    have heq : (1 + b) * δ = (R₂ + b * R₁ - b * log2 5) / 2 := by
      dsimp [δ]
      field_simp [hb'.ne']
    linarith [hbound δ hδ]
  intro δ hδ
  obtain ⟨n, M₁, M₂, enc, hn, hM₁, hM₂, hcode, hR₁, hR₂⟩ := h δ hδ
  have hm₁ : 0 < (M₁ : ℝ) := by exact_mod_cast hM₁
  have hm₂ : 0 < (M₂ : ℝ) := by exact_mod_cast hM₂
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_log (mul_pos hm₂ (Real.rpow_pos_of_pos hm₁ b))
    (pentagon_projection_card_bound hcode)
  rw [Real.log_mul hm₂.ne' (Real.rpow_pos_of_pos hm₁ b).ne',
    Real.log_rpow hm₁, Real.log_pow, ← hbLog] at hlog
  have hcodeLogs : log2 M₂ + b * log2 M₁ ≤ (n : ℝ) * (b * log2 5) := by
    unfold log2
    convert div_le_div_of_nonneg_right hlog hlog₂.le using 1 <;> ring
  have hcombined : ((R₂ - δ) + b * (R₁ - δ)) ≤ b * log2 5 := by
    apply le_of_mul_le_mul_right ?_ hn'
    nlinarith only [hR₂, mul_le_mul_of_nonneg_left hR₁ exponent_pos.le, hcodeLogs]
  linarith

end Pentagon

end InfoTheory.Solutions.ZeroErrorBroadcastChannelSupport

run_cmd do
  for result in [
      ``InfoTheory.Solutions.ZeroErrorBroadcastChannelSupport.weighted_projection_bound,
      ``InfoTheory.Solutions.ZeroErrorBroadcastChannelSupport.pentagon_projection_card_bound,
      ``InfoTheory.Solutions.ZeroErrorBroadcastChannelSupport.pentagon_projection_rate_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Contiguity
import Mathlib.Tactic.Linarith

/-! Drift certificates for binary inputs and common support. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The score may be supplied as an arbitrary real function because each such
score is the natural logarithm of a positive metric, namely its exponential. -/
def scoreDiff (s : X → Y → ℝ) (x z : X) (y : Y) : ℝ := s z y - s x y

/-- The mismatch metric gives equal classes to rows with constant score difference. -/
def MetricEquivalent (s : X → Y → ℝ) (x z : X) : Prop :=
  ∀ y v, scoreDiff s x z y = scoreDiff s x z v

theorem metricEquivalent_symm (s : X → Y → ℝ) (x z : X) :
    MetricEquivalent s x z ↔ MetricEquivalent s z x := by
  constructor <;> intro h y v <;> have hv := h y v <;> unfold scoreDiff at * <;> linarith

noncomputable def classDisagreement (s : X → Y → ℝ) (x z : X) : ℝ := by
  classical
  exact if MetricEquivalent s x z then 0 else 1

/-- Definition 1 of the manuscript, in log-score coordinates. -/
structure DriftCertificate (W : DMC X Y) (s : X → Y → ℝ) where
  redrawChannel : DMC X Y
  supported : SupportedBy redrawChannel W
  potential : X → ℝ
  margin : ℝ
  margin_pos : 0 < margin
  drift (x z : X) :
    potential z - potential x + margin * classDisagreement s x z ≤
      ∑ y, redrawChannel.trans x y * scoreDiff s x z y

def Domination (W : DMC X Y) (s : X → Y → ℝ) : Prop :=
  ∃ a : X → ℝ, ∀ x z y, 0 < W.trans x y → scoreDiff s x z y ≤ a z - a x

/-- Support of a channel row as a finite set. -/
noncomputable def rowSupport (W : DMC X Y) (x : X) : Finset Y := by
  classical
  exact Finset.univ.filter (fun y => 0 < W.trans x y)

theorem mem_rowSupport (W : DMC X Y) (x : X) (y : Y) :
    y ∈ rowSupport W x ↔ 0 < W.trans x y := by
  classical
  simp [rowSupport]

theorem rowSupport_nonempty (W : DMC X Y) (x : X) : (rowSupport W x).Nonempty := by
  classical
  by_contra h
  have hz (y : Y) : W.trans x y = 0 := le_antisymm
    (le_of_not_gt (fun hp => h ⟨y, (mem_rowSupport W x y).2 hp⟩)) (W.nonneg x y)
  simpa only [hz, Finset.sum_const_zero, zero_ne_one] using W.sum_one x

private theorem row_expectation_le (W V : DMC X Y) (hV : SupportedBy V W)
    (x : X) (f : Y → ℝ) (m : ℝ) (hm : ∀ y, 0 < W.trans x y → f y ≤ m) :
    (∑ y, V.trans x y * f y) ≤ m := by
  calc
    _ ≤ ∑ y, V.trans x y * m := by
      apply Finset.sum_le_sum
      intro y _
      rcases (W.nonneg x y).eq_or_lt with h | h
      · simp [hV x y h.symm]
      · exact mul_le_mul_of_nonneg_left (hm y h) (V.nonneg x y)
    _ = _ := by rw [← Finset.sum_mul, V.sum_one, one_mul]

private theorem le_row_expectation (W V : DMC X Y) (hV : SupportedBy V W)
    (x : X) (f : Y → ℝ) (m : ℝ) (hm : ∀ y, 0 < W.trans x y → m ≤ f y) :
    m ≤ ∑ y, V.trans x y * f y := by
  have h := row_expectation_le W V hV x (fun y => -f y) (-m) (fun y hy => neg_le_neg (hm y hy))
  simp_rw [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h
  exact h

/-- Proposition 3(b), both exact binary tests. -/
theorem binaryCertificate_domination_iff (W : DMC Bool Y) (s : Bool → Y → ℝ)
    (hdiff : ¬ MetricEquivalent s false true) :
    let Δ := scoreDiff s false true
    let b := (rowSupport W false).sup' (rowSupport_nonempty W false) Δ
    let l := (rowSupport W true).inf' (rowSupport_nonempty W true) Δ
    (Nonempty (DriftCertificate W s) ↔ l < b) ∧ (Domination W s ↔ b ≤ l) := by
  classical
  dsimp only
  let Δ := scoreDiff s false true
  let b := (rowSupport W false).sup' (rowSupport_nonempty W false) Δ
  let l := (rowSupport W true).inf' (rowSupport_nonempty W true) Δ
  have hrev : ¬ MetricEquivalent s true false :=
    fun h => hdiff ((metricEquivalent_symm s false true).2 h)
  have hb (y : Y) (hy : 0 < W.trans false y) : Δ y ≤ b :=
    Finset.le_sup' _ ((mem_rowSupport W false y).2 hy)
  have hl (y : Y) (hy : 0 < W.trans true y) : l ≤ Δ y :=
    Finset.inf'_le _ ((mem_rowSupport W true y).2 hy)
  have hneg (y : Y) : scoreDiff s true false y = -Δ y := by
    dsimp [scoreDiff, Δ]
    ring
  obtain ⟨y₀, hy₀, hb_eq⟩ := Finset.exists_mem_eq_sup' (H := rowSupport_nonempty W false) Δ
  obtain ⟨y₁, hy₁, hl_eq⟩ := Finset.exists_mem_eq_inf' (H := rowSupport_nonempty W true) Δ
  change _ ∧ (_ ↔ b ≤ l)
  constructor
  · constructor
    · rintro ⟨cert⟩
      have h₀ := cert.drift false true
      have h₁ := cert.drift true false
      simp only [classDisagreement, if_neg hdiff, if_neg hrev, mul_one] at h₀ h₁
      change cert.potential true - cert.potential false + cert.margin ≤
        ∑ y, cert.redrawChannel.trans false y * Δ y at h₀
      have hbV := row_expectation_le W cert.redrawChannel cert.supported false Δ b hb
      have hlV := le_row_expectation W cert.redrawChannel cert.supported true Δ l hl
      simp_rw [hneg, mul_neg, Finset.sum_neg_distrib] at h₁
      change l < b
      linarith [cert.margin_pos]
    · intro h
      let point (x : Bool) := if x then y₁ else y₀
      let V : DMC Bool Y :=
        { trans := fun x y => if y = point x then 1 else 0
          nonneg := fun _ _ => by split <;> norm_num
          sum_one := fun x => by simp }
      have hv : SupportedBy V W := by
        intro x y hy
        change (if y = point x then (1 : ℝ) else 0) = 0
        refine if_neg ?_
        rintro rfl
        cases x
        · exact ((mem_rowSupport W false y₀).1 hy₀).ne' hy
        · exact ((mem_rowSupport W true y₁).1 hy₁).ne' hy
      let a (x : Bool) := if x then (b + l) / 2 else 0
      have he (x z : Bool) : (∑ y, V.trans x y * scoreDiff s x z y) =
          scoreDiff s x z (point x) := by
        simp only [V, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      refine ⟨⟨V, hv, a, (b - l) / 2, by linarith, fun x z => ?_⟩⟩
      rw [he]
      cases x <;> cases z
      · simp [a, classDisagreement, MetricEquivalent, scoreDiff]
      · simp only [classDisagreement, if_neg hdiff, mul_one, a, Bool.false_eq_true, if_false,
          if_true, sub_zero, point]
        change (b + l) / 2 + (b - l) / 2 ≤ Δ y₀
        change b = Δ y₀ at hb_eq
        linarith
      · simp only [classDisagreement, if_neg hrev, mul_one, a, Bool.false_eq_true, if_false,
          if_true, point, hneg]
        change l = Δ y₁ at hl_eq
        linarith
      · simp [a, classDisagreement, MetricEquivalent, scoreDiff]
  · constructor
    · rintro ⟨a, ha⟩
      have h₀ := ha false true y₀ ((mem_rowSupport W false y₀).1 hy₀)
      have h₁ := ha true false y₁ ((mem_rowSupport W true y₁).1 hy₁)
      change Δ y₀ ≤ _ at h₀
      rw [hneg] at h₁
      change b = Δ y₀ at hb_eq
      change l = Δ y₁ at hl_eq
      linarith
    · intro h
      refine ⟨fun x => if x then b else 0, fun x z y hy => ?_⟩
      cases x <;> cases z
      · simp [scoreDiff]
      · simpa [Δ] using hb y hy
      · rw [hneg]
        simpa using neg_le_neg (h.trans (hl y hy))
      · simp [scoreDiff]

/-- Proposition 3(a), a common support that distinguishes every distinct pair
of metric classes admits a drift certificate. -/
theorem commonSupport_certificate [Nonempty X] (W : DMC X Y) (s : X → Y → ℝ)
    (T : Finset Y) (hT : T.Nonempty) (hsupport : ∀ x y, y ∈ T → 0 < W.trans x y)
    (hdistinguish : ∀ x z, (∀ y ∈ T, ∀ v ∈ T, scoreDiff s x z y = scoreDiff s x z v) →
      MetricEquivalent s x z) :
    Nonempty (DriftCertificate W s) := by
  classical
  letI : Nonempty Y := ⟨hT.choose⟩
  let N : ℝ := T.card
  have hN : 0 < N := Nat.cast_pos.mpr hT.card_pos
  let m (x : X) := (∑ y ∈ T, s x y) / N
  let r (x : X) (y : Y) := s x y - m x
  have hzero (x : X) : ∑ y ∈ T, r x y = 0 := by
    simp only [r, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, m]
    change (∑ y ∈ T, s x y) - N * ((∑ y ∈ T, s x y) / N) = 0
    field_simp [hN.ne']
    <;> ring
  let M := Finset.univ.sup' Finset.univ_nonempty (fun p : X × Y => |r p.1 p.2|)
  have hM (x : X) (y : Y) : |r x y| ≤ M :=
    Finset.le_sup' (fun p : X × Y => |r p.1 p.2|) (Finset.mem_univ (x, y))
  have hM₀ : 0 ≤ M :=
    (abs_nonneg _).trans (hM (Classical.choice ‹Nonempty X›) hT.choose)
  let perturbation : ℝ := 1 / (N * (M + 1))
  have hscale : 0 < perturbation := by dsimp [perturbation]; positivity
  have hscaleNorm : perturbation * (M + 1) = 1 / N := by
    dsimp [perturbation]
    field_simp [hN.ne', (show M + 1 ≠ 0 by positivity)]
  let V : DMC X Y :=
    { trans := fun x y => if y ∈ T then 1 / N - perturbation * r x y else 0
      nonneg := fun x y => by
        by_cases hy : y ∈ T
        · rw [if_pos hy, ← hscaleNorm, sub_nonneg]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hM x y).trans (by linarith)))
            hscale.le
        · simp [hy]
      sum_one := fun x => by
        rw [← Finset.sum_filter]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hzero, mul_zero, sub_zero]
        change N * (1 / N) = 1
        field_simp [hN.ne'] }
  let d (x z : X) := ∑ y ∈ T, (r z y - r x y) ^ 2
  have hdpos (x z : X) (hneq : ¬ MetricEquivalent s x z) : 0 < d x z := by
    have hex : ∃ y ∈ T, r z y ≠ r x y := by
      by_contra! h
      apply hneq
      apply hdistinguish
      intro y hy v hv
      have h1 := h y hy
      have h2 := h v hv
      dsimp [r, scoreDiff] at h1 h2 ⊢
      linarith
    obtain ⟨y, hy, hy'⟩ := hex
    exact Finset.sum_pos' (fun v _ => sq_nonneg _) ⟨y, hy, sq_pos_of_ne_zero (sub_ne_zero.mpr hy')⟩
  let bound (p : X × X) : ℝ :=
    if MetricEquivalent s p.1 p.2 then 1 else perturbation / 2 * d p.1 p.2
  let c := Finset.univ.inf' Finset.univ_nonempty bound
  have hc : 0 < c := by
    obtain ⟨p, _, he⟩ := Finset.exists_mem_eq_inf' (H := Finset.univ_nonempty) bound
    change c = bound p at he
    rw [he]
    dsimp [bound]
    split_ifs with hp
    · norm_num
    · exact mul_pos (by positivity) (hdpos _ _ hp)
  let a (x : X) := m x - perturbation / 2 * ∑ y ∈ T, (r x y) ^ 2
  have he (x z : X) : (∑ y, V.trans x y * scoreDiff s x z y) =
      a z - a x + perturbation / 2 * d x z := by
    change (∑ y, (if y ∈ T then 1 / N - perturbation * r x y else 0) * scoreDiff s x z y) = _
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hΔ (y : Y) : scoreDiff s x z y = m z - m x + (r z y - r x y) := by
      dsimp [scoreDiff, r]
      ring
    have hsum : (∑ y ∈ T, (1 / N - perturbation * r x y)) = 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        hzero, mul_zero, sub_zero]
      change N * (1 / N) = 1
      field_simp [hN.ne']
    have hpoly (y : Y) :
        (1 / N - perturbation * r x y) * (r z y - r x y) =
          (1 / N) * (r z y - r x y) +
            (perturbation / 2 * (r x y) ^ 2 - perturbation / 2 * (r z y) ^ 2 + perturbation / 2 * (r z y - r x y) ^ 2) := by
      ring
    calc
      _ = (m z - m x) + ∑ y ∈ T, (1 / N - perturbation * r x y) * (r z y - r x y) := by
        simp_rw [hΔ, mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, hsum, one_mul]
      _ = _ := by
        simp_rw [hpoly, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [Finset.sum_sub_distrib, hzero, hzero]
        simp only [sub_self, mul_zero, zero_add, a, d]
        ring
  refine ⟨⟨V, ?_, a, c, hc, fun x z => ?_⟩⟩
  · intro x y hz
    change (if y ∈ T then 1 / N - perturbation * r x y else 0) = 0
    exact if_neg (fun hy => (hsupport x y hy).ne' hz)
  · rw [he]
    apply add_le_add_right
    by_cases hz : MetricEquivalent s x z
    · simp only [classDisagreement, if_pos hz, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => sq_nonneg _)
    · simp only [classDisagreement, if_neg hz, mul_one]
      have hb := Finset.inf'_le (f := bound) (Finset.mem_univ (x, z))
      change c ≤ bound (x, z) at hb
      simpa only [bound, if_neg hz] using hb

/-- The full-support clause of Proposition 3(a). -/
theorem fullSupport_certificate [Nonempty X] (W : DMC X Y) (s : X → Y → ℝ)
    (h : ∀ x y, 0 < W.trans x y) : Nonempty (DriftCertificate W s) := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, _⟩ := rowSupport_nonempty W x
  letI : Nonempty Y := ⟨y⟩
  exact commonSupport_certificate W s Finset.univ Finset.univ_nonempty
    (fun x y _ => h x y) (fun x z he u v =>
      he u (Finset.mem_univ u) v (Finset.mem_univ v))

/-- The exact drift-certificate obstruction in Proposition 4, in its
equivalent form with one support-wise upper bound per row. -/
theorem noDriftObstruction (W : DMC X Y) (s : X → Y → ℝ)
    (cert : DriftCertificate W s) (Q : X → X → ℝ) (hQ : ∀ x z, 0 ≤ Q x z)
    (hflow : ∀ x, ∑ z, Q x z = ∑ z, Q z x)
    (hmass : 0 < ∑ x, ∑ z, Q x z * classDisagreement s x z)
    (m : X → ℝ) (hm : ∀ x y, 0 < W.trans x y →
      (∑ z, Q x z * scoreDiff s x z y) ≤ m x) : 0 < ∑ x, m x := by
  classical
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun z _ =>
      mul_le_mul_of_nonneg_left (cert.drift x z) (hQ x z)))
  have hlhs : (∑ x, ∑ z, Q x z *
      (cert.potential z - cert.potential x + cert.margin * classDisagreement s x z)) =
      cert.margin * ∑ x, ∑ z, Q x z * classDisagreement s x z := by
    have hpot : (∑ x, ∑ z, Q x z * (cert.potential z - cert.potential x)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun x z => Q x z * cert.potential z)]
      simp_rw [← Finset.sum_mul, ← hflow, sub_self]
    have hfact (x z : X) : Q x z * (cert.margin * classDisagreement s x z) =
        cert.margin * (Q x z * classDisagreement s x z) := by ring
    simp_rw [mul_add, Finset.sum_add_distrib, hfact, ← Finset.mul_sum]
    rw [hpot, zero_add]
  rw [hlhs] at h
  have hrhs : (∑ x, ∑ z, Q x z * ∑ y, cert.redrawChannel.trans x y * scoreDiff s x z y) ≤
      ∑ x, m x := by
    apply Finset.sum_le_sum
    intro x _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hfact (z : X) (y : Y) :
        Q x z * (cert.redrawChannel.trans x y * scoreDiff s x z y) =
          cert.redrawChannel.trans x y * (Q x z * scoreDiff s x z y) := by ring
    simp_rw [hfact, ← Finset.mul_sum]
    exact row_expectation_le W cert.redrawChannel cert.supported x _ _ (hm x)
  exact (mul_pos cert.margin_pos hmass).trans_le (h.trans hrhs)

/-- The three-input score in Example 1 is the logarithm of
`q(x,y) = exp (1{x = y})`. -/
def sparseExampleScore (x y : Fin 3) : ℝ := if x = y then 1 else 0

/-- Example 1 admits neither a drift certificate nor domination. All three
metric classes are distinct, and the channel rows are arbitrary on their
specified supports. -/
theorem sparseExample_obstructions (W : DMC (Fin 3) (Fin 3))
    (h₀ : ∀ y, 0 < W.trans 0 y ↔ y ≠ 2)
    (h₁ : ∀ y, 0 < W.trans 1 y ↔ y ≠ 2)
    (h₂ : ∀ y, 0 < W.trans 2 y ↔ y = 2) :
    (∀ x z, x ≠ z → ¬ MetricEquivalent sparseExampleScore x z) ∧
      ¬ Nonempty (DriftCertificate W sparseExampleScore) ∧
      ¬ Domination W sparseExampleScore := by
  classical
  have hclass (x z : Fin 3) (hne : x ≠ z) : ¬ MetricEquivalent sparseExampleScore x z := by
    intro h
    have he := h x z
    norm_num [scoreDiff, sparseExampleScore, hne, Ne.symm hne] at he
  refine ⟨hclass, ?_, ?_⟩
  · rintro ⟨cert⟩
    have hdis (x z : Fin 3) (hne : x ≠ z) : classDisagreement sparseExampleScore x z = 1 := by
      simp [classDisagreement, hclass x z hne]
    have hb₀ := row_expectation_le W cert.redrawChannel cert.supported 0
      (scoreDiff sparseExampleScore 0 2) 0 (fun y hy => by
        have h := (h₀ y).1 hy
        simp [scoreDiff, sparseExampleScore, Ne.symm h]
        split <;> norm_num)
    have hb₂ := row_expectation_le W cert.redrawChannel cert.supported 2
      (scoreDiff sparseExampleScore 2 0) (-1) (fun y hy => by
        rw [(h₂ y).1 hy]
        norm_num [scoreDiff, sparseExampleScore])
    have hc₀ := cert.drift 0 2
    have hc₂ := cert.drift 2 0
    rw [hdis _ _ (by decide), mul_one] at hc₀ hc₂
    linarith [cert.margin_pos]
  · rintro ⟨a, ha⟩
    have hb₀ := ha 0 1 1 ((h₀ 1).2 (by decide))
    have hb₁ := ha 1 0 0 ((h₁ 0).2 (by decide))
    norm_num [scoreDiff, sparseExampleScore] at hb₀ hb₁
    linarith

end InfoTheory.PaperProofs.MismatchMultiletterLM

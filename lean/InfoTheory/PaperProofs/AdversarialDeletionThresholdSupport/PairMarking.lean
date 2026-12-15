import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PhaseExcess
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! First moments for the marks used in the two-ended matching argument. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Probability of marking a cell with excess `e`. -/
noncomputable def pairMarkProbability (e k β : ℝ) (v : ℕ) : ℝ :=
  min 1 (max (e-k*(v : ℝ)) 0/(β*(v : ℝ)))

private theorem pairMarkProbability_nonneg (e k : ℝ) {β : ℝ} (hβ : 0 ≤ β) (v : ℕ) :
    0 ≤ pairMarkProbability e k β v :=
  le_min zero_le_one (div_nonneg (le_max_right _ _) (mul_nonneg hβ (Nat.cast_nonneg v)))

private theorem pairMarkProbability_le_one (e k β : ℝ) (v : ℕ) :
    pairMarkProbability e k β v ≤ 1 := min_le_left _ _

/-- The product weight of independent Bernoulli marks on a finite set. -/
noncomputable def pairMarkWeight {J : Type*} [Fintype J] (p : J → ℝ)
    (mark : J → Bool) : ℝ :=
  ∏ j, if mark j then p j else 1-p j

theorem pairMarkWeight_nonneg {J : Type*} [Fintype J] (p : J → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (mark : J → Bool) : 0 ≤ pairMarkWeight p mark :=
  Finset.prod_nonneg fun j _ => by split_ifs; exacts [(hp j).1,sub_nonneg.mpr (hp j).2]

theorem pairMarkWeight_sum_one {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℝ) :
    ∑ mark : J → Bool, pairMarkWeight p mark = 1 := by
  unfold pairMarkWeight
  rw [← Fintype.prod_sum (fun j (b : Bool) => if b then p j else 1-p j)]
  exact Finset.prod_eq_one fun j _ => by rw [Fintype.sum_bool]; simp

/-- Exact expectation of the total weight carried by independent marks. -/
theorem pairMarkWeight_expectation {J : Type*} [Fintype J] [DecidableEq J] (p f : J → ℝ) :
    (∑ mark : J → Bool, pairMarkWeight p mark * ∑ j, if mark j then f j else 0) =
      ∑ j, p j*f j := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let A (i : J) (b : Bool) := if b then p i else 1-p i
  let W (i : J) (b : Bool) := if i=j then if b then p j*f j else 0 else A i b
  have hprod (mark : J → Bool) : pairMarkWeight p mark * (if mark j then f j else 0) =
      ∏ i, W i (mark i) := by
    have hW : ∏ i ∈ Finset.univ.erase j, W i (mark i) =
        ∏ i ∈ Finset.univ.erase j, A i (mark i) :=
      Finset.prod_congr rfl fun i hi => by simp only [W,(Finset.mem_erase.mp hi).1,ite_false]
    change (∏ i, A i (mark i)) * _ = _
    rw [← Finset.mul_prod_erase Finset.univ (fun i => A i (mark i)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i => W i (mark i)) (Finset.mem_univ j),hW]
    cases mark j <;> simp [A,W] <;> ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  have hsum : ∏ i ∈ Finset.univ.erase j, ∑ b : Bool, W i b = 1 :=
    Finset.prod_eq_one fun i hi => by
      rw [Fintype.sum_bool]
      simp [W,A,(Finset.mem_erase.mp hi).1]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ b : Bool, W i b) (Finset.mem_univ j),
    hsum,mul_one,Fintype.sum_bool]
  simp [W]

/-- Conditional on a uniformly chosen phase, the expected sum over its
complete cells is the sum of the Bernoulli probabilities times the weights. -/
noncomputable def pairMarksMean (g : ℕ → ℝ) (a N v : ℕ) (k β : ℝ) (weight : ℕ → ℝ) : ℝ :=
  (∑ φ ∈ Finset.range v, ∑ x ∈ phaseWindowStarts N v φ,
    pairMarkProbability (pairCellExcess g (a+x) v) k β v * weight x)/(v : ℝ)

/-- The phase average is the expectation for the actual uniform phase and
the product mark weights of its complete cells. -/
theorem pairMarksMean_eq_sum_marks (g : ℕ → ℝ) (a N v : ℕ) (k β : ℝ) (weight : ℕ → ℝ) :
    pairMarksMean g a N v k β weight =
      (∑ φ ∈ Finset.range v,
        ∑ mark : (phaseWindowStarts N v φ) → Bool,
          pairMarkWeight (fun x : phaseWindowStarts N v φ =>
            pairMarkProbability (pairCellExcess g (a+x.val) v) k β v) mark *
            ∑ x : phaseWindowStarts N v φ, if mark x then weight x.val else 0)/(v : ℝ) := by
  unfold pairMarksMean
  congr 1
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [pairMarkWeight_expectation]
  exact (Finset.sum_coe_sort _ _).symm

private theorem pairMark_probability_id (e k : ℝ) {β : ℝ} (hβ : 0 < β)
    {v : ℕ} (hv : 0 < v) :
    pairMarkProbability e k β v*(v : ℝ) =
      (max (e-k*(v : ℝ)) 0-max (e-(k+β)*(v : ℝ)) 0)/β := by
  have hv' : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have hd : 0 < β*(v : ℝ) := mul_pos hβ hv'
  let s := max (e-k*(v : ℝ)) 0
  have he : max (e-(k+β)*(v : ℝ)) 0 = max (s-β*(v : ℝ)) 0 := by
    dsimp [s]
    by_cases h : 0 ≤ e-k*(v : ℝ)
    · rw [max_eq_left h]
      congr 1
      ring
    · rw [max_eq_right (le_of_not_ge h),max_eq_right (by linarith),
        max_eq_right (by nlinarith)]
  rw [he]
  change min 1 (s/(β*(v : ℝ)))*(v : ℝ) = (s-max (s-β*v) 0)/β
  rcases le_total s (β*(v : ℝ)) with h | h
  · rw [min_eq_right ((div_le_one hd).mpr h),max_eq_right (sub_nonpos.mpr h),sub_zero]
    field_simp
  · rw [min_eq_left ((one_le_div hd).mpr h),max_eq_left (sub_nonneg.mpr h),one_mul]
    field_simp
    ring

private theorem pairMark_excess_loss (e k : ℝ) {β : ℝ}
    (hβ : 0 < β) {v : ℕ} (hv : 0 < v) :
    let p := pairMarkProbability e k β v
    let s := max (e-k*(v : ℝ)) 0
    s+k*v*p-β*v ≤ p*e ∧ p*e ≤ s+k*v*p := by
  let p := pairMarkProbability e k β v
  let s := max (e-k*(v : ℝ)) 0
  let d := β*(v : ℝ)
  have hv' : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have hd : 0 < d := by dsimp [d]; positivity
  have hp₀ : 0 ≤ p := pairMarkProbability_nonneg e k hβ.le v
  have hp₁ : p ≤ 1 := pairMarkProbability_le_one e k β v
  have hs₀ : 0 ≤ s := le_max_right _ _
  have he : p*e = s*p+k*v*p := by
    rcases le_total (e-k*(v : ℝ)) 0 with h | h
    · have hp : p=0 := by simp [p,pairMarkProbability,max_eq_right h]
      simp [hp]
    · dsimp only [s]
      rw [max_eq_left h]
      ring
  have hloss : s-s*p ≤ d := by
    rcases le_total s d with h | h
    · have hsp := mul_nonneg hs₀ hp₀
      linarith
    · have hp : p=1 := min_eq_left ((one_le_div hd).mpr h)
      rw [hp]
      linarith
  have hsp := mul_le_of_le_one_right hs₀ hp₁
  change s+k*v*p-d ≤ p*e ∧ p*e ≤ s+k*v*p
  exact ⟨by linarith only [he,hloss],by linarith only [he,hsp]⟩

/-- The mean marked width is the difference of the two phase excesses,
divided by the marking slope parameter. -/
theorem pairMarksMean_width (g : ℕ → ℝ) (a N : ℕ) {v : ℕ} (hv : 0 < v)
    (k : ℝ) {β : ℝ} (hβ : 0 < β) :
    pairMarksMean g a N v k β (fun _ => v) =
      (pairPhaseExcess g a N v k - pairPhaseExcess g a N v (k+β))/β := by
  unfold pairMarksMean pairPhaseExcess
  rw [sum_phaseWindowStarts hv,sum_phaseWindowStarts hv,sum_phaseWindowStarts hv]
  simp_rw [pairMark_probability_id _ _ hβ hv]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← sub_div,div_right_comm]

/-- The possible loss from soft marking is at most beta times the piece
width. Both inequalities count the actual complete cells. -/
theorem pairMarksMean_excess (g : ℕ → ℝ) (a N : ℕ) {v : ℕ} (hv : 0 < v)
    {k β : ℝ} (hβ : 0 < β) :
    let W := pairMarksMean g a N v k β (fun _ => v)
    let E := pairMarksMean g a N v k β (fun x => pairCellExcess g (a+x) v)
    pairPhaseExcess g a N v k+k*W-β*N ≤ E ∧ E ≤ pairPhaseExcess g a N v k+k*W := by
  unfold pairMarksMean pairPhaseExcess
  simp only [sum_phaseWindowStarts hv]
  let S := Finset.range (N+1-v)
  let e (x : ℕ) := pairCellExcess g (a+x) v
  let p (x : ℕ) := pairMarkProbability (e x) k β v
  let s (x : ℕ) := max (e x-k*(v : ℝ)) 0
  have hv' : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have hs (x : ℕ) : s x + k*v*p x - β*v ≤ p x*e x ∧ p x*e x ≤ s x+k*v*p x :=
    pairMark_excess_loss (e x) k hβ hv
  have hlo := Finset.sum_le_sum (s:=S) fun x _ => (hs x).1
  have hhi := Finset.sum_le_sum (s:=S) fun x _ => (hs x).2
  have hK : (S.card : ℝ) ≤ N := by
    change ((Finset.range (N+1-v)).card : ℝ) ≤ N
    rw [Finset.card_range]
    exact_mod_cast (show N+1-v≤N by omega)
  have hc := mul_le_mul_of_nonneg_left hK (show 0 ≤ β*(v : ℝ) by positivity)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at hlo hhi
  have hx : (∑ x ∈ S, p x*(v : ℝ)) = (∑ x ∈ S, p x)*v := by rw [Finset.sum_mul]
  change (∑ x ∈ S, s x)/(v : ℝ)+k*((∑ x ∈ S, p x*v)/(v : ℝ))-β*N ≤
      (∑ x ∈ S, p x*e x)/(v : ℝ) ∧
    (∑ x ∈ S, p x*e x)/(v : ℝ) ≤ (∑ x ∈ S, s x)/(v : ℝ)+k*((∑ x ∈ S, p x*v)/(v : ℝ))
  rw [hx,mul_div_cancel_right₀ _ hv'.ne']
  constructor
  · apply (le_div_iff₀ hv').mpr
    have he : ((∑ x ∈ S, s x)/(v : ℝ))*(v : ℝ) = ∑ x ∈ S, s x := div_mul_cancel₀ _ hv'.ne'
    nlinarith only [hlo,hc,he]
  · apply (div_le_iff₀ hv').mpr
    have he : ((∑ x ∈ S, s x)/(v : ℝ))*(v : ℝ) = ∑ x ∈ S, s x := div_mul_cancel₀ _ hv'.ne'
    nlinarith only [hhi,he]

/-- Upper bound for the phase error at all thresholds used in marking. -/
noncomputable def pairMarkPhaseError (B l : ℕ) (k β : ℝ) : ℝ :=
  (34+5*(k+β)+110*(8+4*(k+β)))*(B : ℝ)/l

/-- The explicit accumulated error in Lemma 11's displayed first moments. -/
noncomputable def pairMarkError (B l ν : ℕ) (k β : ℝ) : ℝ :=
  (ν : ℝ)*(1+2*(1+k)/β)*pairMarkPhaseError B l k β

private theorem phaseError_le_markPhaseError {B l v : ℕ} {k β a : ℝ}
    (ha : 0 ≤ a) (hah : a ≤ k+β) (hv : (v : ℝ) < 110*(B : ℝ)/l) :
    pairPhaseError B l v a ≤ pairMarkPhaseError B l k β := by
  have hc : 0 ≤ 8+4*a := by linarith
  have hratio : 0 ≤ (B : ℝ)/l := by positivity
  have ht := mul_le_mul_of_nonneg_left hv.le hc
  have hmain : (34+5*a+110*(8+4*a))*((B : ℝ)/l) ≤
      (34+5*(k+β)+110*(8+4*(k+β)))*((B : ℝ)/l) :=
    mul_le_mul_of_nonneg_right (by linarith) hratio
  unfold pairPhaseError pairMarkPhaseError
  ring_nf at ht hmain ⊢
  linarith only [ht,hmain]

/-- The exact three first-moment inequalities of Lemma 11. The intervals
may be any partition of the leader prefix. The sum is the expectation
because a mark contributes its width or its true excess on its piece. -/
theorem pairMarksMean_piece_bounds (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    {B l ν : ℕ} (hB : 0 < B) (hl : 110 ≤ l) (Γ : Set ℝ)
    (hv : 0 < pairSelectedWidth g B) (hρ : pairBlockDensity g B ≤ 2)
    (hx : pairBlockDensity g B-1 > -(181/1000 : ℝ))
    (hZ : ∀ a N, a+N≤B → |windowZeroCount g a N-pairBlockDensity g B*N| ≤ 7*(B : ℝ)/l)
    (hF : ∀ a N, a+N≤B → ∀ c ∈ Γ, ∀ h, 0 < h → h ≤ B →
      |slidingDeficit (fun i => g (a+i)) N c h - (N : ℝ)/B*slidingDeficit g B c h|
        ≤ (5*c+8)*(B : ℝ)/l + 3*c*h)
    {k β : ℝ} (hk : 0 ≤ k) (hβ : 0 < β) (hΓk : 1+k ∈ Γ) (hΓkβ : 1+(k+β) ∈ Γ)
    (start width : Fin ν → ℕ) (hpieces : ∀ i, start i+width i ≤ B) :
    let v := pairSelectedWidth g B
    let H := pairNormalizedExcess g B v
    let V := (H k-H (k+β))/β
    let S := H k+k*V
    let A : ℝ := ∑ i, (width i : ℝ)
    let Λ := pairMarkError B l ν k β
    let W := ∑ i, pairMarksMean g (start i) (width i) v k β (fun _ => v)
    let E := ∑ i, pairMarksMean g (start i) (width i) v k β (fun x => pairCellExcess g (start i+x) v)
    W ≤ A*V+Λ ∧ A*(S-β)-Λ ≤ E ∧ E ≤ A*S+Λ := by
  let v := pairSelectedWidth g B
  let H := pairNormalizedExcess g B v
  let V := (H k-H (k+β))/β
  let S := H k+k*V
  let A : ℝ := ∑ i, (width i : ℝ)
  let D := pairMarkPhaseError B l k β
  let c := 1+2*(1+k)/β
  let W (i : Fin ν) := pairMarksMean g (start i) (width i) v k β (fun _ => v)
  let E (i : Fin ν) := pairMarksMean g (start i) (width i) v k β (fun x => pairCellExcess g (start i+x) v)
  have hD : 0 ≤ D := by
    dsimp [D,pairMarkPhaseError]
    positivity
  obtain ⟨happrox,_,_,_,_,hscale⟩ := pairPhaseAveragedExcess g hg hB (by omega) Γ hv hρ hZ hF
  have hsmall : (v : ℝ) < 110*(B : ℝ)/l := hscale hx hl
  have hc₁ : 2/β ≤ c := by
    dsimp only [c]
    have hh : (2*(1+k))/β-2/β = 2*k/β := by ring
    have hp : 0 ≤ 2*k/β := by positivity
    linarith only [hh,hp]
  have hce : D+k*(2*D/β) ≤ c*D := by
    dsimp only [c]
    have hpos : 0 ≤ 2*D/β := by positivity
    ring_nf at hpos ⊢
    linarith only [hpos]
  have hm (i : Fin ν) :
      W i ≤ (width i : ℝ)*V+c*D ∧
      (width i : ℝ)*(S-β)-c*D ≤ E i ∧ E i ≤ (width i : ℝ)*S+c*D := by
    let X (t : ℝ) := pairPhaseExcess g (start i) (width i) v t
    have hXk : |X k-(width i : ℝ)*H k| ≤ D :=
      (happrox k hk hΓk _ _ (hpieces i)).trans
        (phaseError_le_markPhaseError hk (by linarith) hsmall)
    have hXkβ : |X (k+β)-(width i : ℝ)*H (k+β)| ≤ D :=
      (happrox (k+β) (by linarith) hΓkβ _ _ (hpieces i)).trans
        (phaseError_le_markPhaseError (by linarith) le_rfl hsmall)
    have hW : W i = (X k-X (k+β))/β := pairMarksMean_width g (start i) (width i) hv k hβ
    have hlw : (width i : ℝ)*V-2*D/β ≤ W i := by
      rw [hW]
      apply (le_div_iff₀ hβ).mpr
      have he := (abs_le.mp hXk).1
      have he' := (abs_le.mp hXkβ).2
      dsimp only [V]
      field_simp
      nlinarith only [he,he']
    have huw : W i ≤ (width i : ℝ)*V+2*D/β := by
      rw [hW]
      apply (div_le_iff₀ hβ).mpr
      have he := (abs_le.mp hXk).2
      have he' := (abs_le.mp hXkβ).1
      dsimp only [V]
      field_simp
      nlinarith only [he,he']
    have hmean : X k+k*W i-β*width i ≤ E i ∧ E i ≤ X k+k*W i :=
      pairMarksMean_excess g (start i) (width i) hv hβ
    have hw : 2*D/β ≤ c*D := by
      have hh := mul_le_mul_of_nonneg_right hc₁ hD
      simpa only [div_mul_eq_mul_div, mul_comm (2 : ℝ) D] using hh
    refine ⟨by linarith only [huw,hw], ?_, ?_⟩
    · dsimp only [S]
      have hh := mul_le_mul_of_nonneg_left hlw hk
      nlinarith only [hmean.1,hh,(abs_le.mp hXk).1,hce]
    · dsimp only [S]
      have hh := mul_le_mul_of_nonneg_left huw hk
      nlinarith only [hmean.2,hh,(abs_le.mp hXk).2,hce]
  have hW := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hm i).1
  have hE₁ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hm i).2.1
  have hE₂ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hm i).2.2
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hW hE₁ hE₂
  exact ⟨hW,hE₁,hE₂⟩

end InfoTheory.PaperProofs.AdversarialDeletionThreshold

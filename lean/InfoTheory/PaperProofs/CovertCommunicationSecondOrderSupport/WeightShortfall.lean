import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceCDF

/-! Exponential shortfall of the weight of a uniformly selected codeword. -/

open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.CovertCommunicationSecondOrder

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u
variable {Y : Type u} [Fintype Y]

/-- The number of active symbols in a binary word. -/
def binaryWeight {n : ℕ} (a : Fin n → Bool) : ℕ := Fintype.card {i // a i = true}

/-- The one-letter score, used only under the active law. At zero-mass
outputs the value assigned to the score is immaterial. -/
def activeScore (B : DMC Bool Y) (y : Y) := Real.log (B.trans true y / B.trans false y)

/-- Bob's information variance in squared nats. -/
def binaryVariance (B : DMC Bool Y) := finiteVariance (dmcRow B true) (activeScore B)

/-- Equation (f-def). The argument of the inverse upper tail is 1 - ε. -/
def binaryRate (D V ε x : ℝ) : ℝ :=
  D * x + Real.sqrt V * gaussQinv (1 - ε) * Real.sqrt x +
    (if 0 < V then (1 : ℝ) / 2 else 0) * Real.log x

/-- Both moments in (exp-shortfall), with one uniform constant for all
blocklengths, codebooks, and positive message and key sizes. -/
def WeightShortfallConverse (B : DMC Bool Y) (ε : ℝ) : Prop :=
  let D := klNats (dmcRow B true) (dmcRow B false)
  0 < D / 2 ∧ ∃ C > 0, ∀ {n M K : ℕ}, 0 < M → 0 < K →
    ∀ (enc : Fin K → Fin M → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin M),
    (∀ s m, (∑ y, if dec s y ≠ m then (B.power n).trans (enc s m) y else 0) ≤ ε) →
    ∀ x : ℝ, 1 ≤ x → Real.log M = binaryRate D (binaryVariance B) ε x →
      let d (s : Fin K) (m : Fin M) := max (x - (binaryWeight (enc s m) : ℝ)) 0
      (∑ s, ∑ m, Real.exp (D / 2 * d s m)) / ((K : ℝ) * M) ≤ C ∧
      (∑ s, ∑ m, d s m) / ((K : ℝ) * M) ≤ C / (D / 2)

/-- Completing the square gives a global replacement for the derivative bound.
For weight zero, the auxiliary rate uses Lean's log 0 = 0. The finite minimum
in the small-weight argument absorbs this choice of extension. -/
private theorem rate_gap {D V ε x : ℝ} (hD : 0 < D) (hx : 1 ≤ x)
    {w : ℕ} (hw : (w : ℝ) ≤ x) :
    D / 2 * (x - w) ≤ binaryRate D V ε x - binaryRate D V ε w +
      (Real.sqrt V * gaussQinv (1 - ε)) ^ 2 / (2 * D) := by
  let b := Real.sqrt V * gaussQinv (1 - ε)
  have hl : Real.log (w : ℝ) ≤ Real.log x := by
    by_cases hz : w = 0
    · simpa [hz] using Real.log_nonneg hx
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) hw
  have hj : 0 ≤ (if 0 < V then (1 : ℝ) / 2 else 0) := by split <;> norm_num
  have hd : (Real.sqrt x - Real.sqrt w)^2 ≤ x - w := by
    nlinarith only [Real.sq_sqrt (show 0 ≤ x by linarith),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) w),
      mul_nonneg (Real.sqrt_nonneg w) (sub_nonneg.mpr (Real.sqrt_le_sqrt hw))]
  have hb : -(b * (Real.sqrt x - Real.sqrt w)) ≤
      D / 2 * (x - w) + b^2 / (2 * D) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2 * D)]
    nlinarith only [sq_nonneg (D * (Real.sqrt x - Real.sqrt w) + b),
      mul_le_mul_of_nonneg_left hd (sq_nonneg D)]
  unfold binaryRate
  dsimp [b] at hb
  linarith only [hb, mul_le_mul_of_nonneg_left hl hj]

private def nullCell (B : DMC Bool Y) {n M : ℕ}
    (dec : (Fin n → Y) → Fin M) (m : Fin M) :=
  ∑ y, if dec y = m then (B.power n).trans (fun _ => false) y else 0

private theorem nullCell_sum (B : DMC Bool Y) {n M : ℕ}
    (dec : (Fin n → Y) → Fin M) : ∑ m, nullCell B dec m = 1 := by
  unfold nullCell
  rw [Finset.sum_comm]
  simp [(B.power n).sum_one]

private def CellEstimate (B : DMC Bool Y) (ε c : ℝ) (w : ℕ) : Prop :=
  ∀ {n M : ℕ} (a : Fin n → Bool) (dec : (Fin n → Y) → Fin M) (m : Fin M),
    binaryWeight a = w →
    (∑ y, if dec y ≠ m then (B.power n).trans a y else 0) ≤ ε →
    c * Real.exp (-binaryRate (klNats (dmcRow B true) (dmcRow B false))
      (binaryVariance B) ε w) ≤ nullCell B dec m

private theorem shortfall_of_cells (B : DMC Bool Y) {ε c : ℝ} (hc : 0 < c)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (hcell : ∀ w, CellEstimate B ε c w) : WeightShortfallConverse B ε := by
  let D := klNats (dmcRow B true) (dmcRow B false)
  let V := binaryVariance B
  let L := (Real.sqrt V * gaussQinv (1 - ε)) ^ 2 / (2 * D)
  let R := Real.exp L / c
  have hR : 0 < R := div_pos (Real.exp_pos _) hc
  have hκ : 0 < D / 2 := half_pos hD
  refine ⟨hκ, 1 + R, by positivity, ?_⟩
  intro n M K hM hK enc dec herr x hx hlog d
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hpoint (s : Fin K) (m : Fin M) :
      Real.exp (D / 2 * d s m) ≤ 1 + R * M * nullCell B (dec s) m := by
    let w := binaryWeight (enc s m)
    have hcell' := hcell w (enc s m) (dec s) m rfl (herr s m)
    change c * Real.exp (-binaryRate D V ε w) ≤ _ at hcell'
    have haux := mul_le_mul_of_nonneg_left hcell' (mul_pos hR hm).le
    change Real.exp (D / 2 * max (x - (w : ℝ)) 0) ≤ _
    rcases le_total (w : ℝ) x with hw | hw
    · rw [max_eq_left (sub_nonneg.mpr hw)]
      calc
        _ ≤ Real.exp (binaryRate D V ε x - binaryRate D V ε w + L) :=
          Real.exp_le_exp.mpr (rate_gap hD hx hw)
        _ = R * M * (c * Real.exp (-binaryRate D V ε w)) := by
          rw [← show Real.log M = binaryRate D V ε x from hlog, sub_eq_add_neg,
            Real.exp_add, Real.exp_add, Real.exp_log hm]
          unfold R
          field_simp
        _ ≤ _ := by linarith only [haux]
    · rw [max_eq_right (sub_nonpos.mpr hw), mul_zero, Real.exp_zero]
      exact le_add_of_nonneg_right ((mul_nonneg (mul_pos hR hm).le
        (mul_pos hc (Real.exp_pos _)).le).trans haux)
  have hsum : (∑ s, ∑ m, Real.exp (D / 2 * d s m)) ≤ (1 + R) * ((K : ℝ) * M) := by
    refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun m _ => hpoint s m).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, nullCell_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine ⟨(div_le_iff₀ (mul_pos hk hm)).mpr hsum, ?_⟩
  rw [le_div_iff₀ hκ, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hk hm), mul_comm _ (D / 2)]
  simp only [Finset.mul_sum]
  refine le_trans (b := ∑ s, ∑ m, Real.exp (D / 2 * d s m)) ?_ hsum
  exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun m _ => by
    linarith only [Real.add_one_le_exp (D / 2 * d s m)]

private theorem score_mean (B : DMC Bool Y) :
    finiteMean (dmcRow B true) (activeScore B) =
      klNats (dmcRow B true) (dmcRow B false) := by
  rw [klNats_eq_sum]
  apply Finset.sum_congr rfl
  intro y _
  change B.trans true y * Real.log (B.trans true y / B.trans false y) =
    if B.trans true y ≤ 0 then 0 else _
  split
  · rename_i h
    rw [le_antisymm h (B.nonneg _ _), zero_mul]
  · rfl

private def activeOutputs {n : ℕ} (a : Fin n → Bool) (y : Fin n → Y) :
    Fin (binaryWeight a) → Y :=
  fun j => y ((Fintype.equivFin {i // a i = true}).symm j).val

private theorem block_dominated (B : DMC Bool Y) (hB : ∀ y, 0 < B.trans false y)
    (g : Y → ℝ) (hg : ∀ y, 0 < B.trans true y → activeScore B y ≤ g y)
    {n : ℕ} (a : Fin n → Bool) (y : Fin n → Y) :
    (B.power n).trans a y ≤ Real.exp (∑ j, g (activeOutputs a y j)) *
      (B.power n).trans (fun _ => false) y := by
  let t (i : Fin n) := if a i then g (y i) else 0
  have he : ∑ j, g (activeOutputs a y j) = ∑ i, t i := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => a i = true) t]
    have hz : ∑ i : {i // ¬ a i = true}, t i.val = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [t, i.property]
    rw [hz, add_zero]
    exact Fintype.sum_equiv (Fintype.equivFin {i // a i = true}).symm _ _
      (fun j => (ite_eq_left ((Fintype.equivFin {i // a i = true}).symm j).property).symm)
  change (∏ i, B.trans (a i) (y i)) ≤ _ * ∏ i, B.trans false (y i)
  rw [he, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => B.nonneg _ _) fun i _ => ?_
  cases ha : a i with
  | false => simp [t, ha]
  | true =>
    simp only [t, ha, ite_true]
    rcases (B.nonneg true (y i)).eq_or_lt with hz | hp
    · rw [← hz]
      exact mul_nonneg (Real.exp_nonneg _) (B.nonneg _ _)
    rw [← div_le_iff₀ (hB _)]
    exact (Real.exp_log (div_pos hp (hB _))).symm.le.trans (Real.exp_le_exp.mpr (hg _ hp))

private theorem cell_by_truncation (B : DMC Bool Y) {n M : ℕ}
    (a : Fin n → Bool) (dec : (Fin n → Y) → Fin M) (m : Fin M)
    {ε γ δ : ℝ} (herr : (∑ y, if dec y ≠ m then (B.power n).trans a y else 0) ≤ ε)
    (p : (Fin n → Y) → ℝ) (hp : ε + δ ≤ ∑ y, p y)
    (hp₁ : ∀ y, p y ≤ (B.power n).trans a y)
    (hp₀ : ∀ y, p y ≤ Real.exp γ * (B.power n).trans (fun _ => false) y) :
    δ * Real.exp (-γ) ≤ nullCell B dec m := by
  have hs : ∑ y, p y ≤ (∑ y, if dec y ≠ m then (B.power n).trans a y else 0) +
      Real.exp γ * nullCell B dec m := by
    rw [nullCell, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    by_cases h : dec y = m
    · simpa [h] using hp₀ y
    · simpa [h] using hp₁ y
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hp, hs, herr]

private theorem constant_cell (B : DMC Bool Y) (hB : ∀ y, 0 < B.trans false y)
    {L ε : ℝ} (hL : ∀ y, 0 < B.trans true y → activeScore B y ≤ L)
    {n M : ℕ} (a : Fin n → Bool) (dec : (Fin n → Y) → Fin M) (m : Fin M)
    (herr : (∑ y, if dec y ≠ m then (B.power n).trans a y else 0) ≤ ε) :
    (1 - ε) * Real.exp (-(L * binaryWeight a)) ≤ nullCell B dec m := by
  refine cell_by_truncation B a dec m herr ((B.power n).trans a)
    (by rw [(B.power n).sum_one]; linarith) (fun _ => le_rfl) ?_
  intro y
  simpa [nsmul_eq_mul, mul_comm L] using block_dominated B hB (fun _ => L) hL a y

/-- Lemma 2(1) for zero dispersion. No Gaussian approximation is needed. -/
theorem weightShortfall_zeroVariance (B : DMC Bool Y) (hB : ∀ y, 0 < B.trans false y)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε : ℝ} (hε : ε < 1) (hV : binaryVariance B = 0) : WeightShortfallConverse B ε := by
  have hL (y : Y) (hy : 0 < B.trans true y) :
      activeScore B y ≤ klNats (dmcRow B true) (dmcRow B false) := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun z => B.trans true z *
        (activeScore B z - finiteMean (dmcRow B true) (activeScore B))^2)
      (fun z _ => mul_nonneg (B.nonneg _ _) (sq_nonneg _))).mp hV y (Finset.mem_univ _)
    rw [score_mean] at hz
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hy.ne'))).le
  apply shortfall_of_cells B (sub_pos.mpr hε) hD
  intro w n M a dec m hw herr
  simpa [binaryRate, hV, hw] using constant_cell B hB hL a dec m herr

private theorem active_projection (B : DMC Bool Y) {n : ℕ} (a : Fin n → Bool)
    (F : (Fin (binaryWeight a) → Y) → ℝ) :
    (∑ y, (B.power n).trans a y * F (activeOutputs a y)) =
      ∑ z, (iidDist (dmcRow B true) (binaryWeight a)).pmf z * F z := by
  classical
  let p (i : Fin n) := a i = true
  let e : (Fin n → Y) ≃ ((Fin (binaryWeight a) → Y) × ({i // ¬p i} → Y)) :=
    (Equiv.piEquivPiSubtypeProd p (fun _ => Y)).trans
      (Equiv.prodCongr ((Fintype.equivFin {i // p i}).arrowCongr (Equiv.refl Y)) (Equiv.refl _))
  let q (v : {i // ¬p i} → Y) := ∏ i, B.trans false (v i)
  let P := iidDist (dmcRow B true) (binaryWeight a)
  have hq : ∑ v, q v = 1 := by
    unfold q
    rw [← Fintype.prod_sum (fun (_ : {i // ¬p i}) z => B.trans false z)]
    simp [B.sum_one]
  have he (y : Fin n → Y) : (B.power n).trans a y = P.pmf (e y).1 * q (e y).2 := by
    change (∏ i, B.trans (a i) (y i)) =
      (∏ j, B.trans true (activeOutputs a y j)) * ∏ i : {i // ¬p i}, B.trans false (y i)
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · symm
      exact Fintype.prod_equiv (Fintype.equivFin {i // p i}).symm _ _
        (fun j => by
          rw [show a ((Fintype.equivFin {i // p i}).symm j).val = true from
            ((Fintype.equivFin {i // p i}).symm j).property]
          rfl)
    · apply Finset.prod_congr rfl
      intro i _
      rw [Bool.eq_false_iff.mpr i.property]
  calc
    _ = ∑ z : (Fin (binaryWeight a) → Y) × ({i // ¬p i} → Y), P.pmf z.1 * q z.2 * F z.1 :=
      Fintype.sum_equiv e _ _ (fun y => by rw [he]; rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only
      rw [← Finset.sum_mul, ← Finset.mul_sum, hq, mul_one]

private theorem positive_cells_of_eventual (B : DMC Bool Y)
    (hB : ∀ y, 0 < B.trans false y) {ε : ℝ} (hε : ε < 1)
    {c : ℝ} (hc : 0 < c) {N : ℕ}
    (hl : ∀ w ≥ N, CellEstimate B ε c w) :
    ∃ c' > 0, ∀ w, CellEstimate B ε c' w := by
  obtain ⟨L, hL⟩ := (Set.finite_range (activeScore B)).bddAbove
  let D := klNats (dmcRow B true) (dmcRow B false)
  let r (w : ℕ) := (1 - ε) * Real.exp (binaryRate D (binaryVariance B) ε w - L * w)
  obtain ⟨w₀, _, hmin⟩ := Finset.exists_min_image (Finset.range (N + 1)) r
    (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨min c (r w₀), lt_min hc (mul_pos (sub_pos.mpr hε) (Real.exp_pos _)), ?_⟩
  intro w n M a dec m hw herr
  by_cases h : N ≤ w
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_nonneg _)).trans
      (hl w h a dec m hw herr)
  have hmin' : min c (r w₀) ≤ r w :=
    (min_le_right _ _).trans (hmin w (Finset.mem_range.mpr (by omega)))
  refine (mul_le_mul_of_nonneg_right hmin' (Real.exp_nonneg _)).trans ?_
  have hsmall := constant_cell B hB (L := L) (fun y _ => hL (Set.mem_range_self y)) a dec m herr
  rw [hw] at hsmall
  unfold r D
  rw [mul_assoc, ← Real.exp_add, show ∀ (s t : ℝ), s - t + -s = -t by intros; ring]
  exact hsmall

/-- The fixed threshold displacement absorbs the Berry–Esseen error and
leaves a strict-CDF surplus of 1 / √w. -/
private theorem eventual_score_surplus (hBE : PetrovBerryEsseenFiniteIID.{u})
    (P : ProbDist Y) (f : Y → ℝ) (hV : 0 < finiteVariance P f)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ H : ℝ, ∃ N : ℕ, 0 < N ∧ ∀ w : ℕ, N ≤ w →
      ε + 1 / Real.sqrt w ≤ scoreCDFLeft (iidDist P w) (fun z => ∑ j, f (z j))
        (finiteMean P f * w + Real.sqrt (finiteVariance P f) *
          gaussQinv (1 - ε) * Real.sqrt w + H) := by
  obtain ⟨C, hC, hBE⟩ := hBE
  let q := gaussQinv (1 - ε)
  let σ := Real.sqrt (finiteVariance P f)
  let g (y : Y) := f y - finiteMean P f
  let ρ := finiteMean P (fun y => |g y|^3)
  let T := C * ρ / σ^3
  let p := gaussianPdf1D 1 (|q| + 1)
  let A := (T + 1) / p
  have hp : 0 < p := gaussianPdf1D_pos (by norm_num) _
  have hσ : 0 < σ := Real.sqrt_pos.mpr hV
  have hρ : 0 ≤ ρ := Finset.sum_nonneg fun y _ =>
    mul_nonneg (P.nonneg y) (pow_nonneg (abs_nonneg _) _)
  have hT : 0 ≤ T := by unfold T; positivity
  have hA : 0 < A := by unfold A; positivity
  have hq : stdNormalCDF q = ε := by
    have h := gaussQinv_cdf (α := 1 - ε) (by linarith) (by linarith)
    simpa [q] using h
  have hg : finiteMean P g = 0 := by
    simp only [g, finiteMean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      P.sum_one, one_mul, sub_self]
  obtain ⟨N, hN⟩ := exists_nat_gt (A^2)
  have hN' : 0 < N := Nat.cast_pos.mp ((sq_nonneg _).trans_lt hN)
  refine ⟨σ * A, N, hN', ?_⟩
  intro w hw
  let r := Real.sqrt w
  have hw' := hN'.trans_le hw
  have hr : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw')
  have har : A ≤ r := (Real.le_sqrt hA.le (Nat.cast_nonneg _)).mpr
    (hN.le.trans (Nat.cast_le.mpr hw))
  have hi : A / r ≤ 1 := (div_le_one hr).mpr har
  have hgauss : T / r + 1 / r ≤ stdNormalCDF (q + A / r) - ε := by
    have inc := (normalCDF_increment_bounds (a := q) (b := q + A/r) (K := |q| + 1)
      (by linarith [div_pos hA hr]) (by linarith [neg_abs_le q])
      (by linarith [le_abs_self q, hi])).1
    rw [add_sub_cancel_left] at inc
    change p * (A / r) ≤ stdNormalCDF (q + A/r) - stdNormalCDF q at inc
    rw [hq] at inc
    refine le_trans (b := p * (A / r)) ?_ inc
    unfold A
    exact le_of_eq (by field_simp)
  have hv : 0 < finiteMean P (fun y => (g y)^2) := hV
  have he := (abs_le.mp (hBE P g hg w hw' hv (q + A/r))).1
  change -(C * ((w : ℝ) * ρ) / Real.sqrt ((w : ℝ) * finiteVariance P f)^3) ≤
    scoreCDFLeft (iidDist P w) (fun z => (∑ j, g (z j)) /
      Real.sqrt ((w : ℝ) * finiteVariance P f)) (q + A/r) - stdNormalCDF (q + A/r) at he
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at he
  have heq : C * ((w : ℝ) * ρ) / (r * σ)^3 = T / r := by
    have hrsq : r^2 = w := Real.sq_sqrt (Nat.cast_nonneg _)
    unfold T
    rw [← hrsq]
    field_simp
  have hc : scoreCDFLeft (iidDist P w) (fun z => (∑ j, g (z j)) / (r * σ)) (q + A/r) =
      scoreCDFLeft (iidDist P w) (fun z => ∑ j, f (z j))
        (finiteMean P f * w + σ * q * r + σ * A) := by
    apply Finset.sum_congr rfl
    intro z _
    have hs : ∑ j, g (z j) = (∑ j, f (z j)) - w * finiteMean P f := by
      simp [g, Finset.sum_sub_distrib, nsmul_eq_mul]
    have ht : (q + A/r) * (r * σ) = σ * q * r + σ * A := by field_simp
    simp only [div_lt_iff₀ (mul_pos hr hσ), hs, ht, sub_lt_iff_lt_add,
      show σ * q * r + σ * A + w * finiteMean P f =
        finiteMean P f * w + σ * q * r + σ * A by ring]
  rw [heq, hc] at he
  change ε + 1 / r ≤ scoreCDFLeft (iidDist P w) (fun z => ∑ j, f (z j))
    (finiteMean P f * w + σ * q * r + σ * A)
  linarith only [he, hgauss]

private theorem cell_from_score (B : DMC Bool Y)
    (hB : ∀ y, 0 < B.trans false y) {n M : ℕ}
    (a : Fin n → Bool) (dec : (Fin n → Y) → Fin M) (m : Fin M)
    {ε γ δ : ℝ} (herr : (∑ y, if dec y ≠ m then (B.power n).trans a y else 0) ≤ ε)
    (hγ : ε + δ ≤ scoreCDFLeft (iidDist (dmcRow B true) (binaryWeight a))
      (fun z => ∑ j, activeScore B (z j)) γ) :
    δ * Real.exp (-γ) ≤ nullCell B dec m := by
  let F (z : Fin (binaryWeight a) → Y) : ℝ :=
    if (∑ j, activeScore B (z j)) < γ then 1 else 0
  refine cell_by_truncation B a dec m herr
    (fun y => (B.power n).trans a y * F (activeOutputs a y)) ?_ ?_ ?_
  · rw [active_projection]
    simpa only [F, mul_ite, mul_one, mul_zero, scoreCDFLeft] using hγ
  · intro y
    unfold F
    split <;> simp [(B.power n).nonneg]
  · intro y
    unfold F
    split
    · rename_i ht
      rw [mul_one]
      exact (block_dominated B hB (activeScore B) (fun _ _ => le_rfl) a y).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.le) ((B.power n).nonneg _ _))
    · rw [mul_zero]
      exact mul_nonneg (Real.exp_nonneg _) ((B.power n).nonneg _ _)

/-- Lemma 2(1), conditional only on the finite i.i.d. Berry–Esseen theorem
(Petrov, Chapter V, Theorem 3). The bound holds on all of x ≥ 1. -/
theorem weightShortfall (hBE : PetrovBerryEsseenFiniteIID.{u})
    (B : DMC Bool Y) (hB : ∀ y, 0 < B.trans false y)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : WeightShortfallConverse B ε := by
  rcases (finiteVariance_nonneg (dmcRow B true) (activeScore B)).eq_or_lt with hV | hV
  · exact weightShortfall_zeroVariance B hB hD hε₁ hV.symm
  obtain ⟨H, N, hN, hs⟩ := eventual_score_surplus hBE _ _ hV hε₀ hε₁
  have hlarge : ∀ w ≥ N, CellEstimate B ε (Real.exp (-H)) w := by
    intro w hw n M a dec m ha herr
    subst w
    have hw' : (0 : ℝ) < binaryWeight a := Nat.cast_pos.mpr (hN.trans_le hw)
    have ht := hs (binaryWeight a) hw
    rw [score_mean] at ht
    refine le_trans (le_of_eq ?_) (cell_from_score B hB a dec m herr ht)
    unfold binaryRate binaryVariance
    have hlog : 1 / Real.sqrt (binaryWeight a) = Real.exp (-(Real.log (binaryWeight a) / 2)) := by
      rw [← Real.log_sqrt hw'.le, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr hw'), one_div]
    rw [ite_eq_left hV, ← Real.exp_add, hlog, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨c, hc, hcell⟩ := positive_cells_of_eventual B hB hε₁ (Real.exp_pos _) hlarge
  exact shortfall_of_cells B hc hD hcell

end

run_cmd do
  for result in #[``weightShortfall_zeroVariance, ``weightShortfall] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

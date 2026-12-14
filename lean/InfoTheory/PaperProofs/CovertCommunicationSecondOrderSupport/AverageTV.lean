import InfoTheory.Bridge.ChannelAchievability
import InfoTheory.Bridge.WiretapCoding

/-! Positive linear rates under the average-error total-variation criterion. -/

open scoped BigOperators
open Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- The induced warden law of a keyless code with a uniform message. -/
noncomputable def keylessWardenLaw (W : DMC Bool Z) {n m : ℕ}
    (enc : Fin m → Fin n → Bool) (z : Fin n → Z) : ℝ :=
  (∑ i, (W.power n).trans (enc i) z) / m

/-- The warden law when every transmitted symbol is innocent. -/
def innocentWardenLaw (W : DMC Bool Z) (n : ℕ) (z : Fin n → Z) : ℝ :=
  (W.power n).trans (fun _ => false) z

/-- Total variation of two real mass functions on the finite output alphabet. -/
noncomputable def finiteTV {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : ℝ :=
  (∑ z, |P z - Q z|) / 2

private theorem keylessWardenLaw_nonneg (W : DMC Bool Z) {n m : ℕ}
    (enc : Fin m → Fin n → Bool) (z : Fin n → Z) : 0 ≤ keylessWardenLaw W enc z :=
  div_nonneg (Finset.sum_nonneg fun i _ => (W.power n).nonneg (enc i) z) (by positivity)

private theorem keylessWardenLaw_sum (W : DMC Bool Z) {n m : ℕ} (hm : 0 < m)
    (enc : Fin m → Fin n → Bool) : ∑ z, keylessWardenLaw W enc z = 1 := by
  unfold keylessWardenLaw
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [(W.power n).sum_one, (Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne']

private theorem finiteTV_le_one {Ω : Type*} [Fintype Ω] {P Q : Ω → ℝ}
    (hP : ∀ z, 0 ≤ P z) (hQ : ∀ z, 0 ≤ Q z) (hP₁ : ∑ z, P z = 1) (hQ₁ : ∑ z, Q z = 1) :
    finiteTV P Q ≤ 1 := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ ≤ ∑ z, (P z + Q z) :=
      Finset.sum_le_sum fun z _ => by simpa [abs_of_nonneg (hP z), abs_of_nonneg (hQ z)] using
        (abs_sub_le (P z) 0 (Q z))
    _ = 1 * 2 := by rw [Finset.sum_add_distrib, hP₁, hQ₁]; norm_num

/-- Appending dummy messages encoded by the all-innocent word. -/
def padInnocent {n m : ℕ} (p : ℕ) (enc : Fin m → Fin n → Bool) :
    Fin (m + p) → Fin n → Bool :=
  Fin.addCases enc (fun _ _ => false)

private theorem pad_support [DecidableEq Y] (B : DMC Bool Y) {n m : ℕ}
    (hm : 0 < m) (p : ℕ) (enc : Fin m → Fin n → Bool) (dec : (Fin n → Y) → Fin m) :
    dmcAvgError B n (m+p) (padInnocent p enc) (fun y => Fin.castAdd p (dec y)) =
      ((m : ℝ)/(m+p : ℕ)) * dmcAvgError B n m enc dec + (p : ℝ)/(m+p : ℕ) := by
  have hmn : m + p ≠ 0 := by omega
  have hr : (0 : ℝ) < (m+p : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hmn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold dmcAvgError
  rw [ite_eq_right hmn, ite_eq_right hm.ne', Fin.sum_univ_add]
  have hd (y : Fin n → Y) (j : Fin p) :
      Fin.castAdd p (dec y) ≠ Fin.natAdd m j := by
    intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
    omega
  simp only [padInnocent, Fin.addCases_left, Fin.addCases_right, Fin.castAdd_inj, hd, ne_eq,
    not_false_eq_true, ite_true]
  simp_rw [(B.power n).sum_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hm'.ne', hr.ne']

private theorem pad_tv (W : DMC Bool Z) {n m : ℕ} (hm : 0 < m)
    (p : ℕ) (enc : Fin m → Fin n → Bool) :
    finiteTV (keylessWardenLaw W (padInnocent p enc)) (innocentWardenLaw W n) ≤
      (m : ℝ)/(m+p : ℕ) := by
  let fraction : ℝ := (m : ℝ)/(m+p : ℕ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn : (0 : ℝ) < (m+p : ℕ) := by
    exact_mod_cast (show 0 < m+p by omega)
  have hfraction : 0 ≤ fraction := div_nonneg hm'.le hmn.le
  have he (z : Fin n → Z) :
      keylessWardenLaw W (padInnocent p enc) z - innocentWardenLaw W n z =
        fraction * (keylessWardenLaw W enc z - innocentWardenLaw W n z) := by
    unfold keylessWardenLaw innocentWardenLaw fraction
    rw [Fin.sum_univ_add]
    simp [padInnocent]
    field_simp [hm'.ne', hmn.ne']
    <;> ring
  have hh : finiteTV (keylessWardenLaw W enc) (innocentWardenLaw W n) ≤ 1 :=
    finiteTV_le_one (keylessWardenLaw_nonneg W enc)
    ((W.power n).nonneg (fun _ => false)) (keylessWardenLaw_sum W hm enc)
      ((W.power n).sum_one (fun _ => false))
  have hx : finiteTV (keylessWardenLaw W (padInnocent p enc)) (innocentWardenLaw W n) =
      fraction * finiteTV (keylessWardenLaw W enc) (innocentWardenLaw W n) := by
    unfold finiteTV
    simp_rw [he, abs_mul, abs_of_nonneg hfraction, ← Finset.mul_sum]
    ring
  rw [hx]
  change _ ≤ fraction
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hfraction

private theorem uniform_mutualInfo_pos (B : DMC Bool Y)
    (hB : ∃ y, B.trans true y ≠ B.trans false y) :
    0 < B.mutualInfo ProbDist.uniform := by
  let J := B.joint ProbDist.uniform
  apply lt_of_le_of_ne (mutualInfo_nonneg J)
  intro hf
  have h := (mutualInfo_eq_zero_iff_indep J).mp hf.symm
  obtain ⟨y, hy⟩ := hB
  have hx (b : Bool) : B.trans b y = J.snd.pmf y := by
    have he := congrArg (fun p : ProbDist (Bool × Y) => p.pmf (b,y)) h
    have hj (a : Bool) : J.fst.pmf a = (ProbDist.uniform : ProbDist Bool).pmf a := by
      change (∑ z, ProbDist.uniform.pmf a * B.trans a z) = _
      rw [← Finset.mul_sum, B.sum_one, mul_one]
    change ProbDist.uniform.pmf b * B.trans b y = J.fst.pmf b * J.snd.pmf y at he
    rw [hj] at he
    have hp : (ProbDist.uniform : ProbDist Bool).pmf b ≠ 0 := by norm_num [ProbDist.uniform]
    exact mul_left_cancel₀ hp he
  exact hy ((hx true).trans (hx false).symm)

private theorem rounded_message_growth {r : ℝ} (hr : 0 < r) (A : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N,
      let m := max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * r)⌋₊
      A ≤ (m : ℝ) ∧ (Real.log 2 * r / 2) * n ≤ Real.log m := by
  let c := Real.log 2 * r
  have hc : 0 < c := mul_pos (Real.log_pos (by norm_num)) hr
  have hlim : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * c)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 hlim) (max (A+1) 4))
  refine ⟨N, fun n hn => ?_⟩
  let x := Real.exp ((n : ℝ) * c)
  let m := max 1 ⌊x⌋₊
  have he : (2 : ℝ) ^ ((n : ℝ) * r) = x := by rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; dsimp [x, c]; ring
  rw [he]
  have hA : A+1 ≤ x := (le_max_left _ _).trans (hN n hn)
  have h4 : 4 ≤ x := (le_max_right _ _).trans (hN n hn)
  have hfloor : x < (m : ℝ) + 1 := (Nat.lt_floor_add_one x).trans_le (by
    have hh : (⌊x⌋₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 ⌊x⌋₊
    linarith)
  change A ≤ (m : ℝ) ∧ (c/2) * n ≤ Real.log m
  refine ⟨by linarith, ?_⟩
  have hx : 0 < x := Real.exp_pos _
  have hxm : x/2 ≤ (m : ℝ) := by linarith
  have hlog := Real.log_le_log (half_pos hx) hxm
  rw [Real.log_div hx.ne' (by norm_num)] at hlog
  rw [show Real.log x = (n : ℝ) * c from Real.log_exp _] at hlog
  have h4log := Real.log_le_log (by norm_num) h4
  rw [show Real.log x = (n : ℝ) * c from Real.log_exp _,
    show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h4log
  linarith

/-- The average-error TV conclusion of the main average-error theorem. A
positive rate in nats is achieved with no shared key, by innocent padding. -/
theorem averageErrorTV_linearRate_of_distinct_rows [DecidableEq Y]
    (B : DMC Bool Y) (W : DMC Bool Z)
    (hB : ∃ y, B.trans true y ≠ B.trans false y)
    {ε δ : ℝ} (_hε₀ : 0 < ε) (hε₁ : ε < 1) (hδ : 1 - ε < δ) (hδ₁ : δ < 1) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∃ (m : ℕ) (enc : Fin m → Fin n → Bool) (dec : (Fin n → Y) → Fin m),
        0 < m ∧ dmcAvgError B n m enc dec ≤ ε ∧
          finiteTV (keylessWardenLaw W enc) (innocentWardenLaw W n) ≤ δ ∧
            c * n ≤ Real.log m := by
  let μ := (1 - ε + δ) / 2
  have hμl : 1-ε < μ := by unfold μ; linarith
  have hμδ : μ < δ := by unfold μ; linarith
  have hμ₀ : 0 < μ := by linarith
  have hμ₁ : μ < 1 := hμδ.trans hδ₁
  let ε' := (μ - (1-ε))/μ
  have hε'₀ : 0 < ε' := div_pos (sub_pos.mpr hμl) hμ₀
  have hε'₁ : ε' < 1 := (div_lt_one hμ₀).2 (by linarith)
  have hε'μ : μ * ε' = μ - (1-ε) := by
    dsimp [ε']
    field_simp [hμ₀.ne']
  let r := B.mutualInfo ProbDist.uniform / 2
  have hI := uniform_mutualInfo_pos B hB
  have hr : 0 < r := half_pos hI
  have hrI : r < B.mutualInfo ProbDist.uniform := by dsimp [r]; linarith
  obtain ⟨N₁, code⟩ := dmc_achievable_lt_mutualInfo B ProbDist.uniform hr.le hrI hε'₀
  obtain ⟨N₂, growth⟩ := rounded_message_growth hr (μ / (δ-μ))
  refine ⟨Real.log 2 * r / 2, by positivity, max N₁ N₂, fun n hn => ?_⟩
  let m := max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * r)⌋₊
  obtain ⟨enc, dec, hcode⟩ := code n ((le_max_left _ _).trans hn)
  obtain ⟨hmA, hrate⟩ := growth n ((le_max_right _ _).trans hn)
  change μ / (δ-μ) ≤ (m : ℝ) at hmA
  change dmcAvgError B n m enc dec ≤ ε' at hcode
  change (Real.log 2 * r / 2) * n ≤ Real.log m at hrate
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  let a := (1-μ)/μ
  have ha : 0 ≤ a := div_nonneg (by linarith) hμ₀.le
  let p := ⌊(m : ℝ) * a⌋₊
  have hp : (p : ℝ) ≤ m * a := Nat.floor_le (mul_nonneg (by positivity) ha)
  have hp' : (m : ℝ) * a < p + 1 := Nat.lt_floor_add_one _
  let fraction : ℝ := (m : ℝ)/(m+p : ℕ)
  have hmp : (0 : ℝ) < (m+p : ℕ) := by exact_mod_cast (show 0 < m+p by omega)
  have hla : 0 ≤ fraction := div_nonneg (by positivity) hmp.le
  have harg : μ * a = 1-μ := by dsimp [a]; field_simp [hμ₀.ne']
  have hμp : μ * p ≤ (m : ℝ) * (1-μ) := by
    calc
      _ ≤ μ * ((m : ℝ)*a) := mul_le_mul_of_nonneg_left hp hμ₀.le
      _ = _ := by rw [mul_left_comm, harg]
  have hμp' : (m : ℝ) * (1-μ) < μ * (p+1) := by
    calc
      _ = μ * ((m : ℝ)*a) := by rw [mul_left_comm, harg]
      _ < _ := mul_lt_mul_of_pos_left hp' hμ₀
  have hfractionl : μ ≤ fraction := (le_div_iff₀ hmp).2 (by push_cast; linarith)
  have hfractionu : fraction ≤ δ := (div_le_iff₀ hmp).2 (by
    push_cast
    have hh := (div_le_iff₀ (sub_pos.mpr hμδ)).mp hmA
    have hh' := mul_nonneg (sub_nonneg.mpr hμδ.le) (Nat.cast_nonneg p)
    linarith only [hμp', hh, hh'])
  refine ⟨m+p, padInnocent p enc, fun y => Fin.castAdd p (dec y), by omega, ?_,
    (pad_tv W hm p enc).trans hfractionu, hrate.trans ?_⟩
  · rw [pad_support B hm]
    have hpad : (p : ℝ)/(m+p : ℕ) = 1 - fraction := by
      dsimp [fraction]
      field_simp [hmp.ne']; push_cast; ring
    rw [hpad]
    have hscaled := mul_le_mul_of_nonneg_left hcode hla
    have hsuccess := mul_le_mul_of_nonneg_right hfractionl (sub_nonneg.mpr hε'₁.le)
    linarith only [hscaled, hsuccess, hε'μ]
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast Nat.le_add_right m p)


/-- When the two Bob rows coincide, the probability of a correct decision under a
uniform message is precisely the inverse message count for every decoder. -/
theorem avgError_of_equal_rows [DecidableEq Y] (B : DMC Bool Y)
    (hB : ∀ y, B.trans true y = B.trans false y) {n m : ℕ} (hm : 0 < m)
    (enc : Fin m → Fin n → Bool) (dec : (Fin n → Y) → Fin m) :
    dmcAvgError B n m enc dec = 1 - 1/(m : ℝ) := by
  let q (y : Fin n → Y) := (B.power n).trans (fun _ => false) y
  have he (i : Fin m) (y : Fin n → Y) : (B.power n).trans (enc i) y = q y := by
    change (∏ j, B.trans (enc i j) (y j)) = ∏ j, B.trans false (y j)
    apply Finset.prod_congr rfl
    intro j _
    cases enc i j <;> simp [hB]
  unfold dmcAvgError
  rw [ite_eq_right hm.ne', Finset.sum_comm]
  simp_rw [he]
  have hs (y : Fin n → Y) :
      (∑ i : Fin m, if dec y ≠ i then q y else 0) = ((m : ℝ)-1) * q y := by
    have h (i : Fin m) : (if dec y ≠ i then q y else 0) =
        q y - (if i = dec y then q y else 0) := by
      by_cases hi : i = dec y <;> simp [hi, Ne.symm]
    simp_rw [h, Finset.sum_sub_distrib]
    simp [nsmul_eq_mul]
    ring
  simp_rw [hs, ← Finset.mul_sum]
  rw [show (∑ y, q y) = 1 from (B.power n).sum_one _]
  field_simp [(Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne']

/-- This bound also holds after averaging over an arbitrary finite shared key. -/
theorem message_bound_of_equal_rows [DecidableEq Y] (B : DMC Bool Y)
    (hB : ∀ y, B.trans true y = B.trans false y) {n m K : ℕ} (hm : 0 < m) (hK : 0 < K)
    (enc : Fin K → Fin m → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin m)
    {ε : ℝ} (hε : ε < 1)
    (herror : (∑ k, dmcAvgError B n m (enc k) (dec k)) / K ≤ ε) :
    (m : ℝ) ≤ (1-ε)⁻¹ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  simp_rw [avgError_of_equal_rows B hB hm] at herror
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at herror
  rw [mul_comm, mul_div_cancel_right₀ _ hK'.ne'] at herror
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr hε)).2
  have hp : 1 - ε ≤ 1/(m : ℝ) := by linarith
  have hh := (le_div_iff₀ hm').mp hp
  simpa only [mul_comm] using hh


/-- The finite warden law when both key and message are uniform. -/
noncomputable def keyedWardenLaw (W : DMC Bool Z) {n m K : ℕ}
    (enc : Fin K → Fin m → Fin n → Bool) (z : Fin n → Z) : ℝ :=
  (∑ k, keylessWardenLaw W (enc k) z) / K

/-- The manuscript's feasible message counts with arbitrary shared key and an
average-error constraint, parameterized by the warden covertness constraint. -/
def averageCovertSizes [DecidableEq Y] (B : DMC Bool Y) (W : DMC Bool Z) (n : ℕ)
    (ε : ℝ) (Cover : ((Fin n → Z) → ℝ) → Prop) : Set ℝ :=
  {r | ∃ (m K : ℕ) (enc : Fin K → Fin m → Fin n → Bool)
      (dec : Fin K → (Fin n → Y) → Fin m),
    0 < m ∧ 0 < K ∧ r = (m : ℝ) ∧
      ((∑ k, dmcAvgError B n m (enc k) (dec k)) / K ≤ ε) ∧
      Cover (keyedWardenLaw W enc)}


/-- The supremum definition of the maximal message count under average error. -/
noncomputable def averageCovertMax [DecidableEq Y] (B : DMC Bool Y) (W : DMC Bool Z) (n : ℕ)
    (ε : ℝ) (Cover : ((Fin n → Z) → ℝ) → Prop) : ℝ :=
  sSup (averageCovertSizes B W n ε Cover)

private theorem dmcAvgError_card_bound [DecidableEq Y] (B : DMC Bool Y) {n m : ℕ} (hm : 0 < m)
    (enc : Fin m → Fin n → Bool) (dec : (Fin n → Y) → Fin m) :
    1 - (Fintype.card (Fin n → Y) : ℝ)/(m : ℝ) ≤ dmcAvgError B n m enc dec := by
  let P (i : Fin m) (y : Fin n → Y) := (B.power n).trans (enc i) y
  have he (i : Fin m) (y : Fin n → Y) : (if dec y ≠ i then P i y else 0) =
      P i y - (if i = dec y then P i y else 0) := by
    by_cases h : i = dec y <;> simp [h, Ne.symm]
  have hs : (∑ i : Fin m, ∑ y, if i = dec y then P i y else 0) = ∑ y, P (dec y) y := by
    rw [Finset.sum_comm]
    simp
  have hb : (∑ y, P (dec y) y) ≤ (Fintype.card (Fin n → Y) : ℝ) := by
    have hpoint (y : Fin n → Y) : P (dec y) y ≤ 1 := by
      rw [← (B.power n).sum_one (enc (dec y))]
      exact Finset.single_le_sum (fun a _ => (B.power n).nonneg (enc (dec y)) a) (Finset.mem_univ y)
    simpa using Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset (Fin n → Y))) => hpoint y)
  have hn : (∑ i : Fin m, ∑ y, P i y) = (m : ℝ) := by
    simp [P, (B.power n).sum_one]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold dmcAvgError
  rw [ite_eq_right hm.ne']
  change _ ≤ (1 / (m : ℝ)) * ∑ i, ∑ y, if dec y ≠ i then P i y else 0
  simp_rw [he, Finset.sum_sub_distrib]
  rw [hn, hs]
  calc
    _ = (1 / (m : ℝ)) * ((m : ℝ) - Fintype.card (Fin n → Y)) := by field_simp [hm'.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) (by positivity)

theorem averageCovertSizes_bddAbove [DecidableEq Y]
    (B : DMC Bool Y) (W : DMC Bool Z) (n : ℕ) {ε : ℝ} (hε : ε < 1)
    (Cover : ((Fin n → Z) → ℝ) → Prop) : BddAbove (averageCovertSizes B W n ε Cover) := by
  refine ⟨(Fintype.card (Fin n → Y) : ℝ)/(1-ε), ?_⟩
  rintro _ ⟨m, K, enc, dec, hm, hK, rfl, herr, _⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hs : (K : ℝ) * (1 - (Fintype.card (Fin n → Y) : ℝ)/m) ≤
      ∑ k, dmcAvgError B n m (enc k) (dec k) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin K))) =>
        dmcAvgError_card_bound B hm (enc k) (dec k))
  have he := hs.trans ((div_le_iff₀ hK').mp herr)
  have hdiv : 1 - (Fintype.card (Fin n → Y) : ℝ)/m ≤ ε :=
    (mul_le_mul_iff_of_pos_left hK').mp (by rwa [mul_comm (K : ℝ) ε])
  have hh : 1-ε ≤ (Fintype.card (Fin n → Y) : ℝ)/m := by linarith
  exact (le_div_iff₀ (sub_pos.mpr hε)).mpr
    (by simpa [mul_comm] using (le_div_iff₀ hm').mp hh)

/-- The positive rate conclusion for the maximal message count under average
error and total variation. The witness uses a single key value. -/
theorem averageErrorTV_max_linearRate_of_distinct_rows [DecidableEq Y]
    (B : DMC Bool Y) (W : DMC Bool Z)
    (hB : ∃ y, B.trans true y ≠ B.trans false y)
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hδ : 1 - ε < δ) (hδ₁ : δ < 1) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N,
      c * n ≤ Real.log (averageCovertMax B W n ε
        (fun Q => finiteTV Q (innocentWardenLaw W n) ≤ δ)) := by
  obtain ⟨c, hc, N, hN⟩ := averageErrorTV_linearRate_of_distinct_rows B W hB hε₀ hε₁ hδ hδ₁
  refine ⟨c, hc, N, fun n hn => ?_⟩
  obtain ⟨m, enc, dec, hm, herr, htv, hrate⟩ := hN n hn
  have hmem : (m : ℝ) ∈ averageCovertSizes B W n ε
      (fun Q => finiteTV Q (innocentWardenLaw W n) ≤ δ) := by
    refine ⟨m, 1, fun _ => enc, fun _ => dec, hm, one_pos, rfl, ?_, ?_⟩
    · simpa using herr
    · change finiteTV (keyedWardenLaw W (fun _ : Fin 1 => enc)) _ ≤ δ
      have he : keyedWardenLaw W (fun _ : Fin 1 => enc) = keylessWardenLaw W enc := by
        funext z
        simp [keyedWardenLaw, Fin.sum_univ_one]
      rwa [he]
  exact hrate.trans (Real.log_le_log (by exact_mod_cast hm)
    (le_csSup (averageCovertSizes_bddAbove B W n hε₁ _) hmem))

/-- The optimal message count for an uninformative Bob channel under any
covertness criterion, including the manuscript's KL criterion. -/
theorem averageCovertMax_of_equal_rows [DecidableEq Y] (B : DMC Bool Y) (W : DMC Bool Z)
    (hB : ∀ y, B.trans true y = B.trans false y)
    (n : ℕ) {ε : ℝ} (hε : ε < 1) (Cover : ((Fin n → Z) → ℝ) → Prop) :
    averageCovertMax B W n ε Cover ≤ (1-ε)⁻¹ := by
  unfold averageCovertMax
  by_cases hs : (averageCovertSizes B W n ε Cover).Nonempty
  · apply csSup_le hs
    rintro _ ⟨m, K, enc, dec, hm, hK, rfl, herr, _⟩
    exact message_bound_of_equal_rows B hB hm hK enc dec hε herr
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]
    positivity

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

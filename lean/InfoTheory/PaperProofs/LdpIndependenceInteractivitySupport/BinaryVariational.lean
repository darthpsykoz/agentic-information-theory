import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.BinaryTable

/-! Exact binary variational curve and the symmetry class of its optimizer. -/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open Set Real

private noncomputable def upperTV (δ : ℝ) : ℝ := 2 * sqrt (1 / 4 + δ) - 1

/-- The covariance of the optimal symmetric alternative in Theorem 3. -/
noncomputable def optimalCovariance (α : ℝ) : ℝ := α / 2 + α ^ 2 / 4

private theorem sq_sqrt_sub {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) :
    2 * sqrt (s ^ 2 + δ) - 2 * s = 2 * δ / (sqrt (s ^ 2 + δ) + s) := by
  have ht : 0 < s ^ 2 + δ := add_pos_of_nonneg_of_pos (sq_nonneg _) hδ
  have hsq := sq_sqrt ht.le
  have hpos := add_pos_of_pos_of_nonneg (sqrt_pos.mpr ht) hs
  apply (eq_div_iff hpos.ne').mpr
  nlinarith only [hsq]

private theorem distance_entries (p q δ x y : ℝ) :
    let c := p * q + δ
    productDistance p q δ x y =
      (|c - x * y| + |p - c - x * (1 - y)| + |q - c - (1 - x) * y| +
        |1 - p - q + c - (1 - x) * (1 - y)|) / 2 := by
  dsimp only
  simp only [productDistance, Fintype.sum_prod_type, Fintype.sum_bool, table, Bool.false_eq_true,
    ↓reduceIte, add_zero, sub_zero]
  rw [show p * (1 - q) - δ = p - (p * q + δ) by ring,
    show (1 - p) * q - δ = q - (p * q + δ) by ring,
    show (1 - p) * (1 - q) + δ = 1 - p - q + (p * q + δ) by ring]
  ring

private theorem canonical_bound {p q δ α : ℝ} (hv : Valid p q δ)
    (hs : Separated p q δ α) (hδ : 0 < δ) (hpq : q ≤ p) (hsum : 1 ≤ p + q) :
    α ≤ upperTV δ ∧ (α = upperTV δ → p = 1 / 2 ∧ q = 1 / 2) := by
  let c := p * q + δ
  let t := sqrt c
  have hc : 0 < c := add_pos_of_nonneg_of_pos (mul_nonneg hv.1.1 hv.2.1.1) hδ
  have hcp : c ≤ p := by
    have h := hv.2.2 (true, false)
    simp [table] at h
    dsimp [c]
    nlinarith only [h]
  have ht : t ^ 2 = c := sq_sqrt hc.le
  have htpos : 0 < t := sqrt_pos.mpr hc
  have ht1 : t ≤ 1 := (sqrt_le_iff).2 ⟨by norm_num, by linarith [hcp, hv.1.2]⟩
  have hp0 : 0 < p := hc.trans_le hcp
  have hpHalf : 1 / 2 ≤ p := by linarith
  by_cases hpt : p ≤ t
  · have hqt := hpq.trans hpt
    have hd := hs t ⟨htpos.le, ht1⟩ t ⟨htpos.le, ht1⟩
    have htt : c - t * t = 0 := by nlinarith only [ht]
    have htf : p - c - t * (1 - t) ≤ 0 := by nlinarith only [hpt, ht]
    have hft : q - c - (1 - t) * t ≤ 0 := by nlinarith only [hqt, ht]
    have hff : 0 ≤ 1 - p - q + c - (1 - t) * (1 - t) := by nlinarith only [hpt, hqt, ht]
    have hdist : productDistance p q δ t t = 2 * t - (p + q) := by
      rw [distance_entries]
      change (|c - t * t| + |p - c - t * (1 - t)| + |q - c - (1 - t) * t| +
        |1 - p - q + c - (1 - t) * (1 - t)|) / 2 = _
      rw [htt, abs_zero, abs_of_nonpos htf, abs_of_nonpos hft, abs_of_nonneg hff]
      nlinarith only [ht]
    rw [hdist] at hd
    let s := (p + q) / 2
    have hs0 : 1 / 2 ≤ s := by dsimp [s]; linarith
    have hprod : p * q ≤ s ^ 2 := by dsimp [s]; nlinarith [sq_nonneg (p - q)]
    have htLe : t ≤ sqrt (s ^ 2 + δ) := sqrt_le_sqrt (add_le_add_left hprod δ)
    have hd0 : 0 < sqrt (1 / 4 + δ) + 1 / 2 := by positivity
    have hd1 : 0 < sqrt (s ^ 2 + δ) + s := by
      have : 0 ≤ sqrt (s ^ 2 + δ) := sqrt_nonneg _
      linarith
    have hslt : sqrt (1 / 4 + δ) ≤ sqrt (s ^ 2 + δ) := by
      apply sqrt_le_sqrt
      have hp := mul_nonneg (show 0 ≤ s - 1 / 2 by linarith) (show 0 ≤ s + 1 / 2 by linarith)
      nlinarith only [hp]
    have hden : sqrt (1 / 4 + δ) + 1 / 2 ≤ sqrt (s ^ 2 + δ) + s := by linarith
    have hfrac : 2 * δ / (sqrt (s ^ 2 + δ) + s) ≤
        2 * δ / (sqrt (1 / 4 + δ) + 1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) hd0 hden
    have hI : upperTV δ = 2 * δ / (sqrt (1 / 4 + δ) + 1 / 2) := by
      have he : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
      rw [upperTV, ← he]
      convert sq_sqrt_sub (s := 1 / 2) (by norm_num) hδ using 1
      ring
    have hleft : α ≤ 2 * sqrt (s ^ 2 + δ) - 2 * s := by dsimp [s]; linarith only [hd, htLe]
    have hright : 2 * sqrt (s ^ 2 + δ) - 2 * s ≤ upperTV δ := by
      rw [sq_sqrt_sub (show 0 ≤ s by linarith) hδ, hI]
      exact hfrac
    refine ⟨hleft.trans hright, fun he => ?_⟩
    have hsEq : s = 1 / 2 := by
      by_contra hn
      have hsLt := lt_of_le_of_ne hs0 (Ne.symm hn)
      have hdLt : sqrt (1 / 4 + δ) + 1 / 2 < sqrt (s ^ 2 + δ) + s := by linarith
      have hf := div_lt_div_of_pos_left (show 0 < 2 * δ by positivity) hd0 hdLt
      rw [← hI, ← sq_sqrt_sub (show 0 ≤ s by linarith) hδ] at hf
      linarith only [he, hleft, hf]
    have hsumEq : p + q = 1 := by dsimp [s] at hsEq; linarith
    have hpEq : p = q := by
      by_contra hn
      have hprod' : p * q < s ^ 2 := by
        dsimp [s]
        nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
      have ht' : t < sqrt (1 / 4 + δ) := by
        unfold t c
        apply sqrt_lt_sqrt hc.le
        have hsq : s ^ 2 = 1 / 4 := by rw [hsEq]; norm_num
        nlinarith only [hprod', hsq]
      unfold upperTV at he
      linarith only [he, hd, ht', hsumEq]
    exact ⟨by linarith, by linarith⟩
  · have htp := lt_of_not_ge hpt
    have hpSq : c < p ^ 2 := by
      nlinarith only [ht, mul_pos (sub_pos.mpr htp) (add_pos hp0 htpos)]
    have hq1 : 1 - p ≤ q := by linarith
    have hpq' := mul_le_mul_of_nonneg_left hq1 hp0.le
    have hdelta : δ < p * (2 * p - 1) := by dsimp [c] at hpSq; nlinarith only [hpSq, hpq']
    have hpHalf' : 1 / 2 < p := by
      rcases hpHalf.eq_or_lt with h | h
      · rw [← h] at hdelta
        linarith
      · exact h
    have hcross : 1 / 4 + δ < (2 * p - 1 / 2) ^ 2 := by
      nlinarith only [hdelta, mul_pos hp0 (show 0 < 2 * p - 1 by linarith)]
    have hcross' : sqrt (1 / 4 + δ) + 1 / 2 < 2 * p := by
      have h := sqrt_lt_sqrt (show 0 ≤ 1 / 4 + δ by positivity) hcross
      rw [sqrt_sq (show 0 ≤ 2 * p - 1 / 2 by linarith)] at h
      linarith
    let y := c / p
    have hy : y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hc.le hp0.le, (div_le_one hp0).2 hcp⟩
    have hpy : p * y = c := by dsimp [y]; field_simp [hp0.ne']
    have hyd : y - q = δ / p := by dsimp [y, c]; field_simp [hp0.ne']; ring
    have hzero1 : c - p * y = 0 := by linarith
    have hzero2 : p - c - p * (1 - y) = 0 := by nlinarith only [hpy]
    have hneg : q - c - (1 - p) * y = -(δ / p) := by nlinarith only [hpy, hyd]
    have hpos : 1 - p - q + c - (1 - p) * (1 - y) = δ / p := by
      nlinarith only [hpy, hyd]
    have hd := hs p hv.1 y hy
    rw [distance_entries] at hd
    change α ≤ (|c - p * y| + |p - c - p * (1 - y)| + |q - c - (1 - p) * y| +
      |1 - p - q + c - (1 - p) * (1 - y)|) / 2 at hd
    rw [hzero1, hzero2, hneg, hpos, abs_neg, abs_of_pos (div_pos hδ hp0)] at hd
    have hf : δ / p < upperTV δ := by
      have hr := div_lt_div_of_pos_left (show 0 < 2 * δ by positivity)
        (show 0 < sqrt (1 / 4 + δ) + 1 / 2 by positivity) hcross'
      have h₂ : 2 * δ / (2 * p) = δ / p := by field_simp [hp0.ne']
      rw [h₂] at hr
      have hi := sq_sqrt_sub (s := 1 / 2) (by norm_num) hδ
      norm_num at hi
      rwa [← hi] at hr
    have hlt : α < upperTV δ := by linarith only [hd, hf]
    exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩

private theorem normalized_bound {p q δ α : ℝ} (hv : Valid p q δ) (hs : Separated p q δ α)
    (hδ : 0 < δ) (hsum : 1 ≤ p + q) :
    α ≤ upperTV δ ∧ (α = upperTV δ → p = 1 / 2 ∧ q = 1 / 2) := by
  rcases le_total q p with h | h
  · exact canonical_bound hv hs hδ h hsum
  · obtain ⟨hu, he⟩ := canonical_bound (valid_transpose hv) (separated_transpose hs) hδ h
      (by linarith)
    exact ⟨hu, fun eq => (he eq).symm⟩

private theorem positive_bound {p q δ α : ℝ} (hv : Valid p q δ) (hs : Separated p q δ α)
    (hδ : 0 < δ) :
    α ≤ upperTV δ ∧ (α = upperTV δ → p = 1 / 2 ∧ q = 1 / 2) := by
  by_cases hsum : 1 ≤ p + q
  · exact normalized_bound hv hs hδ hsum
  · have hv' : Valid (1 - p) (1 - q) δ := by simpa using valid_flipRow (valid_flipCol hv)
    have hs' : Separated (1 - p) (1 - q) δ α := by
      simpa using separated_flipRow (separated_flipCol hs)
    obtain ⟨hu, he⟩ := normalized_bound hv' hs' hδ (by linarith)
    refine ⟨hu, fun eq => ?_⟩
    have he' := he eq
    exact ⟨by linarith [he'.1], by linarith [he'.2]⟩

private theorem parameter_bound {p q δ α : ℝ} (hv : Valid p q δ)
    (hs : Separated p q δ α) (hα : 0 < α) :
    α ≤ upperTV |δ| ∧ (α = upperTV |δ| → p = 1 / 2 ∧ q = 1 / 2) := by
  rcases lt_trichotomy δ 0 with h | rfl | h
  · rw [abs_of_neg h]
    obtain ⟨hu, he⟩ := positive_bound (valid_flipCol hv) (separated_flipCol hs) (neg_pos.mpr h)
    exact ⟨hu, fun eq => ⟨(he eq).1, by linarith [(he eq).2]⟩⟩
  · have hd := hs p hv.1 q hv.2.1
    simp [productDistance] at hd
    linarith
  · rw [abs_of_pos h]
    exact positive_bound hv hs h

private theorem square_cap_pair {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v ≤ 1)
    (ht : 1 / 2 ≤ t) :
    min (t ^ 2) (u ^ 2) + min (t ^ 2) (v ^ 2) ≤ t ^ 2 + (1 - t) ^ 2 := by
  let a := min t u
  let b := min t v
  have ht0 : 0 ≤ t := by linarith
  have ha : 0 ≤ a := le_min ht0 hu
  have hb : 0 ≤ b := le_min ht0 hv
  have h_at : a ≤ t := min_le_left _ _
  have h_bt : b ≤ t := min_le_left _ _
  have hsum : a + b ≤ 1 := (add_le_add (min_le_right t u) (min_le_right t v)).trans hs
  have he (z : ℝ) (hz : 0 ≤ z) : min (t ^ 2) (z ^ 2) = (min t z) ^ 2 := by
    rcases le_total t z with h | h
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ ht0 h _)]
    · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ hz h _)]
  rw [he u hu, he v hv]
  change a ^ 2 + b ^ 2 ≤ _
  by_cases hab : a + b ≤ t
  · have h := pow_le_pow_left₀ (add_nonneg ha hb) hab (2 : ℕ)
    nlinarith only [h, mul_nonneg ha hb, sq_nonneg (1 - t)]
  · have h := pow_le_pow_left₀ (show 0 ≤ a + b - t by linarith)
      (show a + b - t ≤ 1 - t by linarith) (2 : ℕ)
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr h_at) (sub_nonneg.mpr h_bt)]

private theorem sqrt_pair_le_one {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sqrt (x * y) + sqrt ((1 - x) * (1 - y)) ≤ 1 := by
  have ha := sq_sqrt hx.1
  have hb := sq_sqrt hy.1
  have hc := sq_sqrt (sub_nonneg.mpr hx.2)
  have hd := sq_sqrt (sub_nonneg.mpr hy.2)
  rw [sqrt_mul hx.1, sqrt_mul (sub_nonneg.mpr hx.2)]
  have hv := sq_nonneg (sqrt x * sqrt (1 - y) - sqrt (1 - x) * sqrt y)
  have he : (sqrt x * sqrt y + sqrt (1 - x) * sqrt (1 - y)) ^ 2 +
      (sqrt x * sqrt (1 - y) - sqrt (1 - x) * sqrt y) ^ 2 = 1 := by
    calc
      _ = ((sqrt x) ^ 2 + (sqrt (1 - x)) ^ 2) *
          ((sqrt y) ^ 2 + (sqrt (1 - y)) ^ 2) := by ring
      _ = _ := by rw [ha, hb, hc, hd]; ring
  nlinarith only [he, hv]

private theorem distance_eq_overlap (p q δ x y : ℝ) :
    productDistance p q δ x y =
      1 - ∑ i : Bool × Bool, min (table p q δ i) (table x y 0 i) := by
  have he (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  have hsum (p q δ : ℝ) : ∑ i : Bool × Bool, table p q δ i = 1 := by
    simp [Fintype.sum_prod_type, table]
    ring
  unfold productDistance
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  ring

private theorem symmetric_separated {α : ℝ} (hα : 0 < α) :
    Separated (1 / 2) (1 / 2) (optimalCovariance α) α := by
  intro x hx y hy
  let t := (1 + α) / 2
  let a := 1 / 4 + optimalCovariance α
  let b := 1 / 4 - optimalCovariance α
  have ha : a = t ^ 2 := by unfold a t optimalCovariance; ring
  have ht : 1 / 2 ≤ t := by dsimp [t]; linarith
  let u := sqrt (x * y)
  let v := sqrt ((1 - x) * (1 - y))
  have hu : u ^ 2 = x * y := sq_sqrt (mul_nonneg hx.1 hy.1)
  have hv : v ^ 2 = (1 - x) * (1 - y) :=
    sq_sqrt (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2))
  have hsum := sqrt_pair_le_one hx hy
  have hcap := square_cap_pair (sqrt_nonneg (x * y)) (sqrt_nonneg ((1 - x) * (1 - y)))
    hsum ht
  change min (t ^ 2) (u ^ 2) + min (t ^ 2) (v ^ 2) ≤ _ at hcap
  rw [hu, hv, ← ha] at hcap
  rw [distance_eq_overlap]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, table, Bool.false_eq_true, ↓reduceIte,
    add_zero, sub_zero]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hquarter : (1 : ℝ) / 2 * (1 / 2) = 1 / 4 := by norm_num
  rw [hhalf, hquarter]
  change α ≤ 1 - (min a (x * y) + min b (x * (1 - y)) +
    (min b ((1 - x) * y) + min a ((1 - x) * (1 - y))))
  have h₁ : min b ((1 - x) * y) ≤ b := min_le_left _ _
  have h₂ : min b (x * (1 - y)) ≤ b := min_le_left _ _
  have hab : a + b = 1 / 2 := by dsimp [a,b]; ring
  have ht' : 2 * t = 1 + α := by dsimp [t]; ring
  nlinarith only [h₁, h₂, hcap, hab, ha, ht']

/-- The displayed covariance lies in the interval specified by Theorem 3. -/
theorem optimalCovariance_mem {α : ℝ} (hα : 0 < α) (hαmax : α ≤ sqrt 2 - 1) :
    optimalCovariance α ∈ Ioc (0 : ℝ) (1 / 4) := by
  have hŝ := sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have h₁ : (1 + α) ^ 2 ≤ 2 := by
    have hle : 1 + α ≤ sqrt 2 := by linarith
    exact hŝ ▸ pow_le_pow_left₀ (by positivity) hle (2 : ℕ)
  have h₀ : 0 < optimalCovariance α := by unfold optimalCovariance; positivity
  have hle : optimalCovariance α ≤ 1 / 4 := by unfold optimalCovariance; nlinarith only [h₁]
  exact ⟨h₀, hle⟩

private theorem symmetric_valid {α : ℝ} (hα : 0 < α) (hαmax : α ≤ sqrt 2 - 1) :
    Valid (1 / 2) (1 / 2) (optimalCovariance α) := by
  obtain ⟨h₀, hle⟩ := optimalCovariance_mem hα hαmax
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨a,b⟩
  cases a <;> cases b <;> norm_num [table] <;> linarith only [h₀, hle]

/-- The symmetric optimal law (P_*(α)), using the paper's displayed entries. -/
noncomputable def optimalLaw (α : ℝ) (hα : 0 < α) (hαmax : α ≤ sqrt 2 - 1) : ProbDist (Bool × Bool) :=
  lawOfTable (symmetric_valid hα hαmax)

/-- The attaining law has precisely the four displayed masses of Theorem 3. -/
theorem optimalLaw_pmf {α : ℝ} (hα : 0 < α) (hαmax : α ≤ sqrt 2 - 1) (i j : Bool) :
    (optimalLaw α hα hαmax).pmf (i, j) =
      if i = j then 1 / 4 + optimalCovariance α else 1 / 4 - optimalCovariance α := by
  cases i <;> cases j <;> norm_num [optimalLaw, lawOfTable, table] <;> ring

private theorem upperTV_optimal {α : ℝ} (hα : 0 < α) :
    upperTV (optimalCovariance α) = α := by
  have he : 1 / 4 + optimalCovariance α = ((1 + α) / 2) ^ 2 := by
    unfold optimalCovariance
    ring
  rw [upperTV, he, sqrt_sq (by positivity : 0 ≤ (1 + α) / 2)]
  ring

private theorem optimal_lower {α : ℝ} (hα : 0 < α) (P : ProbDist (Bool × Bool))
    (hs : Alternative P α) :
    optimalCovariance α ≤ |binaryCovariance P| := by
  let d := |binaryCovariance P|
  have h := (parameter_bound (valid_of_law P) ((alternative_iff P α).1 hs) hα).1
  have hsq := sq_sqrt (show 0 ≤ 1 / 4 + d by positivity)
  unfold upperTV at h
  have hh : (1 + α) / 2 ≤ sqrt (1 / 4 + d) := by
    change α ≤ 2 * sqrt (1 / 4 + d) - 1 at h
    linarith
  have hmul := pow_le_pow_left₀ (show 0 ≤ (1 + α) / 2 by positivity) hh (2 : ℕ)
  unfold optimalCovariance
  change α / 2 + α ^ 2 / 4 ≤ d
  nlinarith only [hmul, hsq]

/-- Exact binary variational value, with an attaining law and uniqueness up to
a column permutation. Row permutation gives the same two representatives. -/
theorem binary_variational_curve {α : ℝ} (hα : 0 < α) (hαmax : α ≤ sqrt 2 - 1) :
    variational α = α ^ 2 * (1 + α / 2) ^ 2 ∧
      Alternative (optimalLaw α hα hαmax) α ∧
      frobeniusSq (optimalLaw α hα hαmax) = variational α ∧
      ∀ (P : ProbDist (Bool × Bool)), Alternative P α → frobeniusSq P = variational α →
        ∃ flip : Bool, ∀ i j : Bool,
          P.pmf (i,j) = (optimalLaw α hα hαmax).pmf (i, if flip then !j else j) := by
  let d := optimalCovariance α
  have hd : 0 < d := by dsimp [d, optimalCovariance]; positivity
  have ho : Alternative (optimalLaw α hα hαmax) α := by
    rw [alternative_iff]
    unfold optimalLaw
    rw [lawOfTable_fst, lawOfTable_snd, lawOfTable_covariance]
    exact symmetric_separated hα
  have hval : frobeniusSq (optimalLaw α hα hαmax) = 4 * d ^ 2 := by
    rw [frobeniusSq_eq]
    unfold optimalLaw
    rw [lawOfTable_covariance]
  have hge (P : ProbDist (Bool × Bool)) (hP : Alternative P α) : 4 * d ^ 2 ≤ frobeniusSq P := by
    rw [frobeniusSq_eq, ← sq_abs (binaryCovariance P)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd.le (optimal_lower hα P hP) _) (by norm_num)
  have hr : variational α = 4 * d ^ 2 := by
    have hmem : 4 * d ^ 2 ∈ {r | ∃ P : ProbDist (Bool × Bool), Alternative P α ∧
        r = frobeniusSq P} := ⟨optimalLaw α hα hαmax, ho, hval.symm⟩
    have hlower : ∀ r ∈ {r | ∃ P : ProbDist (Bool × Bool), Alternative P α ∧
        r = frobeniusSq P}, 4 * d ^ 2 ≤ r := by
      rintro _ ⟨P, hP, rfl⟩
      exact hge P hP
    exact le_antisymm (csInf_le ⟨_, hlower⟩ hmem) (le_csInf ⟨_, hmem⟩ hlower)
  refine ⟨?_, ho, hval.trans hr.symm, ?_⟩
  · rw [hr]
    unfold d optimalCovariance
    ring
  · intro P hP hR
    let δ := binaryCovariance P
    have hsq : |δ| ^ 2 = d ^ 2 := by
      have h := (frobeniusSq_eq P).symm.trans (hR.trans hr)
      change 4 * δ ^ 2 = 4 * d ^ 2 at h
      rw [sq_abs]
      linarith only [h]
    have hAbs : |δ| = d := (sq_eq_sq₀ (abs_nonneg _) hd.le).mp hsq
    have he : α = upperTV |δ| := by rw [hAbs]; exact (upperTV_optimal hα).symm
    have hpq := (parameter_bound (valid_of_law P) ((alternative_iff P α).1 hP) hα).2 he
    by_cases hδ : 0 ≤ δ
    · refine ⟨false, fun i j => ?_⟩
      have hCov : δ = d := (abs_of_nonneg hδ).symm.trans hAbs
      rw [pmf_eq_table, hpq.1, hpq.2]
      change table (1 / 2) (1 / 2) δ (i,j) = table (1 / 2) (1 / 2) d (i,j)
      rw [hCov]
    · refine ⟨true, fun i j => ?_⟩
      have hCov : δ = -d := by rw [abs_of_neg (lt_of_not_ge hδ)] at hAbs; linarith
      rw [pmf_eq_table, hpq.1, hpq.2]
      change table (1 / 2) (1 / 2) δ (i,j) = table (1 / 2) (1 / 2) d (i,!j)
      rw [hCov]
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      simpa only [hhalf] using table_flipCol (1 / 2) (1 / 2) d (i,j)

private theorem covariance_le_quarter {p q δ : ℝ} (hv : Valid p q δ) : δ ≤ 1 / 4 := by
  rcases le_total p q with hpq | hqp
  · have h := hv.2.2 (true, false)
    simp only [table, Bool.false_eq_true, ↓reduceIte] at h
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hpq 1) hv.1.1
    nlinarith only [h, hmul, sq_nonneg (p - 1 / 2)]
  · have h := hv.2.2 (false, true)
    simp only [table, Bool.false_eq_true, ↓reduceIte] at h
    have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_left hqp 1) hv.2.1.1
    nlinarith only [h, hmul, sq_nonneg (q - 1 / 2)]

/-- The exact nonempty alternative region in Proposition 1 for alphabet size two. -/
theorem binary_feasibility {α : ℝ} (hα : 0 < α) :
    (∃ P : ProbDist (Bool × Bool), Alternative P α) ↔ α ≤ sqrt 2 - 1 := by
  refine ⟨?_, fun h => ⟨optimalLaw α hα h, (binary_variational_curve hα h).2.1⟩⟩
  rintro ⟨P, hP⟩
  let d := binaryCovariance P
  have hv := valid_of_law P
  have hb : |d| ≤ 1 / 4 := by
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd]
      exact covariance_le_quarter hv
    · rw [abs_of_nonpos hd]
      exact covariance_le_quarter (valid_flipCol hv)
  have hαb := (parameter_bound hv ((alternative_iff P α).1 hP) hα).1
  change α ≤ 2 * sqrt (1 / 4 + |d|) - 1 at hαb
  have hs := sq_sqrt (by positivity : 0 ≤ 1 / 4 + |d|)
  have h2 := sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hb' : 2 * sqrt (1 / 4 + |d|) ≤ sqrt 2 := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    nlinarith only [hs, h2, hb]
  linarith

end InfoTheory.PaperProofs.LdpIndependenceInteractivity

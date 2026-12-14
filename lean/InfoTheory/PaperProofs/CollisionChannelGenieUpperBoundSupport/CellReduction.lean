import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.Scan

/-! Identification of the normalized scan coefficients with the two
actual conditional Poisson cell laws and potential updates. -/

open Real
open scoped NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

/-- The normalized exponential difference in the certificate. -/
def exponentialSlope (x : ℝ) : ℝ := if x = 0 then 1 else (1 - exp (-x)) / x

private theorem scanC_eq_slope {c β q₀ q₁ : ℝ} (hβ : β ≠ 0)
    (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0) (h₂ : 1-q₀ ≠ 0) :
    scanC c β q₀ q₁ = c * (1 + (q₁/(1-q₀)) * β * exponentialSlope (β*(q₁/q₀))) := by
  unfold scanC exponentialSlope
  rw [if_neg (mul_ne_zero hβ (div_ne_zero hq₁ hq₀)), neg_mul]
  field_simp
  ring

private theorem p1_split (a b : ℝ) :
    poissonAtLeastOne (a+b) - exp (-a) * poissonAtLeastOne b = poissonAtLeastOne a := by
  unfold poissonAtLeastOne
  rw [neg_add, exp_add]
  ring

private theorem p2_split (d r : ℝ) :
    poissonAtLeastTwo (d+r) - exp (-d) * poissonAtLeastTwo r =
      d * exp (-d) * poissonAtLeastOne r + poissonAtLeastTwo d := by
  unfold poissonAtLeastOne poissonAtLeastTwo
  rw [neg_add, exp_add]
  ring

/-- The three reveal probabilities in order 0, 1, and at least 2. -/
structure RevealLaw where
  q₀ : ℝ
  q₁ : ℝ
  q₂ : ℝ

/-- The Poisson cell conditioned on at least one packet. -/
def gOneLaw (a b : ℝ) : RevealLaw :=
  ⟨exp (-a) * poissonAtLeastOne b / poissonAtLeastOne (a+b),
    a * exp (-a) / poissonAtLeastOne (a+b), poissonAtLeastTwo a / poissonAtLeastOne (a+b)⟩

/-- The Poisson cell conditioned on at least two packets. -/
def gTwoLaw (d r : ℝ) : RevealLaw :=
  ⟨exp (-d) * poissonAtLeastTwo r / poissonAtLeastTwo (d+r),
    d * exp (-d) * poissonAtLeastOne r / poissonAtLeastTwo (d+r),
    poissonAtLeastTwo d / poissonAtLeastTwo (d+r)⟩

theorem gOneLaw_valid {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (gOneLaw a b).q₀ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 ≤ (gOneLaw a b).q₁ := by
  have h₀ : 0 ≤ poissonAtLeastOne b :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hb))
  have hu : 0 < poissonAtLeastOne (a+b) := poissonAtLeastOne_pos (by positivity)
  unfold gOneLaw
  refine ⟨⟨by positivity, ?_⟩, by positivity⟩
  apply (div_lt_one hu).mpr
  linarith [p1_split a b, poissonAtLeastOne_pos ha]

theorem gTwoLaw_valid {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) :
    (gTwoLaw d r).q₀ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 ≤ (gTwoLaw d r).q₁ := by
  have h₁ : 0 ≤ poissonAtLeastOne r :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  have h₂ : 0 ≤ poissonAtLeastTwo r := by
    rcases hr.eq_or_lt with h | h
    · subst r
      simp [poissonAtLeastTwo]
    · exact (poissonAtLeastTwo_pos h).le
  have hu : 0 < poissonAtLeastTwo (d+r) := poissonAtLeastTwo_pos (by positivity)
  unfold gTwoLaw
  refine ⟨⟨by positivity, ?_⟩, by positivity⟩
  apply (div_lt_one hu).mpr
  have hprod : 0 ≤ d * exp (-d) * poissonAtLeastOne r := by positivity
  linarith [p2_split d r, poissonAtLeastTwo_pos hd]

theorem gOneLaw_is_conditional (a b : ℝ≥0) :
    let q := gOneLaw a b
    q.q₀ = poissonCellConditioned a b (Set.Ici 1) ({0} ×ˢ Set.univ) ∧
      q.q₁ = poissonCellConditioned a b (Set.Ici 1) ({1} ×ˢ Set.univ) ∧
      q.q₂ = poissonCellConditioned a b (Set.Ici 1) (Set.Ici 2 ×ˢ Set.univ) := by
  rcases poissonCell_G1_probabilities a b with ⟨h₀,h₁,h₂⟩
  exact ⟨h₀.symm, h₁.symm, h₂.symm⟩

theorem gTwoLaw_is_conditional (d r : ℝ≥0) :
    let q := gTwoLaw d r
    q.q₀ = poissonCellConditioned d r (Set.Ici 2) ({0} ×ˢ Set.univ) ∧
      q.q₁ = poissonCellConditioned d r (Set.Ici 2) ({1} ×ˢ Set.univ) ∧
      q.q₂ = poissonCellConditioned d r (Set.Ici 2) (Set.Ici 2 ×ˢ Set.univ) := by
  rcases poissonCell_G2_probabilities d r with ⟨h₀,h₁,h₂⟩
  exact ⟨h₀.symm, h₁.symm, h₂.symm⟩

/-- The unnormalized expected changes in potential for a G1 piece
scanned at the two possible active counts. -/
def gOneChanges (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  let q := gOneLaw a b
  let old := ψ₁ (a+b)
  (q.q₀ * (ψ₁ b-old) + q.q₁ * (1-c-old) + q.q₂ * (ψ₂ a-old),
    q.q₀ * (ψ₁ b-old) + (1-q.q₀) * (ψ₁ a-old))

/-- The expected change in potential for a G2 piece is the same at
both active counts. -/
def gTwoChange (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (d r : ℝ) : ℝ :=
  let q := gTwoLaw d r
  let old := ψ₂ (d+r)
  q.q₀ * (ψ₂ r-old) + q.q₁ * (1-c+ψ₁ r-old) + q.q₂ * (ψ₂ d-old)

/-- The first pair of coefficients from condition (G1), written in terms
of the paper's theta and K. -/
def gOneCertificate (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ × ℝ :=
  let θ := a*exp (-a) / poissonAtLeastOne a
  let K := θ * poissonAtLeastOne b * (ψ₁ b - ψ₁ (a+b)) / a
  (K + θ + (1-θ)*ψ₂ a - ψ₁ (a+b), c-K-ψ₁ a+ψ₁ (a+b),
    if b = 0 then c else c*(1+θ*β*exponentialSlope (β*a/poissonAtLeastOne b)))

/-- The three coefficients from condition (G2). -/
def gTwoCertificate (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (d r : ℝ) : ℝ × ℝ × ℝ :=
  let den := d*exp (-d)*poissonAtLeastOne r + poissonAtLeastTwo d
  let η := d*exp (-d)*poissonAtLeastOne r / den
  let κ := exp (-d)*poissonAtLeastTwo r*(ψ₂ r - ψ₂ (d+r)) / den
  (κ+η*(1+ψ₁ r)+(1-η)*ψ₂ d-ψ₂ (d+r),
    c-κ-η*(1-c+ψ₁ r)-(1-η)*ψ₂ d+ψ₂ (d+r),
    if r = 0 then c else c*(1+η*β*exponentialSlope (β*d*poissonAtLeastOne r/poissonAtLeastTwo r)))

/-- Exact identification of the G1 certificate coefficients with
those obtained from the conditional count law and its potential changes. -/
theorem gOneCertificate_eq_scan {c β a b : ℝ} (hβ : 0 < β) (ha : 0 < a) (hb : 0 ≤ b)
    (ψ₁ ψ₂ : ℝ → ℝ) :
    let q := gOneLaw a b
    let g := gOneChanges c ψ₁ ψ₂ a b
    gOneCertificate c β ψ₁ ψ₂ a b =
      (scanA c q.q₀ q.q₁ g.1, scanB c q.q₀ g.2, scanC c β q.q₀ q.q₁) := by
  intro q g
  let θ := a*exp (-a) / poissonAtLeastOne a
  have hu : 0 < poissonAtLeastOne (a+b) := poissonAtLeastOne_pos (by positivity)
  have hp : 0 < poissonAtLeastOne a := poissonAtLeastOne_pos ha
  have hq₁ : 0 < q.q₁ := div_pos (by positivity) hu
  have hq : 1-q.q₀ = poissonAtLeastOne a / poissonAtLeastOne (a+b) := by
    change 1 - exp (-a) * poissonAtLeastOne b / poissonAtLeastOne (a+b) = _
    field_simp
    linarith [p1_split a b]
  have hqnon : 0 < 1-q.q₀ := by rw [hq]; positivity
  have hθ : q.q₁ / (1-q.q₀) = θ := by
    rw [hq]
    change (a * exp (-a) / poissonAtLeastOne (a+b)) / _ = _
    dsimp [θ]
    field_simp
  have hq₂ : q.q₂ / (1-q.q₀) = 1-θ := by
    rw [hq]
    change (poissonAtLeastTwo a / poissonAtLeastOne (a+b)) / _ = _
    dsimp [θ]
    unfold poissonAtLeastOne poissonAtLeastTwo at *
    field_simp
    ring
  have hq₀ : q.q₀ / (1-q.q₀) = θ * poissonAtLeastOne b / a := by
    rw [hq]
    change (exp (-a) * poissonAtLeastOne b / poissonAtLeastOne (a+b)) / _ = _
    dsimp [θ]
    field_simp
  have hc' : (if b = 0 then c else c*(1+θ*β*exponentialSlope (β*a/poissonAtLeastOne b))) =
      scanC c β q.q₀ q.q₁ := by
    by_cases hz : b = 0
    · subst b
      have he : q.q₀ = 0 := by simp [q, gOneLaw, poissonAtLeastOne]
      simp [he, scanC]
    · have hp' : 0 < poissonAtLeastOne b := poissonAtLeastOne_pos (lt_of_le_of_ne hb (Ne.symm hz))
      have ht : 0 < q.q₀ := div_pos (by positivity) hu
      have he : q.q₁/q.q₀ = a / poissonAtLeastOne b := by
        change (a*exp (-a)/poissonAtLeastOne (a+b))/(exp (-a)*poissonAtLeastOne b/poissonAtLeastOne (a+b)) = _
        field_simp [exp_ne_zero]
      rw [if_neg hz, scanC_eq_slope hβ.ne' ht.ne' hq₁.ne' hqnon.ne',
        hθ, he, mul_div_assoc]
  have hg₀ : g.1 / (1-q.q₀) =
      (θ*poissonAtLeastOne b/a)*(ψ₁ b-ψ₁ (a+b)) +
        θ*(1-c-ψ₁ (a+b)) + (1-θ)*(ψ₂ a-ψ₁ (a+b)) := by
    change (q.q₀ * (ψ₁ b-ψ₁ (a+b)) + q.q₁*(1-c-ψ₁ (a+b)) + q.q₂*(ψ₂ a-ψ₁ (a+b))) / _ = _
    simp only [add_div, mul_div_right_comm, hq₀, hθ, hq₂]
  have hg₁ : g.2 / (1-q.q₀) =
      (θ*poissonAtLeastOne b/a)*(ψ₁ b-ψ₁ (a+b)) + ψ₁ a-ψ₁ (a+b) := by
    change (q.q₀ * (ψ₁ b-ψ₁ (a+b)) + (1-q.q₀)*(ψ₁ a-ψ₁ (a+b))) / _ = _
    simp only [add_div, mul_div_right_comm, hq₀, div_self hqnon.ne', one_mul]
    ring
  let K := θ * poissonAtLeastOne b * (ψ₁ b - ψ₁ (a+b)) / a
  change (K + θ + (1-θ)*ψ₂ a - ψ₁ (a+b), c-K-ψ₁ a+ψ₁ (a+b),
    if b = 0 then c else c*(1+θ*β*exponentialSlope (β*a/poissonAtLeastOne b))) = _
  rw [hc']
  apply Prod.ext
  · simp only [Prod.fst, scanA, add_div, mul_div_assoc, hθ, hg₀]
    unfold K
    ring
  · apply Prod.ext
    · simp only [Prod.snd, Prod.fst, scanB, hg₁]
      unfold K
      ring
    · rfl

/-- Exact identification of the G2 certificate coefficients, including
a zero-measure remainder. -/
theorem gTwoCertificate_eq_scan {c β d r : ℝ} (hβ : 0 < β) (hd : 0 < d) (hr : 0 ≤ r)
    (ψ₁ ψ₂ : ℝ → ℝ) :
    let q := gTwoLaw d r
    let g := gTwoChange c ψ₁ ψ₂ d r
    gTwoCertificate c β ψ₁ ψ₂ d r =
      (scanA c q.q₀ q.q₁ g, scanB c q.q₀ g, scanC c β q.q₀ q.q₁) := by
  intro q g
  let den := d*exp (-d)*poissonAtLeastOne r + poissonAtLeastTwo d
  let η := d*exp (-d)*poissonAtLeastOne r / den
  let κ := exp (-d)*poissonAtLeastTwo r*(ψ₂ r - ψ₂ (d+r)) / den
  have hp₁r : 0 ≤ poissonAtLeastOne r := by
    unfold poissonAtLeastOne
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  have hden : 0 < den := by unfold den; positivity [poissonAtLeastTwo_pos hd]
  have hsum : 0 < poissonAtLeastTwo (d+r) := poissonAtLeastTwo_pos (by positivity)
  have hq : 1-q.q₀ = den / poissonAtLeastTwo (d+r) := by
    change 1 - exp (-d)*poissonAtLeastTwo r / poissonAtLeastTwo (d+r) = _
    dsimp [den]
    field_simp
    linarith [p2_split d r]
  have hqnon : 0 < 1-q.q₀ := by rw [hq]; positivity
  have hη : q.q₁ / (1-q.q₀) = η := by
    rw [hq]
    change (d*exp (-d)*poissonAtLeastOne r/poissonAtLeastTwo (d+r))/_ = _
    dsimp [η]
    field_simp
  have hq₂ : q.q₂ / (1-q.q₀) = 1-η := by
    rw [hq]
    change (poissonAtLeastTwo d / poissonAtLeastTwo (d+r))/_ = _
    change _ = 1 - (d * exp (-d) * poissonAtLeastOne r) / den
    field_simp [hden.ne', hsum.ne']
    dsimp [den]
    ring
  have hκ : q.q₀ * (ψ₂ r - ψ₂ (d+r)) / (1-q.q₀) = κ := by
    rw [hq]
    change (exp (-d)*poissonAtLeastTwo r/poissonAtLeastTwo (d+r)) * _ / _ = _
    dsimp [κ]
    field_simp
  have hc' : (if r = 0 then c else
      c*(1+η*β*exponentialSlope (β*d*poissonAtLeastOne r/poissonAtLeastTwo r))) =
      scanC c β q.q₀ q.q₁ := by
    by_cases hz : r = 0
    · subst r
      have he : q.q₀ = 0 := by simp [q, gTwoLaw, poissonAtLeastTwo]
      simp [he, scanC]
    · have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
      have hp₀ : 0 < q.q₀ := div_pos (by positivity [poissonAtLeastTwo_pos hr']) hsum
      have hp₁ : 0 < q.q₁ := div_pos (by positivity [poissonAtLeastOne_pos hr']) hsum
      have he : q.q₁/q.q₀ = d * poissonAtLeastOne r / poissonAtLeastTwo r := by
        change (d*exp (-d)*poissonAtLeastOne r/poissonAtLeastTwo (d+r))/
          (exp (-d)*poissonAtLeastTwo r/poissonAtLeastTwo (d+r)) = _
        field_simp [exp_ne_zero, (poissonAtLeastTwo_pos hr').ne']
      rw [if_neg hz, scanC_eq_slope hβ.ne' hp₀.ne' hp₁.ne' hqnon.ne', hη, he, mul_div_assoc]
      congr 3
      ring
  have hg : g / (1-q.q₀) =
      κ+η*(1-c+ψ₁ r)+(1-η)*ψ₂ d-ψ₂ (d+r) := by
    have h₀ := mul_div_cancel₀ (q.q₀ * (ψ₂ r - ψ₂ (d+r))) hqnon.ne'
    have h₁ := mul_div_cancel₀ q.q₁ hqnon.ne'
    have h₂ := mul_div_cancel₀ q.q₂ hqnon.ne'
    rw [hκ] at h₀
    rw [hη] at h₁
    rw [hq₂] at h₂
    apply (div_eq_iff hqnon.ne').mpr
    change q.q₀*(ψ₂ r-ψ₂ (d+r)) + q.q₁*(1-c+ψ₁ r-ψ₂ (d+r)) + q.q₂*(ψ₂ d-ψ₂ (d+r)) = _
    rw [← h₀, ← h₁, ← h₂]
    ring
  unfold gTwoCertificate
  change (_, _, if r = 0 then c else
    c*(1+η*β*exponentialSlope (β*d*poissonAtLeastOne r/poissonAtLeastTwo r))) = _
  rw [hc']
  apply Prod.ext
  · simp only [Prod.fst, scanA, add_div, mul_div_assoc, hη, hg]
    ring
  · apply Prod.ext
    · simp only [Prod.snd, Prod.fst, scanB, hg]
      ring
    · rfl

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

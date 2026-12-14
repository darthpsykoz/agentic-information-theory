import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.CellReduction

/-! The deterministic feedback reconstruction and the finite telescoping
part of the conditional drift reduction. -/

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

/-- Reproduce feedback from the truncated counts of the inspected pieces.
The scan stops as soon as the accumulated count reaches two. -/
def feedbackScan : (initial : ℕ) → List ℕ → ℕ
  | k, [] => min k 2
  | k, x :: xs => if 2 ≤ k + min x 2 then 2 else feedbackScan (k + min x 2) xs

/-- Lemma 3(1)'s pathwise truncated-count identity. The final list entry
can be the fresh slice, including a slice of size zero. -/
theorem feedbackScan_eq_min_sum (k : ℕ) (counts : List ℕ) :
    feedbackScan k counts = min (k + counts.sum) 2 := by
  induction counts generalizing k with
  | nil => simp [feedbackScan]
  | cons x xs ih =>
    simp only [feedbackScan, List.sum_cons]
    split
    · next h => omega
    · next h => rw [ih]; omega

noncomputable section

/-- The running unconditional masses and accumulated potential change
in a scan, conditional on the fixed pre-slot state. -/
structure ScanMass where
  zero : ℝ
  one : ℝ
  reward : ℝ

/-- The transition probabilities and the expected changes of potential
for a single inspected cell. -/
structure ScanStep where
  q₀ : ℝ
  q₁ : ℝ
  g₀ : ℝ
  g₁ : ℝ

def ScanStep.update (step : ScanStep) (m : ScanMass) : ScanMass :=
  ⟨step.q₀ * m.zero, step.q₁ * m.zero + step.q₀ * m.one,
    m.reward + m.zero * step.g₀ + m.one * step.g₁⟩

/-- Either a known-singleton piece or a piece controlled by a certificate
inequality of the normalized form. -/
def ScanStep.Admissible (c β : ℝ) (s : ScanStep) : Prop :=
  (s.q₁ ∈ Set.Icc (0 : ℝ) 1 ∧ s.q₀ = 1-s.q₁ ∧ s.g₀ = 0 ∧ s.g₁ = 0) ∨
  (s.q₀ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 ≤ s.q₁ ∧ 0 ≤ scanB c s.q₀ s.g₁ ∧
    shadowSup β (scanA c s.q₀ s.q₁ s.g₀) (scanB c s.q₀ s.g₁) (scanC c β s.q₀ s.q₁) ≤ 0)

private theorem ScanStep.nonneg_q {c β : ℝ} {s : ScanStep} (h : s.Admissible c β) :
    0 ≤ s.q₀ ∧ 0 ≤ s.q₁ := by
  rcases h with ⟨hq, hq₀, _, _⟩ | ⟨hq₀, hq₁, _, _⟩
  · exact ⟨hq₀ ▸ sub_nonneg.mpr hq.2, hq.1⟩
  · exact ⟨hq₀.1, hq₁⟩

private theorem ScanStep.perspective_le {c β : ℝ} {s : ScanStep} {m : ScanMass}
    (hc : 0 ≤ c) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : s.Admissible c β)
    (h₀ : 0 ≤ m.zero) (h₁ : 0 ≤ m.one) :
    (s.update m).reward + perspective c β (s.update m).zero (s.update m).one ≤
      m.reward + perspective c β m.zero m.one := by
  rcases h with ⟨hq, hq₀, hg₀, hg₁⟩ | ⟨hq₀, hq₁, hB, hS⟩
  · simp only [ScanStep.update, hg₀, hg₁, mul_zero, add_zero, hq₀]
    exact add_le_add le_rfl (perspective_singleton_le hc hβ h₀ h₁ hq)
  · have hh := scanStep_perspective_le hc hβ.1 hq₀ hq₁ h₀ h₁ hB hS
    simp only [ScanStep.update]
    linarith only [hh]

/-- Finite composition of step bounds, starting from arbitrary
nonnegative surviving masses. -/
theorem scan_composition {c β : ℝ} (hc : 0 ≤ c) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (steps : List ScanStep) (hgood : ∀ s ∈ steps, s.Admissible c β) (m : ScanMass)
    (h₀ : 0 ≤ m.zero) (h₁ : 0 ≤ m.one) :
    let result := steps.foldl (fun st s => s.update st) m
    0 ≤ result.zero ∧ 0 ≤ result.one ∧
      result.reward + perspective c β result.zero result.one ≤
        m.reward + perspective c β m.zero m.one := by
  induction steps generalizing m with
  | nil => exact ⟨h₀, h₁, le_rfl⟩
  | cons s tail ih =>
    have hs := hgood s List.mem_cons_self
    obtain ⟨hq₀, hq₁⟩ := ScanStep.nonneg_q hs
    obtain ⟨hm₀, hm₁, hl⟩ := ih (fun t ht => hgood t (List.mem_cons_of_mem _ ht)) (s.update m)
      (mul_nonneg hq₀ h₀) (add_nonneg (mul_nonneg hq₁ h₀) (mul_nonneg hq₀ h₁))
    exact ⟨hm₀, hm₁, hl.trans (ScanStep.perspective_le hc hβ hs h₀ h₁)⟩

/-- The finite single-slot calculation in Theorem 1. Once the active
count probabilities and gain increments have the stated recursion, the
expected potential change plus delivered-packet reward is at most c. -/
theorem finite_scan_drift_le {c β x : ℝ} (hc : 0 ≤ c) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (steps : List ScanStep) (hgood : ∀ s ∈ steps, s.Admissible c β)
    (ψ₁ ψ₂ : ℝ → ℝ) (hx : 0 ≤ x) (hψ : ψ₁ x ≤ c)
    (hF : 0 < x → shadowSup β (freshT₀ ψ₂ x) (freshB c ψ₁ x) c ≤ 0) :
    let result := steps.foldl (fun st s => s.update st) ⟨1, 0, 0⟩
    result.reward + (result.zero * freshT₀ ψ₂ x + result.one * freshT₁ c ψ₁ x) ≤ c := by
  intro result
  have h := scan_composition hc hβ steps hgood ⟨1,0,0⟩ (by norm_num) (by norm_num)
  change 0 ≤ result.zero ∧ 0 ≤ result.one ∧
    result.reward + perspective c β result.zero result.one ≤ 0 + perspective c β 1 0 at h
  rw [zero_add, perspective_initial] at h
  exact (add_le_add le_rfl (fresh_drift_le ψ₁ ψ₂ hc hx h.1 h.2.1 hψ hF)).trans h.2.2

/-- The exact G1 transition and gain pair for the finite scan. -/
def gOneStep (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (a b : ℝ) : ScanStep :=
  let q := gOneLaw a b
  let g := gOneChanges c ψ₁ ψ₂ a b
  ⟨q.q₀, q.q₁, g.1, g.2⟩

/-- The exact G2 transition and gain pair for the finite scan. -/
def gTwoStep (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (d r : ℝ) : ScanStep :=
  let q := gTwoLaw d r
  let g := gTwoChange c ψ₁ ψ₂ d r
  ⟨q.q₀, q.q₁, g, g⟩

/-- Condition (G1) implies the step inequality for the conditional G1
count law. This is the G1 branch of Lemma 6. -/
theorem gOneStep_drift {c β a b : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (ha : 0 < a) (hb : 0 ≤ b)
    (ψ₁ ψ₂ : ℝ → ℝ)
    (h : let abc := gOneCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0)
    (m : ScanMass) (hm₀ : 0 ≤ m.zero) (hm₁ : 0 ≤ m.one) :
    let s := gOneStep c ψ₁ ψ₂ a b
    m.zero*s.g₀ + m.one*s.g₁ + perspective c β (s.update m).zero (s.update m).one ≤
      perspective c β m.zero m.one := by
  dsimp only at h
  rw [gOneCertificate_eq_scan hβ ha hb] at h
  obtain ⟨h₀, h₁⟩ := gOneLaw_valid ha hb
  exact scanStep_perspective_le hc hβ.le h₀ h₁ hm₀ hm₁ h.1 h.2

/-- Condition (G2) implies the step inequality for the conditional G2
count law. This is the G2 branch of Lemma 6. -/
theorem gTwoStep_drift {c β d r : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (hd : 0 < d) (hr : 0 ≤ r)
    (ψ₁ ψ₂ : ℝ → ℝ)
    (h : let abc := gTwoCertificate c β ψ₁ ψ₂ d r
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0)
    (m : ScanMass) (hm₀ : 0 ≤ m.zero) (hm₁ : 0 ≤ m.one) :
    let s := gTwoStep c ψ₁ ψ₂ d r
    m.zero*s.g₀ + m.one*s.g₁ + perspective c β (s.update m).zero (s.update m).one ≤
      perspective c β m.zero m.one := by
  dsimp only at h
  rw [gTwoCertificate_eq_scan hβ hd hr] at h
  obtain ⟨h₀, h₁⟩ := gTwoLaw_valid hd hr
  exact scanStep_perspective_le hc hβ.le h₀ h₁ hm₀ hm₁ h.1 h.2

/-- Once the unconditional one-slot expectation bound is established,
the finite-horizon conclusion includes the terminal-potential saving. -/
theorem expected_throughput_with_terminal_potential
    (c : ℝ) (J Φ : ℕ → ℝ) (hJ : J 0 = 0) (hΦ : Φ 0 = 0)
    (hdrift : ∀ t, (J (t+1) - J t) + (Φ (t+1) - Φ t) ≤ c)
    (hΦnon : ∀ t, 0 ≤ Φ t) (T : ℕ) :
    J T ≤ c*T - Φ T ∧ J T ≤ c*T := by
  have hbound (t : ℕ) : J t + Φ t ≤ c*t := by
    induction t with
    | zero => simp [hJ, hΦ]
    | succ t ht =>
      rw [Nat.cast_succ, mul_add, mul_one]
      linarith only [hdrift t, ht]
  constructor <;> linarith [hbound T, hΦnon T]

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

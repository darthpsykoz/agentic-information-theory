import Mathlib

/-!
# Exact value of the trivial-split separation LP at the asymmetric triple `(1, 3/5, 13/10)`

Companion to `attempts/correlated-sources-over-bc/2026-12-12-claude-opus-5-5-asymmetric-separation-curve.md`.

For an entropy triple `h = (h₁, h₂, h₁₂) = (H(U), H(V), H(U,V))` write `α = h₁₂ - h₂`,
`β = h₁₂ - h₁`, `I = h₁ + h₂ - h₁₂`. The linear program `κ(h)` has variables
`ν₀..ν₃` (Gray–Wyner time-sharing weights over `W_s ∈ {const, U, V, UV}`, multiplied by the ratio),
`μ₀..μ₃` (time fractions of the extracted channel phases `{const, U, V, UV}`), `s₁, s₂`
(rate splitting) and `p₁, p₂` (const-phase hash rates), all nonnegative, with `∑ μ = 1` and

* `D₀ + s₁ + s₂ ≤ μ₁ h₁ + μ₂ I + μ₃ h₁`,  `D₀ + s₁ + s₂ ≤ μ₁ I + μ₂ h₂ + μ₃ h₂`,
* `D₁ ≤ s₁ + p₁ + μ₂ α`,  `D₂ ≤ s₂ + p₂ + μ₁ β`,
* `p₁ ≤ μ₀ h₁`, `p₂ ≤ μ₀ h₂`, `p₁ + p₂ ≤ μ₀ h₁₂`,

where `D₀ = ν₁ h₁ + ν₂ h₂ + ν₃ h₁₂`, `D₁ = ν₀ h₁ + ν₂ α`, `D₂ = ν₀ h₂ + ν₁ β`; the objective is
`ν₀ + ν₁ + ν₂ + ν₃`. At `h = (1, 3/5, 13/10)` (so `α = 7/10`, `β = I = 3/10`) this file proves

* `kappa_le`: every feasible point has objective `≤ 251/302` (LP duality, found by `linarith`);
* `kappa_attained`: the explicit "blend" point is feasible with objective exactly `251/302`;
* `closedForm_lt_kappa`: the earlier closed form `max(R_priv, R_joint) = max(13/16, 1643/2000)`
  is strictly smaller than `251/302`.

Only the finite LP arithmetic is formalized here. The information-theoretic meaning of the LP
(universal lower bound on `ρ_sep/ρ*`, attained by random bipartite graph channels) is proved in
the attempt file, not in Lean.
-/

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcAsymmetricLp

/-- Feasibility of the `κ` linear program at the entropy triple `(1, 3/5, 13/10)`. -/
def Feasible (ν₀ ν₁ ν₂ ν₃ μ₀ μ₁ μ₂ μ₃ s₁ s₂ p₁ p₂ : ℝ) : Prop :=
  0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ 0 ≤ ν₂ ∧ 0 ≤ ν₃ ∧ 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ 0 ≤ μ₃ ∧
  0 ≤ s₁ ∧ 0 ≤ s₂ ∧ 0 ≤ p₁ ∧ 0 ≤ p₂ ∧
  μ₀ + μ₁ + μ₂ + μ₃ = 1 ∧
  -- receiver-1 and receiver-2 common-message packing
  (ν₁ * 1 + ν₂ * (3/5) + ν₃ * (13/10)) + s₁ + s₂ ≤ μ₁ * 1 + μ₂ * (3/10) + μ₃ * 1 ∧
  (ν₁ * 1 + ν₂ * (3/5) + ν₃ * (13/10)) + s₁ + s₂ ≤ μ₁ * (3/10) + μ₂ * (3/5) + μ₃ * (3/5) ∧
  -- private demands
  ν₀ * 1 + ν₂ * (7/10) ≤ s₁ + p₁ + μ₂ * (7/10) ∧
  ν₀ * (3/5) + ν₁ * (3/10) ≤ s₂ + p₂ + μ₁ * (3/10) ∧
  -- const-phase distributed hashing pentagon
  p₁ ≤ μ₀ * 1 ∧ p₂ ≤ μ₀ * (3/5) ∧ p₁ + p₂ ≤ μ₀ * (13/10)

/-- LP upper bound: `κ(1, 3/5, 13/10) ≤ 251/302`. Dual multipliers
`(85, 50, 100, 85, 15, 0, 85)/151` on the seven inequality rows and `251/302` on `∑ μ = 1`. -/
theorem kappa_le (ν₀ ν₁ ν₂ ν₃ μ₀ μ₁ μ₂ μ₃ s₁ s₂ p₁ p₂ : ℝ)
    (h : Feasible ν₀ ν₁ ν₂ ν₃ μ₀ μ₁ μ₂ μ₃ s₁ s₂ p₁ p₂) :
    ν₀ + ν₁ + ν₂ + ν₃ ≤ 251 / 302 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hsum, r1, r2, r3, r4, r5, r6, r7⟩ := h
  linarith

/-- The blend vertex `ν = (81/302, 0, 85/151, 0)`, `μ = (51/151, 30/151, 70/151, 0)`,
`s = 0`, `p = (51/151, 153/1510)` is feasible with objective `251/302`. -/
theorem kappa_attained :
    Feasible (81/302) 0 (85/151) 0 (51/151) (30/151) (70/151) 0 0 0 (51/151) (153/1510) ∧
    (81/302 : ℝ) + 0 + 85/151 + 0 = 251 / 302 := by
  refine ⟨?_, by norm_num⟩
  unfold Feasible
  norm_num

/-- The closed form `max(R_priv, R_joint)` evaluated at `(1, 3/5, 13/10)`:
`R_priv = h₁₂/(h₁+h₂) = 13/16`, `R_joint = 1 - αβ(h₁β + h₂α - αβ)/(h₁h₂(α+β)²) = 1643/2000`,
both strictly below `251/302`. -/
theorem closedForm_lt_kappa :
    (13/10 : ℝ) / (1 + 3/5) = 13/16 ∧
    (1 : ℝ) - (7/10 * (3/10) * (1 * (3/10) + 3/5 * (7/10) - 7/10 * (3/10))) /
        (1 * (3/5) * (7/10 + 3/10) ^ 2) = 1643/2000 ∧
    max (13/16 : ℝ) (1643/2000) < 251/302 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [max_lt_iff]
  constructor <;> norm_num

/-- Consequence: the LP value at `(1, 3/5, 13/10)` is exactly `251/302` (as a supremum over
feasible points, attained). -/
theorem kappa_value :
    IsGreatest {v : ℝ | ∃ ν₀ ν₁ ν₂ ν₃ μ₀ μ₁ μ₂ μ₃ s₁ s₂ p₁ p₂ : ℝ,
        Feasible ν₀ ν₁ ν₂ ν₃ μ₀ μ₁ μ₂ μ₃ s₁ s₂ p₁ p₂ ∧ v = ν₀ + ν₁ + ν₂ + ν₃} (251 / 302) := by
  refine ⟨⟨81/302, 0, 85/151, 0, 51/151, 30/151, 70/151, 0, 0, 0, 51/151, 153/1510,
    kappa_attained.1, by norm_num⟩, ?_⟩
  rintro v ⟨ν₀, ν₁, ν₂, ν₃, μ₀, μ₁, μ₂, μ₃, s₁, s₂, p₁, p₂, hf, rfl⟩
  exact kappa_le _ _ _ _ _ _ _ _ _ _ _ _ hf

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedSourcesBcAsymmetricLp.kappa_le,
      ``InfoTheory.PaperProofs.CorrelatedSourcesBcAsymmetricLp.kappa_attained,
      ``InfoTheory.PaperProofs.CorrelatedSourcesBcAsymmetricLp.closedForm_lt_kappa,
      ``InfoTheory.PaperProofs.CorrelatedSourcesBcAsymmetricLp.kappa_value] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CorrelatedSourcesBcAsymmetricLp

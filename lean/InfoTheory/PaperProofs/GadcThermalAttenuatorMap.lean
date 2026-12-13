import Mathlib.Tactic

/-!
# Parameter map from the generalized amplitude damping channel to the thermal attenuator

Algebraic identities behind the attempt
`attempts/generalized-amplitude-damping-quantum-capacity/2026-12-12-claude-opus-5-5-thermal-attenuator-transfer.md`.

The qubit GADC with damping `g` and bath parameter `p` acts on Bloch vectors as
`(x, y, z) ↦ (√(1-g) x, √(1-g) y, (1-g) z + g(1-2p))`. On spin-coherent (Dicke) inputs
its `n`-fold power converges to the bosonic channel `Amp_G ∘ Loss_τ` with
`τ = (1-g)/(1-gp)` and `G = (1-gp)/(1-2gp)`, which is the thermal attenuator with
transmissivity `transm g p = (1-g)/(1-2gp)` and thermal photon number
`photon p = p/(1-2p)`. Only the finite algebra is formalized here:

* the loss/gain composition has the stated transmissivity and added noise;
* the antidegradability point `g = 1/2` maps to `η_AD(ν) = (ν+1/2)/(ν+1)`;
* the positivity threshold `η*(ν) = (8ν²+9ν+2)/(4(2ν+1)(ν+1))` of
  Mele–Catalano–Fanizza–Giovannetti–Lami (arXiv:2607.27449v2, Thm. 2) pulls back to
  `g < (2-p)/(2(2-p²))`.

The analytic transfer (local asymptotic normality) and the bosonic theorem are not
formalized.
-/

namespace InfoTheory.PaperProofs.GadcThermalAttenuatorMap

/-- Transmissivity of the limiting thermal attenuator. -/
noncomputable def transm (g p : ℝ) : ℝ := (1 - g) / (1 - 2 * g * p)

/-- Thermal photon number of the limiting thermal attenuator. -/
noncomputable def photon (p : ℝ) : ℝ := p / (1 - 2 * p)

/-- Antidegradability transmissivity of the thermal attenuator. -/
noncomputable def etaAD (ν : ℝ) : ℝ := (ν + 1 / 2) / (ν + 1)

/-- Positivity transmissivity of Mele–Catalano–Fanizza–Giovannetti–Lami, Theorem 2. -/
noncomputable def etaStar (ν : ℝ) : ℝ := (8 * ν ^ 2 + 9 * ν + 2) / (4 * (2 * ν + 1) * (ν + 1))

/-- The pulled-back damping bound. -/
noncomputable def gammaBound (p : ℝ) : ℝ := (2 - p) / (2 * (2 - p ^ 2))

/-- Bloch-level decomposition `GADC_{g,p} = Exc_{gp} ∘ AD_t`, `t = g(1-p)/(1-gp)`:
the transverse/longitudinal contraction and the translation agree. -/
theorem gadc_decomposition (g p : ℝ) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hp : 0 ≤ p) (hp1 : p < 1 / 2) :
    (1 - g * (1 - p) / (1 - g * p)) * (1 - g * p) = 1 - g ∧
    (1 - g * p) * (1 + g * (1 - p) / (1 - g * p)) - 1 = g * (1 - 2 * p) := by
  have h : 0 < 1 - g * p := by nlinarith
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- The LAN parameters `a = √(1-g)`, `b = 1 - 2gp` give `Loss_{2a²/(1+b)}` and
`Amp_{(1+b)/(2b)}` with the stated `τ`, `G`; their composition has transmissivity
`transm g p` and added noise `(1 - transm g p)(2 photon p + 1)`. -/
theorem loss_gain_composition (g p : ℝ) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hp : 0 ≤ p) (hp1 : p < 1 / 2) :
    2 * (1 - g) / (1 + (1 - 2 * g * p)) = (1 - g) / (1 - g * p) ∧
    (1 + (1 - 2 * g * p)) / (2 * (1 - 2 * g * p)) = (1 - g * p) / (1 - 2 * g * p) ∧
    (1 - g) / (1 - g * p) * ((1 - g * p) / (1 - 2 * g * p)) = transm g p ∧
    (1 - g * p) / (1 - 2 * g * p) * (2 - (1 - g) / (1 - g * p)) - 1
      = (1 - transm g p) * (2 * photon p + 1) := by
  have h1 : 0 < 1 - g * p := by nlinarith
  have h2 : 0 < 1 - 2 * g * p := by nlinarith
  have h3 : 0 < 1 - 2 * p := by linarith
  have n1 : 1 - g * p ≠ 0 := h1.ne'
  have n2 : 1 - 2 * g * p ≠ 0 := h2.ne'
  have n3 : 1 - 2 * p ≠ 0 := h3.ne'
  unfold transm photon
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
  · have hu : (1 - g) / (1 - g * p) * (1 - g * p) = 1 - g := div_mul_cancel₀ _ n1
    have hw : (1 - g * p) / (1 - 2 * g * p) * (1 - 2 * g * p) = 1 - g * p := div_mul_cancel₀ _ n2
    have hv : (1 - g) / (1 - 2 * g * p) * (1 - 2 * g * p) = 1 - g := div_mul_cancel₀ _ n2
    have hx : p / (1 - 2 * p) * (1 - 2 * p) = p := div_mul_cancel₀ _ n3
    have A : (1 - g * p) / (1 - 2 * g * p) * (2 - (1 - g) / (1 - g * p)) - 1
        = g / (1 - 2 * g * p) := by
      rw [eq_div_iff n2]
      linear_combination (2 - (1 - g) / (1 - g * p)) * hw - hu
    have B : (1 - (1 - g) / (1 - 2 * g * p)) * (2 * (p / (1 - 2 * p)) + 1)
        = g / (1 - 2 * g * p) := by
      rw [eq_div_iff n2]
      linear_combination -(2 * (p / (1 - 2 * p)) + 1) * hv + 2 * g * hx
    rw [A, B]

/-- The antidegradability point `g = 1/2` of the GADC maps exactly to the
antidegradability transmissivity of the thermal attenuator. -/
theorem transm_half_eq_etaAD (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1 / 2) :
    transm (1 / 2) p = etaAD (photon p) := by
  have h3 : 0 < 1 - 2 * p := by linarith
  have h4 : 0 < 1 - p := by linarith
  unfold transm etaAD photon
  field_simp
  ring

theorem etaStar_photon (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1 / 2) :
    etaStar (photon p) = (2 + p - 2 * p ^ 2) / (4 * (1 - p)) := by
  have h3 : 0 < 1 - 2 * p := by linarith
  have h4 : 0 < 1 - p := by linarith
  have n3 : 1 - 2 * p ≠ 0 := h3.ne'
  unfold etaStar photon
  have hx : p / (1 - 2 * p) * (1 - 2 * p) = p := div_mul_cancel₀ _ n3
  have nq : (1 - 2 * p) ^ 2 ≠ 0 := pow_ne_zero 2 n3
  have e1 : 8 * (p / (1 - 2 * p)) ^ 2 + 9 * (p / (1 - 2 * p)) + 2
      = (2 + p - 2 * p ^ 2) / (1 - 2 * p) ^ 2 := by
    rw [eq_div_iff nq]
    linear_combination (8 * (p / (1 - 2 * p) * (1 - 2 * p) + p) + 9 * (1 - 2 * p)) * hx
  have e2 : 4 * (2 * (p / (1 - 2 * p)) + 1) * (p / (1 - 2 * p) + 1)
      = 4 * (1 - p) / (1 - 2 * p) ^ 2 := by
    rw [eq_div_iff nq]
    linear_combination 4 * (2 * (p / (1 - 2 * p)) * (1 - 2 * p) + 2 * p + 3 * (1 - 2 * p)) * hx
  rw [e1, e2, div_div_div_cancel_right₀ nq]

/-- Exact difference formula. -/
theorem transm_sub_etaStar (g p : ℝ) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hp : 0 ≤ p) (hp1 : p < 1 / 2) :
    transm g p - etaStar (photon p)
      = (1 - 2 * p) * ((2 - p) - g * (4 - 2 * p ^ 2)) / (4 * (1 - p) * (1 - 2 * g * p)) := by
  have h2 : 0 < 1 - 2 * g * p := by nlinarith
  have h4 : 0 < 1 - p := by linarith
  have n2 : 1 - 2 * g * p ≠ 0 := h2.ne'
  have n4 : 1 - p ≠ 0 := h4.ne'
  rw [etaStar_photon p hp hp1]
  unfold transm
  rw [div_sub_div _ _ n2 (by positivity), div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Pull-back of the bosonic positivity region `η*(ν) < T`. -/
theorem etaStar_lt_transm_iff (g p : ℝ) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hp : 0 ≤ p) (hp1 : p < 1 / 2) :
    etaStar (photon p) < transm g p ↔ g < gammaBound p := by
  have h2 : 0 < 1 - 2 * g * p := by nlinarith
  have h3 : 0 < 1 - 2 * p := by linarith
  have h4 : 0 < 1 - p := by linarith
  have h5 : 0 < 4 - 2 * p ^ 2 := by nlinarith
  have hd : 0 < 4 * (1 - p) * (1 - 2 * g * p) := by positivity
  rw [← sub_pos, transm_sub_etaStar g p hg hg1 hp hp1, div_pos_iff_of_pos_right hd]
  unfold gammaBound
  rw [lt_div_iff₀ (by nlinarith)]
  constructor
  · intro h
    have : 0 < (2 - p) - g * (4 - 2 * p ^ 2) := by
      by_contra hc
      push Not at hc
      nlinarith
    nlinarith
  · intro h
    have : 0 < (2 - p) - g * (4 - 2 * p ^ 2) := by nlinarith
    positivity

/-- Distance of the pulled-back bound from the antidegradability point `1/2`. -/
theorem half_sub_gammaBound (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1 / 2) :
    1 / 2 - gammaBound p = p * (1 - p) / (2 * (2 - p ^ 2)) := by
  have h5 : 0 < 2 - p ^ 2 := by nlinarith
  unfold gammaBound
  field_simp
  ring

/-- Sanity: `η_AD(ν) < η*(ν)` for `ν > 0`. -/
theorem etaAD_lt_etaStar (ν : ℝ) (hν : 0 < ν) : etaAD ν < etaStar ν := by
  unfold etaAD etaStar
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  nlinarith

end InfoTheory.PaperProofs.GadcThermalAttenuatorMap

open Lean InfoTheory.PaperProofs.GadcThermalAttenuatorMap in
run_cmd do
  for result in [``gadc_decomposition, ``loss_gain_composition, ``transm_half_eq_etaAD,
      ``etaStar_photon, ``transm_sub_etaStar, ``etaStar_lt_transm_iff, ``half_sub_gammaBound,
      ``etaAD_lt_etaStar] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

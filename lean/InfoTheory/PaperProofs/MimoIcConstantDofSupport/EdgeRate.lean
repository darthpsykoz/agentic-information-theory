import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ScalarHausdorff
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeInput
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeDigitSums
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FrameRate
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VertexRate
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VectorDigitLaw

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter Set Module
open scoped ENNReal Topology BigOperators Classical

/-- Interference with padded finite digits has the same entropy bound as
its active coordinates, without charging the padded coordinates. -/
theorem padded_interference_dimension {v m C Q p : ℕ} (hvm : v ≤ m)
    {ν : Measure (Fin (m*2) → ℝ)} [IsProbabilityMeasure ν] {β ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (s : Finset ℝ) (hs : s.card ≤ (2*C*Q+1)^p)
    (h : ∀ᵐ x ∂ν, ∃ w : ℕ → ↥(paddedDigitVectors (Nat.mul_le_mul_right 2 hvm) s),
      x = digitSeries ρ Subtype.val w) (hd : IsExactDimensional ν β) :
    β ≤ 2*(v : ℝ)*p*Real.log (2*(C : ℝ)*Q+1) / Real.log (1/ρ) := by
  let T := paddedDigitVectors (Nat.mul_le_mul_right 2 hvm) s
  have he : ∀ᵐ x ∂ν, ∃ w : ℕ → ↥T, x = digitSeries ρ Subtype.val w := h
  have hb := digit_series_dimension hρ (Subtype.val : ↥T → Fin (m*2) → ℝ) he hd
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg ((one_lt_div hρ.1).mpr hρ.2).le)
  obtain ⟨_,w,_⟩ := he.exists
  have hpos : 0 < Fintype.card ↥T := Fintype.card_pos_iff.mpr ⟨w 0⟩
  have hc : Fintype.card ↥T ≤ ((2*C*Q+1)^p)^(2*v) := by
    rw [Fintype.card_coe]
    dsimp only [T]
    simpa only [Nat.mul_comm v 2] using
      (paddedDigitVectors_card (Nat.mul_le_mul_right 2 hvm) s).trans (Nat.pow_le_pow_left hs (v*2))
  have hh := Real.log_le_log (show (0 : ℝ) < Fintype.card ↥T by exact_mod_cast hpos) (Nat.cast_le.mpr hc)
  push_cast at hh
  rw [Real.log_pow,Real.log_pow] at hh
  push_cast at hh
  exact hh.trans_eq (by ring)

/-- Scalar finite-alphabet contractive digit laws have compact support. -/
theorem scalar_digitLaw_compact {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] (p : Measure α) [IsProbabilityMeasure p]
    (ρ : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (d : α → ℝ) :
    IsCompact (digitLaw p ρ d).support := by
  let D : α → Fin 1 → ℝ := fun a _ => d a
  let ν := vectorDigitLaw p ρ D
  haveI : IsProbabilityMeasure ν := vectorDigitLaw_probability p ρ hρ D
  have hc : IsCompact ν.support := vectorDigitLaw_compact p ρ hρ D
  have heq : ν.map (fun x => x 0) = digitLaw p ρ d := by
    unfold ν vectorDigitLaw digitLaw
    rw [Measure.map_map (by fun_prop) (vectorDigitSeries_measurable ρ hρ D)]
    rfl
  rw [← heq]
  exact compact_map_signal hc ν.support_mem_ae (continuous_apply 0)

/-- A fixed scalar law and finite-digit interference yield every rate below
its strictly feasible edge dimension. -/
theorem edge_rate_fixed_gap {K M N a u m : ℕ} (Hc : CrossArray K M N)
    (Φ : Fin K → Fin m → Fin N → ℂ) (Ψ : Fin K → Fin (a+u) → Fin M → ℂ)
    (hΦ : ∀ j i k, ∑ z, star (Φ j i z) * Φ j k z = if i = k then (1 : ℂ) else 0)
    (hΨ : ∀ j i k, ∑ z, star (Ψ j i z) * Ψ j k z = if i = k then (1 : ℂ) else 0)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : IsCompact ν.support)
    (τ t : ℝ) (hτ : IsExactDimensional (edgeScalarVectorLaw ν) τ) (htτ : t ≤ τ)
    (β : Fin K → ℝ)
    (hβ : ∀ j, IsExactDimensional (frameInterference Hc j (Φ j) Ψ
      (fun _ => edgeInput ν a u)) (β j))
    (hcap : ∀ j, 2*(a : ℝ)+2*(u : ℝ)*t+β j < 2*(m : ℝ))
    (d : ℝ) (hd : 0 ≤ d) (hinput : d < (a : ℝ) + (u : ℝ)*t) :
    ∀ᵐ Hd : DirectArray K M N ∂volume, ∀ᶠ P : ℝ in atTop,
      symmetricRate ((splitChannel K M N).symm (Hc,Hd)) P d := by
  let η : Fin K → Measure (Fin ((a+u)*2) → ℝ) := fun _ => edgeInput ν a u
  haveI : ∀ i, IsProbabilityMeasure (η i) := fun _ => inferInstance
  have hηc : ∀ i, IsCompact (η i).support := fun _ => edgeInput_compact ν hν a u
  have hηd : ∀ i, IsExactDimensional (η i) (2*(a : ℝ)+2*(u : ℝ)*τ) :=
    fun _ => edgeInput_exact ν hτ a u
  have hβ0 (j : Fin K) : 0 ≤ β j := exactDimension_nonneg (hβ j)
  have hu : 0 ≤ (u : ℝ) := Nat.cast_nonneg _
  have hgapinput : 2*d < 2*(a : ℝ)+2*(u : ℝ)*τ := by nlinarith
  have hgapcap (j : Fin K) : 2*d+β j < 2*(m : ℝ) := by linarith [hcap j]
  let γ : Fin K → ℝ := fun j => (2*d + β j + min (2*(m : ℝ)) (2*a + 2*u*τ + β j)) / 2
  have hgapmin (j : Fin K) : 2*d + β j < min (2*(m : ℝ)) (2*a+2*u*τ+β j) :=
    lt_min (hgapcap j) (by linarith [hgapinput])
  apply ae_frame_rate Hc Φ Ψ η (fun _ => 2*(a : ℝ)+2*(u : ℝ)*τ) β γ hηc hηd hΦ hΨ hβ
  · intro j
    dsimp [γ]
    linarith [hβ0 j, hgapmin j]
  · intro j
    dsimp [γ]
    have := min_le_right (2*(m : ℝ)) (2*a+2*u*τ+β j)
    linarith [hgapmin j]
  · intro j
    dsimp [γ]
    have := min_le_left (2*(m : ℝ)) (2*a+2*u*τ+β j)
    linarith [hgapmin j]
  · exact hd
  · intro j
    dsimp [γ]
    linarith [hgapmin j]

/-- Edge achievability for orthonormal frames, assuming the physical
interference has the specified finite-digit expansion and exact dimension. -/
theorem edge_rate_from_digit_interference {K M N a u v m r : ℕ}
    (Hc : CrossArray K M N) (Φ : Fin K → Fin m → Fin N → ℂ)
    (Ψ : Fin K → Fin (a+u) → Fin M → ℂ)
    (hΦ : ∀ j i k, ∑ z, star (Φ j i z) * Φ j k z = if i = k then (1 : ℂ) else 0)
    (hΨ : ∀ j i k, ∑ z, star (Ψ j i z) * Ψ j k z = if i = k then (1 : ℂ) else 0)
    (e : Fin r → ℝ) (n₀ : ℕ) (hvm : v ≤ m) (hu : 0 < u)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hm : (m : ℝ) = a + θ * (u + v))
    (hoch : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A)
    (feng : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], FengHuScalar ↥A)
    (hinter : ∀ (l Q : ℕ) (b : Basis (Fin (gainDimension e l)) ℚ (gainSpan e l))
      (ρ : ℝ), 2 ≤ Q → (∀ i, (b i : ℝ) ∈ gainMonomials e l) → ρ ∈ Ioo (0 : ℝ) 1 →
      ∀ j : Fin K, ∃ β : ℝ,
        IsExactDimensional (frameInterference Hc j (Φ j) Ψ
          (fun _ => edgeInput (alphabetLaw (gainDigits b Q) ρ) a u)) β ∧
        ∀ᵐ x ∂(frameInterference Hc j (Φ j) Ψ
          (fun _ => edgeInput (alphabetLaw (gainDigits b Q) ρ) a u)),
          ∃ w : ℕ → ↥(paddedDigitVectors (Nat.mul_le_mul_right 2 hvm) (signedGainDigitSums e b n₀ Q)),
            x = digitSeries ρ Subtype.val w) :
    ∀ᵐ Hd : DirectArray K M N ∂volume, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ P : ℝ in atTop, symmetricRate ((splitChannel K M N).symm (Hc,Hd)) P
        ((a : ℝ) + θ * u - ε) := by
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu
  have hvR : 0 ≤ (v : ℝ) := Nat.cast_nonneg _
  have hd : 0 < (a : ℝ) + θ * u := by positivity
  apply vertex_common_direct_sections Hc hd
  intro d hd0 hdd
  let ε := min (θ / 2) (((a : ℝ) + θ * u - d) / (2 * u))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεθ : ε < θ := by dsimp [ε]; have := min_le_left (θ/2) (((a : ℝ) + θ*u-d)/(2*u)); linarith
  have hrate : d < (a : ℝ) + (θ-ε) * u := by
    have he := min_le_right (θ/2) (((a : ℝ) + θ*u-d)/(2*u))
    change ε ≤ _ at he
    have he' := (le_div_iff₀ (by positivity : 0 < 2*(u : ℝ))).mp he
    nlinarith
  obtain ⟨l,Q,C,b,ρ,t,hQ,hb,hcard,hρ,htlo,hthi,hteq,hdim,hslope⟩ :=
    edge_parameters e n₀ (u := (u : ℝ)) (v := (v : ℝ)) (a := (a : ℝ)) (θ := θ) (ε := ε)
      huR hvR hθ1 hε hεθ hoch
  let S := gainDigits b Q
  have hS : 1 < S.card := by
    dsimp [S]
    rw [gainDigits_card]
    exact one_lt_pow₀ (by omega) (gainDimension_pos e l).ne'
  letI : Nonempty ↥S := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by omega))
  let p : Measure ↥S := Measure.uniformOfFinset Finset.univ
  letI : IsProbabilityMeasure p := (uniform_digit_entropy (α := ↥S)).1
  let ν := alphabetLaw S ρ
  haveI : IsProbabilityMeasure ν := digitLaw_probability p ρ hρ Subtype.val
  have hνc : IsCompact ν.support := scalar_digitLaw_compact p ρ hρ Subtype.val
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨τ,hτ,hτt⟩ := scalar_digit_exact_lower (feng S) p ρ hρ Subtype.val t ht0 (by
    change ENNReal.ofReal t ≤ lowerHausdorffDim (alphabetLaw (gainDigits b Q) ρ)
    rw [hdim])
  choose β hβ hβdigits using hinter l Q b ρ hQ hb hρ
  have hβupper (j : Fin K) : β j ≤ 2*(v : ℝ)*gainDimension e (l+1)*
      Real.log (2*(C : ℝ)*Q+1) / Real.log (1/ρ) :=
    padded_interference_dimension hvm hρ _ hcard (hβdigits j) (hβ j)
  have hcapacity (j : Fin K) : 2*(a : ℝ)+2*(u : ℝ)*t+β j < 2*(m : ℝ) := by
    rw [hm]
    exact hslope (β j) (hβupper j)
  apply edge_rate_fixed_gap Hc Φ Ψ hΦ hΨ ν hνc τ t hτ hτt β hβ hcapacity d hd0
  nlinarith

open Lean in
run_cmd do
  for decl in #[``padded_interference_dimension, ``scalar_digitLaw_compact, ``edge_rate_fixed_gap, ``edge_rate_from_digit_interference] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof

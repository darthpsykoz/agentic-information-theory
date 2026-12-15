import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeIntegerSegments

/-! Convex unit slopes and attainability of strict slope changes. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module
open scoped Classical BigOperators

def envelopeUnitSlope (K M N i : ℕ) : ℝ :=
  envelope K M N (i+1 : ℕ) - envelope K M N i

/-- Convexity makes adjacent unit-interval slopes nondecreasing. -/
theorem envelope_unit_slope_mono {K M N : ℕ} (hM : 0 < M) (i : ℕ) (hi : i+2 ≤ M) :
    envelopeUnitSlope K M N i ≤ envelopeUnitSlope K M N (i+1) := by
  have hi0 : (i : ℝ) ∈ Set.Icc (0 : ℝ) (M : ℝ) := ⟨by positivity, by exact_mod_cast (show i ≤ M by omega)⟩
  have hi2 : ((i+2 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) (M : ℝ) := ⟨by positivity, by exact_mod_cast hi⟩
  have hh := (envelope_convex (K := K) (N := N) hM).slope_mono_adjacent hi0 hi2
    (show (i : ℝ) < ((i+1 : ℕ) : ℝ) by push_cast; linarith)
    (show ((i+1 : ℕ) : ℝ) < ((i+2 : ℕ) : ℝ) by push_cast; linarith)
  unfold envelopeUnitSlope
  push_cast at hh ⊢
  norm_num at hh
  ring_nf at hh ⊢
  linarith

/-- A strict change between two unit slopes is an attainable envelope
vertex. -/
theorem envelope_strict_unit_change_attainable {K M N : ℕ}
    (hK : 2 ≤ K) (hM : 0 < M) (i : ℕ) (hi : i+2 ≤ M)
    (hstrict : envelopeUnitSlope K M N i < envelopeUnitSlope K M N (i+1)) :
    ∃ p : DimensionPair M N, Attainable K M N p ∧
      p.1.val = i+1 ∧ (p.2.val : ℝ) = envelope K M N (i+1 : ℕ) := by
  have hx : (((i+1 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) (M : ℝ) :=
    ⟨by positivity, by exact_mod_cast (show i+1 ≤ M by omega)⟩
  have hv : ¬ ∃ a b s c : ℝ, a < ((i+1 : ℕ) : ℝ) ∧ ((i+1 : ℕ) : ℝ) < b ∧
      Set.Icc a b ⊆ Set.Icc (0 : ℝ) (M : ℝ) ∧
      ∀ z ∈ Set.Icc a b, envelope K M N z = s*z+c := by
    rintro ⟨a,b,s,c,ha,hb,hsub,hline⟩
    let x : ℝ := (i+1 : ℕ)
    let δ : ℝ := min (1/2) (min ((x-a)/2) ((b-x)/2))
    have ha' : a < x := ha
    have hb' : x < b := hb
    have hd : 0 < δ := by dsimp [δ]; positivity
    have hd1 : δ ≤ 1/2 := min_le_left _ _
    have hda : δ ≤ (x-a)/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hdb : δ ≤ (b-x)/2 := (min_le_right _ _).trans (min_le_right _ _)
    have hz0 : x ∈ Set.Icc a b := ⟨le_of_lt ha', le_of_lt hb'⟩
    have hzl : x-δ ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have hzr : x+δ ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have hl : x-δ ∈ Set.Icc (i : ℝ) ((i+1 : ℕ) : ℝ) := by dsimp [x]; push_cast; constructor <;> linarith
    have hr : x+δ ∈ Set.Icc ((i+1 : ℕ) : ℝ) ((i+2 : ℕ) : ℝ) := by dsimp [x]; push_cast; constructor <;> linarith
    have hleft := envelope_affine_unit_interval (N := N) hK hM i (by omega) (x-δ) hl
    have hright := envelope_affine_unit_interval (N := N) hK hM (i+1) (by omega) (x+δ) hr
    have h0 := hline x hz0
    have h1 := hline (x-δ) hzl
    have h2 := hline (x+δ) hzr
    unfold envelopeUnitSlope at hstrict
    dsimp [x] at *
    push_cast at *
    nlinarith
  obtain ⟨p,hp,hx',hy⟩ := envelope_vertices_attainable (N := N) hK hM hx hv
  refine ⟨p,hp,?_,hy⟩
  exact_mod_cast hx'

open Lean in
run_cmd do
  for decl in #[``envelope_unit_slope_mono, ``envelope_strict_unit_change_attainable] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof

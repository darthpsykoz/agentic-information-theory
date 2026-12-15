import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeBasics

/-! Integer-grid affine segments of the achievable dimension envelope. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module
open scoped Classical BigOperators

/-- Since all attainable abscissae are integers, every unit interval of the
convex envelope lies in one affine piece. -/
theorem envelope_affine_unit_interval {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M)
    (i : ℕ) (hi : i < M) :
    ∀ z ∈ Set.Icc (i : ℝ) (i+1 : ℕ),
      envelope K M N z = envelope K M N i +
        (envelope K M N (i+1 : ℕ) - envelope K M N i) * (z-i) := by
  let x : ℝ := (i : ℝ) + 1/2
  have hx : x ∈ Set.Icc (0 : ℝ) M := by
    constructor
    · dsimp [x]; positivity
    · dsimp [x]
      have h : ((i+1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hi
      push_cast at h
      linarith
  obtain ⟨p,q,hp,hq,hpx,hxq,hline⟩ := envelope_piecewise_linear (N := N) hK hM hx
  have hpa : p.1.val ≤ i := by
    have h : (p.1.val : ℝ) < (i+1 : ℕ) := by dsimp [x] at hpx; push_cast; linarith
    have h' : p.1.val < i + 1 := by exact_mod_cast h
    omega
  have hqb : i+1 ≤ q.1.val := by
    have h : (i : ℝ) < q.1.val := by dsimp [x] at hxq; linarith
    have h' : i < q.1.val := by exact_mod_cast h
    omega
  let a : ℝ := p.1.val
  let b : ℝ := q.1.val
  let c : ℝ := p.2.val
  let d : ℝ := q.2.val
  have ha : a ≤ i := by dsimp [a]; exact_mod_cast hpa
  have hb : ((i+1 : ℕ) : ℝ) ≤ b := by dsimp [b]; exact_mod_cast hqb
  have hab : 0 < b-a := by push_cast at hb; linarith
  let slope := (d-c)/(b-a)
  have hval (z : ℝ) (hz : z ∈ Set.Icc a b) :
      envelope K M N z = c + slope*(z-a) := by
    let t : ℝ := (z-a)/(b-a)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hz.1) hab.le, (div_le_one hab).mpr (by linarith [hz.2])⟩
    have hz' : (1-t)*a+t*b = z := by dsimp [t]; field_simp [hab.ne']; ring
    have hh := hline t ht
    change envelope K M N ((1-t)*a+t*b) = (1-t)*c+t*d at hh
    rw [hz'] at hh
    rw [hh]
    dsimp [slope,t]
    field_simp [hab.ne']
    ring
  intro z hz
  have hi1 : (i : ℝ) ∈ Set.Icc a b := ⟨ha, by push_cast at hb; linarith⟩
  have hi2 : ((i+1 : ℕ) : ℝ) ∈ Set.Icc a b := ⟨by push_cast; linarith, hb⟩
  have hz' : z ∈ Set.Icc a b := ⟨ha.trans hz.1, hz.2.trans hb⟩
  rw [hval z hz', hval (i : ℝ) hi1, hval ((i+1 : ℕ) : ℝ) hi2]
  push_cast
  ring

open Lean in
run_cmd do
  for decl in #[``envelope_affine_unit_interval] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof

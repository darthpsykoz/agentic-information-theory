import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.AsymmetricDominance
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.AsymmetricEqualization
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.AsymmetricGraphConverse
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.AsymmetricGraphLimit
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.AsymmetricOperationalBound
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.AsymmetricOperationalWitness
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.CloudPacking
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.Composition
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.ConditionalExtraction
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.DensityProfile
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.DistributedHashing
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.EntropyAffinity
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphBucketing
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphChannel
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphChannelConverse
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphRelaxation
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GrayWynerDirect
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.KornerMartonDirect
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.MoreCapableDefect
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.MoreCapableTensorization
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.OperationalSeparation
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.PairSuperpositionPacking
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.ProjectiveAffineCode
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.ProjectiveInterpolation
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.ProjectivePlane
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.ProjectiveTableLower
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.RandomGraphExistence
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.RandomGraphLimit
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.RateMatching
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.RegionBounds
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.SeparationExtrema
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.SpectralLimits
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.StabilityConverse
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.StabilityGamma
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.SuperpositionAchievability
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.SuperpositionCardinality
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.ThreePhaseOperational
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.TwoPhaseExtraction
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.TwoPhaseOperational
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.VirtualExtraction

/-!
# Gray–Wyner separation for correlated sources over broadcast channels

The operational constructions use the same memoryless codes and joint error event as
`CorrelatedSourcesOverBc`. The entropy optimization, graph channel counting converse,
density profile and projective-plane bounds are developed in the support modules.
-/

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

open InfoTheory.Problems.CorrelatedSourcesOverBc

/-- The incidence graph of a projective plane has joint transmission ratio one. -/
theorem optimalBcTransmissionRatio_projectivePlane (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hq : 2 ≤ Fintype.card F) :
    ∃ hG : (ProjectivePlane.edges F).Nonempty,
      optimalBcTransmissionRatio (edgeSource (ProjectivePlane.edges F) hG)
        (graphChannel (ProjectivePlane.edges F)) = 1 := by
  have hG : 2 ≤ (ProjectivePlane.edges F).card := by
    rw [ProjectivePlane.card_edges]
    have hle : 2 ≤ Fintype.card F ^ 2 + Fintype.card F + 1 := by omega
    calc
      2 ≤ (Fintype.card F ^ 2 + Fintype.card F + 1) * 1 := by simpa using hle
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  exact ⟨Finset.card_pos.mp (by omega), optimalBcTransmissionRatio_graph _ hG⟩

/-- The minimizer condition expressed in terms of the marginal and joint entropies. -/
theorem factors_eq_constant_iff_marginal {i a b : ℝ}
    (hi : 0 ≤ i) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < i + a + b) :
    max (privateFactor i a b) (jointFactor i a b) = separationConstant ↔
      i + a = i + b ∧ i + a + b = (3 - Real.sqrt 2) * (i + a) := by
  rw [(separationConstant_le_max hi ha hb hh).2]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    linear_combination i * hs
  · rintro ⟨he, hrate⟩
    have hab : a = b := by linarith
    have hs₁ : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hz : (Real.sqrt 2 - 1) * (a - Real.sqrt 2 * i) = 0 := by
      rw [← hab] at hrate
      linear_combination hrate - i * hs
    have ha' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs₁.ne'))
    exact ⟨ha', hab.symm.trans ha'⟩

/-- The two LP values and the existing private and joint factors agree on the diagonal. -/
theorem asymmetricLp_diagonal_factors {h : LPEntropies} (hh : h.InOpenCone) (he : h.h₁ = h.h₂) :
    let t := h.h₁₂ / h.h₁
    kappaLP h = hanLP h ∧
    hanLP h = max (privateFactor h.i h.a h.b) (jointFactor h.i h.a h.b) ∧
    max (privateFactor h.i h.a h.b) (jointFactor h.i h.a h.b) =
      max (t/2) ((t^2-4*t+7)/4) := by
  let t := h.h₁₂ / h.h₁
  have hc := h.h₁_pos hh
  have hprod : t * h.h₁ = h.h₁₂ := div_mul_cancel₀ _ hc.ne'
  have ha : h.a = (t-1)*h.h₁ := by
    unfold LPEntropies.a
    linarith
  have hb : h.b = (t-1)*h.h₁ := by
    unfold LPEntropies.b
    linarith
  have hi : h.i = (2-t)*h.h₁ := by
    unfold LPEntropies.i
    linarith
  have ht : t ∈ Set.Icc (1 : ℝ) 2 := by
    have ha' := hh.1
    have hi' := hh.2.2
    rw [ha] at ha'
    rw [hi] at hi'
    exact ⟨by nlinarith [nonneg_of_mul_nonneg_left ha'.le hc],
      by nlinarith [nonneg_of_mul_nonneg_left hi'.le hc]⟩
  have hf : max (privateFactor h.i h.a h.b) (jointFactor h.i h.a h.b) =
      max (t/2) ((t^2-4*t+7)/4) := by
    rw [ha, hb, hi]
    exact equalMarginalFactors hc ht
  exact ⟨asymmetricLp_equalization hh, (asymmetricLp_diagonal hh he).2.trans hf.symm, hf⟩


/-- The two original separation factors are feasible objective values, giving the
LP-only comparison in Theorem 4(1). -/
theorem asymmetricLp_ge_factors {h : LPEntropies} (hh : h.InOpenCone) :
    max (privateFactor h.i h.a h.b) (jointFactor h.i h.a h.b) ≤ kappaLP h := by
  let a := h.a
  let b := h.b
  let I := h.i
  let x := h.h₁
  let y := h.h₂
  let z := h.h₁₂
  let d := a+b
  have ha : 0 < a := hh.1
  have hb : 0 < b := hh.2.1
  have hI : 0 < I := hh.2.2
  have hx : 0 < x := h.h₁_pos hh
  have hy : 0 < y := h.h₂_pos hh
  have hz : 0 < z := h.h₁₂_pos hh
  have hd : 0 < d := add_pos ha hb
  have hx' : x = I+a := by dsimp [x, I, a, LPEntropies.i, LPEntropies.a]; ring
  have hy' : y = I+b := by dsimp [y, I, b, LPEntropies.i, LPEntropies.b]; ring
  have hz' : z = I+a+b := by dsimp [z, I, a, b, LPEntropies.i, LPEntropies.a, LPEntropies.b]; ring
  have hzxy : z ≤ x+y := by linarith
  have hpriv : privateFactor h.i h.a h.b ∈ hanObjectives h := by
    let p := z/(x+y)
    have hp : 0 ≤ p := div_nonneg hz.le (add_nonneg hx.le hy.le)
    have hp₁ : p ≤ 1 := (div_le_one (add_pos hx hy)).mpr hzxy
    have hpx : p*x ≤ x := mul_le_of_le_one_left hx.le hp₁
    have hpy : p*y ≤ y := mul_le_of_le_one_left hy.le hp₁
    have hpsum : p*x+p*y = z := by
      rw [← mul_add]
      exact div_mul_cancel₀ _ (add_pos hx hy).ne'
    refine ⟨![p,0,0,0], ![1,0,0,0], ?_, ?_⟩
    · simp [HanFeasible, lpSimplex, lpObjective, lpReceiver1, lpReceiver2, lpJoint,
        lpDemand0, lpDemand1, lpDemand2, Fin.forall_fin_succ, x, y, z, hp, hpx, hpy, hpsum]
    · suffices privateFactor I a b = p by simpa [lpObjective] using this
      unfold privateFactor
      dsimp [p]
      rw [hx', hy', hz']
      congr 1
      ring
  have hjoint : jointFactor h.i h.a h.b ∈ hanObjectives h := by
    let α₀ := a^2*b^2/(x*y*d^2)
    let α₁ := b/d-α₀*y/b
    let α₂ := a/d-α₀*x/a
    have hα₀ : 0 ≤ α₀ := by positivity
    have hα₁ : 0 ≤ α₁ := by
      have h : α₁ = b/d*(1-a^2/(x*d)) := by
        dsimp [α₁, α₀]
        field_simp [hx.ne',hy.ne',hb.ne',hd.ne']
      rw [h]
      refine mul_nonneg (div_nonneg hb.le hd.le) (sub_nonneg.mpr ?_)
      apply (div_le_one (mul_pos hx hd)).mpr
      have hd' : a ≤ d := le_add_of_nonneg_right hb.le
      calc
        a^2 = a*a := by ring
        _ ≤ x*d := mul_le_mul (by linarith) hd' ha.le hx.le
    have hα₂ : 0 ≤ α₂ := by
      have h : α₂ = a/d*(1-b^2/(y*d)) := by
        dsimp [α₂, α₀]
        field_simp [hx.ne',hy.ne',ha.ne',hd.ne']
      rw [h]
      refine mul_nonneg (div_nonneg ha.le hd.le) (sub_nonneg.mpr ?_)
      apply (div_le_one (mul_pos hy hd)).mpr
      have hd' : b ≤ d := le_add_of_nonneg_left ha.le
      calc
        b^2 = b*b := by ring
        _ ≤ y*d := mul_le_mul (by linarith) hd' hb.le hy.le
    have hsum : b/d+a/d = 1 := by
      rw [← add_div, add_comm b a]
      exact div_self hd.ne'
    have h0 : α₁*x+α₂*y = I+a*b/d := by
      dsimp [α₁, α₂, α₀]
      rw [hx',hy']
      field_simp [(by linarith : I+a ≠ 0), (by linarith : I+b ≠ 0),
        ha.ne',hb.ne',hd.ne']
      dsimp [d]
      ring
    have h1 : α₀*x+α₂*a = a*a/d := by
      dsimp [α₂]
      field_simp [ha.ne',hd.ne']
      ring
    have h2 : α₀*y+α₁*b = b*b/d := by
      dsimp [α₁]
      field_simp [hb.ne',hd.ne']
      ring
    have r1 : x-a/d*a = I+a*b/d := by rw [hx']; field_simp [hd.ne']; dsimp [d]; ring
    have r2 : y-b/d*b = I+a*b/d := by rw [hy']; field_simp [hd.ne']; dsimp [d]; ring
    refine ⟨![α₀,α₁,α₂,0], ![0,b/d,a/d,0], ?_, ?_⟩
    · refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · intro j
        fin_cases j
        · exact hα₀
        · exact hα₁
        · exact hα₂
        · exact le_rfl
      · intro j
        fin_cases j
        · exact le_rfl
        · exact div_nonneg hb.le hd.le
        · exact div_nonneg ha.le hd.le
        · exact le_rfl
      · change 0+b/d+a/d+0 = 1
        simpa using hsum
      · have hr : min (x-a/d*a) (y-b/d*b) = I+a*b/d := by rw [r1,r2,min_self]
        have hs₁ : a*b/d + a*a/d = a := by
          rw [← add_div, div_eq_iff hd.ne']
          dsimp [d]
          ring
        have hs₂ : a*b/d + b*b/d = b := by
          rw [← add_div, div_eq_iff hd.ne']
          dsimp [d]
          ring
        have hE : b/d*b+a/d*a = a*a/d+b*b/d := by ring
        change α₁*x+α₂*y+0*z ≤ min (x-0*x-a/d*a) (y-0*y-b/d*b) ∧
          (α₁*x+α₂*y+0*z)+(α₀*x+α₂*a) ≤ x ∧
          (α₁*x+α₂*y+0*z)+(α₀*y+α₁*b) ≤ y ∧
          (α₁*x+α₂*y+0*z)+(α₀*x+α₂*a)+(α₀*y+α₁*b) ≤
            min (x-0*x-a/d*a) (y-0*y-b/d*b)+(0*z+b/d*b+a/d*a)
        simp only [zero_mul, sub_zero, add_zero, zero_add, h0, h1, h2, hr, hE]
        exact ⟨le_rfl, by linarith, by linarith, by linarith⟩
    · suffices jointFactor I a b = α₀+α₁+α₂ by simpa [lpObjective] using this
      simp only [jointFactor, ha.ne', hb.ne', or_self, ite_false]
      dsimp [α₀, α₁, α₂]
      rw [hx',hy']
      field_simp [(by linarith : I+a ≠ 0), (by linarith : I+b ≠ 0),
        ha.ne',hb.ne',hd.ne',show a+b ≠ 0 from hd.ne']
      dsimp [d]
      ring
  have hg := (asymmetricLp_attained hh).2.2
  rw [asymmetricLp_equalization hh]
  exact max_le (hg hpriv) (hg hjoint)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf (privateToUserName? name |>.getD name) && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The correlated-source broadcast separation axiom guard found no theorems."
  logInfo m!"Correlated-source broadcast separation axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

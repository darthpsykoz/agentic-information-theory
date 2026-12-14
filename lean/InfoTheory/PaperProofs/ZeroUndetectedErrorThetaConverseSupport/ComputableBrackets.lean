import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ActiveRows
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.RationalDensity
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Lattice

/-! Convergence of the rational primal and dual brackets used by the theta algorithm. -/

open scoped BigOperators Classical Topology
open Filter

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V]

/-- Real diagonal weight of a rational theta certificate. -/
def rationalThetaDiagonal (C : Matrix (Option V) (Option V) ℚ) (v : V) : ℝ :=
  C (some v) (some v)

private theorem rat_objective_approx (G : SimpleGraph V) (f : (V → ℝ) → ℝ)
    {u : V → ℝ} (hu : InThetaBody G u) (hf : ContinuousAt f u) {η : ℝ} (hη : 0 < η) :
    ∃ C : Matrix (Option V) (Option V) ℚ,
      ThetaMatrix G (C.map fun r => (r : ℝ)) ∧ (C.map fun r => (r : ℝ)).PosDef ∧
        |f (rationalThetaDiagonal C) - f u| < η := by
  obtain ⟨A,hA,hdiag⟩ := hu
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.1 hf η hη
  obtain ⟨C,hC,hPD,hCclose⟩ := rational_thetaMatrix_dense G hA hδ
  refine ⟨C,hC,hPD,?_⟩
  have hd : dist (rationalThetaDiagonal C) u < δ := by
    apply (dist_pi_lt_iff hδ).2
    intro i
    rw [Real.dist_eq,← hdiag i]
    exact hCclose (some i) (some i)
  simpa only [Real.dist_eq] using hnear hd

private theorem continuousAt_witnessCost (W : DMC X Y) [Nonempty X] {w : Supp W → ℝ}
    (hw : ∀ v, 0 < w v) : ContinuousAt (witnessCost W) w := by
  have hrow (x : X) : ContinuousAt (fun u => rowCost W u x) w := by
    unfold rowCost
    apply tendsto_finsetSum
    intro y hy
    by_cases h : 0 < W.trans x y
    · simp only [logLikelihood,log2,supportWeight_of_pos _ h]
      let v : Supp W := ⟨(x,y),h⟩
      have heval : ContinuousAt (fun u : Supp W → ℝ => u v) w := continuousAt_apply v w
      have hquot : ContinuousAt (fun u : Supp W → ℝ => W.trans x y / u v) w :=
        continuousAt_const.div heval (hw v).ne'
      have hlog : ContinuousAt (fun u : Supp W → ℝ => Real.log (W.trans x y / u v)) w :=
        ContinuousAt.comp' (f := fun u : Supp W → ℝ => W.trans x y / u v) (g := Real.log)
          (Real.continuousAt_log (div_pos h (hw v)).ne') hquot
      exact continuousAt_const.mul (hlog.div_const _)
    · simp only [logLikelihood, supportWeight, dif_neg h]
      exact continuousAt_const
  have hmax : witnessCost W = fun u => Finset.univ.sup' Finset.univ_nonempty (rowCost W u) := by
    funext u
    obtain ⟨x,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (rowCost W u)
    apply IsGreatest.csSup_eq
    refine ⟨⟨x,h.symm⟩,fun r hr => ?_⟩
    obtain ⟨z,hz⟩ := hr
    rw [← hz]
    exact Finset.le_sup' (rowCost W u) (Finset.mem_univ z)
  rw [hmax]
  exact ContinuousAt.finset_sup'_apply _ fun i _ => hrow i

private theorem rational_primal_approx (W : DMC X Y) [Nonempty X] {η : ℝ} (hη : 0 < η) :
    ∃ C : Matrix (Option (Supp W)) (Option (Supp W)) ℚ,
      ThetaMatrix (compatGraph W)ᶜ (C.map fun r => (r : ℝ)) ∧ (C.map fun r => (r : ℝ)).PosDef ∧
      thetaCirc W ≤ witnessCost W (rationalThetaDiagonal C) ∧
        witnessCost W (rationalThetaDiagonal C) < thetaCirc W + η := by
  obtain ⟨w,hw,hpos,heq⟩ := thetaCirc_attained W
  obtain ⟨C,hC,hPD,hclose⟩ := rat_objective_approx _ _ hw (continuousAt_witnessCost W hpos) hη
  have hbody : InThetaBody (compatGraph W)ᶜ (rationalThetaDiagonal C) := ⟨_,hC,fun _ => rfl⟩
  have hpos' (p : Supp W) : 0 < rationalThetaDiagonal C p := hPD.diag_pos (i := some p)
  refine ⟨C,hC,hPD,thetaCirc_le_witnessCost W hbody hpos',?_⟩
  rw [heq] at hclose
  linarith [(abs_lt.mp hclose).2]

noncomputable def dualValue (W : DMC X Y) (u : Supp W → ℝ) : ℝ :=
  log2 (∑ x, rowGeom W u x)

private theorem rational_dual_approx (W : DMC X Y) [Nonempty X] {η : ℝ} (hη : 0 < η) :
    ∃ C : Matrix (Option (Supp W)) (Option (Supp W)) ℚ,
      ThetaMatrix (compatGraph W) (C.map fun r => (r : ℝ)) ∧ (C.map fun r => (r : ℝ)).PosDef ∧
      thetaCirc W - η < dualValue W (rationalThetaDiagonal C) ∧
        dualValue W (rationalThetaDiagonal C) ≤ thetaCirc W := by
  obtain ⟨u,hu,hmax,heq⟩ := thetaCircDual_attained W
  have hreal : Continuous (fun v : Supp W → ℝ => ∑ x, rowGeom W v x) :=
    continuous_finsetSum _ fun x _ => continuous_rowGeom W x
  obtain ⟨A,hA,hPD⟩ := exists_posDef_thetaMatrix (compatGraph W)
  let v (x : Supp W) := A (some x) (some x)
  have hv : InThetaBody (compatGraph W) v := ⟨A,hA,fun _ => rfl⟩
  have hpos (p : Supp W) : 0 < v p := hPD.diag_pos
  have hg : 0 < ∑ x, rowGeom W u x :=
    (Finset.sum_pos (fun x _ => rowGeom_pos W hpos x) Finset.univ_nonempty).trans_le (hmax v hv)
  have hcont : ContinuousAt (fun v : Supp W → ℝ => ∑ x, rowGeom W v x) u :=
    hreal.continuousAt
  have hlog : ContinuousAt Real.log (∑ x, rowGeom W u x) := Real.continuousAt_log hg.ne'
  have hlogComp : ContinuousAt (fun v : Supp W → ℝ => Real.log (∑ x, rowGeom W v x)) u :=
    ContinuousAt.comp' (f := fun v : Supp W → ℝ => ∑ x, rowGeom W v x) (g := Real.log) hlog hcont
  have hf : ContinuousAt (dualValue W) u := hlogComp.div_const _
  obtain ⟨C,hC,hCpos,hclose⟩ := rat_objective_approx _ _ hu hf hη
  have hbody : InThetaBody (compatGraph W) (rationalThetaDiagonal C) := ⟨_,hC,fun _ => rfl⟩
  have hpos' (p : Supp W) : 0 < rationalThetaDiagonal C p := hCpos.diag_pos (i := some p)
  have hsum : 0 < ∑ x, rowGeom W (rationalThetaDiagonal C) x :=
    Finset.sum_pos (fun x _ => rowGeom_pos W hpos' x) Finset.univ_nonempty
  have he : dualValue W u = thetaCirc W := by rw [thetaCirc_eq_thetaCircDual W,heq,dualValue]
  refine ⟨C,hC,hCpos,?_,?_⟩
  · rw [he] at hclose
    linarith [(abs_lt.mp hclose).1]
  · rw [← he]
    exact div_le_div_of_nonneg_right (Real.log_le_log hsum (hmax _ hbody))
      (Real.log_nonneg one_le_two)

/-- Arbitrarily narrow rational output brackets with rational positive definite
witness matrices on both sides. This proves the convergence part of the search. -/
theorem rational_thetaCirc_brackets (W : DMC X Y) [Nonempty X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (L U : ℚ) (P D : Matrix (Option (Supp W)) (Option (Supp W)) ℚ),
      ThetaMatrix (compatGraph W)ᶜ (P.map fun r => (r : ℝ)) ∧ (P.map fun r => (r : ℝ)).PosDef ∧
      ThetaMatrix (compatGraph W) (D.map fun r => (r : ℝ)) ∧ (D.map fun r => (r : ℝ)).PosDef ∧
      (L:ℝ) ≤ dualValue W (rationalThetaDiagonal D) ∧
      dualValue W (rationalThetaDiagonal D) ≤ thetaCirc W ∧
      thetaCirc W ≤ witnessCost W (rationalThetaDiagonal P) ∧
      witnessCost W (rationalThetaDiagonal P) ≤ (U:ℝ) ∧ (U:ℝ) - (L:ℝ) < ε := by
  obtain ⟨P,hP,hPD,hPu,hPnear⟩ := rational_primal_approx W (half_pos hε)
  obtain ⟨D,hD,hDP,hDnear,hDl⟩ := rational_dual_approx W (half_pos hε)
  obtain ⟨L,hL₁,hL₂⟩ := exists_rat_btwn hDnear
  obtain ⟨U,hU₁,hU₂⟩ := exists_rat_btwn hPnear
  exact ⟨L,U,P,D,hP,hPD,hD,hDP,hL₂.le,hDl,hPu,hU₁.le,by linarith⟩

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

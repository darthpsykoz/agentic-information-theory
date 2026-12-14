import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Antiblocker
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.StrongSquare

/-! Averaging the theta body over graph automorphisms, and the Paley example. -/

open InfoTheory InfoTheory.Known
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V : Type*} [Fintype V] [Nonempty V]

/-- A uniform optimizer for the actual theta body of a vertex-transitive graph. -/
theorem uniform_vertexTransitive_thetaBody (G : SimpleGraph V) (hG : VertexTransitive G) :
    InThetaBody G (fun _ => lovaszTheta G / (Fintype.card V : ℝ)) := by
  classical
  let A := G ≃g G
  letI : Finite A := Finite.of_injective
    (fun e : A => e.toEquiv) (fun e f he => RelIso.ext fun x => congrArg (fun p : V ≃ V => p x) he)
  letI : Fintype A := Fintype.ofFinite A
  letI : Nonempty A := ⟨RelIso.refl _⟩
  obtain ⟨u,hu,hsum,_⟩ := lovaszTheta_attained G
  let M : ℝ := Fintype.card A
  let N : ℝ := Fintype.card V
  let avg (x : V) : ℝ := M⁻¹ * ∑ e : A, u (e x)
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hWeight : (∑ _e : A, M⁻¹) = 1 := by simp [M,hM.ne']
  have havg : InThetaBody G avg := by
    have hconv := (thetaBody_convex G).sum_mem (t := Finset.univ) (w := fun _ : A => M⁻¹)
      (fun _ _ => (inv_pos.mpr hM).le) hWeight
      (fun e _ => thetaBody_pullback e (fun _ _ => e.map_adj_iff.mpr) hu)
    have heq : (∑ e : A, M⁻¹ • (u ∘ e)) = avg := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        ← Finset.mul_sum, avg]
    rwa [heq] at hconv
  have hSame (x y : V) : avg x = avg y := by
    obtain ⟨e,he⟩ := hG x y
    let E : A ≃ A :=
      { toFun := fun a => e.trans a
        invFun := fun a => e.symm.trans a
        left_inv := fun a => RelIso.ext fun z => by simp
        right_inv := fun a => RelIso.ext fun z => by simp }
    unfold avg
    congr 1
    have hs := Equiv.sum_comp E (fun a : A => u (a x))
    have happly (a : A) : u (E a x) = u (a y) := by
      change u (a (e x)) = u (a y)
      rw [he]
    simpa only [happly] using hs.symm
  have hTotal : (∑ x, avg x) = lovaszTheta G := by
    simp only [avg, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum_e (e : A) : (∑ x : V, u (e x)) = lovaszTheta G :=
      (Equiv.sum_comp e.toEquiv u).trans hsum
    simp [hsum_e, M, hM.ne']
  let x₀ := Classical.arbitrary V
  have hvalue : avg x₀ = lovaszTheta G / N := by
    apply (eq_div_iff hN.ne').mpr
    have hs : (∑ x, avg x) = ∑ _x : V, avg x₀ :=
      Finset.sum_congr rfl fun x _ => hSame x x₀
    rw [hs] at hTotal
    simpa [N, nsmul_eq_mul,mul_comm] using hTotal
  have heq : avg = fun _ => lovaszTheta G / N := by
    funext x
    exact (hSame x x₀).trans hvalue
  rwa [heq] at havg

/-- The exact theta product for a transitive graph, derived by averaging and
antiblocking without a cited premise. -/
theorem lovaszTransitive_verified : LovaszTransitive V := by
  intro G hG
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  obtain ⟨u,hu,hsum_u,hupper_u⟩ := lovaszTheta_attained G
  obtain ⟨v,hv,hsum_v,hupper_v⟩ := lovaszTheta_attained Gᶜ
  have ha := thetaBody_dot_le_one (uniform_vertexTransitive_thetaBody G hG) hv
  change (∑ i, (lovaszTheta G / N) * v i) ≤ 1 at ha
  rw [← Finset.mul_sum,hsum_v,div_mul_eq_mul_div,div_le_iff₀ hN,one_mul] at ha
  have ht : 0 < lovaszTheta G := by
    let x₀ := Classical.arbitrary V
    have hS : InThetaBody G (fun x => if x = x₀ then 1 else 0) := by
      apply thetaBody_indicator
      rintro i j hij rfl rfl
      exact G.irrefl hij
    have h := hupper_u _ hS
    simp at h
    exact zero_lt_one.trans_le h
  have hz : InThetaBody Gᶜ (fun _ => (lovaszTheta G)⁻¹) := by
    apply thetaBody_antiblocker.2
    refine ⟨fun _ => (inv_pos.mpr ht).le, ?_⟩
    intro z hz
    have h := hupper_u z (by simpa using hz)
    simp only [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans_eq (inv_mul_cancel₀ ht.ne')
  have hb := hupper_v _ hz
  have hLow : N ≤ lovaszTheta G * lovaszTheta Gᶜ := by
    have hdiv : N / lovaszTheta G ≤ lovaszTheta Gᶜ := by
      simpa [N,nsmul_eq_mul,div_eq_mul_inv] using hb
    exact (div_le_iff₀ ht).mp hdiv |>.trans_eq (mul_comm _ _)
  exact ha.antisymm hLow

/-- The Paley example in Theorem 3(a) over the actual finite field. -/
theorem paley_shannonCapacity_eq_theta {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) :
    shannonCapacity (paleyGraph K hq) = lovaszTheta (paleyGraph K hq) ∧
      lovaszTheta (paleyGraph K hq) = Real.sqrt (Fintype.card K) := by
  obtain ⟨e⟩ := paleyGraph_self_complementary hq
  have hv := self_complementary_transitive_powers (lovaszTransitive_verified (V := K))
    (paleyGraph_vertexTransitive hq) e
  exact ⟨hv.2.1.trans hv.1.symm,hv.1⟩

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

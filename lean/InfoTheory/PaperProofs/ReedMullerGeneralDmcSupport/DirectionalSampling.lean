import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalDerivative

/-! Counting bad linear frames for a low-weight word and a fixed evaluation point. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Word (m : ℕ) := Point m → ZMod 2

/-- Candidate linear frames for a `t`-dimensional derivative. -/
abbrev DirectionalFrame (m t : ℕ) := Point t →ₗ[ZMod 2] Point m

noncomputable instance directionalFrameFintype (m t : ℕ) : Fintype (DirectionalFrame m t) := by
  classical
  letI : Finite (DirectionalFrame m t) := Finite.of_injective _ (LinearMap.coe_injective :
    Function.Injective (fun L : DirectionalFrame m t => (L : Point t → Point m)))
  exact Fintype.ofFinite _

private theorem card_point (m : ℕ) : Fintype.card (Point m) = 2 ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- The actual Hamming weight of a binary evaluation word. -/
noncomputable def rmWordWeight {m : ℕ} (f : Word m) : ℕ :=
  ((univ : Finset (Point m)).filter (fun x => f x = 1)).card

/-- There are at most `2^(m*t)` candidate frames, by their basis values. -/
theorem directionalFrame_card_le (m t : ℕ) : Fintype.card (DirectionalFrame m t) ≤ 2 ^ (m*t) := by
  classical
  let B := Pi.basisFun (ZMod 2) (Fin t)
  have h := Fintype.card_le_of_injective (fun (L : DirectionalFrame m t) (j : Fin t) => L (B j)) (by
    intro L L' he
    apply B.ext
    exact fun j => congrFun he j)
  rw [Fintype.card_fun, card_point, Fintype.card_fin, ← pow_mul] at h
  exact h

/-- Every wrong derivative vote has a nonzero witness at which the original
word is one. This includes a wrong zero vote from a rank-deficient frame. -/
theorem sampledDerivative_wrong_has_witness {m t : ℕ} (L : DirectionalFrame m t) (f : Word m)
    (x : Point m) (h : sampledDerivative L f x ≠ f x) : ∃ v : Point t, v ≠ 0 ∧ f (x + L v) = 1 := by
  classical
  have hBit (b : ZMod 2) : b ≠ 1 → b = 0 := by decide +revert
  by_cases hL : Function.Injective L
  · by_contra! hn
    apply h
    unfold sampledDerivative
    rw [ite_eq_left hL, sum_eq_single 0]
    · rw [map_zero, add_zero]
    · intro v _ hv
      exact hBit _ (hn v hv)
    · intro h0
      exact False.elim (h0 (mem_univ _))
  · obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hL
    have hk : L (a-b) = 0 := by rw [map_sub, hab, sub_self]
    refine ⟨a-b, sub_ne_zero.mpr hne, ?_⟩
    rw [hk, add_zero]
    unfold sampledDerivative at h
    rw [ite_eq_right hL] at h
    have hc (u : ZMod 2) : 0 ≠ u → u = 1 := by decide +revert
    exact hc _ h

private theorem nonzero_point_has_one {t : ℕ} {v : Point t} (hv : v ≠ 0) : ∃ j, v j = 1 := by
  classical
  by_contra! h
  apply hv
  funext j
  have hc (u : ZMod 2) : u ≠ 1 → u = 0 := by decide +revert
  exact hc _ (h j)

/-- Uniform-fiber estimate for the image of each nonzero vector under a
candidate frame, including a fixed translation of that image. -/
theorem frame_nonzero_eval_weight_count {m t : ℕ} (f : Word m) (x : Point m) (v : Point t) (hv : v ≠ 0) :
    (2 ^ m) * ((univ : Finset (DirectionalFrame m t)).filter (fun L => f (x + L v) = 1)).card ≤
      rmWordWeight f * Fintype.card (DirectionalFrame m t) := by
  classical
  obtain ⟨i, hi⟩ := nonzero_point_has_one hv
  let B := {L : DirectionalFrame m t // f (x + L v) = 1}
  let Y := {y : Point m // f y = 1}
  let S (u : Point m) : DirectionalFrame m t := (LinearMap.proj i).smulRight u
  have hS (u : Point m) : S u v = u := by
    change v i • u = u
    rw [hi, one_smul]
  let e (a : Point m × B) : Y × DirectionalFrame m t :=
    (⟨x + a.2.val v, a.2.property⟩, a.2.val + S (a.1 - (x + a.2.val v)))
  have he (a : Point m × B) : x + (e a).2 v = a.1 := by
    change x + (a.2.val v + S (a.1 - (x + a.2.val v)) v) = a.1
    rw [hS]
    abel
  have hinj : Function.Injective e := by
    intro a b h
    have h₁ : a.1 = b.1 := (he a).symm.trans (congrArg (fun p : Y × DirectionalFrame m t => x + p.2 v) h |>.trans (he b))
    have hY : x + a.2.val v = x + b.2.val v := congrArg (fun p : Y × DirectionalFrame m t => p.1.val) h
    have hFrame : (e a).2 = (e b).2 := congrArg Prod.snd h
    change a.2.val + S (a.1 - (x + a.2.val v)) = b.2.val + S (b.1 - (x + b.2.val v)) at hFrame
    rw [h₁, hY] at hFrame
    exact Prod.ext h₁ (Subtype.ext (add_right_cancel hFrame))
  have hCard := Fintype.card_le_of_injective e hinj
  simpa only [Fintype.card_prod, card_point, B, Y, Fintype.card_subtype, rmWordWeight] using hCard

/-- For `t = ℓ - 3`, the one-point wrong-vote fraction is at most `1/8`.
The cardinal inequality also covers `t = 0`. -/
theorem directional_bad_frame_card_le {m t : ℕ} (f : Word m) (x : Point m) (hM : t+3 ≤ m)
    (hW : rmWordWeight f ≤ 2 ^ (m-(t+3))) :
    8 * ((univ : Finset (DirectionalFrame m t)).filter (fun L => sampledDerivative L f x ≠ f x)).card ≤
      Fintype.card (DirectionalFrame m t) := by
  classical
  let A := DirectionalFrame m t
  let F : Finset A := univ.filter (fun L => sampledDerivative L f x ≠ f x)
  let T : Finset (Point t) := univ.erase 0
  let B (v : Point t) : Finset A := univ.filter (fun L => f (x + L v) = 1)
  have hSub : F ⊆ T.biUnion B := by
    intro L hL
    obtain ⟨v,hv,hv1⟩ := sampledDerivative_wrong_has_witness L f x (mem_filter.mp hL).2
    exact mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hv,mem_univ _⟩, mem_filter.mpr ⟨mem_univ _,hv1⟩⟩
  have hCount (v : Point t) (hv : v ∈ T) := frame_nonzero_eval_weight_count f x v (mem_erase.mp hv).1
  have hT : T.card ≤ 2^t := (card_le_card (erase_subset _ _)).trans_eq (by rw [card_univ, card_point])
  have hP : 8 * 2^t * rmWordWeight f ≤ 2^m := by
    refine (Nat.mul_le_mul_left _ hW).trans_eq ?_
    calc
      _ = 2^(t+3) * 2^(m-(t+3)) := by rw [pow_add]; ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hM]
  change 8 * F.card ≤ Fintype.card A
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^m by positivity)
  calc
    _ = 8 * (2 ^ m * F.card) := by ring
    _ ≤ 8 * (2 ^ m * ∑ v ∈ T, (B v).card) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((card_le_card hSub).trans Finset.card_biUnion_le))
    _ = 8 * ∑ v ∈ T, 2 ^ m * (B v).card := by rw [mul_sum]
    _ ≤ 8 * ∑ _v ∈ T, rmWordWeight f * Fintype.card A := Nat.mul_le_mul_left _ (sum_le_sum hCount)
    _ = 8 * T.card * rmWordWeight f * Fintype.card A := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
      ac_rfl
    _ ≤ 8 * 2^t * rmWordWeight f * Fintype.card A := by gcongr
    _ ≤ _ := Nat.mul_le_mul_right _ hP

run_cmd do
  for result in #[``directionalFrame_card_le, ``sampledDerivative_wrong_has_witness,
      ``frame_nonzero_eval_weight_count, ``directional_bad_frame_card_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc

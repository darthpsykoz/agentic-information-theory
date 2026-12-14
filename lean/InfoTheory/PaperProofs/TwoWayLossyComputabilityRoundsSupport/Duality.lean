import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.UpperLower
import Mathlib.Tactic

/-! The convex separation step for the rate and distortion region. -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Set

abbrev RateDistortionPoint := ℝ × ℝ × ℝ

/-- The lower end of the rate section at the specified distortions. -/
noncomputable def rateSection (C : Set RateDistortionPoint) (D : ℝ × ℝ) : ℝ :=
  sInf {r | (r, D.1, D.2) ∈ C}

/-- The penalized value on the rate and distortion region. -/
noncomputable def penaltyValue (C : Set RateDistortionPoint) (penalty : ℝ × ℝ) : ℝ :=
  sInf ((fun p : RateDistortionPoint => p.1 + penalty.1 * p.2.1 + penalty.2 * p.2.2) '' C)

noncomputable def rateDualValues (C : Set RateDistortionPoint) (D : ℝ × ℝ) : Set ℝ :=
  (fun penalty : ℝ × ℝ => penaltyValue C penalty - (penalty.1 * D.1 + penalty.2 * D.2)) '' Ici 0

private theorem linear_split (f : RateDistortionPoint →L[ℝ] ℝ) (p : RateDistortionPoint) :
    f p = p.1 * f (1, 0, 0) + p.2.1 * f (0, 1, 0) + p.2.2 * f (0, 0, 1) := by
  have hp : p = p.1 • ((1, 0, 0) : RateDistortionPoint) + p.2.1 • ((0, 1, 0) : RateDistortionPoint) +
      p.2.2 • ((0, 0, 1) : RateDistortionPoint) := by
    rcases p with ⟨r, d₁, d₂⟩
    simp
  calc
    f p = f (p.1 • (1, 0, 0) + p.2.1 • (0, 1, 0) + p.2.2 • (0, 0, 1)) := congrArg f hp
    _ = _ := by rw [f.map_add, f.map_add, f.map_smul, f.map_smul, f.map_smul]; rfl

private theorem rateSection_bddBelow {C : Set RateDistortionPoint}
    (hn : ∀ p ∈ C, 0 ≤ p) (D : ℝ × ℝ) : BddBelow {r | (r, D.1, D.2) ∈ C} :=
  ⟨0, fun r hr => (hn (r, D.1, D.2) hr).1⟩

private theorem penaltyValue_bddBelow {C : Set RateDistortionPoint}
    (hn : ∀ p ∈ C, 0 ≤ p) {penalty : ℝ × ℝ} (hl : 0 ≤ penalty) :
    BddBelow ((fun p : RateDistortionPoint => p.1 + penalty.1 * p.2.1 + penalty.2 * p.2.2) '' C) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨hr, h₁, h₂⟩ := hn p hp
  exact add_nonneg (add_nonneg hr (mul_nonneg hl.1 h₁)) (mul_nonneg hl.2 h₂)

/-- Weak and strong duality, including points on either zero-distortion face. -/
theorem rateSection_eq_sSup_dual {C : Set RateDistortionPoint} (hc : IsClosed C)
    (hv : Convex ℝ C) (hu : IsUpperSet C) (hn : ∀ p ∈ C, 0 ≤ p) {c : ℝ}
    (hfull : (c, 0, 0) ∈ C) {D : ℝ × ℝ} (hD : 0 ≤ D) :
    rateSection C D = sSup (rateDualValues C D) := by
  let R := rateSection C D
  have hDmem : (c, D.1, D.2) ∈ C := hu (a := (c,0,0)) ⟨le_rfl, hD⟩ hfull
  have hsec : {r | (r, D.1, D.2) ∈ C}.Nonempty := ⟨c, hDmem⟩
  have hb : BddBelow {r | (r, D.1, D.2) ∈ C} := rateSection_bddBelow hn D
  have hw (penalty : ℝ × ℝ) (hl : 0 ≤ penalty) : penaltyValue C penalty - (penalty.1 * D.1 + penalty.2 * D.2) ≤ R := by
    apply le_csInf hsec
    intro r hr
    have h := csInf_le (penaltyValue_bddBelow hn hl) (mem_image_of_mem
      (fun p : RateDistortionPoint => p.1 + penalty.1 * p.2.1 + penalty.2 * p.2.2) hr)
    change penaltyValue C penalty ≤ r + penalty.1 * D.1 + penalty.2 * D.2 at h
    linarith
  have hdne : (rateDualValues C D).Nonempty :=
    Nonempty.image _ ⟨0, mem_Ici.mpr le_rfl⟩
  have hdb : BddAbove (rateDualValues C D) :=
    ⟨R, fun _ ⟨penalty, hpenalty, he⟩ => he ▸ hw penalty hpenalty⟩
  apply le_antisymm _ (csSup_le hdne fun _ ⟨penalty, hpenalty, he⟩ => he ▸ hw penalty hpenalty)
  apply le_of_forall_lt
  intro t ht
  have hnot : (t, D.1, D.2) ∉ C := fun ht' => ht.not_ge (csInf_le hb ht')
  obtain ⟨f, u, hf, hC⟩ := geometric_hahn_banach_point_closed hv hc hnot
  let α := f (1, 0, 0)
  let μ₁ := f (0, 1, 0)
  let μ₂ := f (0, 0, 1)
  have h₀ : ∀ p ∈ C, u < p.1 * α + p.2.1 * μ₁ + p.2.2 * μ₂ := by
    intro p hp
    simpa only [linear_split f p] using hC p hp
  have hα : 0 ≤ α := by
    by_contra! h
    let k := max 0 ((u - c * α) / α)
    have hk : 0 ≤ k := le_max_left _ _
    have hp : (c+k, 0, 0) ∈ C := hu (a := (c,0,0)) ⟨by linarith, le_rfl⟩ hfull
    have hle : (c+k)*α ≤ u := by
      have hm := mul_le_mul_of_nonpos_right (le_max_right 0 ((u-c*α)/α)) h.le
      rw [div_mul_cancel₀ _ h.ne] at hm
      linarith
    simpa using (h₀ _ hp).not_ge (by simpa using hle)
  have hμ₁ : 0 ≤ μ₁ := by
    by_contra! h
    let k := max 0 ((u - c * α) / μ₁)
    have hp : (c,k,0) ∈ C := hu (a := (c,0,0)) ⟨le_rfl, le_max_left _ _, le_rfl⟩ hfull
    have hm := mul_le_mul_of_nonpos_right (le_max_right 0 ((u-c*α)/μ₁)) h.le
    rw [div_mul_cancel₀ _ h.ne] at hm
    have hc' := h₀ _ hp
    simp only [zero_mul, add_zero] at hc'
    linarith
  have hμ₂ : 0 ≤ μ₂ := by
    by_contra! h
    let k := max 0 ((u - c * α) / μ₂)
    have hp : (c,0,k) ∈ C := hu (a := (c,0,0)) ⟨le_rfl, le_rfl, le_max_left _ _⟩ hfull
    have hm := mul_le_mul_of_nonpos_right (le_max_right 0 ((u-c*α)/μ₂)) h.le
    rw [div_mul_cancel₀ _ h.ne] at hm
    have hc' := h₀ _ hp
    simp only [zero_mul, add_zero] at hc'
    linarith
  rw [linear_split] at hf
  change t * α + D.1 * μ₁ + D.2 * μ₂ < u at hf
  have hα' : 0 < α := by
    by_contra! h
    have he : α = 0 := le_antisymm h hα
    have h1 := h₀ _ hfull
    simp [he] at hf h1
    linarith [mul_nonneg hD.1 hμ₁, mul_nonneg hD.2 hμ₂]
  let penalty : ℝ × ℝ := (μ₁/α, μ₂/α)
  have hpenalty : 0 ≤ penalty := ⟨div_nonneg hμ₁ hα, div_nonneg hμ₂ hα⟩
  have hlower : u/α ≤ penaltyValue C penalty := by
    apply le_csInf (Nonempty.image _ ⟨_,hfull⟩)
    rintro _ ⟨p, hp, rfl⟩
    apply (div_le_iff₀ hα').mpr
    dsimp [penalty]
    simp only [add_mul, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hα'.ne']
    linarith [h₀ p hp]
  have ht' : t < penaltyValue C penalty - (penalty.1 * D.1 + penalty.2 * D.2) := by
    have h : t + (penalty.1 * D.1 + penalty.2 * D.2) < u/α := by
      apply (lt_div_iff₀ hα').mpr
      dsimp [penalty]
      simp only [add_mul, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hα'.ne']
      linarith
    linarith
  exact ht'.trans_le (le_csSup hdb (mem_image_of_mem _ hpenalty))

/-- The closed upward region determined by the cost triples of the trees. -/
def protocolRegion (S : Set RateDistortionPoint) : Set RateDistortionPoint :=
  closure (upperClosure S : Set RateDistortionPoint)

private theorem subset_protocolRegion (S : Set RateDistortionPoint) : S ⊆ protocolRegion S :=
  subset_upperClosure.trans subset_closure

private theorem protocolRegion_nonneg {S : Set RateDistortionPoint} (hn : ∀ p ∈ S, 0 ≤ p) :
    ∀ p ∈ protocolRegion S, 0 ≤ p := by
  change protocolRegion S ⊆ Ici 0
  apply closure_minimal _ isClosed_Ici
  intro p hp
  obtain ⟨z,hz,hzp⟩ := mem_upperClosure.mp hp
  exact (hn z hz).trans hzp

/-- A nonnegative penalty has the same infimum on tree costs and the closed upward region. -/
theorem penaltyValue_protocolRegion {S : Set RateDistortionPoint} (hne : S.Nonempty)
    (hn : ∀ p ∈ S, 0 ≤ p) {penalty : ℝ × ℝ} (hp : 0 ≤ penalty) :
    penaltyValue (protocolRegion S) penalty = penaltyValue S penalty := by
  let F (p : RateDistortionPoint) := p.1 + penalty.1*p.2.1 + penalty.2*p.2.2
  have hb := penaltyValue_bddBelow hn hp
  have hbc := penaltyValue_bddBelow (protocolRegion_nonneg hn) hp
  have hne' : (protocolRegion S).Nonempty := hne.mono (subset_protocolRegion S)
  apply le_antisymm
  · apply le_csInf (hne.image F)
    rintro _ ⟨p,hpS,rfl⟩
    exact csInf_le hbc (mem_image_of_mem F (subset_protocolRegion S hpS))
  · apply le_csInf (hne'.image F)
    rintro _ ⟨p,hpS,rfl⟩
    have hcont : Continuous F := by fun_prop
    have hsub : protocolRegion S ⊆ F ⁻¹' Ici (penaltyValue S penalty) := by
      apply closure_minimal _ (isClosed_Ici.preimage hcont)
      intro z hz
      obtain ⟨w,hw,hwz⟩ := mem_upperClosure.mp hz
      apply (csInf_le hb (mem_image_of_mem F hw)).trans
      exact add_le_add (add_le_add hwz.1 (mul_le_mul_of_nonneg_left hwz.2.1 hp.1))
        (mul_le_mul_of_nonneg_left hwz.2.2 hp.2)
    exact hsub hpS

/-- Convex duality for a convex set of protocol costs containing a full-reveal point. -/
theorem rateSection_eq_protocol_dual {S : Set RateDistortionPoint} (hv : Convex ℝ S)
    (hn : ∀ p ∈ S, 0 ≤ p) {c : ℝ} (hfull : (c, 0, 0) ∈ S) {D : ℝ × ℝ} (hD : 0 ≤ D) :
    rateSection (protocolRegion S) D = sSup (rateDualValues S D) := by
  have hconv : Convex ℝ ((upperClosure S : UpperSet RateDistortionPoint) : Set RateDistortionPoint) := by
    intro p hp q hq a b ha hb hab
    obtain ⟨x,hx,hxp⟩ := mem_upperClosure.mp hp
    obtain ⟨y,hy,hyq⟩ := mem_upperClosure.mp hq
    refine mem_upperClosure.mpr ⟨a • x + b • y, hv hx hy ha hb hab, ?_⟩
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left hxp.1 ha) (mul_le_mul_of_nonneg_left hyq.1 hb),
      add_le_add (mul_le_mul_of_nonneg_left hxp.2.1 ha) (mul_le_mul_of_nonneg_left hyq.2.1 hb),
      add_le_add (mul_le_mul_of_nonneg_left hxp.2.2 ha) (mul_le_mul_of_nonneg_left hyq.2.2 hb)⟩
  have hup : IsUpperSet (protocolRegion S) := (upperClosure S).upper.closure
  have heq := rateSection_eq_sSup_dual (C := protocolRegion S) isClosed_closure hconv.closure hup
    (protocolRegion_nonneg hn) (subset_protocolRegion S hfull) hD
  rw [heq]
  congr 1
  unfold rateDualValues
  apply image_congr
  intro penalty hp
  rw [penaltyValue_protocolRegion ⟨_,hfull⟩ hn (mem_Ici.mp hp)]

/-- With arbitrary time-sharing, every nonnegative penalty gives the minimum
of the two starting-order values as a lower certificate. -/
theorem timeSharing_rate_lower {S₁ S₂ : Set RateDistortionPoint}
    (hn₁ : ∀ p ∈ S₁, 0 ≤ p) (hn₂ : ∀ p ∈ S₂, 0 ≤ p)
    {c : ℝ} (hfull : (c, 0, 0) ∈ S₁) {D : ℝ × ℝ} (hD : 0 ≤ D) :
    sSup ((fun penalty : ℝ × ℝ => min (penaltyValue S₁ penalty) (penaltyValue S₂ penalty) -
      (penalty.1 * D.1 + penalty.2 * D.2)) '' Ici 0) ≤
    rateSection (protocolRegion (convexHull ℝ (S₁ ∪ S₂))) D := by
  let C := protocolRegion (convexHull ℝ (S₁ ∪ S₂))
  have hr : (c, D.1, D.2) ∈ C := subset_closure (mem_upperClosure.mpr
    ⟨(c,0,0), subset_convexHull ℝ _ (Or.inl hfull), le_rfl, hD⟩)
  apply csSup_le (Nonempty.image _ ⟨0, mem_Ici.mpr le_rfl⟩)
  rintro _ ⟨penalty,hp,rfl⟩
  change 0 ≤ penalty at hp
  let F (p : RateDistortionPoint) := p.1 + penalty.1*p.2.1 + penalty.2*p.2.2
  let lower := min (penaltyValue S₁ penalty) (penaltyValue S₂ penalty)
  let H := F ⁻¹' Ici lower
  have hf : Continuous F := by fun_prop
  have hull : convexHull ℝ (S₁ ∪ S₂) ⊆ H := by
    apply convexHull_min
    · intro p h
      rcases h with h₁ | h₂
      · exact (min_le_left _ _).trans (csInf_le (penaltyValue_bddBelow hn₁ hp) (mem_image_of_mem F h₁))
      · exact (min_le_right _ _).trans (csInf_le (penaltyValue_bddBelow hn₂ hp) (mem_image_of_mem F h₂))
    · intro p hp' q hq' a b ha hb hab
      change lower ≤ F p at hp'
      change lower ≤ F q at hq'
      change lower ≤ F (a • p + b • q)
      rcases p with ⟨r, d₁, d₂⟩
      rcases q with ⟨s, e₁, e₂⟩
      dsimp [F] at *
      nlinarith only [mul_le_mul_of_nonneg_left hp' ha, mul_le_mul_of_nonneg_left hq' hb,
        congrArg (fun t : ℝ => t * lower) hab]
  have hup : IsUpperSet H := by
    intro p q hpq hin
    exact (show lower ≤ F p from hin).trans
      (add_le_add (add_le_add hpq.1 (mul_le_mul_of_nonneg_left hpq.2.1 hp.1))
        (mul_le_mul_of_nonneg_left hpq.2.2 hp.2))
  have hC : C ⊆ H := closure_minimal (upperClosure_min hull hup) (isClosed_Ici.preimage hf)
  apply le_csInf (show {r | (r, D.1, D.2) ∈ C}.Nonempty from ⟨c, hr⟩)
  intro r hr
  have hl : lower ≤ r + penalty.1 * D.1 + penalty.2 * D.2 := hC hr
  dsimp [lower] at hl
  linarith

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

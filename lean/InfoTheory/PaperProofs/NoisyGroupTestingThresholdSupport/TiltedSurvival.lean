import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.HarrisDecoupling
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TiltedTail

/-! The running-maximum event equals the Bernoulli mixture of signed-walk survival. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- Untilted survival probability for a finite array of independent empty-pool indicators. -/
noncomputable def deletionWalkSurvival {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Icc (0 : ℝ) 1) (t : ℝ) : ℝ :=
  (deletionTiltLaw p hp q 0).real
    {z | ∀ r ≤ d, walkPrefix (fun j z => deletionWalkStep p (z j)) r z ≤ t}

/-- The paper's signed-walk survival probability at a deterministic count. -/
noncomputable def signedWalkSurvival (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (t : ℝ) (d : ℕ) : ℝ :=
  deletionWalkSurvival p hp (fun _ : Fin d => ⟨1, by norm_num⟩) t

private theorem deletionWalkPrefix_cons {d : ℕ} (p : ℝ) (k : Fin 3) (z : Fin d → Fin 3) (r : ℕ) :
    walkPrefix (fun j y => deletionWalkStep p (y j)) (r+1) (Fin.cons k z) =
      deletionWalkStep p k + walkPrefix (fun j y => deletionWalkStep p (y j)) r z := by
  simp only [walkPrefix, Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    Fin.cons_zero, Fin.cons_succ, Nat.zero_lt_succ, Nat.succ_lt_succ_iff, if_true]

private theorem deletionWalkSurvives_cons {d : ℕ} (p : ℝ) (k : Fin 3)
    (z : Fin d → Fin 3) (t : ℝ) :
    (∀ r ≤ d+1, walkPrefix (fun j y => deletionWalkStep p (y j)) r (Fin.cons k z) ≤ t) ↔
      0 ≤ t ∧ ∀ r ≤ d, walkPrefix (fun j y => deletionWalkStep p (y j)) r z ≤
        t-deletionWalkStep p k := by
  constructor
  · intro h
    refine ⟨by simpa [walkPrefix] using h 0 (Nat.zero_le _), ?_⟩
    intro r hr
    have he := h (r+1) (Nat.succ_le_succ hr)
    rw [deletionWalkPrefix_cons] at he
    linarith
  · rintro ⟨ht, h⟩ r hr
    cases r with
    | zero => simpa [walkPrefix]
    | succ r =>
      have he := h r (Nat.le_of_succ_le_succ hr)
      rw [deletionWalkPrefix_cons]
      linarith

private theorem deletionWalkSurvival_eq_sum {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Icc (0 : ℝ) 1) (t : ℝ) :
    deletionWalkSurvival p hp q t =
      ∑ z : Fin d → Fin 3, (∏ j, deletionTiltRowMass p (q j) 0 (z j)) *
        if ∀ r ≤ d, walkPrefix (fun j y => deletionWalkStep p (y j)) r z ≤ t then 1 else 0 := by
  classical
  let E : Set (Fin d → Fin 3) :=
    {z | ∀ r ≤ d, walkPrefix (fun j y => deletionWalkStep p (y j)) r z ≤ t}
  let F := Finset.univ.filter (fun z => z ∈ E)
  change (deletionTiltLaw p hp q 0).real E = _
  have hF : (F : Set (Fin d → Fin 3)) = E := by ext x; simp [F]
  rw [← hF, measureReal_finsetAtoms]
  simp_rw [deletionTiltLaw_real_singleton]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl (fun z _ => by split_ifs <;> simp_all [E])

private theorem deletionTiltRowMass_zero (p q : ℝ) (k : Fin 3) :
    deletionTiltRowMass p q 0 k =
      if k = 0 then 1-q else if k = 1 then q*(1-p) else q*p := by
  have hZ : tiltNormalizer p q 0 = 1 := by unfold tiltNormalizer tiltGain; simp
  simp [deletionTiltRowMass, hZ, upMass, downMass]

private theorem deletionWalkSurvival_negative {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Icc (0 : ℝ) 1) {t : ℝ} (ht : t < 0) :
    deletionWalkSurvival p hp q t = 0 := by
  unfold deletionWalkSurvival
  have h : {z : Fin d → Fin 3 | ∀ r ≤ d,
      walkPrefix (fun j z => deletionWalkStep p (z j)) r z ≤ t} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have he := hz 0 (Nat.zero_le d)
    simp [walkPrefix] at he
    exact ht.not_ge he
  rw [h, measureReal_empty]

private theorem deletionWalkSurvival_succ {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin (d+1) → Icc (0 : ℝ) 1) (t : ℝ) (ht : 0 ≤ t) :
    let qTail (i : Fin d) := q i.succ
    deletionWalkSurvival p hp q t =
      (1-(q 0 : ℝ)) * deletionWalkSurvival p hp qTail t +
      (q 0 : ℝ)*((1-p)*deletionWalkSurvival p hp qTail (t-logLikelihoodStep p) +
        p*deletionWalkSurvival p hp qTail (t+logLikelihoodStep p)) := by
  classical
  dsimp only
  simp_rw [deletionWalkSurvival_eq_sum]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Fin 3)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    deletionWalkSurvives_cons, ht, true_and, mul_assoc, ← Finset.mul_sum]
  rw [Fin.sum_univ_three]
  have hm₀ : deletionTiltRowMass p (q 0) 0 0 = 1-(q 0 : ℝ) := by
    norm_num [deletionTiltRowMass_zero]
  have hm₁ : deletionTiltRowMass p (q 0) 0 1 = (q 0 : ℝ)*(1-p) := by
    norm_num [deletionTiltRowMass_zero]
  have hm₂ : deletionTiltRowMass p (q 0) 0 2 = (q 0 : ℝ)*p := by
    norm_num [deletionTiltRowMass_zero]
  have h₀ : deletionWalkStep p 0 = 0 := by norm_num [deletionWalkStep]
  have h₁ : deletionWalkStep p 1 = logLikelihoodStep p := by norm_num [deletionWalkStep]
  have h₂ : deletionWalkStep p 2 = -logLikelihoodStep p := by norm_num [deletionWalkStep]
  simp only [hm₀, hm₁, hm₂, h₀, h₁, h₂, sub_zero, sub_neg_eq_add]
  ring

private theorem signedWalkSurvival_succ (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    signedWalkSurvival p hp t (n+1) =
      (1-p)*signedWalkSurvival p hp (t-logLikelihoodStep p) n +
        p*signedWalkSurvival p hp (t+logLikelihoodStep p) n := by
  unfold signedWalkSurvival
  rw [deletionWalkSurvival_succ p hp _ t ht]
  simp

/-- The untilted running maximum is exactly the independent Bernoulli
expectation of the signed-walk survival at the number of nonzero steps. -/
theorem deletionWalkSurvival_eq_bernoulliExpect {d : ℕ} (p : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (q : Fin d → Icc (0 : ℝ) 1) (t : ℝ) :
    deletionWalkSurvival p hp q t =
      bernoulliCubeExpect (fun j => (q j : ℝ))
        (fun z => signedWalkSurvival p hp t (bernoulliTrueCount z)) := by
  induction d generalizing t with
  | zero =>
    have hq : q = (fun _ : Fin 0 => ⟨1, by norm_num⟩) := by
      funext j
      exact Fin.elim0 j
    rw [hq]
    simp [bernoulliCubeExpect, bernoulliCubeMass, bernoulliTrueCount, signedWalkSurvival] <;> rfl
  | succ d ih =>
    by_cases ht : 0 ≤ t
    · rw [deletionWalkSurvival_succ p hp q t ht]
      rw [ih _ t, ih _ (t-logLikelihoodStep p), ih _ (t+logLikelihoodStep p)]
      rw [bernoulliCubeExpect_fin_succ]
      have hc₀ (z : Fin d → Bool) :
          bernoulliTrueCount (Fin.cons false z) = bernoulliTrueCount z := by
        simp only [bernoulliTrueCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Bool.false_eq_true, ite_false, zero_add]
      have hc₁ (z : Fin d → Bool) :
          bernoulliTrueCount (Fin.cons true z) = bernoulliTrueCount z+1 := by
        simp only [bernoulliTrueCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          ite_true, Nat.add_comm 1]
      simp_rw [hc₀, hc₁, signedWalkSurvival_succ p hp ht]
      let q' (j : Fin d) := (q j.succ : ℝ)
      have hlinear (a b : ℝ) (f g : (Fin d → Bool) → ℝ) :
          bernoulliCubeExpect q' (fun z => a*f z+b*g z) =
            a*bernoulliCubeExpect q' f+b*bernoulliCubeExpect q' g := by
        unfold bernoulliCubeExpect
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [hlinear]
    · rw [deletionWalkSurvival_negative p hp q (lt_of_not_ge ht)]
      have h (m : ℕ) : signedWalkSurvival p hp t m = 0 :=
        deletionWalkSurvival_negative p hp _ (lt_of_not_ge ht)
      simp [h, bernoulliCubeExpect]

/-- Lemma 4, with the independent cavity count represented by its actual
Bernoulli cube and the exact signed-walk survival probability. -/
theorem runningMaximumSurvival_tilt_uniform {p θ δ η : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) (1/3))
    (hη : η ∈ Ioo (0 : ℝ) (min (1-θ) (δ*θ/2))) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) (q : Fin d → Icc (0 : ℝ) 1),
      (∑ j, deletionTiltMaximum θ p (q j)) ≤ (1-δ)*Real.log n →
      (n : ℝ)^(-θ+δ*θ/2) ≤
        bernoulliCubeExpect (fun j => (q j : ℝ))
          (fun z => signedWalkSurvival p hp ((1-θ-η)*Real.log n) (bernoulliTrueCount z)) := by
  filter_upwards [deletionTiltLaw_uniform_tail hp hθ hδ hη] with n hn d q hb
  rw [← deletionWalkSurvival_eq_bernoulliExpect]
  exact hn d q hb

theorem signedWalkSurvival_unit (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) (d : ℕ) :
    signedWalkSurvival p hp t d ∈ Icc (0 : ℝ) 1 := by
  unfold signedWalkSurvival deletionWalkSurvival
  refine ⟨measureReal_nonneg, ?_⟩
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem signedWalkSurvival_antitone (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) :
    Antitone (signedWalkSurvival p hp t) := by
  apply antitone_nat_of_succ_le
  intro d
  induction d generalizing t with
  | zero =>
    by_cases ht : 0 ≤ t
    · have h : signedWalkSurvival p hp t 0 = 1 := by
        unfold signedWalkSurvival deletionWalkSurvival
        have he : {z : Fin 0 → Fin 3 | ∀ r ≤ 0,
            walkPrefix (fun j y => deletionWalkStep p (y j)) r z ≤ t} = Set.univ := by
          ext z
          simp [walkPrefix, ht]
        rw [he, probReal_univ]
      rw [h]
      exact (signedWalkSurvival_unit p hp _ _).2
    · simp only [signedWalkSurvival, deletionWalkSurvival_negative p hp _ (lt_of_not_ge ht)]
      exact le_rfl
  | succ d ih =>
    by_cases ht : 0 ≤ t
    · rw [signedWalkSurvival_succ p hp ht (d+1), signedWalkSurvival_succ p hp ht d]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (by linarith [hp.2]))
        (mul_le_mul_of_nonneg_left (ih _) hp.1.le)
    · simp only [signedWalkSurvival, deletionWalkSurvival_negative p hp _ (lt_of_not_ge ht)]
      exact le_rfl

open Lean in
run_cmd do
  for decl in #[``deletionWalkSurvival, ``signedWalkSurvival,
      ``deletionWalkSurvival_eq_bernoulliExpect, ``runningMaximumSurvival_tilt_uniform,
      ``signedWalkSurvival_unit, ``signedWalkSurvival_antitone] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold

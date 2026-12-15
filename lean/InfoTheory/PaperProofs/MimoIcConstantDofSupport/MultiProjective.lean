import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AlgebraicNull

/-! Projecting a finite family of separately conic blocks in Lemma 1. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MvPolynomial

private theorem algebraic_coordinate_preimage {α β : Type} {S : Set (α → ℂ)}
    (hS : AlgebraicSet S) (f : (β → ℂ) → (α → ℂ))
    (g : α → MvPolynomial β ℂ) (hg : ∀ x i, eval x (g i) = f x i) :
    AlgebraicSet (f ⁻¹' S) := by
  intro a ha
  obtain ⟨p, hp, hz⟩ := hS (f a) ha
  have he (x : β → ℂ) : eval x (eval₂Hom C g p) = eval (f x) p := by
    rw [map_eval₂Hom]
    have hC : (eval x).comp C = RingHom.id ℂ := by ext; simp
    rw [hC, show (fun i => eval x (g i)) = f x from funext (hg x)]
    rfl
  refine ⟨eval₂Hom C g p, by rwa [he], fun x hx => ?_⟩
  rw [he]
  exact hz _ hx

/-- Project nonzero vectors in each block, using one projective projection at
a time. The blocks may have different dimensions, including zero. -/
theorem multiProjective_projection
    (hproj : ∀ (ι σ : Type) [Fintype ι] [Fintype σ] (S : Set ((ι ⊕ σ) → ℂ)),
      AlgebraicSet S → (∀ (x : ι → ℂ) (y : σ → ℂ), Sum.elim x y ∈ S →
        ∀ c : ℂ, Sum.elim x (c • y) ∈ S) →
      AlgebraicSet {x : ι → ℂ | ∃ y : σ → ℂ, y ≠ 0 ∧ Sum.elim x y ∈ S})
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (τ : κ → Type) [∀ k, Fintype (τ k)] (S : Set ((ι ⊕ (Σ k, τ k)) → ℂ))
    (hS : AlgebraicSet S)
    (hc : ∀ (x : ι → ℂ) (y : (Σ k, τ k) → ℂ), Sum.elim x y ∈ S →
      ∀ (k : κ) (c : ℂ), Sum.elim x (fun a => if a.1 = k then c * y a else y a) ∈ S) :
    AlgebraicSet {x : ι → ℂ | ∃ y : (Σ k, τ k) → ℂ,
      (∀ k, (fun i : τ k => y ⟨k,i⟩) ≠ 0) ∧ Sum.elim x y ∈ S} := by
  let α := ι ⊕ (Σ k, τ k)
  -- Coordinates already projected are left as unused variables.
  let T (t : Finset κ) : Set (α → ℂ) := {z | ∃ y : (Σ k, τ k) → ℂ,
    (∀ k ∈ t, (fun i : τ k => y ⟨k,i⟩) ≠ 0) ∧
    (∀ k ∉ t, ∀ i : τ k, y ⟨k,i⟩ = z (.inr ⟨k,i⟩)) ∧
    Sum.elim (fun i => z (.inl i)) y ∈ S}
  have hT (t : Finset κ) : AlgebraicSet (T t) := by
    induction t using Finset.induction_on with
    | empty =>
      suffices T ∅ = S from this.symm ▸ hS
      ext z
      constructor
      · rintro ⟨y, _, hy, hs⟩
        have he : Sum.elim (fun i => z (.inl i)) y = z := by
          funext a
          rcases a with i | ⟨k,i⟩
          · rfl
          · exact hy k (by simp) i
        rwa [he] at hs
      · intro hz
        refine ⟨fun a => z (.inr a), by simp, fun _ _ _ => rfl, ?_⟩
        rwa [show Sum.elim (fun i => z (.inl i)) (fun a => z (.inr a)) = z by
          funext a; cases a <;> rfl]
    | @insert k t hk ih =>
      -- Reroute exactly the k-th block to a fresh group of variables.
      let r : α → α ⊕ τ k := Sum.elim (fun i => .inl (.inl i))
        (fun a => if h : a.1 = k then .inr (h ▸ a.2) else .inl (.inr a))
      let U : Set ((α ⊕ τ k) → ℂ) := (fun z => z ∘ r) ⁻¹' T t
      have hU : AlgebraicSet U := algebraic_coordinate_preimage ih _
        (fun a => X (r a)) (fun _ _ => eval_X _)
      have hs (z : α → ℂ) (v : τ k → ℂ) (i : τ k) :
          (Sum.elim z v ∘ r) (.inr ⟨k,i⟩) = v i := by simp [r]
      have ho (z : α → ℂ) (v : τ k → ℂ) {j : κ} (hj : j ≠ k) (i : τ j) :
          (Sum.elim z v ∘ r) (.inr ⟨j,i⟩) = z (.inr ⟨j,i⟩) := by simp [r, hj]
      have hcone : ∀ (z : α → ℂ) (v : τ k → ℂ), Sum.elim z v ∈ U →
          ∀ c : ℂ, Sum.elim z (c • v) ∈ U := by
        rintro z v ⟨y, hne, he, hy⟩ c
        refine ⟨fun a => if a.1 = k then c * y a else y a, ?_, ?_, hc _ _ hy k c⟩
        · intro j hj
          have hjk : j ≠ k := by rintro rfl; contradiction
          simpa only [ite_eq_right hjk] using hne j hj
        · intro j hj i
          by_cases hjk : j = k
          · subst j
            simp only [ite_true, he k hk, hs, Pi.smul_apply, smul_eq_mul]
          · simp only [ite_eq_right hjk, he j hj, ho _ _ hjk]
      have hstep : T (insert k t) =
          {z : α → ℂ | ∃ v : τ k → ℂ, v ≠ 0 ∧ Sum.elim z v ∈ U} := by
        ext z
        constructor
        · rintro ⟨y, hne, he, hy⟩
          refine ⟨fun i => y ⟨k,i⟩, hne k (Finset.mem_insert_self ..), y,
            fun j hj => hne j (Finset.mem_insert_of_mem hj), ?_, hy⟩
          intro j hj i
          by_cases hjk : j = k
          · subst j
            exact (hs z (fun l => y ⟨k,l⟩) i).symm
          · exact (he j (by simp [hjk, hj]) i).trans (ho z (fun l => y ⟨k,l⟩) hjk i).symm
        · rintro ⟨v, hv, y, hne, he, hy⟩
          refine ⟨y, ?_, ?_, hy⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj
            · have hv' : (fun i => y ⟨j,i⟩) = v := funext fun i => (he j hk i).trans (hs _ _ _)
              exact hv' ▸ hv
            · exact hne j hj
          · intro j hj i
            have h := not_or.mp (mt Finset.mem_insert.mpr hj)
            exact (he j h.2 i).trans (ho _ _ h.1 i)
      rw [hstep]
      exact hproj α (τ k) U hU hcone
  -- All fiber coordinates are now unused, so specialize them to zero.
  let e : (ι → ℂ) → (α → ℂ) := fun x => Sum.elim x 0
  have he : AlgebraicSet (e ⁻¹' T Finset.univ) := by
    refine algebraic_coordinate_preimage (hT _) e (Sum.elim X (fun _ => 0)) ?_
    rintro x (i | a) <;> simp [e]
  simpa [e, T, Set.preimage] using he

run_cmd do
  for result in #[``algebraic_coordinate_preimage, ``multiProjective_projection] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof

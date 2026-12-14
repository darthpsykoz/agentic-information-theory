import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.JointProjection
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.HyperplaneCounting

/-! The finite meet-lattice decomposition of commuting conditional projections. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open Finset
open scoped BigOperators

section FiniteLattice

variable {L A : Type*} [SemilatticeInf L] [Fintype L] [DecidableLE L] [DecidableLT L]
  [AddCommGroup A] [Module ℝ A]

private abbrev strictlyBelow (i : L) : Finset L := univ.filter (· < i)

private abbrev atOrBelow (i : L) : Finset L := univ.filter (· ≤ i)

private theorem strictlyBelow_card_lt {i j : L} (h : i < j) :
    (strictlyBelow i).card < (strictlyBelow j).card := by
  apply card_lt_card
  rw [ssubset_iff_subset_ne]
  constructor
  · intro k hk
    have hk' : k < i := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ k, hk'.trans h⟩
  · intro he
    have hj : i ∈ strictlyBelow j := mem_filter.mpr ⟨mem_univ i, h⟩
    have hi : i ∈ strictlyBelow i := he.symm ▸ hj
    exact (lt_irrefl i) (mem_filter.mp hi).2

private theorem atOrBelow_eq_insert [DecidableEq L] (i : L) :
    atOrBelow i = insert i (strictlyBelow i) := by
  ext j
  simp [atOrBelow, strictlyBelow, le_iff_lt_or_eq, or_comm]

/-- The part of `f` supported at a particular lattice element, obtained by
subtracting all strictly lower components from its projection. -/
noncomputable def projectionComponent (P : L → A →ₗ[ℝ] A) (f : A) (i : L) : A :=
  P i f - ∑ j ∈ (strictlyBelow i).attach, projectionComponent P f j.val
termination_by (strictlyBelow i).card
decreasing_by
  classical
  exact strictlyBelow_card_lt (show j.val < i from (mem_filter.mp j.property).2)

private theorem projectionComponent_eq (P : L → A →ₗ[ℝ] A) (f : A) (i : L) :
    projectionComponent P f i =
      P i f - ∑ j ∈ strictlyBelow i, projectionComponent P f j := by
  conv_lhs => rw [projectionComponent]
  rw [sum_attach]

/-- Every projection is the sum of its principal lower interval components. -/
theorem sum_projectionComponent (P : L → A →ₗ[ℝ] A) (f : A) (i : L) :
    (∑ j ∈ atOrBelow i, projectionComponent P f j) = P i f := by
  classical
  rw [atOrBelow_eq_insert i, sum_insert (by simp [strictlyBelow]), projectionComponent_eq]
  abel

/-- A lattice projection retains exactly the components below its index. -/
theorem projection_projectionComponent (P : L → A →ₗ[ℝ] A)
    (hP : ∀ i j (x : A), P i (P j x) = P (i ⊓ j) x) (f : A) (i j : L) :
    P i (projectionComponent P f j) = if j ≤ i then projectionComponent P f j else 0 := by
  classical
  revert i
  refine (measure (fun j : L => (strictlyBelow j).card)).wf.induction
    (C := fun j => ∀ i, P i (projectionComponent P f j) =
      if j ≤ i then projectionComponent P f j else 0) j ?_
  intro j ih i
  have hLower (l : L) (hl : l ∈ strictlyBelow j) :
      P i (projectionComponent P f l) = if l ≤ i then projectionComponent P f l else 0 :=
    ih l (strictlyBelow_card_lt (mem_filter.mp hl).2) i
  conv_lhs => rw [projectionComponent_eq, map_sub, hP, map_sum]
  have hs :
      (∑ l ∈ strictlyBelow j, P i (projectionComponent P f l)) =
        ∑ l ∈ strictlyBelow j, if l ≤ i then projectionComponent P f l else 0 :=
    sum_congr rfl hLower
  rw [hs, ← sum_filter]
  by_cases hj : j ≤ i
  · rw [ite_eq_left hj, inf_eq_right.mpr hj, projectionComponent_eq]
    congr 1
    apply sum_congr _ (fun _ _ => rfl)
    exact filter_true_of_mem fun l hl => (mem_filter.mp hl).2.le.trans hj
  · rw [ite_eq_right hj]
    have ht : (strictlyBelow j).filter (· ≤ i) = atOrBelow (i ⊓ j) := by
      ext l
      simp only [mem_filter, mem_univ, true_and, atOrBelow, strictlyBelow, le_inf_iff]
      constructor
      · exact fun h => ⟨h.2, h.1.le⟩
      · intro h
        refine ⟨lt_of_le_of_ne h.2 ?_, h.1⟩
        rintro rfl
        exact hj h.1
    rw [ht, sum_projectionComponent, sub_self]

/-- The lattice components are uniquely determined by their partial sums. -/
theorem projectionComponent_unique (P : L → A →ₗ[ℝ] A) (f : A) (F : L → A)
    (hF : ∀ i, (∑ j ∈ atOrBelow i, F j) = P i f) :
    F = projectionComponent P f := by
  classical
  funext i
  refine (measure (fun j : L => (strictlyBelow j).card)).wf.induction
    (C := fun i => F i = projectionComponent P f i) i ?_
  intro i ih
  have hs : (∑ j ∈ strictlyBelow i, F j) = ∑ j ∈ strictlyBelow i, projectionComponent P f j :=
    sum_congr rfl fun j hj => ih j (strictlyBelow_card_lt (mem_filter.mp hj).2)
  have h := hF i
  rw [atOrBelow_eq_insert, sum_insert (by simp [strictlyBelow]), hs] at h
  rw [projectionComponent_eq, eq_sub_iff_add_eq]
  exact h

end FiniteLattice

private abbrev Point (m : ℕ) := Fin m → ZMod 2

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc

private theorem jointAgree_symmetry {m r k : ℕ} {S : Set (Point m)} {a b : JointState m r k} :
    jointAgree S a b ↔ jointAgree S b a := ⟨jointAgree_symm, jointAgree_symm⟩

/-- Real observables are identified by their values on positive joint atoms. -/
abbrev JointSupport {m r k : ℕ} (W : DMC Bool (Fin k)) := {a : JointState m r k // 0 < jointAtom W a}

private noncomputable def extendFromSupport {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (a : JointState m r k) : ℝ :=
  if h : 0 < jointAtom W a then f ⟨a, h⟩ else 0

private theorem jointProjection_congr_support {m r k : ℕ} (W : DMC Bool (Fin k))
    (S : Set (Point m)) {f g : JointState m r k → ℝ}
    (h : ∀ a : JointSupport W, f a.val = g a.val) :
    jointProjection W S f = jointProjection W S g := by
  classical
  funext x
  unfold jointProjection
  congr 1
  apply sum_congr rfl
  intro a _
  by_cases ha : 0 < jointAtom W a
  · rw [h ⟨a, ha⟩]
  · have hz : jointAtom W a = 0 := le_antisymm (le_of_not_gt ha) (jointAtom_nonneg W a)
    simp [hz]

private theorem jointProjection_add {m r k : ℕ} (W : DMC Bool (Fin k))
    (S : Set (Point m)) (f g : JointState m r k → ℝ) (a : JointState m r k) :
    jointProjection W S (fun x => f x + g x) a =
      jointProjection W S f a + jointProjection W S g a := by
  classical
  unfold jointProjection
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun b _ => by split <;> simp_all [mul_add]

private theorem jointProjection_smul {m r k : ℕ} (W : DMC Bool (Fin k))
    (S : Set (Point m)) (u : ℝ) (f : JointState m r k → ℝ) (a : JointState m r k) :
    jointProjection W S (fun x => u * f x) a = u * jointProjection W S f a := by
  classical
  unfold jointProjection
  rw [← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro b _
  split <;> simp_all [mul_left_comm]

/-- Conditional expectation as a linear operator on real observables of the
positive support of the joint word-and-observation law. -/
noncomputable def supportProjection {m r k : ℕ} (W : DMC Bool (Fin k)) (S : Set (Point m)) :
    (JointSupport (m := m) (r := r) W → ℝ) →ₗ[ℝ] (JointSupport (m := m) (r := r) W → ℝ) where
  toFun f a := jointProjection W S (extendFromSupport W f) a.val
  map_add' f g := by
    funext a
    have h : extendFromSupport W (f + g) = fun x => extendFromSupport W f x + extendFromSupport W g x := by
      funext x
      unfold extendFromSupport
      split <;> simp_all
    exact congrFun (congrArg (jointProjection W S) h) a.val |>.trans
      (jointProjection_add W S (extendFromSupport W f) (extendFromSupport W g) a.val)
  map_smul' u f := by
    funext a
    have h : extendFromSupport W (u • f) = fun x => u * extendFromSupport W f x := by
      funext x
      unfold extendFromSupport
      split <;> simp_all [smul_eq_mul]
    exact congrFun (congrArg (jointProjection W S) h) a.val |>.trans
      (jointProjection_smul W S u (extendFromSupport W f) a.val)

/-- A conditional expectation on the positive joint support agrees with
integration of its ambient representative against the same finite law. -/
theorem supportProjection_ambient {m r k : ℕ} (W : DMC Bool (Fin k)) (S : Set (Point m))
    (f : JointState m r k → ℝ) (a : JointSupport (m := m) (r := r) W) :
    supportProjection W S (fun b => f b.val) a = jointProjection W S f a.val := by
  classical
  change jointProjection W S (extendFromSupport W (fun b => f b.val)) a.val = _
  unfold jointProjection
  congr 1
  apply sum_congr rfl
  intro b _
  by_cases hb : 0 < jointAtom W b
  · simp [extendFromSupport, hb]
  · have hz := le_antisymm (le_of_not_gt hb) (jointAtom_nonneg W b)
    simp [hz]

/-- On the actual support, these linear projections compose by intersection. -/
theorem supportProjection_comp {m r k : ℕ} (W : DMC Bool (Fin k))
    (U V : Submodule (ZMod 2) (Point m)) (f : JointSupport (r := r) W → ℝ) :
    supportProjection W (↑U : Set _) (supportProjection W (↑V : Set _) f) =
      supportProjection W ((↑U : Set (Point m)) ∩ (↑V : Set (Point m))) f := by
  funext a
  change jointProjection W (↑U : Set _)
      (extendFromSupport W (supportProjection W (↑V : Set _) f)) a.val =
    jointProjection W ((↑U : Set _) ∩ ↑V) (extendFromSupport W f) a.val
  have h := jointProjection_congr_support W (↑U : Set _)
    (f := extendFromSupport W (supportProjection W (↑V : Set _) f))
    (g := jointProjection W (↑V : Set _) (extendFromSupport W f))
    (fun b => by simp [extendFromSupport, b.property, supportProjection])
  rw [h, jointProjection_comp W U V _ a.val a.property]

private theorem jointProjection_univ {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointState m r k → ℝ) (a : JointSupport W) :
    jointProjection W Set.univ f a.val = f a.val := by
  classical
  have h (b : JointState m r k) : jointAgree Set.univ a.val b ↔ b = a.val := by
    constructor
    · intro h
      exact Prod.ext (Subtype.ext (funext fun x => (h x (Set.mem_univ x)).1.symm))
        (funext fun x => (h x (Set.mem_univ x)).2.symm)
    · rintro rfl x _
      exact ⟨rfl, rfl⟩
  unfold jointProjection jointAtomMass
  simp_rw [h, sum_ite_eq', mem_univ, ite_true]
  exact mul_div_cancel_left₀ _ a.property.ne'

/-- Conditioning on all coordinates is the identity. -/
theorem supportProjection_univ {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) : supportProjection W Set.univ f = f := by
  funext a
  exact (jointProjection_univ W (extendFromSupport W f) a).trans
    (dite_eq_left a.property)

private noncomputable def jointInner {m r k : ℕ} (W : DMC Bool (Fin k))
    (f g : JointState m r k → ℝ) : ℝ := by
  classical
  exact ∑ a, jointAtom W a * f a * g a

private theorem jointInner_projection {m r k : ℕ} (W : DMC Bool (Fin k)) (S : Set (Point m))
    (f g : JointState m r k → ℝ) :
    jointInner W (jointProjection W S f) g = jointInner W f (jointProjection W S g) := by
  classical
  unfold jointInner jointProjection
  calc
    _ = ∑ a : JointState m r k, ∑ b : JointState m r k,
          if jointAgree S a b then
            jointAtom W a * (jointAtom W b * f b) * g a / jointAtomMass W S a else 0 := by
        apply sum_congr rfl
        intro a _
        rw [sum_div, mul_sum, sum_mul]
        apply sum_congr rfl
        intro b _
        split
        · ring
        · simp
    _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        rw [sum_div, mul_sum]
        apply sum_congr rfl
        intro a _
        by_cases ha : jointAgree S b a
        · rw [ite_eq_left ha, ite_eq_left (jointAgree_symmetry.mp ha), jointAtomMass_congr W
            (jointAgree_symmetry.mp ha)]
          ring
        · rw [ite_eq_right ha, ite_eq_right (fun h => ha (jointAgree_symmetry.mp h)), zero_div, mul_zero]

/-- The finite weighted inner product on the joint positive-support
space, written using extensions by zero. -/
noncomputable def supportInner {m r k : ℕ} (W : DMC Bool (Fin k))
    (f g : JointSupport (m := m) (r := r) W → ℝ) : ℝ :=
  jointInner W (extendFromSupport W f) (extendFromSupport W g)

/-- On the positive support, the inner product is the sum against the
unmodified joint-atom weights. -/
theorem supportInner_eq_sum {m r k : ℕ} (W : DMC Bool (Fin k))
    (f g : JointSupport (m := m) (r := r) W → ℝ) :
    supportInner W f g = (by
      classical
      letI : Fintype (JointSupport (m := m) (r := r) W) := Fintype.ofFinite _
      exact ∑ a, jointAtom W a.val * (f a * g a)) := by
  classical
  letI : Fintype (JointSupport (m := m) (r := r) W) := Fintype.ofFinite _
  let w (a : JointState m r k) := jointAtom W a * (extendFromSupport W f a * extendFromSupport W g a)
  let s : Finset (JointState m r k) := univ.filter fun a => 0 < jointAtom W a
  calc
    _ = ∑ a ∈ s, w a := by
      unfold supportInner jointInner
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases h : 0 < jointAtom W a <;> simp [w, extendFromSupport, h, mul_assoc]
    _ = ∑ a : JointSupport W, w a.val := sum_subtype s (fun a => by simp [s]) w
    _ = _ := by
      apply sum_congr rfl
      intro a _
      simp [w, extendFromSupport, a.property]

private theorem jointInner_congr_support {m r k : ℕ} (W : DMC Bool (Fin k))
    {f₁ f₂ g₁ g₂ : JointState m r k → ℝ}
    (hf : ∀ a : JointSupport W, f₁ a.val = f₂ a.val)
    (hg : ∀ a : JointSupport W, g₁ a.val = g₂ a.val) :
    jointInner W f₁ g₁ = jointInner W f₂ g₂ := by
  classical
  unfold jointInner
  apply sum_congr rfl
  intro a _
  by_cases h : 0 < jointAtom W a
  · rw [hf ⟨a, h⟩, hg ⟨a, h⟩]
  · have hz := le_antisymm (le_of_not_gt h) (jointAtom_nonneg W a)
    simp [hz]

/-- Conditional expectation is self-adjoint for the true weighted inner product. -/
theorem supportInner_projection {m r k : ℕ} (W : DMC Bool (Fin k)) (S : Set (Point m))
    (f g : JointSupport (m := m) (r := r) W → ℝ) :
    supportInner W (supportProjection W S f) g = supportInner W f (supportProjection W S g) := by
  unfold supportInner
  calc
    _ = jointInner W (jointProjection W S (extendFromSupport W f)) (extendFromSupport W g) :=
      jointInner_congr_support W (fun a => by simp [extendFromSupport, a.property, supportProjection]) (fun _ => rfl)
    _ = jointInner W (extendFromSupport W f) (jointProjection W S (extendFromSupport W g)) :=
      jointInner_projection W S _ _
    _ = _ := (jointInner_congr_support W (fun _ => rfl)
      (fun a => by simp [extendFromSupport, a.property, supportProjection])).symm

section ReedMullerLattice

private abbrev Subspace (m : ℕ) := Submodule (ZMod 2) (Point m)

local instance (m : ℕ) : Finite (Subspace m) := by
  classical
  exact Finite.of_injective (fun L : Subspace m => (L : Set (Point m))) SetLike.coe_injective

noncomputable local instance subspaceFintype (m : ℕ) : Fintype (Subspace m) := Fintype.ofFinite _

noncomputable local instance subspaceDecidableLE (m : ℕ) : DecidableLE (Subspace m) :=
  Classical.decRel _

noncomputable local instance subspaceDecidableLT (m : ℕ) : DecidableLT (Subspace m) :=
  Classical.decRel _

/-- The component of an actual Reed–Muller joint observable indexed by a
linear subspace of the evaluation sites. -/
noncomputable def rmLatticeComponent {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (L : Subspace m) :
    JointSupport (m := m) (r := r) W → ℝ :=
  @projectionComponent (Subspace m) (JointSupport (m := m) (r := r) W → ℝ)
    _ (subspaceFintype m) (subspaceDecidableLT m) _ _
    (fun U => supportProjection W (↑U : Set (Point m))) f L

private theorem rmProjection_component {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (U L : Subspace m) :
    supportProjection W (↑U : Set _) (rmLatticeComponent W f L) =
      (by classical exact if L ≤ U then rmLatticeComponent W f L else 0) := by
  classical
  apply projection_projectionComponent _ _ f U L
  intro i j x
  change supportProjection W (↑i : Set (Point m)) (supportProjection W (↑j : Set (Point m)) x) =
    supportProjection W ((i ⊓ j : Subspace m) : Set (Point m)) x
  rw [Submodule.coe_inf]
  exact supportProjection_comp W i j x

/-- A lattice component is constant on each restriction fiber of its
indexing subspace. -/
theorem rmLatticeComponent_congr {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (L : Subspace m)
    (a b : JointSupport (m := m) (r := r) W) (h : jointAgree (↑L : Set _) a.val b.val) :
    rmLatticeComponent W f L a = rmLatticeComponent W f L b := by
  classical
  have hFix : supportProjection W (↑L : Set _) (rmLatticeComponent W f L) =
      rmLatticeComponent W f L := (rmProjection_component W f L L).trans (ite_eq_left le_rfl)
  rw [← hFix]
  change jointProjection W (↑L : Set _) _ a.val = jointProjection W (↑L : Set _) _ b.val
  exact jointProjection_state_congr W _ _ h

private theorem supportInner_zero_left {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) :
    supportInner W 0 f = 0 := by
  classical
  unfold supportInner jointInner
  simp [extendFromSupport]

private theorem supportInner_zero_right {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) :
    supportInner W f 0 = 0 := by
  classical
  unfold supportInner jointInner
  simp [extendFromSupport]

/-- Components with distinct subspace indices are orthogonal in the real
weighted inner product of the joint law. -/
theorem rmLatticeComponent_orthogonal {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) {I J : Subspace m} (h : I ≠ J) :
    supportInner W (rmLatticeComponent W f I) (rmLatticeComponent W f J) = 0 := by
  classical
  have hl (L : Subspace m) : supportProjection W (↑L : Set _) (rmLatticeComponent W f L) =
      rmLatticeComponent W f L := (rmProjection_component W f L L).trans (ite_eq_left le_rfl)
  by_cases hJI : J ≤ I
  · have hn : ¬ I ≤ J := fun hIJ => h (le_antisymm hIJ hJI)
    have hz := (rmProjection_component W f J I).trans (ite_eq_right hn)
    rw [← hl J, ← supportInner_projection, hz, supportInner_zero_left]
  · have hz := (rmProjection_component W f I J).trans (ite_eq_right hJI)
    rw [← hl I, supportInner_projection, hz, supportInner_zero_right]

/-- Exact expansion of every subspace projection as a sum of components. -/
theorem rmLatticeComponent_sum {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (U : Subspace m) :
    (∑ L ∈ atOrBelow U, rmLatticeComponent W f L) = supportProjection W (↑U : Set (Point m)) f := by
  unfold rmLatticeComponent
  exact @sum_projectionComponent (Subspace m) (JointSupport (m := m) (r := r) W → ℝ)
    _ (subspaceFintype m) (subspaceDecidableLE m) (subspaceDecidableLT m) _ _
    (fun U => supportProjection W (↑U : Set (Point m))) f U

/-- The sum over all subspace components recovers the original observable. -/
theorem rmLatticeComponent_sum_all {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) :
    (∑ L, rmLatticeComponent W f L) = f := by
  have hAll : atOrBelow (⊤ : Subspace m) = univ := by
    ext L
    simp [atOrBelow]
  have hTop : ((⊤ : Subspace m) : Set (Point m)) = Set.univ := Submodule.top_coe
  have h := rmLatticeComponent_sum W f (⊤ : Subspace m)
  rw [hAll, hTop] at h
  exact h.trans (supportProjection_univ W f)

/-- The expansions into principal lower intervals determine all components. -/
theorem rmLatticeComponent_unique {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (F : Subspace m → JointSupport (m := m) (r := r) W → ℝ)
    (hF : ∀ U : Subspace m, (∑ L ∈ atOrBelow U, F L) = supportProjection W (↑U : Set (Point m)) f) :
    F = rmLatticeComponent W f := by
  unfold rmLatticeComponent
  exact @projectionComponent_unique (Subspace m) (JointSupport (m := m) (r := r) W → ℝ)
    _ (subspaceFintype m) (subspaceDecidableLE m) (subspaceDecidableLT m) _ _
    (fun U => supportProjection W (↑U : Set (Point m))) f F hF

/-- The unique orthogonal decomposition with the specified subspace projection sums. -/
theorem rmLatticeDecomposition {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) :
    ∃! F : Subspace m → JointSupport (m := m) (r := r) W → ℝ,
      (∑ L, F L) = f ∧
      (∀ U, (∑ L ∈ atOrBelow U, F L) = supportProjection W (↑U : Set (Point m)) f) ∧
      ∀ I J, I ≠ J → supportInner W (F I) (F J) = 0 := by
  refine ⟨rmLatticeComponent W f, ⟨rmLatticeComponent_sum_all W f, rmLatticeComponent_sum W f,
    fun _ _ h => rmLatticeComponent_orthogonal W f h⟩, ?_⟩
  intro F hF
  exact rmLatticeComponent_unique W f F hF.2.1

open InfoTheory.Solutions.ReedMullerCapacityGeneralDmcSupport (reedMullerCode_comp_linear)

private def relabelStateFn {m r k : ℕ} (A : Point m ≃ₗ[ZMod 2] Point m) (a : JointState m r k) :
    JointState m r k :=
  (⟨fun x => a.1.val (A x), reedMullerCode_comp_linear a.1.property A.toLinearMap⟩, fun x => a.2 (A x))

/-- A linear change of evaluation coordinates acts on the jointly realized
codeword and observation. -/
def relabelState {m r k : ℕ} (A : Point m ≃ₗ[ZMod 2] Point m) : JointState m r k ≃ JointState m r k :=
  ⟨relabelStateFn A, relabelStateFn A.symm,
    fun a => Prod.ext (Subtype.ext (funext fun x => by simp [relabelStateFn, LinearEquiv.apply_symm_apply]))
      (funext fun x => by simp [relabelStateFn, LinearEquiv.apply_symm_apply]),
    fun a => Prod.ext (Subtype.ext (funext fun x => by simp [relabelStateFn, LinearEquiv.symm_apply_apply]))
      (funext fun x => by simp [relabelStateFn, LinearEquiv.symm_apply_apply])⟩

/-- Linear relabeling preserves the actual joint word-and-output atom mass. -/
theorem jointAtom_relabelState {m r k : ℕ} (W : DMC Bool (Fin k))
    (A : Point m ≃ₗ[ZMod 2] Point m) (a : JointState m r k) :
    jointAtom W (relabelState A a) = jointAtom W a := by
  classical
  unfold jointAtom
  congr 1
  exact Equiv.prod_comp A.toEquiv (fun x => W.trans (decide (a.1.val x = 1)) (a.2 x))

/-- Linear relabeling on the positive support of the actual joint law. -/
def relabelJointSupport {m r k : ℕ} (W : DMC Bool (Fin k))
    (A : Point m ≃ₗ[ZMod 2] Point m) (a : JointSupport (m := m) (r := r) W) :
    JointSupport (m := m) (r := r) W :=
  ⟨relabelState A a.val, (jointAtom_relabelState W A a.val).symm ▸ a.property⟩

/-- Invariance under every binary linear automorphism, in the manuscript's
sense of relabeling both the codeword and the channel output. -/
def LinearInvariant {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) : Prop :=
  ∀ (A : Point m ≃ₗ[ZMod 2] Point m) (a : JointSupport (m := m) (r := r) W),
    f (relabelJointSupport W A a) = f a

private theorem jointAgree_relabelState {m r k : ℕ} (A : Point m ≃ₗ[ZMod 2] Point m)
    (U : Subspace m) (a b : JointState m r k) :
    jointAgree (↑U : Set _) (relabelState A a) (relabelState A b) ↔
      jointAgree (↑(U.map A.toLinearMap) : Set (Point m)) a b := by
  constructor
  · rintro h _ ⟨y, hy, rfl⟩
    exact h y hy
  · intro h x hx
    exact h (A x) ⟨x, hx, rfl⟩

private theorem jointAtomMass_map_relabelState {m r k : ℕ} (W : DMC Bool (Fin k))
    (A : Point m ≃ₗ[ZMod 2] Point m) (U : Subspace m) (a : JointState m r k) :
    jointAtomMass W (↑U : Set _) (relabelState A a) =
        jointAtomMass W (↑(U.map A.toLinearMap) : Set (Point m)) a := by
  classical
  unfold jointAtomMass
  rw [← (relabelState A).sum_comp (fun b =>
    if jointAgree (↑U : Set _) (relabelState A a) b then jointAtom W b else 0)]
  refine sum_congr rfl fun b _ => ?_
  rw [if_congr (jointAgree_relabelState A U a b) (jointAtom_relabelState W A b) rfl]

private theorem jointProjection_map_relabelState {m r k : ℕ} (W : DMC Bool (Fin k))
    (A : Point m ≃ₗ[ZMod 2] Point m) (U : Subspace m) (f : JointState m r k → ℝ)
    (a : JointState m r k) :
    jointProjection W (↑U : Set _) f (relabelState A a) =
        jointProjection W (↑(U.map A.toLinearMap) : Set (Point m)) (f ∘ relabelState A) a := by
  classical
  unfold jointProjection
  rw [jointAtomMass_map_relabelState W A U a, ← (relabelState A).sum_comp (fun b =>
    if jointAgree (↑U : Set _) (relabelState A a) b then jointAtom W b * f b else 0)]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  simp only [Function.comp_apply]
  rw [if_congr (jointAgree_relabelState A U a b) (by rw [jointAtom_relabelState W A b]) rfl]

private theorem extendFromSupport_invariant {m r k : ℕ} {W : DMC Bool (Fin k)}
    {f : JointSupport (m := m) (r := r) W → ℝ} (hf : LinearInvariant W f)
    (A : Point m ≃ₗ[ZMod 2] Point m) (a : JointState m r k) :
    extendFromSupport W f (relabelState A a) = extendFromSupport W f a := by
  unfold extendFromSupport
  by_cases h : 0 < jointAtom W a
  · rw [dite_eq_left h, dite_eq_left (by rwa [jointAtom_relabelState])]
    exact hf A ⟨a, h⟩
  · rw [dite_eq_right h, dite_eq_right (by rwa [jointAtom_relabelState])]

/-- The projected energy of a linearly invariant observable is preserved
under linear relabeling of the subspace. -/
theorem supportInner_projection_map {m r k : ℕ} (W : DMC Bool (Fin k))
    (A : Point m ≃ₗ[ZMod 2] Point m) (U : Subspace m) {f : JointSupport (r := r) W → ℝ}
    (h : LinearInvariant W f) :
    supportInner W (supportProjection W (↑U : Set _) f) (supportProjection W (↑U : Set _) f) =
      supportInner W (supportProjection W (↑(U.map A.toLinearMap) : Set (Point m)) f)
        (supportProjection W (↑(U.map A.toLinearMap) : Set (Point m)) f) := by
  classical
  let F := extendFromSupport W (supportProjection W (↑U : Set _) f)
  let G := extendFromSupport W (supportProjection W (↑(U.map A.toLinearMap) : Set (Point m)) f)
  have hMap (a : JointState m r k) : F (relabelState A a) = G a := by
    unfold F G extendFromSupport
    by_cases ha : 0 < jointAtom W a
    · rw [dite_eq_left ha, dite_eq_left (by rwa [jointAtom_relabelState])]
      change jointProjection W (↑U : Set _) (extendFromSupport W f) (relabelState A a) = _
      rw [jointProjection_map_relabelState W A U]
      have hId : (extendFromSupport W f) ∘ relabelState A = extendFromSupport W f := by
        funext b
        exact extendFromSupport_invariant h A b
      rw [hId]
      rfl
    · rw [dite_eq_right ha, dite_eq_right (by rwa [jointAtom_relabelState])]
  change jointInner W F F = jointInner W G G
  unfold jointInner
  rw [← (relabelState A).sum_comp (fun a => jointAtom W a * F a * F a)]
  exact sum_congr rfl fun a _ => by rw [jointAtom_relabelState W A a, hMap a]

private theorem extendFromSupport_sum {m r k : ℕ} (W : DMC Bool (Fin k)) {I : Type*}
    (s : Finset I) (F : I → JointSupport (m := m) (r := r) W → ℝ) (a : JointState m r k) :
    extendFromSupport W (∑ i ∈ s, F i) a = ∑ i ∈ s, extendFromSupport W (F i) a := by
  classical
  by_cases ha : 0 < jointAtom W a <;> simp [extendFromSupport, ha, Finset.sum_apply]

private theorem supportInner_sum_left {m r k : ℕ} (W : DMC Bool (Fin k)) {I : Type*}
    (s : Finset I) (F : I → JointSupport (m := m) (r := r) W → ℝ) (g : JointSupport W → ℝ) :
    supportInner W (∑ i ∈ s, F i) g = ∑ i ∈ s, supportInner W (F i) g := by
  classical
  unfold supportInner jointInner
  simp_rw [extendFromSupport_sum, mul_sum, sum_mul]
  rw [sum_comm]

private theorem supportInner_sum_right {m r k : ℕ} (W : DMC Bool (Fin k)) {I : Type*}
    (s : Finset I) (f : JointSupport (m := m) (r := r) W → ℝ) (G : I → JointSupport W → ℝ) :
    supportInner W f (∑ i ∈ s, G i) = ∑ i ∈ s, supportInner W f (G i) := by
  classical
  unfold supportInner jointInner
  simp_rw [extendFromSupport_sum, mul_sum]
  rw [sum_comm]

private theorem supportInner_sum_self_of_orthogonal {m r k : ℕ} (W : DMC Bool (Fin k)) {I : Type*}
    (s : Finset I) (F : I → JointSupport (m := m) (r := r) W → ℝ)
    (hF : ∀ i j, i ≠ j → supportInner W (F i) (F j) = 0) :
    supportInner W (∑ i ∈ s, F i) (∑ i ∈ s, F i) = ∑ i ∈ s, supportInner W (F i) (F i) := by
  classical
  rw [supportInner_sum_left]
  apply sum_congr rfl
  intro i hi
  rw [supportInner_sum_right]
  exact sum_eq_single i (fun j _ hj => hF i j hj.symm) (fun h => False.elim (h hi))

/-- The squared weighted norm of a projection is the sum of the energies of
the components indexed by its principal lower interval. -/
theorem supportInner_projection_eq_component_sum {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (U : Subspace m) :
    supportInner W (supportProjection W (↑U : Set _) f) (supportProjection W (↑U : Set _) f) =
      ∑ L ∈ atOrBelow U, supportInner W (rmLatticeComponent W f L) (rmLatticeComponent W f L) := by
  rw [← rmLatticeComponent_sum W f U]
  exact supportInner_sum_self_of_orthogonal W _ _ fun _ _ h => rmLatticeComponent_orthogonal W f h

section HyperplaneEnergy

noncomputable local instance (m : ℕ) : Fintype (Hyperplane m) := Fintype.ofFinite _

private noncomputable def hyperplaneWeight {m : ℕ} (L : Subspace m) : ℝ :=
  ((2 : ℝ) ^ (m - Module.finrank (ZMod 2) L) - 1) / ((2 : ℝ)^m - 1)

/-- All hyperplanes have the same projected energy for a linearly invariant
observable of the joint codeword and channel output. -/
theorem hyperplane_energy_eq {m r k : ℕ} (W : DMC Bool (Fin k))
    {f : JointSupport (m := m) (r := r) W → ℝ} (h : LinearInvariant W f) (H K : Hyperplane m) :
    supportInner W (supportProjection W (↑H.val : Set _) f) (supportProjection W (↑H.val : Set _) f) =
      supportInner W (supportProjection W (↑K.val : Set _) f) (supportProjection W (↑K.val : Set _) f) := by
  obtain ⟨A, hA⟩ := hyperplane_linear_transitive H K
  have he := supportInner_projection_map W A H.val h
  rw [hA] at he
  exact he

/-- The exact hyperplane energy average in Lemma 2. The count of hyperplanes
containing each subspace gives the coefficient of its orthogonal component. -/
theorem hyperplane_energy_formula {m r k : ℕ} (W : DMC Bool (Fin k))
    {f : JointSupport (m := m) (r := r) W → ℝ} (h : LinearInvariant W f) (H : Hyperplane m) :
    supportInner W (supportProjection W (↑H.val : Set _) f) (supportProjection W (↑H.val : Set _) f) =
      ∑ L, hyperplaneWeight L * supportInner W (rmLatticeComponent W f L) (rmLatticeComponent W f L) := by
  classical
  let E (L : Subspace m) := supportInner W (rmLatticeComponent W f L) (rmLatticeComponent W f L)
  let A (U : Hyperplane m) := supportInner W (supportProjection W (↑U.val : Set _) f)
    (supportProjection W (↑U.val : Set _) f)
  have hM : 0 < m := by have hh := H.property; omega
  have hCard : (Fintype.card (Hyperplane m) : ℝ) = (2 : ℝ)^m - 1 := by
    rw [← Nat.card_eq_fintype_card, card_hyperplane, Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ)^m))]
    push_cast
    rfl
  have hpos : 0 < (2 : ℝ)^m - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hM.ne')
  have hCount (L : Subspace m) :
      (∑ H : Hyperplane m, if L ≤ H.val then E L else 0) =
        ((2 : ℝ) ^ (m - Module.finrank (ZMod 2) L) - 1) * E L := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
    rw [← Nat.card_eq_fintype_card, card_hyperplane_contains,
      Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ)^(m - Module.finrank (ZMod 2) L)))]
    push_cast
    rfl
  have hExpand (U : Hyperplane m) : A U = ∑ L : Subspace m, if L ≤ U.val then E L else 0 := by
    rw [← sum_filter]
    exact supportInner_projection_eq_component_sum W f U.val
  change A H = _
  calc
    _ = (∑ U : Hyperplane m, A U) / ((2 : ℝ)^m - 1) := by
      simp_rw [show ∀ U, A U = A H from fun U => hyperplane_energy_eq W h U H]
      rw [sum_const, card_univ, nsmul_eq_mul, hCard, mul_div_cancel_left₀ _ hpos.ne']
    _ = (∑ L : Subspace m, ∑ U : Hyperplane m, if L ≤ U.val then E L else 0) / ((2 : ℝ)^m - 1) := by
      simp_rw [hExpand]
      rw [sum_comm]
    _ = _ := by
      rw [sum_div]
      apply sum_congr rfl
      intro L _
      rw [hCount]
      unfold hyperplaneWeight E
      ring

private theorem supportInner_self_nonneg {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) : 0 ≤ supportInner W f f := by
  classical
  unfold supportInner jointInner
  apply sum_nonneg
  intro a _
  rw [mul_assoc, ← sq]
  exact mul_nonneg (jointAtom_nonneg W a) (sq_nonneg _)

private theorem weight_bottom (m : ℕ) (hm : 0 < m) : hyperplaneWeight (⊥ : Subspace m) = 1 := by
  unfold hyperplaneWeight
  rw [finrank_bot, Nat.sub_zero, div_self]
  exact (sub_pos.mpr (one_lt_pow₀ (by norm_num) hm.ne')).ne'

private theorem weight_le_half {m : ℕ} (hm : 0 < m) {L : Subspace m} (hL : L ≠ ⊥) :
    hyperplaneWeight L ≤ 1 / 2 := by
  have hd : 0 < Module.finrank (ZMod 2) L :=
    Nat.pos_of_ne_zero (fun hz => hL (Submodule.finrank_eq_zero.mp hz))
  have hP : (2 : ℝ)^(m - Module.finrank (ZMod 2) L) ≤ (2 : ℝ)^(m - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow : (2 : ℝ)^m = (2 : ℝ)^(m - 1) * 2 := by
    rw [← pow_succ]
    exact congrArg (fun k : ℕ => (2 : ℝ)^k) (by omega)
  have hpos : 0 < (2 : ℝ)^m - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hm.ne')
  unfold hyperplaneWeight
  rw [div_le_div_iff₀ hpos (by norm_num)]
  linarith only [hP, hpow]

/-- The bound in Lemma 2 under the exact joint-law weighted squared norm. -/
theorem hyperplane_energy_le {m r k : ℕ} (W : DMC Bool (Fin k))
    {f : JointSupport (m := m) (r := r) W → ℝ} (h : LinearInvariant W f) (H : Hyperplane m) :
    supportInner W (supportProjection W (↑H.val : Set _) f) (supportProjection W (↑H.val : Set _) f) ≤
      supportInner W (supportProjection W ((⊥ : Subspace m) : Set (Point m)) f)
        (supportProjection W ((⊥ : Subspace m) : Set (Point m)) f) +
      (1 / 2) * supportInner W (f - supportProjection W ((⊥ : Subspace m) : Set (Point m)) f)
        (f - supportProjection W ((⊥ : Subspace m) : Set (Point m)) f) := by
  classical
  let F := rmLatticeComponent W f
  let E (L : Subspace m) := supportInner W (F L) (F L)
  let R : Finset (Subspace m) := univ.erase ⊥
  have hM : 0 < m := by have hh := H.property; omega
  have hBot : supportProjection W ((⊥ : Subspace m) : Set (Point m)) f = F ⊥ := by
    have h := (rmLatticeComponent_sum W f ⊥).symm
    have he : atOrBelow (⊥ : Subspace m) = {⊥} := by
      ext L
      simp [atOrBelow]
    rw [he, sum_singleton] at h
    exact h
  have hRest : (∑ L ∈ R, F L) = f - F ⊥ := by
    apply eq_sub_of_add_eq
    calc
      _ = ∑ L : Subspace m, F L := sum_erase_add _ _ (mem_univ _)
      _ = f := rmLatticeComponent_sum_all W f
  have hRestE : supportInner W (f - F ⊥) (f - F ⊥) = ∑ L ∈ R, E L := by
    rw [← hRest]
    exact supportInner_sum_self_of_orthogonal W _ _ fun _ _ h => rmLatticeComponent_orthogonal W f h
  rw [hyperplane_energy_formula W h H, hBot, hRestE]
  change (∑ L : Subspace m, hyperplaneWeight L * E L) ≤ E ⊥ + (1 / 2) * ∑ L ∈ R, E L
  rw [← sum_erase_add _ _ (mem_univ (⊥ : Subspace m)), weight_bottom m hM, one_mul,
    add_comm (∑ L ∈ R, hyperplaneWeight L * E L), mul_sum]
  apply add_le_add_right
  exact sum_le_sum (fun L hL => mul_le_mul_of_nonneg_right (weight_le_half hM (mem_erase.mp hL).1)
    (supportInner_self_nonneg W (F L)))

/-- The sum of all lattice components at or below a given dimension. -/
noncomputable def lowLatticeObservable {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (d : ℕ) : JointSupport (m := m) (r := r) W → ℝ := by
  classical
  exact ∑ L ∈ univ.filter (fun L : Subspace m => Module.finrank (ZMod 2) L ≤ d), rmLatticeComponent W f L

/-- The low-dimensional component sum is the orthogonal projection of the
original observable onto that part of the lattice. -/
theorem supportInner_lowLatticeObservable {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (d : ℕ) :
    supportInner W f (lowLatticeObservable W f d) =
      supportInner W (lowLatticeObservable W f d) (lowLatticeObservable W f d) := by
  classical
  let s : Finset (Subspace m) := univ.filter fun L => Module.finrank (ZMod 2) L ≤ d
  let F := rmLatticeComponent W f
  change supportInner W f (∑ L ∈ s, F L) = supportInner W (∑ L ∈ s, F L) (∑ L ∈ s, F L)
  have hDiag : ∀ L ∈ s, supportInner W f (F L) = supportInner W (F L) (F L) := by
    intro L _
    conv_lhs => rw [← rmLatticeComponent_sum_all W f]
    rw [supportInner_sum_left]
    exact sum_eq_single L (fun J _ h => rmLatticeComponent_orthogonal W f h)
      (fun h => (h (mem_univ L)).elim)
  rw [supportInner_sum_right, supportInner_sum_self_of_orthogonal W s F
    (fun _ _ h => rmLatticeComponent_orthogonal W f h)]
  exact sum_congr rfl hDiag

private theorem hyperplaneWeight_le_one {m : ℕ} (hm : 0 < m) (L : Subspace m) :
    hyperplaneWeight L ≤ 1 := by
  unfold hyperplaneWeight
  have hpos : 0 < (2 : ℝ)^m - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hm.ne')
  exact (div_le_one hpos).mpr (sub_le_sub_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) _)

private theorem hyperplaneWeight_le_inv_pow {m d : ℕ} (hm : 0 < m) (hd : d ≤ m)
    (L : Subspace m) (hL : d ≤ Module.finrank (ZMod 2) L) : hyperplaneWeight L ≤ ((2 : ℝ)^d)⁻¹ := by
  have hPos : 0 < (2 : ℝ)^m - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hm.ne')
  have hD : (1 : ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have hP : (2 : ℝ)^(m - Module.finrank (ZMod 2) L) ≤ (2 : ℝ)^(m - d) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hPow : (2 : ℝ)^(m - d) * (2 : ℝ)^d = (2 : ℝ)^m := by rw [← pow_add, Nat.sub_add_cancel hd]
  have hProd := mul_le_mul_of_nonneg_right hP (show (0 : ℝ) ≤ 2^d by positivity)
  unfold hyperplaneWeight
  rw [← one_div, div_le_div_iff₀ hPos (by positivity)]
  linarith only [hPow, hProd, hD]

/-- In the hyperplane energy formula, weights up to dimension `d` are at
most one and the higher-dimensional weights are bounded by `2⁻ᵈ`. -/
theorem hyperplane_energy_le_lowLatticeObservable {m r k : ℕ} (W : DMC Bool (Fin k))
    {f : JointSupport (m := m) (r := r) W → ℝ} (h : LinearInvariant W f) (H : Hyperplane m)
    (d : ℕ) (hd : d ≤ m) :
    supportInner W (supportProjection W (↑H.val : Set _) f) (supportProjection W (↑H.val : Set _) f) ≤
      supportInner W (lowLatticeObservable W f d) (lowLatticeObservable W f d) +
        ((2 : ℝ)^d)⁻¹ * supportInner W f f := by
  classical
  let F := rmLatticeComponent W f
  let E (L : Subspace m) := supportInner W (F L) (F L)
  let q (L : Subspace m) := Module.finrank (ZMod 2) L ≤ d
  let t : Finset (Subspace m) := univ.filter fun L => ¬ q L
  have hM : 0 < m := by have hh := H.property; omega
  have hLow : supportInner W (lowLatticeObservable W f d) (lowLatticeObservable W f d) =
      ∑ L ∈ univ.filter q, E L :=
    supportInner_sum_self_of_orthogonal W _ _ (fun _ _ h => rmLatticeComponent_orthogonal W f h)
  have hFull : supportInner W f f = ∑ L, E L := by
    conv_lhs => rw [← rmLatticeComponent_sum_all W f]
    exact supportInner_sum_self_of_orthogonal W _ _ (fun _ _ h => rmLatticeComponent_orthogonal W f h)
  rw [hyperplane_energy_formula W h H, hLow, hFull, ← sum_filter_add_sum_filter_not univ q]
  apply add_le_add
  · exact sum_le_sum (fun L _ => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hyperplaneWeight_le_one hM L)
        (supportInner_self_nonneg W (F L)))
  · rw [mul_sum]
    apply le_trans (sum_le_sum (s := t) (fun L hL => ?_))
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun L _ _ =>
        mul_nonneg (by positivity) (supportInner_self_nonneg W (F L))))
    exact mul_le_mul_of_nonneg_right (hyperplaneWeight_le_inv_pow hM hd L
      (le_of_lt (lt_of_not_ge (mem_filter.mp hL).2))) (supportInner_self_nonneg W (F L))

end HyperplaneEnergy

end ReedMullerLattice

run_cmd do
  for result in #[``sum_projectionComponent, ``projection_projectionComponent, ``projectionComponent_unique,
      ``supportProjection_comp, ``supportProjection_ambient, ``supportInner_eq_sum, ``supportInner_projection, ``rmLatticeComponent_congr,
      ``rmLatticeComponent_orthogonal,
      ``rmLatticeComponent_sum, ``rmLatticeComponent_sum_all, ``rmLatticeComponent_unique, ``rmLatticeDecomposition,
      ``jointAtom_relabelState, ``supportInner_projection_map,
      ``supportInner_projection_eq_component_sum, ``hyperplane_energy_eq,
      ``hyperplane_energy_formula, ``hyperplane_energy_le, ``supportInner_lowLatticeObservable,
      ``hyperplane_energy_le_lowLatticeObservable] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc

import InfoTheory.Bridge.BroadcastCoding
import InfoTheory.Bridge.WynerZiv
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.Regions
import InfoTheory.Known.CostConstrainedCoding

/-! Pair decoding for superposition codes with a common and one private
message. This adapts the broadcast packing argument to count error whenever
the first receiver misses either index, using the public typical sets and
conditional channel. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

section IndependentDraws

variable {α : Type*} [Fintype α]

private lemma bc_sum_pi_prod_mul_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ProbDist α) (i₀ : ι) (f : α → ℝ) :
    ∑ g : ι → α, (∏ i : ι, Q.pmf (g i)) * f (g i₀) = ∑ x : α, Q.pmf x * f x := by
  let F : ι → α → ℝ := fun i x => if i = i₀ then Q.pmf x * f x else Q.pmf x
  have hfun : ∀ g : ι → α,
      (∏ i : ι, Q.pmf (g i)) * f (g i₀) = ∏ i : ι, F i (g i) := by
    intro g
    rw [← Finset.mul_prod_erase Finset.univ (fun i => Q.pmf (g i)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i => F i (g i)) (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, F i (g i) =
        ∏ i ∈ Finset.univ.erase i₀, Q.pmf (g i) :=
      Finset.prod_congr rfl fun i hi => by simp [F, (Finset.mem_erase.mp hi).1]
    rw [hrest]; simp only [F, ↓reduceIte]; ring
  simp_rw [hfun, ← Fintype.prod_sum F]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ x : α, F i x) (Finset.mem_univ i₀)]
  have hi₀ : ∑ x : α, F i₀ x = ∑ x : α, Q.pmf x * f x := by simp [F]
  have hrest : ∏ i ∈ Finset.univ.erase i₀, ∑ x : α, F i x = 1 :=
    Finset.prod_eq_one fun i hi => by
      simp only [F, (Finset.mem_erase.mp hi).1, ↓reduceIte]; exact Q.sum_one
  rw [hi₀, hrest, mul_one]

private lemma bc_sum_pi_prod_mul_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ProbDist α) (i₀ i₁ : ι) (hne : i₁ ≠ i₀) (f h : α → ℝ) :
    ∑ g : ι → α, (∏ i : ι, Q.pmf (g i)) * (f (g i₀) * h (g i₁)) =
      (∑ x : α, Q.pmf x * f x) * (∑ x' : α, Q.pmf x' * h x') := by
  let F : ι → α → ℝ := fun i x =>
    if i = i₀ then Q.pmf x * f x else if i = i₁ then Q.pmf x * h x else Q.pmf x
  have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
  have hfun : ∀ g : ι → α,
      (∏ i : ι, Q.pmf (g i)) * (f (g i₀) * h (g i₁)) = ∏ i : ι, F i (g i) := by
    intro g
    rw [← Finset.mul_prod_erase Finset.univ (fun i => Q.pmf (g i)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i => Q.pmf (g i)) hi₁_mem,
        ← Finset.mul_prod_erase Finset.univ (fun i => F i (g i)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i => F i (g i)) hi₁_mem]
    have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase i₁, F i (g i) =
        ∏ i ∈ (Finset.univ.erase i₀).erase i₁, Q.pmf (g i) :=
      Finset.prod_congr rfl fun i hi => by
        have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
        have h2 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [F, h1, h2]
    rw [hrest]; simp only [F, hne, ↓reduceIte]; ring
  simp_rw [hfun, ← Fintype.prod_sum F]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ x : α, F i x) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i => ∑ x : α, F i x) hi₁_mem]
  have hi₀_sum : ∑ x : α, F i₀ x = ∑ x : α, Q.pmf x * f x := by simp [F]
  have hi₁_sum : ∑ x : α, F i₁ x = ∑ x : α, Q.pmf x * h x := by simp [F, hne]
  have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase i₁, ∑ x : α, F i x = 1 :=
    Finset.prod_eq_one fun i hi => by
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have h2 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp only [F, h1, h2, ↓reduceIte]; exact Q.sum_one
  rw [hi₀_sum, hi₁_sum, hrest, mul_one]

end IndependentDraws

section Packing

variable {U X Y₁ Y₂ : Type*} [Fintype U] [Fintype X] [Fintype Y₁] [Fintype Y₂]

private lemma bc_sum_ite_fst_power (W : BroadcastChannel X Y₁ Y₂) {n : ℕ} (x : Fin n → X)
    (p : (Fin n → Y₁) → Prop) [DecidablePred p] :
    ∑ y : Fin n → Y₁ × Y₂, (if p (fun i => (y i).1) then (W.power n).trans x y else 0) =
      ∑ y₁ : Fin n → Y₁, if p y₁ then ((bcMarginal1 W).power n).trans x y₁ else 0 :=
  sum_ite_fst_power W x p

private lemma bc_sum_ite_snd_power (W : BroadcastChannel X Y₁ Y₂) {n : ℕ} (x : Fin n → X)
    (p : (Fin n → Y₂) → Prop) [DecidablePred p] :
    ∑ y : Fin n → Y₁ × Y₂, (if p (fun i => (y i).2) then (W.power n).trans x y else 0) =
      ∑ y₂ : Fin n → Y₂, if p y₂ then ((bcMarginal2 W).power n).trans x y₂ else 0 :=
  sum_ite_snd_power W x p

private lemma condChannel_power_mul_iid (Pux : ProbDist (U × X)) (n : ℕ)
    (u : Fin n → U) (x : Fin n → X) :
    (iidDist Pux.fst n).pmf u * ((condChannelOfJoint Pux).power n).trans u x =
      (iidDist Pux n).pmf (fun i => (u i, x i)) :=
  (jointIidDist_eq_fst_mul_condChannelPower Pux n u x).symm

private lemma bcAuxJoint_map_UXY1 (W : BroadcastChannel X Y₁ Y₂) (Pux : ProbDist (U × X)) :
    (bcAuxJoint W Pux).map (fun z => (z.1, z.2.1)) =
      (dmcPrecomp (bcMarginal1 W) Prod.snd).joint Pux := by
  classical
  apply probDist_eq_of_pmf; rintro ⟨⟨u, x⟩, y₁⟩
  unfold ProbDist.map bcAuxJoint DMC.joint dmcPrecomp bcMarginal1; dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (u, x)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y₁]
    · simp [Finset.mul_sum]
    · intro y₁' _ hne; exact Finset.sum_eq_zero fun y₂ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro ux' _ hne; exact Finset.sum_eq_zero fun y _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma bcAuxJoint_map_XY1 (W : BroadcastChannel X Y₁ Y₂) (Pux : ProbDist (U × X)) :
    (bcAuxJoint W Pux).map (fun z => (z.1.2, z.2.1)) =
      (bcMarginal1 W).joint Pux.snd := by
  classical
  apply probDist_eq_of_pmf; rintro ⟨x, y₁⟩
  unfold ProbDist.map bcAuxJoint DMC.joint ProbDist.snd bcMarginal1; dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right, Finset.sum_eq_single x]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y₁]
    · simp [Finset.mul_sum]
    · intro y₁' _ hne; exact Finset.sum_eq_zero fun y₂ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x' _ hne; exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun y _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma bcAuxJoint_map_UY1_pmf (W : BroadcastChannel X Y₁ Y₂) (Pux : ProbDist (U × X))
    (u : U) (y₁ : Y₁) :
    ((bcAuxJoint W Pux).map (fun z => (z.1.1, z.2.1))).pmf (u, y₁) =
      ∑ x : X, Pux.pmf (u, x) * (bcMarginal1 W).trans x y₁ := by
  classical
  unfold ProbDist.map bcAuxJoint bcMarginal1; dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single u]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y₁]
    · simp [Finset.mul_sum]
    · intro y₁' _ hne; exact Finset.sum_eq_zero fun y₂ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u' _ hne; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma bcAuxJoint_map_UY2_pmf (W : BroadcastChannel X Y₁ Y₂) (Pux : ProbDist (U × X))
    (u : U) (y₂ : Y₂) :
    ((bcAuxJoint W Pux).map (fun z => (z.1.1, z.2.2))).pmf (u, y₂) =
      ∑ x : X, Pux.pmf (u, x) * (bcMarginal2 W).trans x y₂ := by
  classical
  unfold ProbDist.map bcAuxJoint bcMarginal2; dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single u]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single y₂]
    · simp [Finset.mul_sum]
    · intro y₂' _ hne; exact Finset.sum_eq_zero fun y₁ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u' _ hne; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Markov chain `U — X — Y₁` implies `I(U, X; Y₁) = I(X; Y₁)`. -/
private lemma bcAuxJoint_mutualInfo_UX_Y1_eq (W : BroadcastChannel X Y₁ Y₂)
    (Pux : ProbDist (U × X)) :
    mutualInfo ((bcAuxJoint W Pux).map (fun z => (z.1, z.2.1))) =
      mutualInfo ((bcAuxJoint W Pux).map (fun z => (z.1.2, z.2.1))) := by
  rw [bcAuxJoint_map_UXY1, bcAuxJoint_map_XY1]
  have h := dmcPrecomp_mutualInfo_eq (bcMarginal1 W) Pux Prod.snd
  rwa [map_snd_eq_snd] at h

private lemma condChannel_power_eq_div (Pux : ProbDist (U × X)) (n : ℕ)
    (u : Fin n → U) (x : Fin n → X) (hu : (iidDist Pux.fst n).pmf u ≠ 0) :
    ((condChannelOfJoint Pux).power n).trans u x =
      (iidDist Pux n).pmf (fun i => (u i, x i)) / (iidDist Pux.fst n).pmf u := by
  rw [eq_div_iff hu, mul_comm, condChannel_power_mul_iid]

/-- A single cloud in a superposition codebook: cloud center `u ∈ U^n` together with `M₁`
    satellite codewords `xs : Fin M₁ → X^n`. -/
private abbrev CloudCode (U X : Type*) (n M₁ : ℕ) :=
  (Fin n → U) × (Fin M₁ → Fin n → X)

/-- Distribution of a single random cloud `(U^n, (X^n(1), …, X^n(M₁)))` where `U^n ~ P_U^n`
    and each satellite `X^n(m₁)` is drawn conditionally i.i.d. `~ P_{X|U}^n(· | U^n)`. -/
private noncomputable def cloudDist (Pux : ProbDist (U × X)) (n M₁ : ℕ) :
    ProbDist (CloudCode U X n M₁) where
  pmf := fun c => (iidDist Pux.fst n).pmf c.1 *
    ∏ m₁ : Fin M₁, ((condChannelOfJoint Pux).power n).trans c.1 (c.2 m₁)
  nonneg := fun c => mul_nonneg ((iidDist Pux.fst n).nonneg c.1)
    (Finset.prod_nonneg fun m₁ _ => ((condChannelOfJoint Pux).power n).nonneg c.1 (c.2 m₁))
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ u : Fin n → U,
        ∑ xs : Fin M₁ → Fin n → X,
          (iidDist Pux.fst n).pmf u *
            ∏ m₁ : Fin M₁, ((condChannelOfJoint Pux).power n).trans u (xs m₁) =
        (iidDist Pux.fst n).pmf u := fun u => by
      rw [← Finset.mul_sum, ← Fintype.prod_sum]
      have h1 : ∏ _m₁ : Fin M₁, ∑ x : Fin n → X, ((condChannelOfJoint Pux).power n).trans u x = 1 :=
        Finset.prod_eq_one fun _ _ => ((condChannelOfJoint Pux).power n).sum_one u
      rw [h1, mul_one]
    simp_rw [hinner]
    exact (iidDist Pux.fst n).sum_one

private lemma cloudDist_sum_single_sat (Pux : ProbDist (U × X)) (n M₁ : ℕ)
    (m₁ : Fin M₁) (f : (Fin n → U) → (Fin n → X) → ℝ) :
    ∑ c : CloudCode U X n M₁, (cloudDist Pux n M₁).pmf c * f c.1 (c.2 m₁) =
      ∑ u : Fin n → U, ∑ x : Fin n → X, (iidDist Pux n).pmf (fun i => (u i, x i)) * f u x := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [cloudDist, mul_assoc]
  rw [← Finset.mul_sum]
  let Q : ProbDist (Fin n → X) := dmcRow ((condChannelOfJoint Pux).power n) u
  have hQ := bc_sum_pi_prod_mul_single Q m₁ (fun x => f u x)
  dsimp only [Q, dmcRow] at hQ
  rw [hQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, condChannel_power_mul_iid]

private lemma cloudDist_sum_pair_sat (Pux : ProbDist (U × X)) (n M₁ : ℕ)
    (m₁ m₁' : Fin M₁) (hne : m₁' ≠ m₁) (f g : (Fin n → U) → (Fin n → X) → ℝ) :
    ∑ c : CloudCode U X n M₁, (cloudDist Pux n M₁).pmf c * (f c.1 (c.2 m₁) * g c.1 (c.2 m₁')) =
      ∑ u : Fin n → U,
        (∑ x : Fin n → X, (iidDist Pux n).pmf (fun i => (u i, x i)) * f u x) *
        (∑ x' : Fin n → X, ((condChannelOfJoint Pux).power n).trans u x' * g u x') := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [cloudDist, mul_assoc]
  rw [← Finset.mul_sum]
  let Q : ProbDist (Fin n → X) := dmcRow ((condChannelOfJoint Pux).power n) u
  have hQ := bc_sum_pi_prod_mul_pair Q m₁ m₁' hne (fun x => f u x) (fun x' => g u x')
  dsimp only [Q, dmcRow] at hQ
  rw [hQ, ← mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, condChannel_power_mul_iid]

private lemma cloudDist_sum_center_only (Pux : ProbDist (U × X)) (n M₁ : ℕ)
    (f : (Fin n → U) → ℝ) :
    ∑ c : CloudCode U X n M₁, (cloudDist Pux n M₁).pmf c * f c.1 =
      ∑ u : Fin n → U, (iidDist Pux.fst n).pmf u * f u := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [cloudDist, mul_right_comm ((iidDist Pux.fst n).pmf u), ← Finset.mul_sum]
  have h1 : ∑ xs : Fin M₁ → Fin n → X,
      ∏ m₁ : Fin M₁, ((condChannelOfJoint Pux).power n).trans u (xs m₁) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => ((condChannelOfJoint Pux).power n).sum_one u
  rw [h1, mul_one]

private lemma supIid_UXY1_pmf (W : BroadcastChannel X Y₁ Y₂) (Pux : ProbDist (U × X))
    (n : ℕ) (u : Fin n → U) (x : Fin n → X) (y₁ : Fin n → Y₁) :
    (iidDist Pux n).pmf (fun i => (u i, x i)) * ((bcMarginal1 W).power n).trans x y₁ =
      (iidDist ((bcAuxJoint W Pux).map (fun z => (z.1, z.2.1))) n).pmf
        (supZipEquiv U X Y₁ n (u, x, y₁)) := by
  rw [bcAuxJoint_map_UXY1]
  unfold iidDist DMC.power DMC.joint dmcPrecomp
  simp only [supZipEquiv, Equiv.coe_fn_mk]
  rw [← Finset.prod_mul_distrib]

private lemma supIid_UY1_marginal (W : BroadcastChannel X Y₁ Y₂) (Pux : ProbDist (U × X))
    (n : ℕ) (u : Fin n → U) (y₁ : Fin n → Y₁) :
    ∑ x : Fin n → X, (iidDist Pux n).pmf (fun i => (u i, x i)) *
        ((bcMarginal1 W).power n).trans x y₁ =
      (iidDist ((bcAuxJoint W Pux).map (fun z => (z.1.1, z.2.1))) n).pmf
        (fun i => (u i, y₁ i)) := by
  have hfun : ∀ x : Fin n → X,
      (iidDist Pux n).pmf (fun i => (u i, x i)) * ((bcMarginal1 W).power n).trans x y₁ =
        ∏ i : Fin n, Pux.pmf (u i, x i) * (bcMarginal1 W).trans (x i) (y₁ i) := fun x => by
    unfold iidDist DMC.power; dsimp only; rw [← Finset.prod_mul_distrib]
  simp_rw [hfun]
  rw [← Fintype.prod_sum (fun i x => Pux.pmf (u i, x) * (bcMarginal1 W).trans x (y₁ i))]
  unfold iidDist; dsimp only
  exact Finset.prod_congr rfl fun i _ => (bcAuxJoint_map_UY1_pmf W Pux (u i) (y₁ i)).symm

private lemma supIid_Y1_marginal (W : BroadcastChannel X Y₁ Y₂) (Pux : ProbDist (U × X))
    (n : ℕ) (y₁ : Fin n → Y₁) :
    ∑ u : Fin n → U, ∑ x : Fin n → X,
        (iidDist Pux n).pmf (fun i => (u i, x i)) * ((bcMarginal1 W).power n).trans x y₁ =
      (iidDist ((bcAuxJoint W Pux).map (fun z => z.2.1)) n).pmf y₁ := by
  simp_rw [supIid_UY1_marginal]
  change (jointIidDist ((bcAuxJoint W Pux).map (fun z => (z.1.1, z.2.1))) n).snd.pmf y₁ = _
  rw [jointIidDist_snd]
  have hsnd : ((bcAuxJoint W Pux).map (fun z => (z.1.1, z.2.1))).snd =
      (bcAuxJoint W Pux).map (fun z => z.2.1) := by
    rw [← map_snd_eq_snd, map_comp_eq]; rfl
  rw [hsnd]

private lemma supIid_UY2_marginal (W : BroadcastChannel X Y₁ Y₂) (Pux : ProbDist (U × X))
    (n : ℕ) (u : Fin n → U) (y₂ : Fin n → Y₂) :
    ∑ x : Fin n → X, (iidDist Pux n).pmf (fun i => (u i, x i)) *
        ((bcMarginal2 W).power n).trans x y₂ =
      (jointIidDist ((bcAuxJoint W Pux).map (fun z => (z.1.1, z.2.2))) n).pmf (u, y₂) := by
  have hfun : ∀ x : Fin n → X,
      (iidDist Pux n).pmf (fun i => (u i, x i)) * ((bcMarginal2 W).power n).trans x y₂ =
        ∏ i : Fin n, Pux.pmf (u i, x i) * (bcMarginal2 W).trans (x i) (y₂ i) := fun x => by
    unfold iidDist DMC.power; dsimp only; rw [← Finset.prod_mul_distrib]
  simp_rw [hfun]
  rw [← Fintype.prod_sum (fun i x => Pux.pmf (u i, x) * (bcMarginal2 W).trans x (y₂ i))]
  unfold jointIidDist; dsimp only
  exact Finset.prod_congr rfl fun i _ => (bcAuxJoint_map_UY2_pmf W Pux (u i) (y₂ i)).symm

private lemma supIid_Y2_marginal (W : BroadcastChannel X Y₁ Y₂) (Pux : ProbDist (U × X))
    (n : ℕ) (y₂ : Fin n → Y₂) :
    ∑ u : Fin n → U, ∑ x : Fin n → X,
        (iidDist Pux n).pmf (fun i => (u i, x i)) * ((bcMarginal2 W).power n).trans x y₂ =
      (iidDist ((bcAuxJoint W Pux).map (fun z => (z.1.1, z.2.2))).snd n).pmf y₂ := by
  simp_rw [supIid_UY2_marginal]
  change (jointIidDist ((bcAuxJoint W Pux).map (fun z => (z.1.1, z.2.2))) n).snd.pmf y₂ = _
  rw [jointIidDist_snd]

private lemma supTypicalSet_card_le (W : BroadcastChannel X Y₁ Y₂) (Pux : ProbDist (U × X))
    (n : ℕ) (ε : ℝ) :
    ((supTypicalSet W Pux n ε).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy ((bcAuxJoint W Pux).map (fun z => (z.1, z.2.1))) + ε)) := by
  classical
  have hle : (supTypicalSet W Pux n ε).card ≤
      (weakTypicalSet ((bcAuxJoint W Pux).map (fun z => (z.1, z.2.1))) n ε).card := by
    refine Finset.card_le_card_of_injOn (supZipEquiv U X Y₁ n) ?_ ?_
    · intro t ht; exact ((mem_supTypicalSet W Pux n ε t).mp ht).2.2.2.2
    · intro t₁ _ t₂ _ h; exact (supZipEquiv U X Y₁ n).injective h
  exact le_trans (by exact_mod_cast hle) (weakTypicalSet_card_le _ n ε)

private lemma supTypicalSet_indep_bounds
    (W : BroadcastChannel X Y₁ Y₂) (Pux : ProbDist (U × X)) (n : ℕ) (ε : ℝ) :
    let J := bcAuxJoint W Pux
    let P_Y1 := J.map (fun z => z.2.1)
    let P_UY1 := J.map (fun z => (z.1.1, z.2.1))
    let A := supTypicalSet W Pux n ε
    (∑ t ∈ A, (iidDist P_UY1 n).pmf (fun i => (t.1 i, t.2.2 i)) *
        ((condChannelOfJoint Pux).power n).trans t.1 t.2.1 ≤
      (2 : ℝ) ^ (-((n : ℝ) * (condMutualInfo (J.map (fun z => (z.1.2, z.2.1, z.1.1))) - 4 * ε)))) ∧
    (∑ t ∈ A, (iidDist Pux n).pmf (fun i => (t.1 i, t.2.1 i)) * (iidDist P_Y1 n).pmf t.2.2 ≤
      (2 : ℝ) ^ (-((n : ℝ) * (mutualInfo (J.map (fun z => (z.1.2, z.2.1))) - 3 * ε)))) := by
  classical
  dsimp only
  let J := bcAuxJoint W Pux
  let P_Y1 := J.map (fun z => z.2.1)
  let P_UY1 := J.map (fun z => (z.1.1, z.2.1))
  let P_UXY1 := J.map (fun z => (z.1, z.2.1))
  let A := supTypicalSet W Pux n ε
  constructor
  · -- Event E₁: same cloud, wrong satellite
    have hterm : ∀ t ∈ A,
        (iidDist P_UY1 n).pmf (fun i => (t.1 i, t.2.2 i)) *
          ((condChannelOfJoint Pux).power n).trans t.1 t.2.1 ≤
        (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_UY1 - ε))) *
        ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux - ε))) /
         (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux.fst + ε)))) := by
      intro t ht
      have hm := (mem_supTypicalSet W Pux n ε t).mp ht
      have hu := hm.1
      have hux := hm.2.1
      have huy1 := hm.2.2.2.1
      simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hux huy1
      have hupos : 0 < (iidDist Pux.fst n).pmf t.1 :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hu.1
      rw [condChannel_power_eq_div Pux n t.1 t.2.1 hupos.ne']
      have hdiv : (iidDist Pux n).pmf (fun i => (t.1 i, t.2.1 i)) / (iidDist Pux.fst n).pmf t.1 ≤
          (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux - ε))) /
          (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux.fst + ε))) :=
        div_le_div₀ (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hux.2
          (Real.rpow_pos_of_pos (by norm_num) _) hu.1
      exact mul_le_mul huy1.2 hdiv (div_nonneg ((iidDist Pux n).nonneg _) hupos.le)
        (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
    have hcmi_eq : condMutualInfo (J.map (fun z => (z.1.2, z.2.1, z.1.1))) =
        shannonEntropy Pux + shannonEntropy P_UY1 - shannonEntropy P_UXY1 - shannonEntropy Pux.fst := by
      let e : ((U × X) × Y₁) ≃ (X × Y₁ × U) :=
        { toFun := fun t => (t.1.2, t.2, t.1.1)
          invFun := fun t => ((t.2.2, t.1), t.2.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have h1 : (J.map (fun z => (z.1.2, z.2.1, z.1.1))).map (fun t => (t.1, t.2.2)) =
          Pux.map Prod.swap := by
        rw [map_comp_eq]
        have hJux : J.map (fun z => z.1) = Pux := by
          have : J.map (fun z => z.1) = P_UXY1.map Prod.fst := by rw [map_comp_eq]; rfl
          rw [this, map_fst_eq_fst]; dsimp only [P_UXY1, J]; rw [bcAuxJoint_map_UXY1, dmc_joint_fst]
        rw [← hJux, map_comp_eq]; rfl
      have h2 : (J.map (fun z => (z.1.2, z.2.1, z.1.1))).map (fun t => (t.2.1, t.2.2)) =
          P_UY1.map Prod.swap := by
        rw [map_comp_eq, map_comp_eq]; rfl
      have h3 : (J.map (fun z => (z.1.2, z.2.1, z.1.1))).map (fun t => t.2.2) = Pux.fst := by
        rw [map_comp_eq]
        have hJux : J.map (fun z => z.1) = Pux := by
          have : J.map (fun z => z.1) = P_UXY1.map Prod.fst := by rw [map_comp_eq]; rfl
          rw [this, map_fst_eq_fst]; dsimp only [P_UXY1, J]; rw [bcAuxJoint_map_UXY1, dmc_joint_fst]
        rw [← map_fst_eq_fst, ← hJux, map_comp_eq]; rfl
      have h4 : J.map (fun z => (z.1.2, z.2.1, z.1.1)) = P_UXY1.map e := by
        rw [map_comp_eq]; rfl
      unfold condMutualInfo; dsimp only
      rw [h1, h2, h3, h4, shannonEntropy_swap, shannonEntropy_swap, shannonEntropy_map_equiv e]
    calc ∑ t ∈ A, (iidDist P_UY1 n).pmf (fun i => (t.1 i, t.2.2 i)) *
            ((condChannelOfJoint Pux).power n).trans t.1 t.2.1
      _ ≤ ∑ _t ∈ A, ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_UY1 - ε))) *
            ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux - ε))) /
             (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux.fst + ε))))) := Finset.sum_le_sum hterm
      _ = (A.card : ℝ) * ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_UY1 - ε))) *
            ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux - ε))) /
             (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux.fst + ε))))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy P_UXY1 + ε)) *
            ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_UY1 - ε))) *
             ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux - ε))) /
              (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux.fst + ε))))) :=
          mul_le_mul_of_nonneg_right (supTypicalSet_card_le W Pux n ε) (by positivity)
      _ = (2 : ℝ) ^ (-((n : ℝ) *
            (condMutualInfo (J.map (fun z => (z.1.2, z.2.1, z.1.1))) - 4 * ε))) := by
          rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; rw [hcmi_eq]; ring
  · -- Event E₂: wrong cloud, any satellite
    have hterm : ∀ t ∈ A,
        (iidDist Pux n).pmf (fun i => (t.1 i, t.2.1 i)) * (iidDist P_Y1 n).pmf t.2.2 ≤
        (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux - ε))) *
        (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_Y1 - ε))) := by
      intro t ht
      have hm := (mem_supTypicalSet W Pux n ε t).mp ht
      have hux := hm.2.1
      have hy1 := hm.2.2.1
      simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hux hy1
      exact mul_le_mul hux.2 hy1.2 ((iidDist P_Y1 n).nonneg _)
        (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
    have hmi_eq : mutualInfo (J.map (fun z => (z.1.2, z.2.1))) =
        shannonEntropy Pux + shannonEntropy P_Y1 - shannonEntropy P_UXY1 := by
      rw [← bcAuxJoint_mutualInfo_UX_Y1_eq]
      have hfst : P_UXY1.fst = Pux := by
        dsimp only [P_UXY1, J]; rw [bcAuxJoint_map_UXY1, dmc_joint_fst]
      have hsnd : P_UXY1.snd = P_Y1 := by
        rw [← map_snd_eq_snd, map_comp_eq]; rfl
      unfold mutualInfo
      change shannonEntropy P_UXY1.fst + shannonEntropy P_UXY1.snd - shannonEntropy P_UXY1 = _
      rw [hfst, hsnd]
    calc ∑ t ∈ A, (iidDist Pux n).pmf (fun i => (t.1 i, t.2.1 i)) * (iidDist P_Y1 n).pmf t.2.2
      _ ≤ ∑ _t ∈ A, ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux - ε))) *
            (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_Y1 - ε)))) := Finset.sum_le_sum hterm
      _ = (A.card : ℝ) * ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux - ε))) *
            (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_Y1 - ε)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy P_UXY1 + ε)) *
            ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Pux - ε))) *
             (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_Y1 - ε)))) :=
          mul_le_mul_of_nonneg_right (supTypicalSet_card_le W Pux n ε) (by positivity)
      _ = (2 : ℝ) ^ (-((n : ℝ) * (mutualInfo (J.map (fun z => (z.1.2, z.2.1))) - 3 * ε))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; rw [hmi_eq]; ring

/-- Receiver 1's joint-typicality superposition decoder: outputs the unique pair `(m₁, m₂)`
    such that `(u(m₂), x(m₂, m₁), y₁) ∈ supTypicalSet W Pux n ε`, or `(0, 0)` otherwise. -/
private noncomputable def pairTypicalDecoder (W : BroadcastChannel X Y₁ Y₂) (Pux : ProbDist (U × X))
    (n M₁ M₂ : ℕ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (ε : ℝ)
    (clouds : Fin M₂ → CloudCode U X n M₁) (y₁ : Fin n → Y₁) : Fin M₁ × Fin M₂ := by
  classical
  exact if h : ∃! m : Fin M₁ × Fin M₂,
      ((clouds m.2).1, (clouds m.2).2 m.1, y₁) ∈ supTypicalSet W Pux n ε then
    Classical.choose h
  else
    (⟨0, hM₁⟩, ⟨0, hM₂⟩)

open Classical in
private lemma pairTypicalDecoder_error_indicator_le (W : BroadcastChannel X Y₁ Y₂)
    (Pux : ProbDist (U × X)) (n M₁ M₂ : ℕ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (ε : ℝ)
    (clouds : Fin M₂ → CloudCode U X n M₁) (y₁ : Fin n → Y₁) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    let A := supTypicalSet W Pux n ε
    (if pairTypicalDecoder W Pux n M₁ M₂ hM₁ hM₂ ε clouds y₁ ≠ (m₁,m₂) then (1 : ℝ) else 0) ≤
      (if ((clouds m₂).1, (clouds m₂).2 m₁, y₁) ∉ A then (1 : ℝ) else 0) +
      (∑ m₁' ∈ Finset.univ.erase m₁,
        if ((clouds m₂).1, (clouds m₂).2 m₁', y₁) ∈ A then (1 : ℝ) else 0) +
      (∑ m₂' ∈ Finset.univ.erase m₂, ∑ m₁' : Fin M₁,
        if ((clouds m₂').1, (clouds m₂').2 m₁', y₁) ∈ A then (1 : ℝ) else 0) := by
  dsimp only
  let A := supTypicalSet W Pux n ε
  have hnn1 : (0 : ℝ) ≤ ∑ m₁' ∈ Finset.univ.erase m₁,
      if ((clouds m₂).1, (clouds m₂).2 m₁', y₁) ∈ A then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hnn2 : (0 : ℝ) ≤ ∑ m₂' ∈ Finset.univ.erase m₂, ∑ m₁' : Fin M₁,
      if ((clouds m₂').1, (clouds m₂').2 m₁', y₁) ∈ A then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases herr : pairTypicalDecoder W Pux n M₁ M₂ hM₁ hM₂ ε clouds y₁ ≠ (m₁,m₂)
  · rw [ite_eq_left herr]
    by_cases hm : ((clouds m₂).1, (clouds m₂).2 m₁, y₁) ∈ A
    · rw [ite_eq_right (not_not.mpr hm), zero_add]
      have hex : ∃ m' : Fin M₁ × Fin M₂, m' ≠ (m₁, m₂) ∧
          ((clouds m'.2).1, (clouds m'.2).2 m'.1, y₁) ∈ A := by
        by_contra hnone; push Not at hnone
        have huniq : ∃! m : Fin M₁ × Fin M₂, ((clouds m.2).1, (clouds m.2).2 m.1, y₁) ∈ A :=
          ⟨(m₁, m₂), hm, fun m hm' => by by_contra hne; exact hnone m hne hm'⟩
        have hdec : pairTypicalDecoder W Pux n M₁ M₂ hM₁ hM₂ ε clouds y₁ = (m₁, m₂) := by
          unfold pairTypicalDecoder
          split_ifs with h'
          · have hspec := Classical.choose_spec h'
            by_contra hne; exact hnone _ hne hspec.1
          · exact absurd huniq h'
        exact herr hdec
      obtain ⟨⟨m₁', m₂'⟩, hne, hmem'⟩ := hex
      by_cases hm2 : m₂' = m₂
      · subst hm2
        have hm1 : m₁' ≠ m₁ := fun h => hne (by subst h; rfl)
        have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.univ.erase m₁,
            if ((clouds m₂').1, (clouds m₂').2 k, y₁) ∈ A then (1 : ℝ) else 0 := by
          calc (1 : ℝ) = (if ((clouds m₂').1, (clouds m₂').2 m₁', y₁) ∈ A then (1 : ℝ) else 0) := by
                rw [ite_eq_left hmem']
            _ ≤ _ := Finset.single_le_sum
                (f := fun k => if ((clouds m₂').1, (clouds m₂').2 k, y₁) ∈ A then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num)
                (Finset.mem_erase.mpr ⟨hm1, Finset.mem_univ m₁'⟩)
        linarith
      · have h2 : (1 : ℝ) ≤ ∑ k₂ ∈ Finset.univ.erase m₂, ∑ k₁ : Fin M₁,
            if ((clouds k₂).1, (clouds k₂).2 k₁, y₁) ∈ A then (1 : ℝ) else 0 := by
          have hin : (1 : ℝ) ≤ ∑ k₁ : Fin M₁,
              if ((clouds m₂').1, (clouds m₂').2 k₁, y₁) ∈ A then (1 : ℝ) else 0 := by
            calc (1 : ℝ) = (if ((clouds m₂').1, (clouds m₂').2 m₁', y₁) ∈ A then (1 : ℝ) else 0) := by
                  rw [ite_eq_left hmem']
              _ ≤ _ := Finset.single_le_sum
                  (f := fun k₁ => if ((clouds m₂').1, (clouds m₂').2 k₁, y₁) ∈ A then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ m₁')
          exact le_trans hin (Finset.single_le_sum
            (f := fun k₂ => ∑ k₁ : Fin M₁, if ((clouds k₂).1, (clouds k₂).2 k₁, y₁) ∈ A then (1 : ℝ) else 0)
            (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hm2, Finset.mem_univ m₂'⟩))
        linarith
    · rw [ite_eq_left hm]; linarith
  · rw [ite_eq_right herr]
    have h0 : (0 : ℝ) ≤ if ((clouds m₂).1, (clouds m₂).2 m₁, y₁) ∉ A then (1 : ℝ) else 0 := by
      split_ifs <;> norm_num
    linarith

open Classical in
private lemma supTypicalDec2_err_indicator_le (P_UY2 : ProbDist (U × Y₂))
    (n M₂ : ℕ) (hM₂ : 0 < M₂) (ε : ℝ)
    (uCode : Fin M₂ → Fin n → U) (y₂ : Fin n → Y₂) (m₂ : Fin M₂) :
    let A₂ := jointTypicalSet P_UY2 n ε
    (if jointTypicalDec P_UY2 n M₂ hM₂ ε uCode y₂ ≠ m₂ then (1 : ℝ) else 0) ≤
      (if (uCode m₂, y₂) ∉ A₂ then (1 : ℝ) else 0) +
      ∑ m₂' ∈ Finset.univ.erase m₂,
        (if (uCode m₂', y₂) ∈ A₂ then (1 : ℝ) else 0) := by
  dsimp only
  let A₂ := jointTypicalSet P_UY2 n ε
  have hnn : (0 : ℝ) ≤ ∑ m₂' ∈ Finset.univ.erase m₂,
      if (uCode m₂', y₂) ∈ A₂ then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases herr : jointTypicalDec P_UY2 n M₂ hM₂ ε uCode y₂ ≠ m₂
  · rw [ite_eq_left herr]
    by_cases hm : (uCode m₂, y₂) ∈ A₂
    · rw [ite_eq_right (not_not.mpr hm), zero_add]
      have hex : ∃ m₂' : Fin M₂, m₂' ≠ m₂ ∧ (uCode m₂', y₂) ∈ A₂ := by
        by_contra hnone; push Not at hnone
        have huniq : ∃! k : Fin M₂, (uCode k, y₂) ∈ A₂ :=
          ⟨m₂, hm, fun k hk => by by_contra hne; exact hnone k hne hk⟩
        have hdec : jointTypicalDec P_UY2 n M₂ hM₂ ε uCode y₂ = m₂ := by
          unfold jointTypicalDec
          split_ifs with h'
          · have hspec := Classical.choose_spec h'
            by_contra hne; exact hnone _ hne hspec.1
          · exact absurd huniq h'
        exact herr hdec
      obtain ⟨m₂', hm2', hmem'⟩ := hex
      calc (1 : ℝ) = (if (uCode m₂', y₂) ∈ A₂ then (1 : ℝ) else 0) := by rw [ite_eq_left hmem']
        _ ≤ _ := Finset.single_le_sum
            (f := fun k => if (uCode k, y₂) ∈ A₂ then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hm2', Finset.mem_univ m₂'⟩)
    · rw [ite_eq_left hm]; linarith
  · rw [ite_eq_right herr]
    have h0 : (0 : ℝ) ≤ if (uCode m₂, y₂) ∉ A₂ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    linarith

/-- The finite superposition packing bound with both labels decoded at the
first receiver. The average error counts either a wrong pair at the first
receiver or a wrong common label at the second receiver. -/
theorem pair_superposition_random_coding_bound (W : BroadcastChannel X Y₁ Y₂)
    (Pux : ProbDist (U × X)) (n M₁ M₂ : ℕ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (ε : ℝ) :
    let J := bcAuxJoint W Pux
    let P_UY2 := J.map (fun z => (z.1.1, z.2.2))
    let P_UXY1 := J.map (fun z => (z.1, z.2.1))
    ∃ (enc : Fin M₁ → Fin M₂ → Fin n → X)
      (dec₁ : (Fin n → Y₁) → Fin M₁ × Fin M₂)
      (dec₂ : (Fin n → Y₂) → Fin M₂),
      ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
          (if dec₁ (fun i => (y i).1) ≠ (m₁,m₂) ∨ dec₂ (fun i => (y i).2) ≠ m₂
           then (W.power n).trans (enc m₁ m₂) y else 0) ≤
        (1 - ∑ t ∈ supTypicalSet W Pux n ε, (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n t)) +
        (1 - ∑ xy ∈ jointTypicalSet P_UY2 n ε, (jointIidDist P_UY2 n).pmf xy) +
        ((M₁ - 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-((n : ℝ) * (condMutualInfo (J.map (fun z => (z.1.2, z.2.1, z.1.1))) - 4 * ε))) +
        (((M₂ - 1 : ℕ) * M₁ : ℕ) : ℝ) *
          (2 : ℝ) ^ (-((n : ℝ) * (mutualInfo (J.map (fun z => (z.1.2, z.2.1))) - 3 * ε))) +
        ((M₂ - 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-((n : ℝ) * (mutualInfo P_UY2 - 3 * ε))) := by
  classical
  dsimp only
  let J := bcAuxJoint W Pux
  let P_UY2 := J.map (fun z => (z.1.1, z.2.2))
  let P_UXY1 := J.map (fun z => (z.1, z.2.1))
  let P_UY1 := J.map (fun z => (z.1.1, z.2.1))
  let P_Y1 := J.map (fun z => z.2.1)
  let A₁ := supTypicalSet W Pux n ε
  let A₂ := jointTypicalSet P_UY2 n ε
  let Q := cloudDist Pux n M₁
  let w : (Fin M₂ → CloudCode U X n M₁) → ℝ := fun clouds => ∏ m₂ : Fin M₂, Q.pmf (clouds m₂)
  have hw0 : ∀ clouds, 0 ≤ w clouds := fun clouds => Finset.prod_nonneg fun m₂ _ => Q.nonneg _
  have hw1 : ∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds = 1 := by
    unfold w; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => Q.sum_one
  let dec₁Of : (Fin M₂ → CloudCode U X n M₁) → (Fin n → Y₁) → Fin M₁ × Fin M₂ :=
    fun clouds y₁ => pairTypicalDecoder W Pux n M₁ M₂ hM₁ hM₂ ε clouds y₁
  let dec₂Of : (Fin M₂ → CloudCode U X n M₁) → (Fin n → Y₂) → Fin M₂ :=
    fun clouds y₂ => jointTypicalDec P_UY2 n M₂ hM₂ ε (fun m₂ => (clouds m₂).1) y₂
  let bcErr : (Fin M₂ → CloudCode U X n M₁) → ℝ := fun clouds =>
    ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
        if dec₁Of clouds (fun i => (y i).1) ≠ (m₁,m₂) ∨ dec₂Of clouds (fun i => (y i).2) ≠ m₂
        then (W.power n).trans ((clouds m₂).2 m₁) y else 0
  let B : ℝ :=
    (1 - ∑ t ∈ A₁, (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n t)) +
    (1 - ∑ xy ∈ A₂, (jointIidDist P_UY2 n).pmf xy) +
    ((M₁ - 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (-((n : ℝ) * (condMutualInfo (J.map (fun z => (z.1.2, z.2.1, z.1.1))) - 4 * ε))) +
    (((M₂ - 1 : ℕ) * M₁ : ℕ) : ℝ) *
      (2 : ℝ) ^ (-((n : ℝ) * (mutualInfo (J.map (fun z => (z.1.2, z.2.1))) - 3 * ε))) +
    ((M₂ - 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (-((n : ℝ) * (mutualInfo P_UY2 - 3 * ε)))
  -- Bound the expected error for any fixed message pair `(m₁, m₂)`
  have hpair : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
      ∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
        (∑ y : Fin n → Y₁ × Y₂,
          if dec₁Of clouds (fun i => (y i).1) ≠ (m₁,m₂) ∨ dec₂Of clouds (fun i => (y i).2) ≠ m₂
          then (W.power n).trans ((clouds m₂).2 m₁) y else 0) ≤ B := by
    intro m₁ m₂
    -- Step 1: Union bound splitting into Receiver 1 error + Receiver 2 error
    have hsplit_rx : ∀ clouds : Fin M₂ → CloudCode U X n M₁,
        (∑ y : Fin n → Y₁ × Y₂,
          if dec₁Of clouds (fun i => (y i).1) ≠ (m₁,m₂) ∨ dec₂Of clouds (fun i => (y i).2) ≠ m₂
          then (W.power n).trans ((clouds m₂).2 m₁) y else 0) ≤
        (∑ y₁ : Fin n → Y₁,
          ((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
            (if dec₁Of clouds y₁ ≠ (m₁,m₂) then (1 : ℝ) else 0)) +
        (∑ y₂ : Fin n → Y₂,
          ((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
            (if dec₂Of clouds y₂ ≠ m₂ then (1 : ℝ) else 0)) := by
      intro clouds
      have hor : ∀ y : Fin n → Y₁ × Y₂,
          (if dec₁Of clouds (fun i => (y i).1) ≠ (m₁,m₂) ∨ dec₂Of clouds (fun i => (y i).2) ≠ m₂
           then (W.power n).trans ((clouds m₂).2 m₁) y else 0) ≤
          (if dec₁Of clouds (fun i => (y i).1) ≠ (m₁,m₂) then (W.power n).trans ((clouds m₂).2 m₁) y else 0) +
          (if dec₂Of clouds (fun i => (y i).2) ≠ m₂ then (W.power n).trans ((clouds m₂).2 m₁) y else 0) := by
        intro y; have hnn := (W.power n).nonneg ((clouds m₂).2 m₁) y
        by_cases h1 : dec₁Of clouds (fun i => (y i).1) ≠ (m₁,m₂) <;>
        by_cases h2 : dec₂Of clouds (fun i => (y i).2) ≠ m₂ <;>
        simp [h1, h2, hnn]
      calc _ ≤ (∑ y, if dec₁Of clouds (fun i => (y i).1) ≠ (m₁,m₂) then (W.power n).trans ((clouds m₂).2 m₁) y else 0) +
               (∑ y, if dec₂Of clouds (fun i => (y i).2) ≠ m₂ then (W.power n).trans ((clouds m₂).2 m₁) y else 0) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun y _ => hor y
        _ = (∑ y₁, if dec₁Of clouds y₁ ≠ (m₁,m₂) then ((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ else 0) +
            (∑ y₂, if dec₂Of clouds y₂ ≠ m₂ then ((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ else 0) := by
            rw [bc_sum_ite_fst_power W ((clouds m₂).2 m₁) (fun y₁ => dec₁Of clouds y₁ ≠ (m₁,m₂)),
                bc_sum_ite_snd_power W ((clouds m₂).2 m₁) (fun y₂ => dec₂Of clouds y₂ ≠ m₂)]
        _ = _ := by
            congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    -- Step 2: Evaluate the 5 ensemble averages
    -- Term 1a (E₀ for Rx 1): true triple not in A₁
    have hE10 : (∑ y₁ : Fin n → Y₁, ∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
        (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
          (if ((clouds m₂).1, (clouds m₂).2 m₁, y₁) ∉ A₁ then (1 : ℝ) else 0))) =
        1 - ∑ t ∈ A₁, (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n t) := by
      have hinner : ∀ y₁ : Fin n → Y₁,
          (∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
            (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
              (if ((clouds m₂).1, (clouds m₂).2 m₁, y₁) ∉ A₁ then (1 : ℝ) else 0))) =
          ∑ u : Fin n → U, ∑ x : Fin n → X,
            if (u, x, y₁) ∉ A₁ then (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n (u, x, y₁)) else 0 := by
        intro y₁
        rw [bc_sum_pi_prod_mul_single Q m₂
          (fun c => ((bcMarginal1 W).power n).trans (c.2 m₁) y₁ * (if (c.1, c.2 m₁, y₁) ∉ A₁ then (1 : ℝ) else 0))]
        dsimp only [Q]
        rw [cloudDist_sum_single_sat Pux n M₁ m₁
          (fun u x => ((bcMarginal1 W).power n).trans x y₁ * (if (u, x, y₁) ∉ A₁ then (1 : ℝ) else 0))]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_assoc, supIid_UXY1_pmf]; split_ifs <;> ring
      simp_rw [hinner]
      have hprod : ∑ y₁ : Fin n → Y₁, ∑ u : Fin n → U, ∑ x : Fin n → X,
            (if (u, x, y₁) ∉ A₁ then (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n (u, x, y₁)) else 0) =
          ∑ t : (Fin n → U) × (Fin n → X) × (Fin n → Y₁),
            if t ∉ A₁ then (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n t) else 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [hprod]
      have htot : ∑ t : (Fin n → U) × (Fin n → X) × (Fin n → Y₁),
          (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n t) = 1 := by
        rw [Fintype.sum_equiv (supZipEquiv U X Y₁ n) _ (fun z => (iidDist P_UXY1 n).pmf z) (fun _ => rfl)]
        exact (iidDist P_UXY1 n).sum_one
      have hsplit : ∑ t : (Fin n → U) × (Fin n → X) × (Fin n → Y₁),
          (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n t) =
          (∑ t, if t ∈ A₁ then (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n t) else 0) +
          (∑ t, if t ∉ A₁ then (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n t) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by by_cases h : t ∈ A₁ <;> simp [h]
      have hmem : (∑ t, if t ∈ A₁ then (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n t) else 0) =
          ∑ t ∈ A₁, (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n t) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      linarith
    -- Term 1b (E₁ for Rx 1): same cloud m₂, wrong satellite m₁' ≠ m₁
    have hE11 : ∀ m₁' ∈ Finset.univ.erase m₁,
        (∑ y₁ : Fin n → Y₁, ∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
          (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
            (if ((clouds m₂).1, (clouds m₂).2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))) =
        ∑ t ∈ A₁, (iidDist P_UY1 n).pmf (fun i => (t.1 i, t.2.2 i)) *
          ((condChannelOfJoint Pux).power n).trans t.1 t.2.1 := by
      intro m₁' hm₁'
      have hne : m₁' ≠ m₁ := (Finset.mem_erase.mp hm₁').1
      have hinner : ∀ y₁ : Fin n → Y₁,
          (∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
            (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
              (if ((clouds m₂).1, (clouds m₂).2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))) =
          ∑ u : Fin n → U, ∑ x' : Fin n → X,
            if (u, x', y₁) ∈ A₁ then
              (iidDist P_UY1 n).pmf (fun i => (u i, y₁ i)) * ((condChannelOfJoint Pux).power n).trans u x'
            else 0 := by
        intro y₁
        rw [bc_sum_pi_prod_mul_single Q m₂
          (fun c => ((bcMarginal1 W).power n).trans (c.2 m₁) y₁ * (if (c.1, c.2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))]
        rw [cloudDist_sum_pair_sat Pux n M₁ m₁ m₁' hne
          (fun _ x => ((bcMarginal1 W).power n).trans x y₁)
          (fun u x' => if (u, x', y₁) ∈ A₁ then (1 : ℝ) else 0)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [supIid_UY1_marginal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => by split_ifs <;> ring
      simp_rw [hinner]
      have hprod : ∑ y₁ : Fin n → Y₁, ∑ u : Fin n → U, ∑ x' : Fin n → X,
            (if (u, x', y₁) ∈ A₁ then
              (iidDist P_UY1 n).pmf (fun i => (u i, y₁ i)) * ((condChannelOfJoint Pux).power n).trans u x' else 0) =
          ∑ t : (Fin n → U) × (Fin n → X) × (Fin n → Y₁),
            if t ∈ A₁ then
              (iidDist P_UY1 n).pmf (fun i => (t.1 i, t.2.2 i)) * ((condChannelOfJoint Pux).power n).trans t.1 t.2.1
            else 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [hprod, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    -- Term 1c (E₂ for Rx 1): wrong cloud m₂' ≠ m₂, any m₁'
    have hE12 : ∀ m₂' ∈ Finset.univ.erase m₂, ∀ m₁' : Fin M₁,
        (∑ y₁ : Fin n → Y₁, ∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
          (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
            (if ((clouds m₂').1, (clouds m₂').2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))) =
        ∑ t ∈ A₁, (iidDist Pux n).pmf (fun i => (t.1 i, t.2.1 i)) * (iidDist P_Y1 n).pmf t.2.2 := by
      intro m₂' hm₂' m₁'
      have hne : m₂' ≠ m₂ := (Finset.mem_erase.mp hm₂').1
      have hinner : ∀ y₁ : Fin n → Y₁,
          (∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
            (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
              (if ((clouds m₂').1, (clouds m₂').2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))) =
          ∑ u' : Fin n → U, ∑ x' : Fin n → X,
            if (u', x', y₁) ∈ A₁ then
              (iidDist Pux n).pmf (fun i => (u' i, x' i)) * (iidDist P_Y1 n).pmf y₁
            else 0 := by
        intro y₁
        rw [bc_sum_pi_prod_mul_pair Q m₂ m₂' hne
          (fun c => ((bcMarginal1 W).power n).trans (c.2 m₁) y₁)
          (fun c' => if (c'.1, c'.2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0)]
        rw [cloudDist_sum_single_sat Pux n M₁ m₁ (fun _ x => ((bcMarginal1 W).power n).trans x y₁),
            supIid_Y1_marginal,
            cloudDist_sum_single_sat Pux n M₁ m₁' (fun u' x' => if (u', x', y₁) ∈ A₁ then (1 : ℝ) else 0)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => by split_ifs <;> ring
      simp_rw [hinner]
      have hprod : ∑ y₁ : Fin n → Y₁, ∑ u' : Fin n → U, ∑ x' : Fin n → X,
            (if (u', x', y₁) ∈ A₁ then
              (iidDist Pux n).pmf (fun i => (u' i, x' i)) * (iidDist P_Y1 n).pmf y₁ else 0) =
          ∑ t : (Fin n → U) × (Fin n → X) × (Fin n → Y₁),
            if t ∈ A₁ then
              (iidDist Pux n).pmf (fun i => (t.1 i, t.2.1 i)) * (iidDist P_Y1 n).pmf t.2.2 else 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u' _ => Finset.sum_comm
      rw [hprod, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    -- Term 2a (F₀ for Rx 2): true pair not in A₂
    have hE20 : (∑ y₂ : Fin n → Y₂, ∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
        (((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
          (if ((clouds m₂).1, y₂) ∉ A₂ then (1 : ℝ) else 0))) =
        1 - ∑ xy ∈ A₂, (jointIidDist P_UY2 n).pmf xy := by
      have hinner : ∀ y₂ : Fin n → Y₂,
          (∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
            (((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
              (if ((clouds m₂).1, y₂) ∉ A₂ then (1 : ℝ) else 0))) =
          ∑ u : Fin n → U, if (u, y₂) ∉ A₂ then (jointIidDist P_UY2 n).pmf (u, y₂) else 0 := by
        intro y₂
        rw [bc_sum_pi_prod_mul_single Q m₂
          (fun c => ((bcMarginal2 W).power n).trans (c.2 m₁) y₂ * (if (c.1, y₂) ∉ A₂ then (1 : ℝ) else 0))]
        dsimp only [Q]
        rw [cloudDist_sum_single_sat Pux n M₁ m₁
          (fun u x => ((bcMarginal2 W).power n).trans x y₂ * (if (u, y₂) ∉ A₂ then (1 : ℝ) else 0))]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hpull : ∑ x : Fin n → X,
            (iidDist Pux n).pmf (fun i => (u i, x i)) *
              (((bcMarginal2 W).power n).trans x y₂ * (if (u, y₂) ∉ A₂ then (1 : ℝ) else 0)) =
            (∑ x : Fin n → X, (iidDist Pux n).pmf (fun i => (u i, x i)) *
              ((bcMarginal2 W).power n).trans x y₂) * (if (u, y₂) ∉ A₂ then (1 : ℝ) else 0) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [hpull, supIid_UY2_marginal]; split_ifs <;> ring
      simp_rw [hinner]
      rw [← Fintype.sum_prod_type_right (fun xy : (Fin n → U) × (Fin n → Y₂) =>
        if xy ∉ A₂ then (jointIidDist P_UY2 n).pmf xy else 0)]
      have hsplit : ∑ xy : (Fin n → U) × (Fin n → Y₂), (jointIidDist P_UY2 n).pmf xy =
          (∑ xy, if xy ∈ A₂ then (jointIidDist P_UY2 n).pmf xy else 0) +
          (∑ xy, if xy ∉ A₂ then (jointIidDist P_UY2 n).pmf xy else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun xy _ => by by_cases h : xy ∈ A₂ <;> simp [h]
      rw [(jointIidDist P_UY2 n).sum_one] at hsplit
      have hmem : (∑ xy, if xy ∈ A₂ then (jointIidDist P_UY2 n).pmf xy else 0) =
          ∑ xy ∈ A₂, (jointIidDist P_UY2 n).pmf xy := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      linarith
    -- Term 2b (F₁ for Rx 2): wrong cloud m₂' ≠ m₂
    have hE21 : ∀ m₂' ∈ Finset.univ.erase m₂,
        (∑ y₂ : Fin n → Y₂, ∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
          (((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
            (if ((clouds m₂').1, y₂) ∈ A₂ then (1 : ℝ) else 0))) =
        ∑ xy ∈ A₂, ((iidDist P_UY2.fst n).prod (iidDist P_UY2.snd n)).pmf xy := by
      intro m₂' hm₂'
      have hne : m₂' ≠ m₂ := (Finset.mem_erase.mp hm₂').1
      have hfst : P_UY2.fst = Pux.fst := by
        rw [← map_fst_eq_fst, map_comp_eq]
        have hJux : J.map (fun z => z.1) = Pux := by
          have : J.map (fun z => z.1) = P_UXY1.map Prod.fst := by rw [map_comp_eq]; rfl
          rw [this, map_fst_eq_fst]; dsimp only [P_UXY1, J]; rw [bcAuxJoint_map_UXY1, dmc_joint_fst]
        rw [← map_fst_eq_fst, ← hJux, map_comp_eq]; rfl
      have hinner : ∀ y₂ : Fin n → Y₂,
          (∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
            (((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
              (if ((clouds m₂').1, y₂) ∈ A₂ then (1 : ℝ) else 0))) =
          ∑ u' : Fin n → U,
            if (u', y₂) ∈ A₂ then ((iidDist P_UY2.fst n).prod (iidDist P_UY2.snd n)).pmf (u', y₂) else 0 := by
        intro y₂
        rw [bc_sum_pi_prod_mul_pair Q m₂ m₂' hne
          (fun c => ((bcMarginal2 W).power n).trans (c.2 m₁) y₂)
          (fun c' => if (c'.1, y₂) ∈ A₂ then (1 : ℝ) else 0)]
        rw [cloudDist_sum_single_sat Pux n M₁ m₁ (fun _ x => ((bcMarginal2 W).power n).trans x y₂),
            supIid_Y2_marginal,
            cloudDist_sum_center_only Pux n M₁ (fun u' => if (u', y₂) ∈ A₂ then (1 : ℝ) else 0)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        unfold ProbDist.prod; dsimp only; rw [hfst]; split_ifs <;> ring
      simp_rw [hinner]
      rw [← Fintype.sum_prod_type_right (fun xy : (Fin n → U) × (Fin n → Y₂) =>
        if xy ∈ A₂ then ((iidDist P_UY2.fst n).prod (iidDist P_UY2.snd n)).pmf xy else 0),
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    -- Step 3: Assemble the union bound over clouds
    have hrx1_le : ∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
          (∑ y₁ : Fin n → Y₁, ((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
            (if dec₁Of clouds y₁ ≠ (m₁,m₂) then (1 : ℝ) else 0)) ≤
        (1 - ∑ t ∈ A₁, (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n t)) +
        ((M₁ - 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-((n : ℝ) * (condMutualInfo (J.map (fun z => (z.1.2, z.2.1, z.1.1))) - 4 * ε))) +
        (((M₂ - 1 : ℕ) * M₁ : ℕ) : ℝ) *
          (2 : ℝ) ^ (-((n : ℝ) * (mutualInfo (J.map (fun z => (z.1.2, z.2.1))) - 3 * ε))) := by
      have hpt : ∀ clouds : Fin M₂ → CloudCode U X n M₁,
          w clouds * (∑ y₁ : Fin n → Y₁, ((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
            (if dec₁Of clouds y₁ ≠ (m₁,m₂) then (1 : ℝ) else 0)) ≤
          (∑ y₁, w clouds * (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
            (if ((clouds m₂).1, (clouds m₂).2 m₁, y₁) ∉ A₁ then (1 : ℝ) else 0))) +
          (∑ m₁' ∈ Finset.univ.erase m₁, ∑ y₁, w clouds * (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
            (if ((clouds m₂).1, (clouds m₂).2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))) +
          (∑ m₂' ∈ Finset.univ.erase m₂, ∑ m₁' : Fin M₁, ∑ y₁, w clouds *
            (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
              (if ((clouds m₂').1, (clouds m₂').2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))) := by
        intro clouds
        have hs1 : (∑ m₁' ∈ Finset.univ.erase m₁, ∑ y₁, w clouds *
              (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
                (if ((clouds m₂).1, (clouds m₂).2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))) =
            ∑ y₁, ∑ m₁' ∈ Finset.univ.erase m₁, w clouds *
              (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
                (if ((clouds m₂).1, (clouds m₂).2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0)) := Finset.sum_comm
        have hs2 : (∑ m₂' ∈ Finset.univ.erase m₂, ∑ m₁' : Fin M₁, ∑ y₁, w clouds *
              (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
                (if ((clouds m₂').1, (clouds m₂').2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))) =
            ∑ y₁, ∑ m₂' ∈ Finset.univ.erase m₂, ∑ m₁' : Fin M₁, w clouds *
              (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
                (if ((clouds m₂').1, (clouds m₂').2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0)) := by
          trans (∑ m₂' ∈ Finset.univ.erase m₂, ∑ y₁, ∑ m₁' : Fin M₁, w clouds *
            (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
              (if ((clouds m₂').1, (clouds m₂').2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0)))
          · exact Finset.sum_congr rfl fun m₂' _ => Finset.sum_comm
          · exact Finset.sum_comm
        rw [Finset.mul_sum, hs1, hs2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y₁ _ => ?_
        have hcoeff : 0 ≤ w clouds * ((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ :=
          mul_nonneg (hw0 clouds) (((bcMarginal1 W).power n).nonneg _ _)
        have hind := pairTypicalDecoder_error_indicator_le W Pux n M₁ M₂ hM₁ hM₂ ε clouds y₁ m₁ m₂
        have hmul := mul_le_mul_of_nonneg_left hind hcoeff
        calc w clouds * (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
              (if dec₁Of clouds y₁ ≠ (m₁,m₂) then (1 : ℝ) else 0))
          _ = (w clouds * ((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁) *
              (if dec₁Of clouds y₁ ≠ (m₁,m₂) then (1 : ℝ) else 0) := by ring
          _ ≤ _ := hmul
          _ = _ := by
              rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
              congr 1
              · congr 1
                · ring
                · exact Finset.sum_congr rfl fun _ _ => by ring
              · refine Finset.sum_congr rfl fun _ _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hsum_le := Finset.sum_le_sum fun clouds (_ : clouds ∈ Finset.univ) => hpt clouds
      simp_rw [Finset.sum_add_distrib] at hsum_le
      have hswap0 : (∑ clouds, ∑ y₁, w clouds * (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
            (if ((clouds m₂).1, (clouds m₂).2 m₁, y₁) ∉ A₁ then (1 : ℝ) else 0))) =
          1 - ∑ t ∈ A₁, (iidDist P_UXY1 n).pmf (supZipEquiv U X Y₁ n t) := by
        rw [Finset.sum_comm]; exact hE10
      have hswap1 : (∑ clouds, ∑ m₁' ∈ Finset.univ.erase m₁, ∑ y₁, w clouds *
            (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
              (if ((clouds m₂).1, (clouds m₂).2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))) =
          ((M₁ - 1 : ℕ) : ℝ) * ∑ t ∈ A₁, (iidDist P_UY1 n).pmf (fun i => (t.1 i, t.2.2 i)) *
            ((condChannelOfJoint Pux).power n).trans t.1 t.2.1 := by
        rw [Finset.sum_comm]
        have hinner : ∀ m₁' ∈ Finset.univ.erase m₁,
            (∑ clouds, ∑ y₁, w clouds * (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
              (if ((clouds m₂).1, (clouds m₂).2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))) =
            ∑ t ∈ A₁, (iidDist P_UY1 n).pmf (fun i => (t.1 i, t.2.2 i)) *
              ((condChannelOfJoint Pux).power n).trans t.1 t.2.1 := fun m₁' hm₁' => by
          rw [Finset.sum_comm]; exact hE11 m₁' hm₁'
        rw [Finset.sum_congr rfl hinner, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ m₁), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hswap2 : (∑ clouds, ∑ m₂' ∈ Finset.univ.erase m₂, ∑ m₁' : Fin M₁, ∑ y₁, w clouds *
            (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
              (if ((clouds m₂').1, (clouds m₂').2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))) =
          (((M₂ - 1 : ℕ) * M₁ : ℕ) : ℝ) * ∑ t ∈ A₁,
            (iidDist Pux n).pmf (fun i => (t.1 i, t.2.1 i)) * (iidDist P_Y1 n).pmf t.2.2 := by
        rw [Finset.sum_comm]
        have hinner : ∀ m₂' ∈ Finset.univ.erase m₂,
            (∑ clouds, ∑ m₁' : Fin M₁, ∑ y₁, w clouds *
              (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
                (if ((clouds m₂').1, (clouds m₂').2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))) =
            (M₁ : ℝ) * ∑ t ∈ A₁,
              (iidDist Pux n).pmf (fun i => (t.1 i, t.2.1 i)) * (iidDist P_Y1 n).pmf t.2.2 := fun m₂' hm₂' => by
          rw [Finset.sum_comm]
          have hm1 : ∀ m₁' : Fin M₁,
              (∑ clouds, ∑ y₁, w clouds * (((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
                (if ((clouds m₂').1, (clouds m₂').2 m₁', y₁) ∈ A₁ then (1 : ℝ) else 0))) =
              ∑ t ∈ A₁, (iidDist Pux n).pmf (fun i => (t.1 i, t.2.1 i)) * (iidDist P_Y1 n).pmf t.2.2 :=
            fun m₁' => by rw [Finset.sum_comm]; exact hE12 m₂' hm₂' m₁'
          rw [Finset.sum_congr rfl fun m₁' _ => hm1 m₁', Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ m₂), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← mul_assoc, Nat.cast_mul]
      rw [hswap0, hswap1, hswap2] at hsum_le
      have hpack := supTypicalSet_indep_bounds W Pux n ε
      dsimp only at hpack
      have hb1 := mul_le_mul_of_nonneg_left hpack.1 (Nat.cast_nonneg (M₁ - 1))
      have hb2 := mul_le_mul_of_nonneg_left hpack.2 (Nat.cast_nonneg ((M₂ - 1) * M₁))
      linarith
    have hrx2_le : ∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
          (∑ y₂ : Fin n → Y₂, ((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
            (if dec₂Of clouds y₂ ≠ m₂ then (1 : ℝ) else 0)) ≤
        (1 - ∑ xy ∈ A₂, (jointIidDist P_UY2 n).pmf xy) +
        ((M₂ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (mutualInfo P_UY2 - 3 * ε))) := by
      have hpt : ∀ clouds : Fin M₂ → CloudCode U X n M₁,
          w clouds * (∑ y₂ : Fin n → Y₂, ((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
            (if dec₂Of clouds y₂ ≠ m₂ then (1 : ℝ) else 0)) ≤
          (∑ y₂, w clouds * (((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
            (if ((clouds m₂).1, y₂) ∉ A₂ then (1 : ℝ) else 0))) +
          (∑ m₂' ∈ Finset.univ.erase m₂, ∑ y₂, w clouds *
            (((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
              (if ((clouds m₂').1, y₂) ∈ A₂ then (1 : ℝ) else 0))) := by
        intro clouds
        rw [Finset.mul_sum, Finset.sum_comm (s := Finset.univ.erase m₂), ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y₂ _ => ?_
        have hcoeff : 0 ≤ w clouds * ((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ :=
          mul_nonneg (hw0 clouds) (((bcMarginal2 W).power n).nonneg _ _)
        have hind := supTypicalDec2_err_indicator_le P_UY2 n M₂ hM₂ ε (fun k => (clouds k).1) y₂ m₂
        have hmul := mul_le_mul_of_nonneg_left hind hcoeff
        calc w clouds * (((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
              (if dec₂Of clouds y₂ ≠ m₂ then (1 : ℝ) else 0))
          _ = (w clouds * ((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂) *
              (if dec₂Of clouds y₂ ≠ m₂ then (1 : ℝ) else 0) := by ring
          _ ≤ _ := hmul
          _ = _ := by
              rw [mul_add, Finset.mul_sum]
              congr 1
              · ring
              · exact Finset.sum_congr rfl fun _ _ => by ring
      have hsum_le := Finset.sum_le_sum fun clouds (_ : clouds ∈ Finset.univ) => hpt clouds
      rw [Finset.sum_add_distrib] at hsum_le
      have hswap0 : (∑ clouds, ∑ y₂, w clouds * (((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
            (if ((clouds m₂).1, y₂) ∉ A₂ then (1 : ℝ) else 0))) =
          1 - ∑ xy ∈ A₂, (jointIidDist P_UY2 n).pmf xy := by
        rw [Finset.sum_comm]; exact hE20
      have hswap1 : (∑ clouds, ∑ m₂' ∈ Finset.univ.erase m₂, ∑ y₂, w clouds *
            (((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
              (if ((clouds m₂').1, y₂) ∈ A₂ then (1 : ℝ) else 0))) =
          ((M₂ - 1 : ℕ) : ℝ) * ∑ xy ∈ A₂, ((iidDist P_UY2.fst n).prod (iidDist P_UY2.snd n)).pmf xy := by
        rw [Finset.sum_comm]
        have hinner : ∀ m₂' ∈ Finset.univ.erase m₂,
            (∑ clouds, ∑ y₂, w clouds * (((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
              (if ((clouds m₂').1, y₂) ∈ A₂ then (1 : ℝ) else 0))) =
            ∑ xy ∈ A₂, ((iidDist P_UY2.fst n).prod (iidDist P_UY2.snd n)).pmf xy := fun m₂' hm₂' => by
          rw [Finset.sum_comm]; exact hE21 m₂' hm₂'
        rw [Finset.sum_congr rfl hinner, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ m₂), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hswap0, hswap1] at hsum_le
      have hpack2 := jointTypicalSet_indep_prob_le P_UY2 n ε
      have hb2 := mul_le_mul_of_nonneg_left hpack2 (Nat.cast_nonneg (M₂ - 1))
      linarith
    calc ∑ clouds, w clouds * (∑ y : Fin n → Y₁ × Y₂,
            if dec₁Of clouds (fun i => (y i).1) ≠ (m₁,m₂) ∨ dec₂Of clouds (fun i => (y i).2) ≠ m₂
            then (W.power n).trans ((clouds m₂).2 m₁) y else 0)
      _ ≤ ∑ clouds, (w clouds * (∑ y₁, ((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
              (if dec₁Of clouds y₁ ≠ (m₁,m₂) then (1 : ℝ) else 0)) +
            w clouds * (∑ y₂, ((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
              (if dec₂Of clouds y₂ ≠ m₂ then (1 : ℝ) else 0))) := by
          refine Finset.sum_le_sum fun clouds _ => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hsplit_rx clouds) (hw0 clouds)
      _ = (∑ clouds, w clouds * (∑ y₁, ((bcMarginal1 W).power n).trans ((clouds m₂).2 m₁) y₁ *
              (if dec₁Of clouds y₁ ≠ (m₁,m₂) then (1 : ℝ) else 0))) +
          (∑ clouds, w clouds * (∑ y₂, ((bcMarginal2 W).power n).trans ((clouds m₂).2 m₁) y₂ *
              (if dec₂Of clouds y₂ ≠ m₂ then (1 : ℝ) else 0))) := Finset.sum_add_distrib
      _ ≤ B := by dsimp only [B]; linarith
  -- Average over `(m₁, m₂)` and extract a deterministic codebook
  have hexp_le : ∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds * bcErr clouds ≤ B := by
    have havg : ∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds * bcErr clouds =
        ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
          ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ clouds : Fin M₂ → CloudCode U X n M₁, w clouds *
            (∑ y : Fin n → Y₁ × Y₂,
              if dec₁Of clouds (fun i => (y i).1) ≠ (m₁,m₂) ∨ dec₂Of clouds (fun i => (y i).2) ≠ m₂
              then (W.power n).trans ((clouds m₂).2 m₁) y else 0) := by
      have h1 : ∀ clouds, w clouds * bcErr clouds =
          ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
            ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, w clouds * ∑ y : Fin n → Y₁ × Y₂,
              if dec₁Of clouds (fun i => (y i).1) ≠ (m₁,m₂) ∨ dec₂Of clouds (fun i => (y i).2) ≠ m₂
              then (W.power n).trans ((clouds m₂).2 m₁) y else 0 := fun clouds => by
        dsimp only [bcErr]
        rw [← mul_assoc, mul_comm (w clouds), mul_assoc, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun m₁ _ => Finset.mul_sum _ _ _
      simp_rw [h1]
      rw [← Finset.mul_sum]
      congr 1
      trans (∑ m₁ : Fin M₁, ∑ clouds : Fin M₂ → CloudCode U X n M₁, ∑ m₂ : Fin M₂,
          w clouds * ∑ y : Fin n → Y₁ × Y₂,
            if dec₁Of clouds (fun i => (y i).1) ≠ (m₁,m₂) ∨ dec₂Of clouds (fun i => (y i).2) ≠ m₂
            then (W.power n).trans ((clouds m₂).2 m₁) y else 0)
      · exact Finset.sum_comm
      · exact Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
    rw [havg]
    have hM12_pos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM₁ hM₂
    calc ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
          ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ clouds, w clouds * _
      _ ≤ ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ _m₁ : Fin M₁, ∑ _m₂ : Fin M₂, B :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => hpair m₁ m₂) (by positivity)
      _ = ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * (((M₁ * M₂ : ℕ) : ℝ) * B) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = B := by field_simp [hM12_pos.ne']
  obtain ⟨clouds, hclouds⟩ := InfoTheory.Known.CostConstrainedCoding.exists_le_of_weighted_sum_le_cc w bcErr B hw0 hw1 hexp_le
  exact ⟨fun m₁ m₂ => (clouds m₂).2 m₁, dec₁Of clouds, dec₂Of clouds, hclouds⟩

private lemma bc_two_rpow_neg_le_of_ge {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {n : ℕ} (hn : log2 (1 / c) / ε ≤ (n : ℝ)) :
    (2 : ℝ) ^ (-((n : ℝ) * ε)) ≤ c := by
  have h1 : log2 (1 / c) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog : Real.log (1 / c) ≤ (n : ℝ) * ε * Real.log 2 := by
    unfold log2 at h1; exact (div_le_iff₀ hlog2).mp h1
  have hexp : 1 / c ≤ (2 : ℝ) ^ ((n : ℝ) * ε) := by
    calc 1 / c
      _ = Real.exp (Real.log (1 / c)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((n : ℝ) * ε * Real.log 2) := Real.exp_le_exp.mpr hlog
      _ = Real.exp (Real.log 2 * ((n : ℝ) * ε)) := by ring_nf
      _ = (2 : ℝ) ^ ((n : ℝ) * ε) := (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _).symm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((n : ℝ) * ε)) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul1 : (2 : ℝ) ^ (-((n : ℝ) * ε)) * (2 : ℝ) ^ ((n : ℝ) * ε) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
  have hmul2 : (1 / c) * (2 : ℝ) ^ (-((n : ℝ) * ε)) ≤ 1 :=
    calc (1 / c) * (2 : ℝ) ^ (-((n : ℝ) * ε))
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * ε) * (2 : ℝ) ^ (-((n : ℝ) * ε)) :=
          mul_le_mul_of_nonneg_right hexp (le_of_lt hpos)
      _ = 1 := by rw [mul_comm, hmul1]
  have hmul3 := mul_le_mul_of_nonneg_left hmul2 (le_of_lt hc)
  have hsimp : c * ((1 / c) * (2 : ℝ) ^ (-((n : ℝ) * ε))) = (2 : ℝ) ^ (-((n : ℝ) * ε)) := by
    field_simp [ne_of_gt hc]
  linarith

private lemma bc_max_one_floor_two_rpow_le (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
  have hfl : 1 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) := Nat.le_floor (by exact_mod_cast hge1)
  change ((max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℕ) : ℝ) ≤ _
  rw [max_eq_right hfl]
  exact Nat.floor_le (by positivity)

private lemma bc_sub_one_max_floor_le (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) - 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) * R) := by
  have hle : ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) - 1 : ℕ) : ℝ) ≤
      ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le _ 1)
  exact le_trans hle (bc_max_one_floor_two_rpow_le n hR)


private theorem pair_code_error_eq {n M₁ M₂ : ℕ} (W : BroadcastChannel X Y₁ Y₂)
    (enc : Fin M₁ → Fin M₂ → Fin n → X)
    (dec₁ : (Fin n → Y₁) → Fin M₁ × Fin M₂) (dec₂ : (Fin n → Y₂) → Fin M₂) :
    let C : CommonPrivateCode W n M₂ M₁ 1 :=
      ⟨fun m => enc m.2.1 m.1, fun y => ((dec₁ y).2,(dec₁ y).1), fun y => (dec₂ y,0)⟩
    C.averageError = ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
        (if dec₁ (fun i => (y i).1) ≠ (m₁,m₂) ∨ dec₂ (fun i => (y i).2) ≠ m₂
          then (W.power n).trans (enc m₁ m₂) y else 0) := by
  classical
  dsimp only [CommonPrivateCode.averageError]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Nat.mul_one]
  simp only [div_eq_mul_inv,one_mul, mul_comm M₂ M₁]
  rw [mul_comm _ (((M₁ * M₂ : ℕ) : ℝ)⁻¹), Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  unfold CommonPrivateCode.errorAt
  refine Finset.sum_congr rfl fun y _ => ?_
  change (if ((dec₁ (fun i => (y i).1)).2,(dec₁ (fun i => (y i).1)).1) = (m₂,m₁) ∧
    (dec₂ (fun i => (y i).2),(0 : Fin 1)) = (m₂,0) then 0 else _) = _
  by_cases h₁ : dec₁ (fun i => (y i).1) = (m₁,m₂) <;>
    by_cases h₂ : dec₂ (fun i => (y i).2) = m₂ <;> simp_all [Prod.ext_iff,and_comm]

/-- The active strict cuts suffice for the exact common/private code model. -/
theorem pair_superposition_achievable (W : BroadcastChannel X Y₁ Y₂)
    (Pux : ProbDist (U × X)) {R₁ R₂ : ℝ} (hR₁0 : 0 ≤ R₁) (hR₂0 : 0 ≤ R₂)
    (hR₂ : R₂ = 0 ∨ R₂ < mutualInfo ((bcAuxJoint W Pux).map (fun z => (z.1.1, z.2.2))))
    (hR₁ : R₁ = 0 ∨ R₁ < condMutualInfo ((bcAuxJoint W Pux).map (fun z => (z.1.2, z.2.1, z.1.1))))
    (hRsum : R₂ = 0 ∨ R₁ + R₂ < mutualInfo ((bcAuxJoint W Pux).map (fun z => (z.1.2, z.2.1)))) :
    IsCommonPrivateAchievable W (rates R₂ R₁ 0) := by
  let J := bcAuxJoint W Pux
  let I2 := mutualInfo (J.map (fun z => (z.1.1, z.2.2)))
  let I1 := condMutualInfo (J.map (fun z => (z.1.2, z.2.1, z.1.1)))
  let Isum := mutualInfo (J.map (fun z => (z.1.2, z.2.1)))
  -- Pick a single positive gap `Δ` across all active (nonzero-rate) constraints
  let g1 : ℝ := if R₁ = 0 then 1 else I1 - R₁
  let g2 : ℝ := if R₂ = 0 then 1 else I2 - R₂
  let g3 : ℝ := if R₂ = 0 then 1 else Isum - (R₁ + R₂)
  have hg1 : 0 < g1 := by
    dsimp only [g1]; split_ifs with h
    · exact zero_lt_one
    · linarith [hR₁.resolve_left h]
  have hg2 : 0 < g2 := by
    dsimp only [g2]; split_ifs with h
    · exact zero_lt_one
    · linarith [hR₂.resolve_left h]
  have hg3 : 0 < g3 := by
    dsimp only [g3]; split_ifs with h
    · exact zero_lt_one
    · linarith [hRsum.resolve_left h]
  let ε : ℝ := min (min g1 g2) g3 / 5
  have hε : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨fun j => ?_, fun δ hδ => ?_⟩
  · fin_cases j
    · exact hR₂0
    · exact hR₁0
    · exact le_rfl
  have hδ5 : 0 < δ / 5 := by linarith
  obtain ⟨N₁, hN₁⟩ := sup_aep_prob_tendsto_one W Pux hε hδ5
  obtain ⟨N₂, hN₂⟩ := joint_aep_prob_tendsto_one (J.map (fun z => (z.1.1, z.2.2))) hε hδ5
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge (log2 (1 / (δ / 5)) / ε)
  refine ⟨max (max N₁ N₂) N₃, fun n hn => ?_⟩
  change ∃ C : CommonPrivateCode W n (messageCount n R₂) (messageCount n R₁)
    (messageCount n 0), C.averageError ≤ δ
  rw [messageCount_zero]
  let M₁ := messageCount n R₁
  let M₂ := messageCount n R₂
  have hM₁ : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  obtain ⟨enc, dec₁, dec₂, hbound⟩ := pair_superposition_random_coding_bound W Pux n M₁ M₂ hM₁ hM₂ ε
  refine ⟨⟨fun m => enc m.2.1 m.1,fun y => ((dec₁ y).2,(dec₁ y).1),fun y => (dec₂ y,0)⟩, ?_⟩
  rw [pair_code_error_eq W enc dec₁ dec₂]
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ N₃)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ N₃)) hn
  have hn3 : log2 (1 / (δ / 5)) / ε ≤ (n : ℝ) :=
    le_trans hN₃ (by exact_mod_cast le_trans (le_max_right _ N₃) hn)
  have hpow_le : (2 : ℝ) ^ (-((n : ℝ) * ε)) ≤ δ / 5 := bc_two_rpow_neg_le_of_ge hε hδ5 hn3
  have ht1 : 1 - ∑ t ∈ supTypicalSet W Pux n ε,
      (iidDist (J.map (fun z => (z.1, z.2.1))) n).pmf (supZipEquiv U X Y₁ n t) ≤ δ / 5 := by
    have := hN₁ n hn1; linarith
  have ht2 : 1 - ∑ xy ∈ jointTypicalSet (J.map (fun z => (z.1.1, z.2.2))) n ε,
      (jointIidDist (J.map (fun z => (z.1.1, z.2.2))) n).pmf xy ≤ δ / 5 := by
    have := hN₂ n hn2; linarith
  have ht3 : ((M₁ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (I1 - 4 * ε))) ≤ δ / 5 := by
    by_cases h0 : R₁ = 0
    · have hM1_eq : M₁ = 1 := by dsimp only [M₁]; rw [h0]; simp
      rw [hM1_eq]; simp; linarith
    · have hgap : 5 * ε ≤ I1 - R₁ := by
        have h1 : 5 * ε ≤ g1 := by
          dsimp only [ε]
          have := le_trans (min_le_left (min g1 g2) g3) (min_le_left g1 g2)
          linarith
        simpa [g1, h0] using h1
      calc ((M₁ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (I1 - 4 * ε)))
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ (-((n : ℝ) * (I1 - 4 * ε))) :=
            mul_le_mul_of_nonneg_right (bc_sub_one_max_floor_le n hR₁0) (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) * R₁ + -((n : ℝ) * (I1 - 4 * ε))) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ ≤ (2 : ℝ) ^ (-((n : ℝ) * ε)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        _ ≤ δ / 5 := hpow_le
  have ht4 : (((M₂ - 1 : ℕ) * M₁ : ℕ) : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (Isum - 3 * ε))) ≤ δ / 5 := by
    by_cases h0 : R₂ = 0
    · have hM2_eq : M₂ = 1 := by dsimp only [M₂]; rw [h0]; simp
      rw [hM2_eq]; simp; linarith
    · have hgap : 5 * ε ≤ Isum - (R₁ + R₂) := by
        have h1 : 5 * ε ≤ g3 := by dsimp only [ε]; linarith [min_le_right (min g1 g2) g3]
        simpa [g3, h0] using h1
      have hMprod : (((M₂ - 1 : ℕ) * M₁ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) := by
        rw [Nat.cast_mul]
        calc ((M₂ - 1 : ℕ) : ℝ) * (M₁ : ℝ)
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) * (2 : ℝ) ^ ((n : ℝ) * R₁) :=
              mul_le_mul (bc_sub_one_max_floor_le n hR₂0) (bc_max_one_floor_two_rpow_le n hR₁0)
                (Nat.cast_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      calc (((M₂ - 1 : ℕ) * M₁ : ℕ) : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (Isum - 3 * ε)))
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) * (2 : ℝ) ^ (-((n : ℝ) * (Isum - 3 * ε))) :=
            mul_le_mul_of_nonneg_right hMprod (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂) + -((n : ℝ) * (Isum - 3 * ε))) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ ≤ (2 : ℝ) ^ (-((n : ℝ) * ε)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        _ ≤ δ / 5 := hpow_le
  have ht5 : ((M₂ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (I2 - 3 * ε))) ≤ δ / 5 := by
    by_cases h0 : R₂ = 0
    · have hM2_eq : M₂ = 1 := by dsimp only [M₂]; rw [h0]; simp
      rw [hM2_eq]; simp; linarith
    · have hgap : 5 * ε ≤ I2 - R₂ := by
        have h1 : 5 * ε ≤ g2 := by
          dsimp only [ε]
          have := le_trans (min_le_left (min g1 g2) g3) (min_le_right g1 g2)
          linarith
        simpa [g2, h0] using h1
      calc ((M₂ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (I2 - 3 * ε)))
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) * (2 : ℝ) ^ (-((n : ℝ) * (I2 - 3 * ε))) :=
            mul_le_mul_of_nonneg_right (bc_sub_one_max_floor_le n hR₂0) (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) * R₂ + -((n : ℝ) * (I2 - 3 * ε))) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ ≤ (2 : ℝ) ^ (-((n : ℝ) * ε)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        _ ≤ δ / 5 := hpow_le
  linarith


/-- The strong marginal mutual information agrees with the sum-rate
information in the pair-decoding packing bound. -/
theorem pairSuperposition_strongInputInfo (W : BroadcastChannel X Y₁ Y₂) (Pux : ProbDist (U × X)) :
    mutualInfo ((bcAuxJoint W Pux).map (fun z => (z.1.2,z.2.1))) =
      (marginalFst W).mutualInfo Pux.snd := by
  rw [bcAuxJoint_map_XY1]
  rfl

end Packing

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

import InfoTheory.Core.Entropy
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.Floor.Semiring

/-! Finite rectangle distributions, their costs, and local pullbacks. -/

namespace InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers

open Finset
open scoped BigOperators

/-- A Cartesian product represented by its two sides. -/
abbrev Rectangle (X Y : Type*) := Finset X × Finset Y

def Contains {X Y : Type*} (R : Rectangle X Y) (x : X) (y : Y) : Prop :=
  x ∈ R.1 ∧ y ∈ R.2

open Classical in
/-- Probability of a finite event. -/
noncomputable def eventProb {A : Type*} [Fintype A] (P : ProbDist A) (E : A → Prop) : ℝ :=
  ∑ a : A, P.pmf a * (if E a then 1 else 0)

theorem eventProb_congr {A : Type*} [Fintype A] (P : ProbDist A) {E F : A → Prop}
    (h : ∀ a, E a ↔ F a) : eventProb P E = eventProb P F := by
  classical
  unfold eventProb
  exact Finset.sum_congr rfl fun a _ => by rw [propext (h a)]

theorem eventProb_map {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (f : A → B) (E : B → Prop) :
    eventProb (P.map f) E = eventProb P (fun a => E (f a)) := by
  classical
  unfold eventProb ProbDist.map
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single_of_mem (f a) (Finset.mem_univ _) (fun b _ hb => by simp [Ne.symm hb])]
  simp

theorem eventProb_prod {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (Q : ProbDist B) (E : A → Prop) (F : B → Prop) :
    eventProb (P.prod Q) (fun ab => E ab.1 ∧ F ab.2) = eventProb P E * eventProb Q F := by
  classical
  unfold eventProb
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [ProbDist.prod, Prod.fst, Prod.snd]
  by_cases ha : E a <;> by_cases hb : F b <;> simp [ha, hb]

open Classical in
/-- The mass-one distribution on an outcome. -/
noncomputable def pointLaw {A : Type*} [Fintype A] (a : A) : ProbDist A where
  pmf := fun x => if x = a then 1 else 0
  nonneg := by intro x; split <;> norm_num
  sum_one := by simp

open Classical in
theorem eventProb_pointLaw {A : Type*} [Fintype A] (a : A) (E : A → Prop) :
    eventProb (pointLaw a) E = if E a then 1 else 0 := by
  classical
  unfold eventProb pointLaw
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun b _ hb => by simp [hb])]
  simp

theorem eventProb_uniform {A : Type*} [Fintype A] [Nonempty A] (E : A → Prop) [DecidablePred E] :
    eventProb (ProbDist.uniform : ProbDist A) E =
      ((Finset.univ.filter E).card : ℝ) / Fintype.card A := by
  classical
  unfold eventProb
  calc
    _ = ∑ _x ∈ (Finset.univ.filter E), (1 : ℝ) / Fintype.card A := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : E x <;> simp [ProbDist.uniform, hx]
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Inclusion probability in a sampled rectangle. -/
noncomputable def acceptance {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ProbDist (Rectangle X Y)) (x : X) (y : Y) : ℝ :=
  eventProb P fun R => Contains R x y

/-- A sampler with the threshold and factor-two gap of Definition 1. -/
def IsSampler {X Y : Type*} [Fintype X] [Fintype Y]
    (yes no : X → Y → Prop) (P : ProbDist (Rectangle X Y)) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧
    (∀ x y, yes x y → α ≤ acceptance P x y) ∧
    (∀ x y, no x y → acceptance P x y ≤ α / 2)

noncomputable def thresholdCost (α : ℝ) : ℝ := 1 + log2 (1 / α)

/-- Infimum over the feasible distributions and thresholds in Definition 1. -/
noncomputable def rectangleCost {X Y : Type*} [Fintype X] [Fintype Y] (yes no : X → Y → Prop) :
    ℝ :=
  sInf {z | ∃ (P : ProbDist (Rectangle X Y)) (α : ℝ),
    IsSampler yes no P α ∧ z = thresholdCost α}

theorem thresholdCost_ge_one {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    1 ≤ thresholdCost α := by
  unfold thresholdCost log2
  have h : 1 ≤ (1 : ℝ) / α := (le_div_iff₀ hα).mpr (by simpa using hα1)
  have hz := div_nonneg (Real.log_nonneg h) (Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ)))
  linarith

theorem rectangleCost_le {X Y : Type*} [Fintype X] [Fintype Y] {yes no : X → Y → Prop}
    {P : ProbDist (Rectangle X Y)} {α : ℝ} (h : IsSampler yes no P α) :
    rectangleCost yes no ≤ thresholdCost α := by
  apply csInf_le
  · exact ⟨1, fun _ ⟨_, _, ha, he⟩ => he ▸ thresholdCost_ge_one ha.1 ha.2.1⟩
  · exact ⟨P, α, h, rfl⟩

/-- A nonempty positive promise disjoint from the negative promise admits
a sampler by uniformly choosing a positive pair and outputting its singleton rectangle. -/
theorem sampler_of_disjoint {X Y : Type*} [Fintype X] [Fintype Y] (yes no : X → Y → Prop)
    (hne : ∃ x y, yes x y) (hdisj : ∀ x y, yes x y → ¬ no x y) :
    ∃ (P : ProbDist (Rectangle X Y)) (α : ℝ), IsSampler yes no P α := by
  classical
  let Ω := {xy : X × Y // yes xy.1 xy.2}
  have : Nonempty Ω := by
    obtain ⟨x, y, hxy⟩ := hne
    exact ⟨⟨(x, y), hxy⟩⟩
  let f : Ω → Rectangle X Y := fun xy => ({xy.val.1}, {xy.val.2})
  let α : ℝ := 1 / Fintype.card Ω
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hα : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 :=
    (div_le_one hc).2 (by exact_mod_cast (show 1 ≤ Fintype.card Ω from Fintype.card_pos))
  refine ⟨ProbDist.uniform.map f, α, hα, hα1, ?_, ?_⟩
  · intro x y hxy
    let t : Ω := ⟨(x, y), hxy⟩
    have he (xy : Ω) : Contains (f xy) x y ↔ xy = t := by
      constructor
      · intro h
        apply Subtype.ext
        have h' : x = xy.val.1 ∧ y = xy.val.2 := by simpa [f, Contains] using h
        exact Prod.ext h'.1.symm h'.2.symm
      · rintro rfl
        simp [f, Contains, t]
    unfold acceptance
    rw [eventProb_map, eventProb_congr _ he, eventProb_uniform]
    have hs : Finset.univ.filter (fun xy : Ω => xy = t) = {t} := by ext xy; simp
    rw [hs, Finset.card_singleton, Nat.cast_one]
  · intro x y hxy
    have he (xy : Ω) : Contains (f xy) x y ↔ False := by
      simp only [iff_false]
      intro h
      have h' : x = xy.val.1 ∧ y = xy.val.2 := by simpa [f, Contains] using h
      exact hdisj x y (by rw [h'.1, h'.2]; exact xy.2) hxy
    unfold acceptance
    rw [eventProb_map, eventProb_congr _ he]
    simpa [eventProb] using (show 0 ≤ α / 2 by positivity)

open Classical in
noncomputable def pullbackRectangle {X Y X' Y' : Type*} [Fintype X'] [Fintype Y']
    (f : X' → X) (g : Y' → Y) (R : Rectangle X Y) : Rectangle X' Y' :=
  (Finset.univ.filter (fun x => f x ∈ R.1), Finset.univ.filter (fun y => g y ∈ R.2))

/-- Pullback preserves the inclusion probability of every mapped input pair. -/
theorem acceptance_pullback {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (P : ProbDist (Rectangle X Y)) (f : X' → X) (g : Y' → Y) (x : X') (y : Y') :
    acceptance (P.map (pullbackRectangle f g)) x y = acceptance P (f x) (g y) := by
  unfold acceptance
  rw [eventProb_map]
  apply eventProb_congr
  intro R
  simp [Contains, pullbackRectangle]

/-- The pullback portion of Proposition 1. The source problem admits a
sampler whenever its positive promise is nonempty and its layers are disjoint. -/
theorem rectangleCost_pullback {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    {yes no : X → Y → Prop} {yes' no' : X' → Y' → Prop}
    (f : X' → X) (g : Y' → Y)
    (hy : ∀ x y, yes' x y → yes (f x) (g y))
    (hn : ∀ x y, no' x y → no (f x) (g y))
    (hne' : ∃ x y, yes' x y) (hdisj : ∀ x y, yes x y → ¬ no x y) :
    rectangleCost yes' no' ≤ rectangleCost yes no := by
  have hne : ∃ x y, yes x y := by
    obtain ⟨x, y, hxy⟩ := hne'
    exact ⟨f x, g y, hy _ _ hxy⟩
  have hex := sampler_of_disjoint yes no hne hdisj
  unfold rectangleCost
  apply le_csInf
  · obtain ⟨P, α, h⟩ := hex
    exact ⟨thresholdCost α, P, α, h, rfl⟩
  · rintro _ ⟨P, α, h, rfl⟩
    apply rectangleCost_le (P := P.map (pullbackRectangle f g))
    refine ⟨h.1, h.2.1, ?_, ?_⟩
    · intro x y hxy
      rw [acceptance_pullback]
      exact h.2.2.1 _ _ (hy x y hxy)
    · intro x y hxy
      rw [acceptance_pullback]
      exact h.2.2.2 _ _ (hn x y hxy)

private noncomputable def rectangleInter {X Y : Type*} (R S : Rectangle X Y) :
    Rectangle X Y := by
  classical
  exact (R.1 ∩ S.1, R.2 ∩ S.2)

/-- Intersecting independent draws from a rectangle law preserves the
rectangle structure and yields a product of the inclusion probabilities. -/
noncomputable def repeatLaw {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ProbDist (Rectangle X Y)) : ℕ → ProbDist (Rectangle X Y)
  | 0 => pointLaw (Finset.univ, Finset.univ)
  | n + 1 => ((repeatLaw P n).prod P).map fun RS => rectangleInter RS.1 RS.2

theorem acceptance_repeatLaw {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ProbDist (Rectangle X Y)) (x : X) (y : Y) (s : ℕ) :
    acceptance (repeatLaw P s) x y = (acceptance P x y) ^ s := by
  classical
  induction s with
  | zero => simp [repeatLaw, acceptance, eventProb_pointLaw, Contains]
  | succ s ih =>
    rw [repeatLaw, acceptance, eventProb_map]
    have he :
        eventProb ((repeatLaw P s).prod P) (fun RS => Contains (rectangleInter RS.1 RS.2) x y) =
          eventProb ((repeatLaw P s).prod P) (fun RS => Contains RS.1 x y ∧ Contains RS.2 x y) := by
      apply eventProb_congr
      intro RS
      simp only [Contains, rectangleInter, Finset.mem_inter]
      tauto
    rw [he, eventProb_prod _ _ (fun R => Contains R x y) (fun R => Contains R x y)]
    change acceptance (repeatLaw P s) x y * acceptance P x y = _
    rw [ih, pow_succ]

end InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers

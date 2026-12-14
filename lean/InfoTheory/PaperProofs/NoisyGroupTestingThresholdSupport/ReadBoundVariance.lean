import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.HarrisDecoupling
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Variance of the weak-evidence count on the Bernoulli background. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- Variance under the finite product Bernoulli law. -/
def bernoulliCubeVariance {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) (f : (V → Bool) → ℝ) : ℝ :=
  bernoulliCubeExpect p (fun x => f x ^ 2) - (bernoulliCubeExpect p f)^2

private theorem expect_sum {V I : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) (J : Finset I)
    (f : I → (V → Bool) → ℝ) :
    bernoulliCubeExpect p (fun x => ∑ i ∈ J, f i x) = ∑ i ∈ J, bernoulliCubeExpect p (f i) := by
  simp only [bernoulliCubeExpect, Finset.mul_sum]
  exact Finset.sum_comm

private theorem variance_fin_succ {n : ℕ} (p : Fin (n+1) → ℝ) (f : (Fin (n+1) → Bool) → ℝ) :
    let q (v : Fin n) := p v.succ
    let f₀ (x : Fin n → Bool) := f (Fin.cons false x)
    let f₁ (x : Fin n → Bool) := f (Fin.cons true x)
    bernoulliCubeVariance p f =
      (1-p 0) * bernoulliCubeVariance q f₀ + p 0 * bernoulliCubeVariance q f₁ +
        p 0 * (1-p 0) * (bernoulliCubeExpect q f₀ - bernoulliCubeExpect q f₁)^2 := by
  dsimp only
  unfold bernoulliCubeVariance
  rw [bernoulliCubeExpect_fin_succ p (fun x => f x ^ 2), bernoulliCubeExpect_fin_succ p f]
  ring

/-- If each coordinate can affect at most `K` summands, the variance of their
sum is at most `K` times the sum of variances. Conditioning on one coordinate
gives an equivalent product-space proof of the paper's Walsh bound. -/
theorem bernoulliCubeVariance_read_bound {I : Type*} {n : ℕ} (J : Finset I) (p : Fin n → ℝ)
    (hp₀ : ∀ v, 0 ≤ p v) (hp₁ : ∀ v, p v ≤ 1)
    (F : I → (Fin n → Bool) → ℝ) (dep : I → Finset (Fin n)) (K : ℕ)
    (hF : ∀ i ∈ J, ∀ x y, (∀ v ∈ dep i, x v = y v) → F i x = F i y)
    (hK : ∀ v, (J.filter fun i => v ∈ dep i).card ≤ K) :
    bernoulliCubeVariance p (fun x => ∑ i ∈ J, F i x) ≤
      (K : ℝ) * ∑ i ∈ J, bernoulliCubeVariance p (F i) := by
  induction n with
  | zero =>
    have h (f : (Fin 0 → Bool) → ℝ) : bernoulliCubeVariance p f = 0 := by
      let x₀ : Fin 0 → Bool := Fin.elim0
      have hconst (g : (Fin 0 → Bool) → ℝ) : bernoulliCubeExpect p g = g x₀ := by
        unfold bernoulliCubeExpect
        simp_rw [show ∀ x, g x = g x₀ from fun x => congrArg g (Subsingleton.elim x x₀)]
        rw [← Finset.sum_mul, bernoulliCubeMass_sum, one_mul]
      rw [bernoulliCubeVariance, hconst, hconst, sub_self]
    simp [h]
  | succ n ih =>
    let q (v : Fin n) := p v.succ
    let F₀ (i : I) (x : Fin n → Bool) := F i (Fin.cons false x)
    let F₁ (i : I) (x : Fin n → Bool) := F i (Fin.cons true x)
    let dep' (i : I) := Finset.univ.filter (fun v : Fin n => v.succ ∈ dep i)
    have hF' (b : Bool) (i : I) (hi : i ∈ J) (x y : Fin n → Bool)
        (h : ∀ v ∈ dep' i, x v = y v) : F i (Fin.cons b x) = F i (Fin.cons b y) := by
      apply hF i hi
      intro v hv
      refine Fin.cases ?_ (fun v hv => ?_) v hv
      · simp
      · simpa only [Fin.cons_succ] using h v (by simp [dep', hv])
    have hK' (v : Fin n) : (J.filter fun i => v ∈ dep' i).card ≤ K := by
      simpa [dep'] using hK v.succ
    have h₀ := ih q (fun v => hp₀ v.succ) (fun v => hp₁ v.succ) F₀ dep'
      (hF' false) hK'
    have h₁ := ih q (fun v => hp₀ v.succ) (fun v => hp₁ v.succ) F₁ dep'
      (hF' true) hK'
    let D i := bernoulliCubeExpect q (F₀ i) - bernoulliCubeExpect q (F₁ i)
    let J₀ := J.filter (fun i => (0 : Fin (n+1)) ∈ dep i)
    have hD (i : I) (hi : i ∈ J) (hz : i ∉ J₀) : D i = 0 := by
      have he : F₀ i = F₁ i := by
        funext x
        apply hF i hi
        intro v hv
        refine Fin.cases ?_ (fun v _ => ?_) v hv
        · intro hv
          exact (hz (Finset.mem_filter.mpr ⟨hi,hv⟩)).elim
        · simp
      simp [D, he]
    have hsum : ∑ i ∈ J₀, D i = ∑ i ∈ J, D i :=
      Finset.sum_subset (Finset.filter_subset _ _) hD
    have hC : (∑ i ∈ J, D i)^2 ≤ (K : ℝ) * ∑ i ∈ J, D i ^ 2 := by
      rw [← hsum]
      calc
        _ ≤ (J₀.card : ℝ) * ∑ i ∈ J₀, D i ^ 2 := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq J₀ (fun _ => (1 : ℝ)) D
        _ ≤ _ := by
          apply mul_le_mul
          · exact_mod_cast hK (0 : Fin (n+1))
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ => sq_nonneg (D i))
          · positivity
          · positivity
    rw [variance_fin_succ p (fun x => ∑ i ∈ J, F i x)]
    change (1-p 0) * bernoulliCubeVariance q (fun x => ∑ i ∈ J, F₀ i x) +
      p 0 * bernoulliCubeVariance q (fun x => ∑ i ∈ J, F₁ i x) +
        p 0 * (1-p 0) *
          (bernoulliCubeExpect q (fun x => ∑ i ∈ J, F₀ i x) -
            bernoulliCubeExpect q (fun x => ∑ i ∈ J, F₁ i x))^2 ≤ _
    rw [expect_sum, expect_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ (1-p 0) * ((K : ℝ) * ∑ i ∈ J, bernoulliCubeVariance q (F₀ i)) +
          p 0 * ((K : ℝ) * ∑ i ∈ J, bernoulliCubeVariance q (F₁ i)) +
            p 0 * (1-p 0) * ((K : ℝ) * ∑ i ∈ J, D i ^ 2) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr (hp₁ 0)))
          (mul_le_mul_of_nonneg_left h₁ (hp₀ 0)))
          (mul_le_mul_of_nonneg_left hC (mul_nonneg (hp₀ 0) (sub_nonneg.mpr (hp₁ 0))))
      _ = _ := by
        simp only [variance_fin_succ, ← Finset.mul_sum, Finset.sum_add_distrib, F₀, F₁, D, q]
        ring

section PoolVariance

variable {n : ℕ} {Test : Type*} [Fintype Test]

/-- Rows incident to an item in the trimmed design. -/
def incidentRows (pool : Test → Finset (Fin n)) (i : Fin n) : Finset Test :=
  Finset.univ.filter (fun j => i ∈ pool j)

/-- Items that share a row with the given item, including the item itself. -/
def poolNeighborhood (pool : Test → Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  insert i ((incidentRows pool i).biUnion pool)

private theorem mem_poolNeighborhood (pool : Test → Finset (Fin n)) (i v : Fin n) :
    v ∈ poolNeighborhood pool i ↔ v = i ∨ ∃ j, i ∈ pool j ∧ v ∈ pool j := by
  simp [poolNeighborhood, incidentRows, Finset.mem_biUnion]

/-- The source quantity `Xᵢ = 𝟙{i ∉ A} f(Uᵢ)` on the actual Bernoulli background. -/
def weakEvidenceWeight (pool : Test → Finset (Fin n)) (f : ℕ → ℝ) (i : Fin n)
    (A : Fin n → Bool) : ℝ :=
  if A i then 0 else f (∑ j ∈ incidentRows pool i, rowAvoidance ((pool j).erase i) A)

/-- Finite Lemma 5, Step 2 for the actual weak-evidence count, with the row-size
bound kept as an integer parameter `R` (`R ≤ 4 n L/k` in the trimmed design). -/
theorem weakEvidenceWeight_variance_bound (pool : Test → Finset (Fin n))
    (J : Finset (Fin n)) (f : ℕ → ℝ) (D R : ℕ)
    (hD : ∀ i, (incidentRows pool i).card ≤ D) (hR : ∀ j, (pool j).card ≤ R)
    (hf : ∀ r ≤ D, 0 ≤ f r ∧ f r ≤ 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    let p : Fin n → ℝ := fun _ => ρ
    let X := weakEvidenceWeight pool f
    bernoulliCubeVariance p (fun x => ∑ i ∈ J, X i x) ≤
      ((1+D*R : ℕ) : ℝ) * bernoulliCubeExpect p (fun x => ∑ i ∈ J, X i x) := by
  intro p X
  have hdep (i : Fin n) (_ : i ∈ J) (a b : Fin n → Bool)
      (h : ∀ v ∈ poolNeighborhood pool i, a v = b v) : X i a = X i b := by
    have hself := h i ((mem_poolNeighborhood pool i i).mpr (Or.inl rfl))
    have hc : (∑ j ∈ incidentRows pool i, rowAvoidance ((pool j).erase i) a) =
        ∑ j ∈ incidentRows pool i, rowAvoidance ((pool j).erase i) b := by
      apply Finset.sum_congr rfl
      intro j hj
      have hi : i ∈ pool j := (Finset.mem_filter.mp hj).2
      unfold rowAvoidance
      congr 1
      apply propext
      constructor <;> intro hz v hv
      · rw [← h v ((mem_poolNeighborhood pool i v).mpr
          (Or.inr ⟨j, hi, Finset.mem_of_mem_erase hv⟩))]
        exact hz v hv
      · rw [h v ((mem_poolNeighborhood pool i v).mpr
          (Or.inr ⟨j, hi, Finset.mem_of_mem_erase hv⟩))]
        exact hz v hv
    simp only [X, weakEvidenceWeight, hself, hc]
  have hK (v : Fin n) : (J.filter fun i => v ∈ poolNeighborhood pool i).card ≤ 1+D*R := by
    calc
      _ ≤ (poolNeighborhood pool v).card := by
        apply Finset.card_le_card
        intro i hi
        rcases (mem_poolNeighborhood pool i v).mp (Finset.mem_filter.mp hi).2 with hv | ⟨j,hij,hvj⟩
        · exact (mem_poolNeighborhood pool v i).mpr (Or.inl hv.symm)
        · exact (mem_poolNeighborhood pool v i).mpr (Or.inr ⟨j,hvj,hij⟩)
      _ ≤ ((incidentRows pool v).biUnion pool).card + 1 := Finset.card_insert_le _ _
      _ ≤ (incidentRows pool v).card * R + 1 :=
        Nat.add_le_add_right (Finset.card_biUnion_le_card_mul _ _ R (fun j _ => hR j)) _
      _ ≤ _ := by simpa [Nat.add_comm] using Nat.add_le_add_right (Nat.mul_le_mul_right R (hD v)) 1
  have hvar (i : Fin n) : bernoulliCubeVariance p (X i) ≤ bernoulliCubeExpect p (X i) := by
    have hX (A : Fin n → Bool) : 0 ≤ X i A ∧ X i A ≤ 1 := by
      have hs : (∑ j ∈ incidentRows pool i, rowAvoidance ((pool j).erase i) A) ≤ D := by
        calc
          _ ≤ ∑ j ∈ incidentRows pool i, (1 : ℕ) := by
            apply Finset.sum_le_sum
            intro j _
            unfold rowAvoidance
            split_ifs <;> omega
          _ ≤ D := by simpa using hD i
      change 0 ≤ weakEvidenceWeight pool f i A ∧ weakEvidenceWeight pool f i A ≤ 1
      unfold weakEvidenceWeight
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact hf _ hs
    have he : bernoulliCubeExpect p (fun a => X i a ^ 2) ≤ bernoulliCubeExpect p (X i) := by
      apply Finset.sum_le_sum
      intro a _
      obtain ⟨h₀,h₁⟩ := hX a
      apply mul_le_mul_of_nonneg_left _ (bernoulliCubeMass_nonneg p (fun _ => hρ₀) (fun _ => hρ₁) a)
      simpa [pow_two] using mul_le_mul_of_nonneg_left h₁ h₀
    exact (sub_le_self _ (sq_nonneg _)).trans he
  calc
    _ ≤ ((1+D*R : ℕ) : ℝ) * ∑ i ∈ J, bernoulliCubeVariance p (X i) :=
      bernoulliCubeVariance_read_bound J p (fun _ => hρ₀) (fun _ => hρ₁) X
        (poolNeighborhood pool) _ hdep hK
    _ ≤ _ := by
      rw [expect_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hvar i)) (by positivity)

open MeasureTheory in
/-- The finite weak-evidence variance bound with the running-maximum minorant
from Lemma 3, with no additional restrictions on its values. -/
theorem runningMaximumMinorant_weakEvidenceVariance_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (increments : ℕ → Ω → ℝ) (t : ℝ)
    (pool : Test → Finset (Fin n)) (J : Finset (Fin n)) (D R : ℕ)
    (hD : ∀ i, (incidentRows pool i).card ≤ D) (hR : ∀ j, (pool j).card ≤ R)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    let w : ℕ → ℝ := fun u => μ.real {ω | ∀ r ≤ u, (∑ j ∈ Finset.range r, increments j ω) ≤ t}
    let X := weakEvidenceWeight pool (convexMinorant D w)
    let p : Fin n → ℝ := fun _ => ρ
    bernoulliCubeVariance p (fun x => ∑ i ∈ J, X i x) ≤
      ((1+D*R : ℕ) : ℝ) * bernoulliCubeExpect p (fun x => ∑ i ∈ J, X i x) := by
  intro w X p
  refine weakEvidenceWeight_variance_bound pool J (convexMinorant D w) D R hD hR ?_ ρ hρ₀ hρ₁
  intro u hu
  obtain ⟨_, _, h⟩ := runningMaximumMinorant_properties μ increments D t
  have hw₀ : 0 ≤ w u := measureReal_nonneg
  have hw₁ : w u ≤ 1 := measureReal_le_one
  exact ⟨(div_nonneg hw₀ (by positivity)).trans (h u hu).1, (h u hu).2.trans hw₁⟩

end PoolVariance

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold

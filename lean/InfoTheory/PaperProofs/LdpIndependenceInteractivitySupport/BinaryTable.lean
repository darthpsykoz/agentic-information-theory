import InfoTheory.Core.Entropy

/-! Probability tables and total variation for the binary independence problem. -/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open Set
open scoped BigOperators

/-- The (2\times2) table with positive-state marginals `p,q` and covariance `δ`. -/
def table (p q δ : ℝ) (i : Bool × Bool) : ℝ :=
  if i.1 then if i.2 then p * q + δ else p * (1 - q) - δ
  else if i.2 then (1 - p) * q - δ else (1 - p) * (1 - q) + δ

/-- The total variation from this table to the product with marginals `x,y`. -/
noncomputable def productDistance (p q δ x y : ℝ) : ℝ :=
  (∑ i : Bool × Bool, |table p q δ i - table x y 0 i|) / 2

/-- Parameters lying in the simplex, using both marginals and all four entries. -/
def Valid (p q δ : ℝ) : Prop :=
  p ∈ Icc 0 1 ∧ q ∈ Icc 0 1 ∧ ∀ i, 0 ≤ table p q δ i

/-- Separation from every binary product law, in the paper's total variation. -/
def Separated (p q δ α : ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, α ≤ productDistance p q δ x y

/-- The covariance of a binary table, determined by the two true-bit marginals. -/
def binaryCovariance (P : ProbDist (Bool × Bool)) : ℝ :=
  P.pmf (true, true) - P.fst.pmf true * P.snd.pmf true

private theorem row_prob (P : ProbDist (Bool × Bool)) : P.fst.pmf true ∈ Icc 0 1 := by
  constructor
  · exact P.fst.nonneg _
  · rw [← P.fst.sum_one, Fintype.sum_bool]
    linarith [P.fst.nonneg false]

private theorem col_prob (P : ProbDist (Bool × Bool)) : P.snd.pmf true ∈ Icc 0 1 := by
  constructor
  · exact P.snd.nonneg _
  · rw [← P.snd.sum_one, Fintype.sum_bool]
    linarith [P.snd.nonneg false]

theorem pmf_eq_table (P : ProbDist (Bool × Bool)) (i : Bool × Bool) :
    P.pmf i = table (P.fst.pmf true) (P.snd.pmf true) (binaryCovariance P) i := by
  have h := P.sum_one
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool] at h
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [binaryCovariance, table, ProbDist.fst, ProbDist.snd]
    <;> nlinarith only [h]

theorem valid_of_law (P : ProbDist (Bool × Bool)) :
    Valid (P.fst.pmf true) (P.snd.pmf true) (binaryCovariance P) :=
  ⟨row_prob P, col_prob P, fun i => (pmf_eq_table P i) ▸ P.nonneg i⟩

def lawOfTable {p q δ : ℝ} (h : Valid p q δ) : ProbDist (Bool × Bool) where
  pmf := table p q δ
  nonneg := h.2.2
  sum_one := by simp [Fintype.sum_prod_type, table]; ring

theorem lawOfTable_fst {p q δ : ℝ} (h : Valid p q δ) :
    (lawOfTable h).fst.pmf true = p := by
  simp [lawOfTable, ProbDist.fst, table]
  ring

theorem lawOfTable_snd {p q δ : ℝ} (h : Valid p q δ) :
    (lawOfTable h).snd.pmf true = q := by
  simp [lawOfTable, ProbDist.snd, table]
  ring

theorem lawOfTable_covariance {p q δ : ℝ} (h : Valid p q δ) :
    binaryCovariance (lawOfTable h) = δ := by
  unfold binaryCovariance
  rw [lawOfTable_fst, lawOfTable_snd]
  change p * q + δ - p * q = δ
  ring

private theorem bool_pmf (p : ProbDist Bool) (i : Bool) :
    p.pmf i = if i then p.pmf true else 1 - p.pmf true := by
  have h := p.sum_one
  rw [Fintype.sum_bool] at h
  cases i with
  | false => simp; linarith
  | true => rfl

theorem tv_eq_productDistance (P : ProbDist (Bool × Bool)) (a b : ProbDist Bool) :
    tvDistance P (a.prod b) =
      productDistance (P.fst.pmf true) (P.snd.pmf true) (binaryCovariance P)
        (a.pmf true) (b.pmf true) := by
  simp only [tvDistance, productDistance, div_eq_mul_inv, one_mul]
  rw [mul_comm ((2 : ℝ)⁻¹)]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  rw [pmf_eq_table P]
  have h : (a.prod b).pmf (i,j) = table (a.pmf true) (b.pmf true) 0 (i,j) := by
    simp only [ProbDist.prod]
    rw [bool_pmf a i, bool_pmf b j]
    cases i <;> cases j <;> simp [table]
  rw [h]

/-- A joint law at distance at least `α` from every product. -/
def Alternative (P : ProbDist (Bool × Bool)) (α : ℝ) : Prop :=
  ∀ a b : ProbDist Bool, α ≤ tvDistance P (a.prod b)

theorem alternative_iff (P : ProbDist (Bool × Bool)) (α : ℝ) :
    Alternative P α ↔ Separated (P.fst.pmf true) (P.snd.pmf true) (binaryCovariance P) α := by
  constructor
  · intro h x hx y hy
    simpa [tv_eq_productDistance, ProbDist.bernoulli] using
      h (ProbDist.bernoulli x hx.1 hx.2) (ProbDist.bernoulli y hy.1 hy.2)
  · intro h a b
    have hb (p : ProbDist Bool) : p.pmf true ∈ Icc 0 1 := by
      have := p.sum_one
      rw [Fintype.sum_bool] at this
      exact ⟨p.nonneg _, by linarith [p.nonneg false]⟩
    rw [tv_eq_productDistance]
    exact h _ (hb a) _ (hb b)

/-- The exact squared Frobenius norm of the joint-law residual. -/
def frobeniusSq (P : ProbDist (Bool × Bool)) : ℝ :=
  ∑ i, (P.pmf i - (P.fst.prod P.snd).pmf i) ^ 2

theorem frobeniusSq_eq (P : ProbDist (Bool × Bool)) :
    frobeniusSq P = 4 * binaryCovariance P ^ 2 := by
  unfold frobeniusSq
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ProbDist.prod]
  rw [bool_pmf P.fst false, bool_pmf P.snd false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [pmf_eq_table P, table, Bool.false_eq_true, ↓reduceIte]
  ring

/-- The paper's variational functional `R(2, α)` on the true binary laws. -/
noncomputable def variational (α : ℝ) : ℝ :=
  sInf {r | ∃ P : ProbDist (Bool × Bool), Alternative P α ∧ r = frobeniusSq P}

theorem table_flipCol (p q δ : ℝ) (i : Bool × Bool) :
    table p (1 - q) (-δ) i = table p q δ (i.1, !i.2) := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [table] <;> ring

theorem table_flipRow (p q δ : ℝ) (i : Bool × Bool) :
    table (1 - p) q (-δ) i = table p q δ (!i.1, i.2) := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [table] <;> ring

theorem table_transpose (p q δ : ℝ) (i : Bool × Bool) :
    table q p δ i = table p q δ (i.2, i.1) := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [table] <;> ring

theorem valid_flipCol {p q δ : ℝ} (h : Valid p q δ) : Valid p (1 - q) (-δ) := by
  refine ⟨h.1, ⟨by linarith [h.2.1.2], by linarith [h.2.1.1]⟩, fun i => ?_⟩
  rw [table_flipCol]
  exact h.2.2 _

theorem valid_flipRow {p q δ : ℝ} (h : Valid p q δ) : Valid (1 - p) q (-δ) := by
  refine ⟨⟨by linarith [h.1.2], by linarith [h.1.1]⟩, h.2.1, fun i => ?_⟩
  rw [table_flipRow]
  exact h.2.2 _

theorem valid_transpose {p q δ : ℝ} (h : Valid p q δ) : Valid q p δ := by
  refine ⟨h.2.1, h.1, fun i => ?_⟩
  rw [table_transpose]
  exact h.2.2 _

theorem separated_flipCol {p q δ α : ℝ} (h : Separated p q δ α) :
    Separated p (1 - q) (-δ) α := by
  intro x hx y hy
  have h₀ := h x hx (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h₁ : productDistance p (1 - q) (-δ) x y = productDistance p q δ x (1 - y) := by
    unfold productDistance
    congr 1
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, table_flipCol,
      Bool.not_false, Bool.not_true]
    have hp (i : Bool) (j : Bool) := table_flipCol x y 0 (i, j)
    have h_apply (i j : Bool) : table x y 0 (i,j) = table x (1-y) 0 (i,!j) := by
      simpa using (hp i (!j)).symm
    rw [h_apply false false, h_apply false true, h_apply true false, h_apply true true]
    simp [add_comm]
  rwa [h₁]

theorem separated_flipRow {p q δ α : ℝ} (h : Separated p q δ α) :
    Separated (1 - p) q (-δ) α := by
  intro x hx y hy
  have h₀ := h (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ y hy
  have h₁ : productDistance (1 - p) q (-δ) x y = productDistance p q δ (1 - x) y := by
    unfold productDistance
    congr 1
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, table_flipRow,
      Bool.not_false, Bool.not_true]
    have h_apply (i j : Bool) : table x y 0 (i,j) = table (1-x) y 0 (!i,j) := by
      simpa using (table_flipRow x y 0 (!i, j)).symm
    rw [h_apply false false, h_apply false true, h_apply true false, h_apply true true]
    simp [add_comm]
  rwa [h₁]

theorem separated_transpose {p q δ α : ℝ} (h : Separated p q δ α) : Separated q p δ α := by
  intro x hx y hy
  have h₀ := h y hy x hx
  have h₁ : productDistance q p δ x y = productDistance p q δ y x := by
    unfold productDistance
    congr 1
    have h_apply (i j : Bool) := table_transpose y x 0 (i,j)
    have h_swap (i j : Bool) := table_transpose p q δ (i,j)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, h_swap, h_apply]
    ring
  rwa [h₁]

end InfoTheory.PaperProofs.LdpIndependenceInteractivity

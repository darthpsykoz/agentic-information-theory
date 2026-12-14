import InfoTheory.Bridge.ChannelCoding
import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.BlockIid
import Mathlib.Tactic

/-! The full conditional product law for finitely many pages, with projected entropy identities. -/

open InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- The page law conditional on the spine. At zero-mass spine values,
any row is valid, so we use the original page marginal. -/
def conditionalPage (P : ProbDist (α × β)) (a : α) : ProbDist β :=
  if ha : P.fst.pmf a = 0 then P.snd else
    { pmf := fun b => P.pmf (a,b) / P.fst.pmf a
      nonneg := fun b => div_nonneg (P.nonneg _) (P.fst.nonneg _)
      sum_one := by rw [← Finset.sum_div]; exact div_self ha }

theorem conditionalPage_weighted (P : ProbDist (α × β)) (a : α) (b : β) :
    P.fst.pmf a * (conditionalPage P a).pmf b = P.pmf (a,b) := by
  by_cases ha : P.fst.pmf a = 0
  · have hle : P.pmf (a,b) ≤ P.fst.pmf a :=
      Finset.single_le_sum (fun c _ => P.nonneg (a,c)) (Finset.mem_univ b)
    rw [ha] at hle
    simp [ha, le_antisymm hle (P.nonneg (a,b))]
  · simp only [conditionalPage, dite_eq_right ha]
    field_simp

private def pageChannel (row : α → ProbDist β) : DMC α β :=
  ⟨fun a => (row a).pmf, fun a => (row a).nonneg, fun a => (row a).sum_one⟩

private theorem eq_of_pmf {P Q : ProbDist α} (h : P.pmf = Q.pmf) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

private theorem join_conditionalPage (P : ProbDist (α × β)) :
    (pageChannel (conditionalPage P)).joint P.fst = P :=
  eq_of_pmf (funext fun x => conditionalPage_weighted P x.1 x.2)

/-- Sample the spine once, then independently sample every page from
its conditional law given that spine value. -/
def multiPageCopy (P : ProbDist (α × β)) (n : ℕ) : ProbDist (α × (Fin n → β)) :=
  (pageChannel fun a => piProdDist (fun _ : Fin n => conditionalPage P a)).joint P.fst

theorem multiPageCopy_pmf (P : ProbDist (α × β)) {n : ℕ} (a : α) (y : Fin n → β) :
    (multiPageCopy P n).pmf (a,y) = P.fst.pmf a * ∏ i, (conditionalPage P a).pmf (y i) := rfl

private theorem pushforwardPageChannel (Q : ProbDist α) (row : α → ProbDist β) (f : β → γ) :
    ((pageChannel row).joint Q).map (fun x => (x.1, f x.2)) =
      (pageChannel fun a => (row a).map f).joint Q := by
  classical
  unfold ProbDist.map DMC.joint pageChannel
  congr
  funext z
  obtain ⟨a,c⟩ := z
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · simp only [true_and, eq_self]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp_all
  · intro a' _ hne
    simp [hne]
  · simp

private theorem evalProduct {n : ℕ} (Q : Fin n → ProbDist β) (j : Fin n) :
    (piProdDist Q).map (fun y => y j) = Q j := by
  classical
  let w (i : Fin n) (b u : β) := if i = j then if u = b then (Q i).pmf u else 0 else (Q i).pmf u
  have term (b : β) (y : Fin n → β) :
      (if y j = b then ∏ i, (Q i).pmf (y i) else 0) = ∏ i, w i b (y i) := by
    by_cases h : y j = b
    · rw [ite_eq_left h]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i
        simp [w,h]
      · simp [w,hi]
    · rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [w,h])]
  unfold ProbDist.map piProdDist
  congr
  funext b
  change (∑ y : Fin n → β, if y j = b then ∏ i, (Q i).pmf (y i) else 0) = (Q j).pmf b
  simp_rw [term, ← Fintype.prod_sum]
  rw [Finset.prod_eq_single j]
  · simp [w]
  · intro i _ hi
    simp [w,hi,(Q i).sum_one]
  · simp

/-- Every single page has the original joint distribution with the spine. -/
theorem multiPageCopy_marginal (P : ProbDist (α × β)) {n : ℕ} (j : Fin n) :
    (multiPageCopy P n).map (fun x => (x.1, x.2 j)) = P := by
  unfold multiPageCopy
  rw [pushforwardPageChannel P.fst
    (fun a => piProdDist (fun _ : Fin n => conditionalPage P a)) (fun y => y j)]
  simp_rw [evalProduct]
  exact join_conditionalPage P

/-- Every projected single-page marginal has its original law, including
when only part of the spine is retained. -/
theorem multiPageCopy_projected_marginal {δ : Type*} [Fintype δ]
    (P : ProbDist (α × β)) {n : ℕ} (j : Fin n) (spine : α → δ) (page : β → γ) :
    (multiPageCopy P n).map (fun x => (spine x.1, page (x.2 j))) =
      P.map (fun x => (spine x.1, page x.2)) := by
  calc
    _ = ((multiPageCopy P n).map (fun x => (x.1, x.2 j))).map
        (fun x => (spine x.1, page x.2)) := by rw [map_comp_eq]; rfl
    _ = _ := by rw [multiPageCopy_marginal]

/-- A permutation of the independent, identically distributed pages
preserves the entire joint law. -/
theorem multiPageCopy_exchangeable (P : ProbDist (α × β)) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (multiPageCopy P n).map (fun x => (x.1, x.2 ∘ σ)) = multiPageCopy P n := by
  classical
  have hr (a : α) :
      (piProdDist (fun _ : Fin n => conditionalPage P a)).map (fun y => y ∘ σ) =
        piProdDist (fun _ : Fin n => conditionalPage P a) := by
    unfold ProbDist.map piProdDist
    congr
    funext y
    rw [Finset.sum_eq_single (y ∘ σ.symm)]
    · have h : (y ∘ σ.symm) ∘ σ = y := by ext i; simp
      rw [ite_eq_left h]
      exact Equiv.prod_comp σ.symm (fun i => (conditionalPage P a).pmf (y i))
    · intro u _ hu
      have h : u ∘ σ ≠ y := fun he => hu (by
        funext i
        simpa using congrFun he (σ.symm i))
      rw [ite_eq_right h]
    · simp
  unfold multiPageCopy
  rw [pushforwardPageChannel _ _ (fun y => y ∘ σ)]
  simp_rw [hr]

/-- Restricting the copy tuple to any chosen pages gives exactly the shorter copy law. -/
theorem multiPageCopy_restrict (P : ProbDist (α × β)) {n r : ℕ} (e : Fin r ↪ Fin n) :
    (multiPageCopy P n).map (fun x => (x.1, fun i => x.2 (e i))) = multiPageCopy P r := by
  unfold multiPageCopy
  rw [pushforwardPageChannel P.fst
    (fun a => piProdDist (fun _ : Fin n => conditionalPage P a)) (fun y i => y (e i))]
  have h (a : α) : (piProdDist (fun _ : Fin n => conditionalPage P a)).map
      (fun y i => y (e i)) = piProdDist (fun _ : Fin r => conditionalPage P a) :=
    InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.iidDist_map_restriction
      (conditionalPage P a) e
  simp_rw [h]

private theorem projectProduct {n : ℕ} (Q : Fin n → ProbDist β) (f : Fin n → β → γ) :
    (piProdDist Q).map (fun y i => f i (y i)) = piProdDist (fun i => (Q i).map (f i)) := by
  classical
  unfold ProbDist.map piProdDist
  congr
  funext z
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases he : (fun i => f i (y i)) = z
  · rw [ite_eq_left he]
    change (∏ i, (Q i).pmf (y i)) = _
    apply Finset.prod_congr rfl
    intro i _
    rw [ite_eq_left (congrFun he i)]
  · have h : ∃ i, f i (y i) ≠ z i := not_forall.mp fun h => he (funext h)
    obtain ⟨i,hi⟩ := h
    rw [ite_eq_right he, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]

/-- The conditional independence identity applies to arbitrary page projections.
An unused page may be projected to a constant. -/
theorem multiPageCopy_projected_entropy (P : ProbDist (α × β)) {n : ℕ}
    (f : Fin n → β → γ) :
    shannonEntropy ((multiPageCopy P n).map (fun x => (x.1, fun i => f i (x.2 i)))) +
        (n - 1 : ℝ) * shannonEntropy P.fst =
      ∑ i, shannonEntropy (P.map (fun x => (x.1, f i x.2))) := by
  have hp (i : Fin n) : P.map (fun x => (x.1, f i x.2)) =
      (pageChannel fun a => (conditionalPage P a).map (f i)).joint P.fst :=
    (congrArg (fun Q : ProbDist (α × β) => Q.map (fun x => (x.1, f i x.2)))
      (join_conditionalPage P).symm).trans (pushforwardPageChannel _ _ (f i))
  unfold multiPageCopy
  rw [pushforwardPageChannel P.fst
    (fun a => piProdDist (fun _ : Fin n => conditionalPage P a)) (fun y i => f i (y i))]
  simp_rw [hp, projectProduct, dmc_joint_shannonEntropy]
  change shannonEntropy P.fst +
      (∑ a, P.fst.pmf a * shannonEntropy (piProdDist (fun i => (conditionalPage P a).map (f i)))) +
      (n - 1 : ℝ) * shannonEntropy P.fst =
    ∑ i, (shannonEntropy P.fst + ∑ a, P.fst.pmf a * shannonEntropy ((conditionalPage P a).map (f i)))
  simp_rw [shannonEntropy_piProdDist, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset α))]
  simp
  ring

private theorem entropy_encode {δ : Type*} [Fintype δ] (P : ProbDist α)
    (f : α → β) (code : β → δ) (hcode : Function.Injective code) :
    shannonEntropy (P.map (code ∘ f)) = shannonEntropy (P.map f) := by
  rw [← map_comp_eq]
  exact shannonEntropy_map_injective _ hcode

set_option maxHeartbeats 1000000 in
/-- The conditional entropy equation for any selected pages and any
subtuple of each page, allowing different projection types on each page. -/
theorem multiPageCopy_selected_entropy (P : ProbDist (α × β)) {n r : ℕ}
    (e : Fin r ↪ Fin n) {δ : Fin r → Type*} [∀ i, Fintype (δ i)]
    (f : ∀ i : Fin r, β → δ i) :
    shannonEntropy ((multiPageCopy P n).map (fun x => (x.1, fun i => f i (x.2 (e i))))) +
        (r - 1 : ℝ) * shannonEntropy P.fst =
      ∑ i, shannonEntropy (P.map (fun x => (x.1, f i x.2))) := by
  classical
  let label (i : Fin r) (b : β) : Sigma δ := ⟨i, f i b⟩
  let allCode (x : α × (∀ i, δ i)) : α × (Fin r → Sigma δ) :=
    (x.1, fun i => ⟨i, x.2 i⟩)
  have hall : Function.Injective allCode := by
    intro x y h
    have hsp : x.1 = y.1 := congrArg (fun z : α × (Fin r → Sigma δ) => z.1) h
    have hp (i : Fin r) : x.2 i = y.2 i := by
      have hi : (⟨i, x.2 i⟩ : Sigma δ) = ⟨i, y.2 i⟩ :=
        congrArg (fun z : α × (Fin r → Sigma δ) => z.2 i) h
      exact sigma_mk_injective hi
    exact Prod.ext hsp (funext hp)
  have leftEntropy : shannonEntropy ((multiPageCopy P r).map
      (fun x => (x.1, fun i => label i (x.2 i)))) =
      shannonEntropy ((multiPageCopy P r).map (fun x => (x.1, fun i => f i (x.2 i)))) := by
    let readPage (x : α × (Fin r → β)) : α × (∀ i, δ i) := (x.1, fun i => f i (x.2 i))
    exact entropy_encode (multiPageCopy P r) readPage allCode hall
  have rightEntropy (i : Fin r) : shannonEntropy (P.map (fun x => (x.1, label i x.2))) =
      shannonEntropy (P.map (fun x => (x.1, f i x.2))) := by
    let code (x : α × δ i) : α × Sigma δ := (x.1, ⟨i, x.2⟩)
    have hc : Function.Injective code := by
      intro x y h
      have hsp : x.1 = y.1 := congrArg (fun z : α × Sigma δ => z.1) h
      have hp : (⟨i, x.2⟩ : Sigma δ) = ⟨i, y.2⟩ := congrArg (fun z : α × Sigma δ => z.2) h
      exact Prod.ext hsp (sigma_mk_injective hp)
    exact entropy_encode P (fun x : α × β => (x.1, f i x.2)) code hc
  have hsum : (∑ i, shannonEntropy (P.map (fun x => (x.1, label i x.2)))) =
      ∑ i, shannonEntropy (P.map (fun x => (x.1, f i x.2))) :=
    Finset.sum_congr rfl (fun i _ => rightEntropy i)
  have h := multiPageCopy_projected_entropy P label
  rw [leftEntropy, hsum] at h
  have hmap : (multiPageCopy P n).map (fun x => (x.1, fun i => f i (x.2 (e i)))) =
      (multiPageCopy P r).map (fun x => (x.1, fun i => f i (x.2 i))) := by
    calc
      _ = ((multiPageCopy P n).map (fun x => (x.1, fun i => x.2 (e i)))).map
          (fun x => (x.1, fun i => f i (x.2 i))) := by rw [map_comp_eq]; rfl
      _ = _ := by rw [multiPageCopy_restrict]
  rw [hmap]
  exact h

/-- The entropy of the composite atoms has all elemental Shannon inequalities. -/
theorem multiPageCopy_polymatroid (P : ProbDist (α × β)) {n t : ℕ}
    {δ : Fin t → Type*} [∀ i, Fintype (δ i)] (atom : α × (Fin n → β) → ∀ i, δ i) :
    IsPolymatroid t (subsetEntropy ((multiPageCopy P n).map atom)) :=
  subsetEntropy_isPolymatroid _

/-- Manuscript Lemma 1, for the law of the given spine and page composite tuples.
Page restrictions use an embedding of the chosen page labels, and each page
projection can retain a different tuple of atoms. -/
theorem multiPageCopy_lemma (P : ProbDist (α × β)) (n : ℕ) :
    ∃ Q : ProbDist (α × (Fin n → β)),
      (∀ a y, Q.pmf (a,y) = P.fst.pmf a * ∏ i, (conditionalPage P a).pmf (y i)) ∧
      (∀ j : Fin n, Q.map (fun x => (x.1, x.2 j)) = P) ∧
      (∀ σ : Equiv.Perm (Fin n), Q.map (fun x => (x.1, x.2 ∘ σ)) = Q) ∧
      (∀ {t : ℕ} {δ : Fin t → Type*} [∀ i, Fintype (δ i)]
        (atom : α × (Fin n → β) → ∀ i, δ i), IsPolymatroid t (subsetEntropy (Q.map atom))) ∧
      (∀ {δ γ : Type*} [Fintype δ] [Fintype γ] (j : Fin n) (spine : α → δ) (page : β → γ),
        Q.map (fun x => (spine x.1, page (x.2 j))) = P.map (fun x => (spine x.1, page x.2))) ∧
      (∀ {r : ℕ} (e : Fin r ↪ Fin n) {δ : Fin r → Type*} [∀ i, Fintype (δ i)]
        (f : ∀ i : Fin r, β → δ i),
          shannonEntropy (Q.map (fun x => (x.1, fun i => f i (x.2 (e i))))) +
              (r - 1 : ℝ) * shannonEntropy P.fst =
            ∑ i, shannonEntropy (P.map (fun x => (x.1, f i x.2)))) :=
  ⟨multiPageCopy P n, multiPageCopy_pmf P, multiPageCopy_marginal P,
    multiPageCopy_exchangeable P, multiPageCopy_polymatroid P,
    multiPageCopy_projected_marginal P, multiPageCopy_selected_entropy P⟩

end

end InfoTheory.PaperProofs.VamosDepth2InformationRatio

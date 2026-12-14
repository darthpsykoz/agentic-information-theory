import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.PortLP

/-! Applicability and exact evaluation of sparse signed integer duals. -/

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

abbrev Terms := List (ℕ × ℤ)

def Terms.value (x : ℕ → ℝ) (ts : Terms) : ℝ :=
  (ts.map fun t => (t.2 : ℝ) * x t.1).sum

def scale (w : ℤ) (ts : Terms) : Terms :=
  ts.map fun t => (t.1, w*t.2)

private theorem value_append (x : ℕ → ℝ) (a b : Terms) :
    Terms.value x (a++b) = Terms.value x a + Terms.value x b := by simp [Terms.value]

private theorem value_scale (x : ℕ → ℝ) (w : ℤ) (a : Terms) :
    Terms.value x (scale w a) = (w : ℝ) * Terms.value x a := by
  induction a with
  | nil => simp [Terms.value, scale]
  | cons t ts ih =>
    rcases t with ⟨m,z⟩
    simp only [scale, List.map_cons, Terms.value, List.sum_cons, Int.cast_mul] at *
    rw [ih, mul_add, mul_assoc]

private def insertTerm (t : ℕ × ℤ) : Terms → Terms
  | [] => [t]
  | u :: us =>
    if t.1 < u.1 then t :: u :: us
    else if t.1 = u.1 then (u.1, t.2+u.2) :: us
    else u :: insertTerm t us

private theorem value_insertTerm (x : ℕ → ℝ) (t : ℕ × ℤ) (us : Terms) :
    Terms.value x (insertTerm t us) = (t.2 : ℝ)*x t.1 + Terms.value x us := by
  induction us with
  | nil => simp [insertTerm, Terms.value]
  | cons u us ih =>
    rcases t with ⟨i,z⟩
    rcases u with ⟨j,w⟩
    by_cases h : i < j
    · simp [insertTerm, h, Terms.value]
    by_cases hij : i = j
    · subst i
      simp [insertTerm, Terms.value, Int.cast_add, add_mul, add_assoc]
    · simp [insertTerm, h, hij, Terms.value] at *
      rw [ih]
      ac_rfl

private theorem value_collect (x : ℕ → ℝ) (ts : Terms) :
    Terms.value x (ts.foldr insertTerm []) = Terms.value x ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.foldr_cons, value_insertTerm, ih]; rfl

private theorem value_filter_zero (x : ℕ → ℝ) (ts : Terms) :
    Terms.value x (ts.filter fun t => t.2 != 0) = Terms.value x ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i,z⟩ := t
    by_cases hz : z = 0
    · subst z
      simpa [Terms.value] using ih
    · simp [Terms.value, hz] at *
      rw [ih]

private def sortTerms : ℕ → Terms → Terms
  | 0, ts => ts
  | _ + 1, [] => []
  | _ + 1, [t] => [t]
  | n + 1, a :: b :: ts =>
    let terms := a :: b :: ts
    let half := terms.length / 2
    (sortTerms n (terms.take half)).merge (sortTerms n (terms.drop half)) (fun t u => t.1 ≤ u.1)

private theorem sortTerms_perm (n : ℕ) (ts : Terms) : (sortTerms n ts).Perm ts := by
  induction n generalizing ts with
  | zero => exact List.Perm.refl ts
  | succ n ih =>
    match ts with
    | [] => exact List.Perm.nil
    | [t] => exact List.Perm.refl [t]
    | a :: b :: ts =>
      have hp := (ih ((a :: b :: ts).take ((a :: b :: ts).length / 2))).append
        (ih ((a :: b :: ts).drop ((a :: b :: ts).length / 2)))
      simpa only [sortTerms, List.take_append_drop] using
        (List.merge_perm_append (le := fun (t u : ℕ × ℤ) => t.1 ≤ u.1)).trans hp

/-- Sort by coordinate, add repeated coefficients, and remove zeros.
The explicit recursion bound lets the kernel evaluate the sort. -/
def normalize (ts : Terms) : Terms :=
  ((sortTerms ts.length ts).foldr insertTerm []).filter fun t => t.2 != 0

theorem value_normalize (x : ℕ → ℝ) (ts : Terms) :
    Terms.value x (normalize ts) = Terms.value x ts := by
  rw [normalize, value_filter_zero, value_collect]
  exact ((sortTerms_perm ts.length ts).map (fun t : ℕ × ℤ => (t.2 : ℝ)*x t.1)).sum_eq

private def Row.slackTerms (r : Row) : Terms :=
  (0,r.rhs) :: (r.neg.map fun i => (i,1)) ++ (r.pos.map fun i => (i,-1))

private theorem Row.value_slackTerms {x : ℕ → ℝ} (hx : x 0 = 1) (r : Row) :
    Terms.value x r.slackTerms = (r.rhs : ℝ) - r.value x := by
  have hn (l : List ℕ) : (l.map fun a => -x a).sum = -(l.map x).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; ring
  simp [Terms.value, Row.slackTerms, hx, Row.value, List.map_map, Function.comp_def, hn]
  ring

/-- All inequality weights are naturals. Equality weights can have either sign. -/
structure Dual where
  upper : List (ℕ × Inequality)
  equal : List (ℤ × Equality)

def Dual.valid (d : Dual) (c : Case) : Bool :=
  (d.upper.all fun t => t.2.valid c) && (d.equal.all fun t => t.2.valid c)

def Dual.terms (d : Dual) (c : Case) : Terms :=
  (d.upper.flatMap fun t => scale t.1 ((t.2.row c).slackTerms)) ++
    (d.equal.flatMap fun t => scale t.1 ((t.2.row c).slackTerms))

private theorem value_flatMap_nonneg {α : Type*} (x : ℕ → ℝ) (ts : List α) (f : α → Terms)
    (h : ∀ t ∈ ts, 0 ≤ Terms.value x (f t)) : 0 ≤ Terms.value x (ts.flatMap f) := by
  induction ts with
  | nil => simp [Terms.value]
  | cons t ts ih =>
    rw [List.flatMap_cons, value_append]
    exact add_nonneg (h t (List.mem_cons_self)) (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

private theorem dual_value_nonneg {d : Dual} {c : Case} {x : ℕ → ℝ} (hx : Feasible c x)
    (hd : d.valid c = true) : 0 ≤ Terms.value x (d.terms c) := by
  obtain ⟨hu,he⟩ := Bool.and_eq_true_iff.mp hd
  rw [Dual.terms, value_append]
  apply add_nonneg
  · apply value_flatMap_nonneg
    intro t ht
    rw [value_scale, Row.value_slackTerms hx.constant]
    exact mul_nonneg (by exact_mod_cast Nat.zero_le t.1)
      (sub_nonneg.mpr (hx.upper t.2 (List.all_eq_true.mp hu t ht)))
  · apply value_flatMap_nonneg
    intro t ht
    rw [value_scale, Row.value_slackTerms hx.constant, hx.equal t.2 (List.all_eq_true.mp he t ht),
      sub_self, mul_zero]

/-- Integer verification of the exact objective and every coordinate of
the sparse dual identity. The validated row tags tie the computation to
the rank-based copy relaxation rather than to a supplied array of rows. -/
theorem dual_lower_bound {c : Case} {d : Dual} {x : ℕ → ℝ}
    (hx : Feasible c x) (hd : d.valid c = true)
    {num den : ℕ} (hden : 0 < den)
    (hc : normalize (d.terms c) = [(0,-(num : ℤ)), (1,den)]) :
    (num : ℝ)/den ≤ x 1 := by
  have h := dual_value_nonneg hx hd
  rw [← value_normalize, hc] at h
  simp only [Terms.value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Int.cast_neg, Int.cast_natCast, hx.constant, mul_one] at h
  exact (div_le_iff₀ (by exact_mod_cast hden)).2 (by linarith)

end InfoTheory.PaperProofs.VamosDepth2InformationRatio

import InfoTheory.Known

/-!
# `α(H^{⊠3}) ≥ 28` and `Θ(H) > α(H) = 3` for the 7-vertex graph `H = FhcYG`

`H` is the 7-vertex graph with graph6 code `FhcYG`: edges
`01, 04, 12, 16, 23, 34, 35, 45, 56` (a 5-cycle `0-1-2-3-4-0`, a vertex `5` adjacent to `3, 4, 6`,
and a vertex `6` adjacent to `1, 5`). It is one of the eight graphs on at most seven vertices
whose Shannon capacity is not settled by the standard bounds; its independence number is `3`,
and `α(H^{⊠2}) = 9`, so earlier lower bounds stopped at `Θ(H) ≥ 3`.

This file certifies a 28-word independent set in the strong cube (found by local search,
`attempts/shannon-capacity-computability/code/cube_ils.py`), hence `28^{1/3} ≤ Θ(H)` and in
particular `3 < Θ(H)`, on the exact objects `indepNumber`, `strongPower`, `shannonCapacity`.

Method (as in `ShannonCapacityC7PolakSchrijver`): a Boolean checker on lists of naturals,
proved sound once and evaluated by the kernel (`decide +kernel`; no `native_decide`).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityFhcYGCube

open InfoTheory InfoTheory.Known

/-- Adjacency of `FhcYG` on letters `< 7`, as a Boolean. -/
def adjB (a b : ℕ) : Bool :=
  [(0, 1), (0, 4), (1, 2), (1, 6), (2, 3), (3, 4), (3, 5), (4, 5), (5, 6)].any
    (fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))

/-- The graph `FhcYG` on `Fin 7`. -/
def fhcYG : SimpleGraph (Fin 7) where
  Adj i j := adjB i.val j.val = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel fhcYG.Adj := fun i j => inferInstanceAs (Decidable (adjB i.val j.val = true))

/-- Two letters are equal or adjacent. -/
def nearN (a b : ℕ) : Bool := a == b || adjB a b

/-- Two words are non-confusable: some coordinate has letters that are distinct and non-adjacent. -/
def farL : List ℕ → List ℕ → Bool
  | a :: as, b :: bs => !nearN a b || farL as bs
  | _, _ => false

/-- All pairs in the list are non-confusable. -/
def allFar : List (List ℕ) → Bool
  | [] => true
  | x :: xs => xs.all (farL x) && allFar xs

/-- A well-formed word: three letters, each `< 7`. -/
def okW (l : List ℕ) : Bool := l.length == 3 && l.all (fun a => decide (a < 7))

/-- The word of `H^{⊠3}` encoded by a list (letters reduced mod 7). -/
def toWord (l : List ℕ) : Fin 3 → Fin 7 :=
  fun i => ⟨l.getD i.val 0 % 7, Nat.mod_lt _ (by norm_num)⟩

theorem coord_sound_fin : ∀ a b : Fin 7, nearN a.val b.val = false →
    ¬ (a = b ∨ fhcYG.Adj a b) := by
  decide

theorem farL_sound : ∀ x y : List ℕ, farL x y = true →
    ∃ n, n < x.length ∧ n < y.length ∧ nearN (x.getD n 0) (y.getD n 0) = false
  | [], _, h => by simp [farL] at h
  | _ :: _, [], h => by simp [farL] at h
  | a :: as, b :: bs, h => by
    simp only [farL, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · exact ⟨0, by simp, by simp, by simpa using h⟩
    · obtain ⟨n, h1, h2, h3⟩ := farL_sound as bs h
      exact ⟨n + 1, by simpa using h1, by simpa using h2, by simpa using h3⟩

theorem okW_spec {l : List ℕ} (h : okW l = true) : l.length = 3 ∧ ∀ a ∈ l, a < 7 := by
  simp only [okW, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem getD_lt {l : List ℕ} (h : ∀ a ∈ l, a < 7) (n : ℕ) : l.getD n 0 < 7 := by
  rw [List.getD_eq_getElem?_getD]
  cases hn : l[n]? with
  | none => simp
  | some a => simpa using h a (List.mem_of_getElem? hn)

/-- Soundness of `farL`: far words are distinct and non-adjacent in `H^{⊠3}`. -/
theorem farL_not_adj {x y : List ℕ} (hx : okW x = true) (hy : okW y = true)
    (h : farL x y = true) :
    toWord x ≠ toWord y ∧ ¬ (strongPower fhcYG 3).Adj (toWord x) (toWord y) := by
  obtain ⟨hxl, hx7⟩ := okW_spec hx
  obtain ⟨hyl, hy7⟩ := okW_spec hy
  obtain ⟨n, hn, -, hfar⟩ := farL_sound x y h
  rw [hxl] at hn
  have ha := getD_lt hx7 n
  have hb := getD_lt hy7 n
  have hc := coord_sound_fin ⟨x.getD n 0, ha⟩ ⟨y.getD n 0, hb⟩ hfar
  have hxw : toWord x ⟨n, hn⟩ = ⟨x.getD n 0, ha⟩ :=
    Fin.ext (show x.getD n 0 % 7 = x.getD n 0 from Nat.mod_eq_of_lt ha)
  have hyw : toWord y ⟨n, hn⟩ = ⟨y.getD n 0, hb⟩ :=
    Fin.ext (show y.getD n 0 % 7 = y.getD n 0 from Nat.mod_eq_of_lt hb)
  have hi : ¬ (toWord x ⟨n, hn⟩ = toWord y ⟨n, hn⟩ ∨
      fhcYG.Adj (toWord x ⟨n, hn⟩) (toWord y ⟨n, hn⟩)) := by
    rw [hxw, hyw]; exact hc
  refine ⟨fun he => hi (Or.inl (congrFun he _)), fun hadj => hi (hadj.2 ⟨n, hn⟩)⟩

theorem allFar_pairwise : ∀ L : List (List ℕ), allFar L = true →
    L.Pairwise (fun x y => farL x y = true)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [allFar, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (allFar_pairwise xs h.2)

/-- Any list of well-formed, pairwise far words gives an independent set of its length. -/
theorem le_indepNumber_of_allFar (L : List (List ℕ)) (hok : L.all okW = true)
    (hfar : allFar L = true) :
    L.length ≤ indepNumber (strongPower fhcYG 3) := by
  classical
  have hok' : ∀ x ∈ L, okW x = true := by simpa only [List.all_eq_true] using hok
  have hP := allFar_pairwise L hfar
  have hP' : (L.map toWord).Pairwise (fun u v =>
      u ≠ v ∧ ¬ (strongPower fhcYG 3).Adj u v) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hP
    intro x y hx hy hxy
    exact farL_not_adj (hok' x hx) (hok' y hy) hxy
  have hnd : (L.map toWord).Nodup := hP'.imp fun h => h.1
  refine le_indepNumber_iff.2 ⟨(L.map toWord).toFinset, ?_, ?_⟩
  · intro u hu v hv
    rw [List.mem_toFinset] at hu hv
    have : Std.Symm (fun u v : Fin 3 → Fin 7 => ¬ (strongPower fhcYG 3).Adj u v) :=
      ⟨fun a b h h' => h h'.symm⟩
    exact List.Pairwise.forall_of_forall
      (R := fun u v : Fin 3 → Fin 7 => ¬ (strongPower fhcYG 3).Adj u v)
      (fun x _ => (strongPower fhcYG 3).loopless.irrefl x)
      (hP'.imp fun h => h.2) hu hv
  · rw [List.toFinset_card_of_nodup hnd, List.length_map]

/-- A 28-word independent set in the strong cube of `FhcYG`. -/
def code28 : List (List ℕ) := [
  [0, 0, 5], [0, 2, 3], [0, 3, 0], [0, 3, 6], [0, 4, 2], [0, 6, 3], [1, 1, 1],
  [2, 0, 4], [2, 2, 3], [2, 3, 6], [2, 4, 2], [2, 5, 0], [2, 6, 5], [3, 0, 6],
  [3, 2, 0], [3, 6, 2], [4, 0, 0], [4, 6, 0], [4, 6, 6], [5, 0, 2], [5, 2, 2],
  [5, 2, 6], [6, 0, 5], [6, 2, 4], [6, 4, 0], [6, 5, 2], [6, 5, 6], [6, 6, 4]]

theorem code28_length : code28.length = 28 := by decide +kernel

theorem code28_ok : code28.all okW = true := by decide +kernel

theorem code28_allFar : allFar code28 = true := by decide +kernel

/-- `α(FhcYG^{⊠3}) ≥ 28`. -/
theorem indepNumber_strongPower_fhcYG_three_ge :
    28 ≤ indepNumber (strongPower fhcYG 3) := by
  have := le_indepNumber_of_allFar code28 code28_ok code28_allFar
  rwa [code28_length] at this

/-- `28^{1/3} ≤ Θ(FhcYG)`. -/
theorem rpow_28_le_shannonCapacity_fhcYG :
    (28 : ℝ) ^ ((1 : ℝ) / 3) ≤ shannonCapacity fhcYG := by
  have h := indepNumber_strongPower_rpow_le_shannonCapacity fhcYG (k := 3) (by norm_num)
  have h28 : (28 : ℝ) ≤ indepNumber (strongPower fhcYG 3) := by
    exact_mod_cast indepNumber_strongPower_fhcYG_three_ge
  refine le_trans ?_ h
  push_cast
  exact Real.rpow_le_rpow (by norm_num) h28 (by norm_num)

/-- `3 < Θ(FhcYG)`, while `α(FhcYG) = 3`: the capacity strictly exceeds the independence number. -/
theorem three_lt_shannonCapacity_fhcYG : (3 : ℝ) < shannonCapacity fhcYG := by
  refine lt_of_lt_of_le ?_ rpow_28_le_shannonCapacity_fhcYG
  have h3 : ((3 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (3 : ℝ) = ((3 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := h3.symm
    _ < (28 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)

/-- Decimal form: `3.0365 < Θ(FhcYG)` (since `3.0365³ < 28`). -/
theorem three_point_zero_three_six_five_lt_shannonCapacity_fhcYG :
    (30365 / 10000 : ℝ) < shannonCapacity fhcYG := by
  refine lt_of_lt_of_le ?_ rpow_28_le_shannonCapacity_fhcYG
  have h3 : ((30365 / 10000 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 30365 / 10000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (30365 / 10000 : ℝ) = ((30365 / 10000 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := h3.symm
    _ < (28 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)

/-- `α(FhcYG) = 3`: an independent triple exists, and no four vertices are independent. -/
theorem indepNumber_fhcYG : indepNumber fhcYG = 3 := by
  refine le_antisymm (indepNumber_le_iff.2 (by decide +kernel)) (le_indepNumber_iff.2 ⟨{0, 2, 5}, ?_, ?_⟩)
  · decide
  · decide

run_cmd do
  for result in #[``le_indepNumber_of_allFar, ``indepNumber_strongPower_fhcYG_three_ge,
      ``rpow_28_le_shannonCapacity_fhcYG, ``three_lt_shannonCapacity_fhcYG,
      ``three_point_zero_three_six_five_lt_shannonCapacity_fhcYG, ``indepNumber_fhcYG] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ShannonCapacityFhcYGCube

import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.PairingSlope

/-!
The local geometry in Proposition 1 of the pentagon converse. The count hypothesis concerns
the actual single-coordinate shifted outputs of the maximum independent code.
-/

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

open PentagonFourierRigidity
open scoped BigOperators

variable {n : ℕ}

private abbrev Word (n : ℕ) := Fin n → ZMod 5

/-- The two compatible codewords condition at every signed single-coordinate shift. -/
def HasTwoShiftCounts (A : Finset (Word n)) : Prop :=
  ∀ a ∈ A, ∀ i, NA A (singleShift a i 1) = 2 ∧ NA A (singleShift a i (-1)) = 2

/-- The two nonzero channel displacements. -/
def IsPentagonSign (s : ZMod 5) : Prop := s = 1 ∨ s = -1

private def Step (s : ZMod 5) : Prop := s = 0 ∨ IsPentagonSign s

private instance (s : ZMod 5) : Decidable (IsPentagonSign s) := by unfold IsPentagonSign; infer_instance
private instance (s : ZMod 5) : Decidable (Step s) := by unfold Step; infer_instance

private theorem sign_ne_zero {s : ZMod 5} (hs : IsPentagonSign s) : s ≠ 0 :=
  (show ∀ s : ZMod 5, IsPentagonSign s → s ≠ 0 by decide) s hs

private theorem step_neg {s : ZMod 5} (hs : Step s) : Step (-s) :=
  (show ∀ s : ZMod 5, Step s → Step (-s) by decide) s hs

private theorem compat_step (a b : Word n) : Compat a b ↔ ∀ i, Step (b i - a i) :=
  compat_iff _ _

private theorem compat_singleShift (a : Word n) (i : Fin n) {s : ZMod 5}
    (hs : IsPentagonSign s) : Compat (singleShift a i s) a := by
  apply (compat_symm _ _).mpr
  apply (compat_step _ _).mpr
  intro j
  by_cases hj : j = i
  · simpa [Step, singleShift, hj] using (Or.inr hs : Step s)
  · simpa [Step, singleShift, hj] using (Or.inl rfl : Step 0)

private theorem hammingDist_singleShift (a : Word n) (i : Fin n) {s : ZMod 5}
    (hs : IsPentagonSign s) : hammingDist a (singleShift a i s) = 1 := by
  classical
  have hfilter : (Finset.univ.filter (fun j => a j ≠ singleShift a i s j)) = {i} := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [singleShift, sign_ne_zero hs]
    · simp [singleShift, hj]
  unfold hammingDist
  rw [hfilter]
  simp

private theorem only_two_compat {A : Finset (Word n)} {a b y : Word n}
    (hcount : NA A y = 2) (ha : a ∈ A) (hca : Compat y a)
    (hb : b ∈ A) (hcb : Compat y b) (hne : b ≠ a) :
    A.filter (Compat y) = {a, b} := by
  classical
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, hca⟩
    · exact Finset.mem_filter.mpr ⟨hb, hcb⟩
  · rw [← NA, hcount]
    exact (Finset.card_pair hne.symm).ge

/-- A shifted output with ambiguity two has exactly one competitor for the sent word. -/
theorem singleShift_existsUnique_competitor {A : Finset (Word n)} {a : Word n}
    (ha : a ∈ A) (i : Fin n) {s : ZMod 5} (hs : IsPentagonSign s)
    (hcount : NA A (singleShift a i s) = 2) :
    ∃! b, b ∈ A ∧ Compat (singleShift a i s) b ∧ b ≠ a := by
  classical
  let F := A.filter (Compat (singleShift a i s))
  have haF : a ∈ F := Finset.mem_filter.mpr ⟨ha, compat_singleShift a i hs⟩
  have hcard : (F.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem haF]
    change NA A (singleShift a i s) - 1 = 1
    rw [hcount]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
  refine ⟨b, ?_, ?_⟩
  · have h : b ∈ F.erase a := by simp [hb]
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
    exact ⟨(Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2, hne⟩
  · intro c hc
    have h : c ∈ F.erase a := Finset.mem_erase.mpr
      ⟨hc.2.2, Finset.mem_filter.mpr ⟨hc.1, hc.2.1⟩⟩
    simpa [hb] using h

private theorem μ_add_sq : μ + μ ^ 2 = 1 := by
  have hsq := sqrt5_sq
  unfold μ
  nlinarith

/-- The unique additional codeword has Hamming distance two from the shifted output. -/
theorem singleShift_competitor_distance {A : Finset (Word n)} {a b : Word n}
    (hA : IsMaxIndep A) (ha : a ∈ A) (i : Fin n) {s : ZMod 5}
    (hs : IsPentagonSign s) (hcount : NA A (singleShift a i s) = 2)
    (hb : b ∈ A) (hcb : Compat (singleShift a i s) b) (hne : b ≠ a) :
    hammingDist b (singleShift a i s) = 2 := by
  classical
  have h := rigidity_identity hA (singleShift a i s)
  rw [only_two_compat hcount ha (compat_singleShift a i hs) hb hcb hne] at h
  have hsum : μ + μ ^ hammingDist b (singleShift a i s) = 1 := by
    simpa [hne.symm, hammingDist_singleShift a i hs] using h
  apply (pow_right_strictAnti₀ μ_pos μ_lt_one).injective
  linarith [μ_add_sq]

/-- A displacement supported on the distinct coordinates `i` and `j`. -/
def pairMove (i j : Fin n) (s t : ZMod 5) : Word n :=
  fun k => if k = i then s else if k = j then t else 0

private theorem codewords_incompatible {A : Finset (Word n)} (hA : IsIndepSet (G n) A)
    {a b : Word n} (ha : a ∈ A) (hb : b ∈ A) (hne : b ≠ a) : ¬ Compat a b := by
  rintro (h | h)
  · exact hne h
  · exact hA b hb a ha h

private theorem shift_at_double {s d : ZMod 5} (hs : IsPentagonSign s)
    (h : Step (d - s)) (hn : ¬ Step d) : d = 2 * s :=
  (show ∀ s d : ZMod 5, IsPentagonSign s → Step (d - s) → ¬ Step d → d = 2 * s by decide)
    s d hs h hn

/-- A competitor changes the sent coordinate by twice its shift and changes exactly
one other coordinate by a nonzero channel displacement. -/
theorem singleShift_competitor_move {A : Finset (Word n)} {a b : Word n}
    (hA : IsMaxIndep A) (ha : a ∈ A) (i : Fin n) {s : ZMod 5}
    (hs : IsPentagonSign s) (hcount : NA A (singleShift a i s) = 2)
    (hb : b ∈ A) (hcb : Compat (singleShift a i s) b) (hne : b ≠ a) :
    ∃ j, j ≠ i ∧ ∃ t, IsPentagonSign t ∧ b = a + pairMove i j (2 * s) t := by
  classical
  have hgood := (compat_step _ _).mp hcb
  have hother (j : Fin n) (hj : j ≠ i) : Step (b j - a j) := by
    simpa [singleShift, hj] using hgood j
  have hbad : ¬ Step (b i - a i) := by
    intro h
    apply codewords_incompatible hA.1 ha hb hne
    apply (compat_step _ _).mpr
    intro j
    by_cases hj : j = i
    · simpa [hj] using h
    · exact hother j hj
  have h_at : b i - a i = 2 * s := by
    apply shift_at_double hs _ hbad
    rw [sub_sub]
    simpa [singleShift] using hgood i
  let D := Finset.univ.filter (fun j => b j ≠ singleShift a i s j)
  have hiD : i ∈ D := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro h
    have hsame : b i - a i = s := by simp [show b i = a i + s by simpa [singleShift] using h]
    apply hbad
    rw [hsame]
    exact Or.inr hs
  have hcard : D.card = 2 := singleShift_competitor_distance hA ha i hs hcount hb hcb hne
  have hc : (D.erase i).card = 1 := by rw [Finset.card_erase_of_mem hiD, hcard]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
  have hjD : j ∈ D.erase i := by simp [hj]
  obtain ⟨hji, hjmem⟩ := Finset.mem_erase.mp hjD
  have hjne : b j ≠ a j := by simpa [singleShift, hji] using (Finset.mem_filter.mp hjmem).2
  have ht : IsPentagonSign (b j - a j) := (hother j hji).resolve_left (sub_ne_zero.mpr hjne)
  refine ⟨j, hji, b j - a j, ht, ?_⟩
  funext k
  by_cases hki : k = i
  · subst k
    simpa [pairMove, add_comm] using sub_eq_iff_eq_add.mp h_at
  · by_cases hkj : k = j
    · subst k
      simp [pairMove, hki]
    · have hkD : k ∉ D := by
        intro hk
        have h : k ∈ D.erase i := Finset.mem_erase.mpr ⟨hki, hk⟩
        exact hkj (by simpa [hj] using h)
      have heq : b k = a k := by
        by_contra hne
        apply hkD
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [singleShift, hki] using hne⟩
      simpa [pairMove, hki, hkj] using heq

private theorem pairMove_neg (i j : Fin n) (s t : ZMod 5) :
    -pairMove i j s t = pairMove i j (-s) (-t) := by
  funext k
  simp only [Pi.neg_apply, pairMove]
  split_ifs <;> simp

private theorem compat_pairMove (a : Word n) {i j : Fin n}
    {s t : ZMod 5} (hs : IsPentagonSign s) (ht : IsPentagonSign t) :
    Compat (singleShift a i s) (a + pairMove i j (2 * s) t) ∧
      a + pairMove i j (2 * s) t ≠ a := by
  constructor
  · apply (compat_step _ _).mpr
    intro k
    have hd :
        (a + pairMove i j (2 * s) t) k - singleShift a i s k =
        pairMove i j (2 * s) t k - (if k = i then s else 0) := by
      simp only [Pi.add_apply, singleShift]
      split_ifs <;> abel
    rw [hd]
    by_cases hki : k = i
    · simpa [Step, pairMove, hki, show 2 * s - s = s by ring] using (Or.inr hs : Step s)
    · by_cases hkj : k = j
      · subst k
        simpa [Step, pairMove, hki] using (Or.inr ht : Step t)
      · simp [Step, pairMove, hki, hkj]
  · intro h
    have hi : (2 : ZMod 5) * s = 0 := by
      have hh := congrFun h i
      simpa [pairMove] using hh
    exact (show ∀ s : ZMod 5, IsPentagonSign s → 2 * s ≠ 0 by decide) s hs hi

private theorem opposite_pairMove {A : Finset (Word n)} (hA : IsIndepSet (G n) A)
    {a : Word n} {i j k : Fin n}
    {t u : ZMod 5} (ht : IsPentagonSign t) (hu : IsPentagonSign u)
    (hp : a + pairMove i j 2 t ∈ A) (hm : a + pairMove i k (-2) u ∈ A) :
    j = k ∧ u = -t := by
  have hdiff (l : Fin n) :
      (a + pairMove i j 2 t) l - (a + pairMove i k (-2) u) l =
        pairMove i j 2 t l - pairMove i k (-2) u l := by
    simp only [Pi.add_apply]
    abel
  have h_at : (a + pairMove i j 2 t) i - (a + pairMove i k (-2) u) i = -1 := by
    rw [hdiff]
    simpa [pairMove] using (show (2 : ZMod 5) - (-2) = -1 by decide)
  have hne : a + pairMove i j 2 t ≠ a + pairMove i k (-2) u := by
    intro h
    rw [h, sub_self] at h_at
    exact (by decide : (0 : ZMod 5) ≠ -1) h_at
  have hsep := codewords_incompatible hA hm hp hne
  have hjk : j = k := by
    by_contra h
    apply hsep
    apply (compat_step _ _).mpr
    intro l
    by_cases hli : l = i
    · rw [hli, h_at]
      exact Or.inr (Or.inr rfl)
    · rw [hdiff]
      by_cases hlj : l = j
      · subst l
        simpa [Step, pairMove, hli, h] using (Or.inr ht : Step t)
      · by_cases hlk : l = k
        · subst l
          simpa [pairMove, hli, hlj] using step_neg (Or.inr hu : Step u)
        · simp [Step, pairMove, hli, hlj, hlk]
  subst k
  refine ⟨rfl, ?_⟩
  have hor : u = t ∨ u = -t :=
    (show ∀ t u : ZMod 5, IsPentagonSign t → IsPentagonSign u → u = t ∨ u = -t by decide)
      t u ht hu
  apply hor.resolve_left
  intro h
  apply hsep
  apply (compat_step _ _).mpr
  intro l
  by_cases hli : l = i
  · rw [hli, h_at]
    exact Or.inr (Or.inr rfl)
  · rw [hdiff, h]
    simp [Step, pairMove, hli]

/-- The competitors for the positive and negative shifts use the same partner coordinate
and opposite signs, so they lie on opposite sides of the sent codeword. -/
theorem singleShift_opposite_competitors {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) {a : Word n} (ha : a ∈ A) (i : Fin n) :
    ∃ j, j ≠ i ∧ ∃ t, IsPentagonSign t ∧
      a + pairMove i j 2 t ∈ A ∧ a - pairMove i j 2 t ∈ A := by
  have hpc := (hcount a ha i).1
  have hmc := (hcount a ha i).2
  obtain ⟨p, hp, _⟩ := singleShift_existsUnique_competitor ha i (Or.inl rfl) hpc
  obtain ⟨m, hm, _⟩ := singleShift_existsUnique_competitor ha i (Or.inr rfl) hmc
  obtain ⟨j, hji, t, ht, hp'⟩ :=
    singleShift_competitor_move hA ha i (Or.inl rfl) hpc hp.1 hp.2.1 hp.2.2
  obtain ⟨k, _, u, hu, hm'⟩ :=
    singleShift_competitor_move hA ha i (Or.inr rfl) hmc hm.1 hm.2.1 hm.2.2
  have hpos : a + pairMove i j 2 t ∈ A := by simpa [hp'] using hp.1
  have hneg : a + pairMove i k (-2) u ∈ A := by
    simpa [hm', mul_neg] using hm.1
  obtain ⟨hjk, hut⟩ := opposite_pairMove hA.1 ht hu hpos hneg
  rw [← hjk, hut] at hneg
  exact ⟨j, hji, t, ht, hpos, by simpa [sub_eq_add_neg, pairMove_neg] using hneg⟩

private theorem negative_pairMove_competitor (a : Word n) {i j : Fin n}
    {t : ZMod 5} (ht : IsPentagonSign t) :
    Compat (singleShift a i (-1)) (a - pairMove i j 2 t) ∧ a - pairMove i j 2 t ≠ a := by
  have hneg : IsPentagonSign (-t) := by
    rcases ht with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  simpa [sub_eq_add_neg, pairMove_neg, mul_neg] using
    compat_pairMove a (Or.inr rfl : IsPentagonSign (-1)) hneg

/-- For each word and first coordinate, the whole corresponding five-point affine line
lies in the code. -/
theorem singleShift_paired_affineLine {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) {a : Word n} (ha : a ∈ A) (i : Fin n) :
    ∃ j, j ≠ i ∧ ∃ t, IsPentagonSign t ∧
      ∀ c : ZMod 5, a + c • pairMove i j 2 t ∈ A := by
  obtain ⟨j, hji, t, ht, hp, _⟩ := singleShift_opposite_competitors hA hcount ha i
  refine ⟨j, hji, t, ht, ?_⟩
  let v := pairMove i j 2 t
  have next {x : Word n} (hx : x ∈ A) (hprev : x - v ∈ A) : x + v ∈ A := by
    obtain ⟨k, _, u, hu, hplus, hminus⟩ :=
      singleShift_opposite_competitors hA hcount hx i
    obtain ⟨b, _, hb⟩ := singleShift_existsUnique_competitor hx i (Or.inr rfl)
      (hcount x hx i).2
    have heq : x - v = x - pairMove i k 2 u :=
      (hb _ ⟨hprev, negative_pairMove_competitor x ht⟩).trans
      (hb _ ⟨hminus, negative_pairMove_competitor x hu⟩).symm
    have hvec : v = pairMove i k 2 u := sub_right_injective heq
    rwa [hvec]
  let f (k : ℕ) : Word n := a + (k : ZMod 5) • v
  have hf (k : ℕ) : f (k + 1) = f k + v := by
    simp [f, add_smul, add_assoc]
  have hfmem (k : ℕ) : f k ∈ A ∧ f (k + 1) ∈ A := by
    induction k with
    | zero => exact ⟨by simpa [f] using ha, by simpa [f] using hp⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hf (k + 1)]
      apply next ih.2
      rw [hf, add_sub_cancel_right]
      exact ih.1
  intro c
  simpa [f, ZMod.natCast_zmod_val] using (hfmem c.val).1

/-- At each codeword and coordinate, the partner and its sign are unique. -/
theorem singleShift_pairMove_unique {A : Finset (Word n)} (hcount : HasTwoShiftCounts A)
    {a : Word n} (ha : a ∈ A) {i j k : Fin n} (hji : j ≠ i) (hki : k ≠ i)
    {t u : ZMod 5} (ht : IsPentagonSign t) (hu : IsPentagonSign u)
    (hp : a + pairMove i j 2 t ∈ A) (hq : a + pairMove i k 2 u ∈ A) :
    j = k ∧ t = u := by
  have hs : IsPentagonSign 1 := Or.inl rfl
  obtain ⟨b, _, hb⟩ := singleShift_existsUnique_competitor ha i hs (hcount a ha i).1
  have heq : a + pairMove i j 2 t = a + pairMove i k 2 u :=
    (hb _ ⟨hp, by simpa using (compat_pairMove a hs ht :
      Compat (singleShift a i 1) (a + pairMove i j (2 * 1) t) ∧
      a + pairMove i j (2 * 1) t ≠ a)⟩).trans
    (hb _ ⟨hq, by simpa using (compat_pairMove a hs hu :
      Compat (singleShift a i 1) (a + pairMove i k (2 * 1) u) ∧
      a + pairMove i k (2 * 1) u ≠ a)⟩).symm
  have hd : pairMove i j 2 t = pairMove i k 2 u := add_left_cancel heq
  have hjk : j = k := by
    by_contra hne
    exact sign_ne_zero ht (by simpa [pairMove, hji, hne] using congrFun hd j)
  subst k
  exact ⟨rfl, by simpa [pairMove, hji] using congrFun hd j⟩

private theorem pairMove_swap {i j : Fin n} (hji : j ≠ i)
    {t : ZMod 5} (ht : IsPentagonSign t) :
    (2 * t) • pairMove i j 2 t = pairMove j i 2 (-t) := by
  funext k
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hki : k = i
  · subst k
    simpa [pairMove, Ne.symm hji] using
      (show ∀ t : ZMod 5, (2 * t) * 2 = -t by decide) t
  · by_cases hkj : k = j
    · subst k
      simpa [pairMove, hji] using
        (show ∀ t : ZMod 5, IsPentagonSign t → (2 * t) * t = 2 by decide) t ht
    · simp [pairMove, hki, hkj]

/-- Swapping the two coordinates leaves the affine line unchanged, with sign `-t` in
the normalized direction for coordinate `j`. -/
theorem singleShift_reciprocal_line (a : Word n) {i j : Fin n} (hji : j ≠ i)
    {t : ZMod 5} (ht : IsPentagonSign t) :
    Set.range (fun c : ZMod 5 => a + c • pairMove j i 2 (-t)) =
      Set.range (fun c : ZMod 5 => a + c • pairMove i j 2 t) := by
  ext x
  change (∃ c : ZMod 5, a + c • pairMove j i 2 (-t) = x) ↔
    ∃ c : ZMod 5, a + c • pairMove i j 2 t = x
  rw [← pairMove_swap hji ht]
  simp only [smul_smul]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c * (2 * t), hc⟩
  · rintro ⟨c, hc⟩
    have hinv : (-2 * t) * (2 * t) = 1 :=
      (show ∀ t : ZMod 5, IsPentagonSign t → (-2 * t) * (2 * t) = 1 by decide) t ht
    refine ⟨c * (-2 * t), ?_⟩
    rwa [mul_assoc, hinv, mul_one]

/-- The partner of a coordinate's partner is the original coordinate, with the opposite
normalized sign. -/
theorem singleShift_reciprocal_partner {A : Finset (Word n)} (hcount : HasTwoShiftCounts A)
    {a : Word n} (ha : a ∈ A) {i j : Fin n} (hji : j ≠ i)
    {t : ZMod 5} (ht : IsPentagonSign t)
    (hline : ∀ c : ZMod 5, a + c • pairMove i j 2 t ∈ A) :
    IsPentagonSign (-t) ∧ a + pairMove j i 2 (-t) ∈ A ∧
      ∀ k, k ≠ j → ∀ u, IsPentagonSign u → a + pairMove j k 2 u ∈ A →
        k = i ∧ u = -t := by
  have hsign : IsPentagonSign (-t) := by
    rcases ht with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  have hmem : a + pairMove j i 2 (-t) ∈ A := by
    rw [← pairMove_swap hji ht]
    exact hline (2 * t)
  exact ⟨hsign, hmem, fun k hk u hu hp =>
    singleShift_pairMove_unique hcount ha hk hji.symm hu hsign hp hmem⟩

/-- Along a paired affine line, the partner and sign for its first coordinate are constant. -/
theorem singleShift_pairMove_along_line {A : Finset (Word n)} (hcount : HasTwoShiftCounts A)
    {a : Word n} {i j : Fin n} (hji : j ≠ i) {t : ZMod 5} (ht : IsPentagonSign t)
    (hline : ∀ c : ZMod 5, a + c • pairMove i j 2 t ∈ A)
    (c : ZMod 5) {k : Fin n} (hki : k ≠ i) {u : ZMod 5} (hu : IsPentagonSign u)
    (hmem : (a + c • pairMove i j 2 t) + pairMove i k 2 u ∈ A) :
    k = j ∧ u = t := by
  have hp : (a + c • pairMove i j 2 t) + pairMove i j 2 t ∈ A := by
    simpa [add_smul, add_assoc] using hline (c + 1)
  exact singleShift_pairMove_unique hcount (hline c) hki hji hu ht hmem hp

/-- The affine line is unchanged when based at any one of its points. -/
theorem singleShift_line_rebase (a : Word n) (i j : Fin n) (t c : ZMod 5) :
    Set.range (fun d : ZMod 5 => (a + c • pairMove i j 2 t) + d • pairMove i j 2 t) =
      Set.range (fun d : ZMod 5 => a + d • pairMove i j 2 t) := by
  ext x
  change (∃ d : ZMod 5, (a + c • pairMove i j 2 t) + d • pairMove i j 2 t = x) ↔
    ∃ d : ZMod 5, a + d • pairMove i j 2 t = x
  simp only [add_assoc, ← add_smul]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨c + d, hd⟩
  · rintro ⟨d, hd⟩
    have heq : c + (d - c) = d := by abel
    exact ⟨d - c, by rwa [heq]⟩

/-- Each of these affine lines contains exactly five distinct words. -/
theorem singleShift_line_card (a : Word n) (i j : Fin n) (t : ZMod 5) :
    Nat.card (Set.range (fun c : ZMod 5 => a + c • pairMove i j 2 t)) = 5 := by
  have hinj : Function.Injective (fun c : ZMod 5 => a + c • pairMove i j 2 t) := by
    intro c d h
    have hi : a i + c * 2 = a i + d * 2 := by
      simpa [pairMove, smul_eq_mul] using congrFun h i
    exact (show ∀ c d : ZMod 5, c * 2 = d * 2 → c = d by decide) c d (add_left_cancel hi)
  exact (Nat.card_congr (Equiv.ofInjective _ hinj).symm).trans (Nat.card_zmod 5)

/-- For a fixed first coordinate, the paired lines in the code are equal or disjoint.
Together with existence at each codeword, this gives the five-point partition. -/
theorem singleShift_lines_disjoint_or_equal {A : Finset (Word n)} (hcount : HasTwoShiftCounts A)
    {a b : Word n} {i j k : Fin n} (hji : j ≠ i) (hki : k ≠ i)
    {t u : ZMod 5} (ht : IsPentagonSign t) (hu : IsPentagonSign u)
    (ha : ∀ c : ZMod 5, a + c • pairMove i j 2 t ∈ A)
    (hb : ∀ c : ZMod 5, b + c • pairMove i k 2 u ∈ A) :
    let La := Set.range (fun c : ZMod 5 => a + c • pairMove i j 2 t)
    let Lb := Set.range (fun c : ZMod 5 => b + c • pairMove i k 2 u)
    Disjoint La Lb ∨ La = Lb := by
  classical
  dsimp only
  by_cases hdisj : Disjoint (Set.range (fun c : ZMod 5 => a + c • pairMove i j 2 t))
    (Set.range (fun c : ZMod 5 => b + c • pairMove i k 2 u))
  · exact Or.inl hdisj
  · obtain ⟨x, ⟨c, hcx⟩, ⟨d, hdx⟩⟩ := Set.not_disjoint_iff.mp hdisj
    change a + c • pairMove i j 2 t = x at hcx
    change b + d • pairMove i k 2 u = x at hdx
    have hmem : (a + c • pairMove i j 2 t) + pairMove i k 2 u ∈ A := by
      rw [hcx, ← hdx]
      simpa [add_smul, add_assoc] using hb (d + 1)
    obtain ⟨heq, hsign⟩ := singleShift_pairMove_along_line hcount hji ht ha c hki hu hmem
    subst k
    subst u
    refine Or.inr ?_
    rw [← singleShift_line_rebase a i j t c, ← singleShift_line_rebase b i j t d, hcx, hdx]

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

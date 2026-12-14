import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.PairingGeometry
import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.Bridge.ChannelCoding

/-!
The entropy globalization in Proposition 1. Random words are uniform on the actual code,
and the line random variable takes the five-point affine lines in that code as values.
-/

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

open PentagonFourierRigidity
open scoped BigOperators

noncomputable section

variable {n : ℕ}

private abbrev Word (n : ℕ) := Fin n → ZMod 5

private theorem exists_localPair {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (a : A) (i : Fin n) :
    ∃ p : Fin n × ZMod 5, p.1 ≠ i ∧ IsPentagonSign p.2 ∧
      ∀ c : ZMod 5, a.val + c • pairMove i p.1 2 p.2 ∈ A := by
  obtain ⟨j, hji, t, ht, hline⟩ := singleShift_paired_affineLine hA hcount a.property i
  exact ⟨(j, t), hji, ht, hline⟩

/-- The normalized partner coordinate and sign at a codeword. -/
def pairingLocalPair {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (a : A) (i : Fin n) : Fin n × ZMod 5 :=
  Classical.choose (exists_localPair hA hcount a i)

theorem pairingLocalPair_spec {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (a : A) (i : Fin n) :
    let p := pairingLocalPair hA hcount a i
    p.1 ≠ i ∧ IsPentagonSign p.2 ∧ ∀ c : ZMod 5, a.val + c • pairMove i p.1 2 p.2 ∈ A :=
  Classical.choose_spec (exists_localPair hA hcount a i)

private def pairingLineSet (a : Word n) (i j : Fin n) (t : ZMod 5) : Finset (Word n) :=
  Finset.univ.image (fun c : ZMod 5 => a + c • pairMove i j 2 t)

/-- The actual affine line of the given codeword for a fixed coordinate. -/
def pairingLineLabel {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (i : Fin n) (a : A) : Finset (Word n) :=
  let p := pairingLocalPair hA hcount a i
  pairingLineSet a.val i p.1 p.2

private theorem mem_pairingLineSet {x a : Word n} {i j : Fin n} {t : ZMod 5} :
    x ∈ pairingLineSet a i j t ↔ ∃ c : ZMod 5, a + c • pairMove i j 2 t = x := by
  simp [pairingLineSet]

private theorem pairingLineLabel_self_mem {A : Finset (Word n)} {hA : IsMaxIndep A}
    {hcount : HasTwoShiftCounts A} {i : Fin n} (a : A) :
    a.val ∈ pairingLineLabel hA hcount i a :=
  mem_pairingLineSet.mpr ⟨0, by simp⟩

private theorem pairingLineLabel_eq_iff_mem {A : Finset (Word n)} {hA : IsMaxIndep A}
    {hcount : HasTwoShiftCounts A} {i : Fin n} (x a : A) :
    pairingLineLabel hA hcount i x = pairingLineLabel hA hcount i a ↔
      x.val ∈ pairingLineLabel hA hcount i a := by
  constructor
  · intro h
    rw [← h]
    exact pairingLineLabel_self_mem x
  · intro hx
    let p := pairingLocalPair hA hcount x i
    let q := pairingLocalPair hA hcount a i
    obtain ⟨hp, hps, hpx⟩ := pairingLocalPair_spec hA hcount x i
    obtain ⟨hq, hqs, hqa⟩ := pairingLocalPair_spec hA hcount a i
    have h := singleShift_lines_disjoint_or_equal hcount hp hq hps hqs hpx hqa
    have hn : ¬ Disjoint (Set.range (fun c : ZMod 5 => x.val + c • pairMove i p.1 2 p.2))
        (Set.range (fun c : ZMod 5 => a.val + c • pairMove i q.1 2 q.2)) :=
      Set.not_disjoint_iff.mpr ⟨x.val, ⟨0, by simp⟩, mem_pairingLineSet.mp hx⟩
    have heq := h.resolve_left hn
    ext y
    change y ∈ pairingLineSet x.val i p.1 p.2 ↔ y ∈ pairingLineSet a.val i q.1 q.2
    rw [mem_pairingLineSet, mem_pairingLineSet]
    exact Set.ext_iff.mp heq y

/-- The uniform distribution on the finite subtype of words in `A`. -/
def pairingUniformCode (A : Finset (Word n)) (h : A.Nonempty) : ProbDist A := by
  letI : Nonempty A := ⟨⟨h.choose, h.choose_spec⟩⟩
  exact ProbDist.uniform

private theorem pairingUniformCode_pos {A : Finset (Word n)} (h : A.Nonempty) (a : A) :
    0 < (pairingUniformCode A h).pmf a := by
  haveI : Nonempty A := ⟨a⟩
  change 0 < 1 / (Fintype.card A : ℝ)
  positivity

private theorem map_pos_at {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) (x : α) (hx : 0 < P.pmf x) :
    0 < (P.map f).pmf (f x) := by
  classical
  change 0 < ∑ a, if f a = f x then P.pmf a else 0
  refine hx.trans_le ?_
  simpa using Finset.single_le_sum
    (f := fun a => if f a = f x then P.pmf a else 0)
    (fun a _ => by split_ifs <;> first | exact P.nonneg a | exact le_rfl) (Finset.mem_univ x)

private theorem exists_of_map_pos {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) {y : β} (hy : 0 < (P.map f).pmf y) :
    ∃ x, f x = y := by
  classical
  by_contra h
  push Not at h
  change 0 < ∑ a, if f a = y then P.pmf a else 0 at hy
  simp [h] at hy

private theorem map_support_of_cmi_zero {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist α) (X : α → β) (L : α → γ) (Z : α → δ)
    (hCI : condMutualInfo (P.map (fun x => (X x, L x, Z x))) = 0)
    (x y : α) (hx : 0 < P.pmf x) (hy : 0 < P.pmf y) (hz : Z x = Z y) :
    ∃ w, X w = X x ∧ L w = L y ∧ Z w = Z x := by
  let J := P.map (fun x => (X x, L x, Z x))
  let XZ := J.map (fun z => (z.1, z.2.2))
  let LZ := J.map (fun z => (z.2.1, z.2.2))
  let PZ := J.map (fun z => z.2.2)
  have hX : 0 < XZ.pmf (X x, Z x) := by
    unfold XZ J
    rw [Bridge.map_comp_eq]
    exact map_pos_at P (fun x => (X x, Z x)) x hx
  have hL : 0 < LZ.pmf (L y, Z x) := by
    rw [hz]
    unfold LZ J
    rw [Bridge.map_comp_eq]
    exact map_pos_at P (fun x => (L x, Z x)) y hy
  have hZ : 0 < PZ.pmf (Z x) := by
    unfold PZ J
    rw [Bridge.map_comp_eq]
    exact map_pos_at P Z x hx
  have hpos : 0 < J.pmf (X x, L y, Z x) := by
    rw [(Bridge.condMutualInfo_eq_zero_iff J).mp hCI]
    change 0 < if PZ.pmf (Z x) = 0 then 0 else
      XZ.pmf (X x, Z x) * LZ.pmf (L y, Z x) / PZ.pmf (Z x)
    rw [if_neg hZ.ne']
    exact div_pos (mul_pos hX hL) hZ
  obtain ⟨w, hw⟩ := exists_of_map_pos P (fun x => (X x, L x, Z x)) hpos
  exact ⟨w, (Prod.mk.inj hw).1, (Prod.mk.inj (Prod.mk.inj hw).2).1,
    (Prod.mk.inj (Prod.mk.inj hw).2).2⟩

/-- Conditional mutual information between coordinate `i` and its actual line label. -/
def pairingLineCMI {A : Finset (Word n)} (hA : IsMaxIndep A) (hcount : HasTwoShiftCounts A)
    (ha : A.Nonempty) (i : Fin n) {γ : Type*} [Fintype γ] (Z : A → γ) : ℝ :=
  condMutualInfo ((pairingUniformCode A ha).map (fun x => (x.val i, pairingLineLabel hA hcount i x, Z x)))

private theorem pairingLine_relation {a x : Word n} {i j : Fin n} {t : ZMod 5}
    (hji : j ≠ i) (ht : IsPentagonSign t) (hx : x ∈ pairingLineSet a i j t) :
    x i - 2 * t * x j = a i - 2 * t * a j := by
  obtain ⟨c, rfl⟩ := mem_pairingLineSet.mp hx
  rcases ht with rfl | rfl <;> simp [pairMove, hji, smul_eq_mul] <;> ring

private theorem pairingLine_hits_coordinate {a : Word n} {i j : Fin n} {t : ZMod 5}
    (hji : j ≠ i) (ht : IsPentagonSign t) (u : ZMod 5) :
    ∃ c : ZMod 5, (a + c • pairMove i j 2 t) j = u := by
  refine ⟨(u - a j) * t, ?_⟩
  rcases ht with rfl | rfl <;> simp [pairMove, hji, smul_eq_mul] <;> ring

/-- Conditional independence given the partner coordinate forces the affine relation
of the anchor line on every word in the code. The conditioning variable may encode the
partner coordinate by any map with the same fibers. -/
theorem pairing_affineRelation_of_CMI_zero {A : Finset (Word n)}
    (hA : IsMaxIndep A) (hcount : HasTwoShiftCounts A) (a : A) (i : Fin n)
    {γ : Type*} [Fintype γ] (Z : A → γ)
    (hZ : ∀ x y : A, Z x = Z y ↔
      x.val (pairingLocalPair hA hcount a i).1 = y.val (pairingLocalPair hA hcount a i).1)
    (hCI : pairingLineCMI hA hcount ⟨a.val, a.property⟩ i Z = 0) :
    let p := pairingLocalPair hA hcount a i
    ∀ x ∈ A, x i - 2 * p.2 * x p.1 = a.val i - 2 * p.2 * a.val p.1 := by
  dsimp only
  let p := pairingLocalPair hA hcount a i
  obtain ⟨hji, ht, hline⟩ := pairingLocalPair_spec hA hcount a i
  intro x hx
  let X : A := ⟨x, hx⟩
  obtain ⟨c, hc⟩ := pairingLine_hits_coordinate (a := a.val) hji ht (x p.1)
  let Y : A := ⟨a.val + c • pairMove i p.1 2 p.2, hline c⟩
  have hZY : Z X = Z Y := (hZ X Y).mpr hc.symm
  have hYL : pairingLineLabel hA hcount i Y = pairingLineLabel hA hcount i a :=
    (pairingLineLabel_eq_iff_mem Y a).mpr (mem_pairingLineSet.mpr ⟨c, rfl⟩)
  let P := pairingUniformCode A ⟨a.val, a.property⟩
  obtain ⟨W, hWi, hWL, hWZ⟩ := map_support_of_cmi_zero P (fun w : A => w.val i)
    (pairingLineLabel hA hcount i) Z hCI X Y
    (pairingUniformCode_pos _ _) (pairingUniformCode_pos _ _) hZY
  have hWM : W.val ∈ pairingLineSet a.val i p.1 p.2 :=
    (pairingLineLabel_eq_iff_mem W a).mp (hWL.trans hYL)
  have hr := pairingLine_relation hji ht hWM
  have hWj := (hZ W X).mp hWZ
  rw [hWi, hWj] at hr
  exact hr

/-- The local partner relation is an involution without fixed coordinates. -/
theorem pairingLocalPair_involution {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (a : A) :
    Function.Involutive (fun i => (pairingLocalPair hA hcount a i).1) := by
  intro i
  let p := pairingLocalPair hA hcount a i
  let q := pairingLocalPair hA hcount a p.1
  obtain ⟨hp, hps, hpline⟩ := pairingLocalPair_spec hA hcount a i
  obtain ⟨hq, hqs, hqline⟩ := pairingLocalPair_spec hA hcount a p.1
  have hqmem : a.val + pairMove p.1 q.1 2 q.2 ∈ A := by simpa using hqline 1
  exact ((singleShift_reciprocal_partner hcount a.property hp hps hpline).2.2
    q.1 hq q.2 hqs hqmem).1

private def pairingLinePoint {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (a : A) (i : Fin n) (c : ZMod 5) : A :=
  let p := pairingLocalPair hA hcount a i
  ⟨a.val + c • pairMove i p.1 2 p.2, (pairingLocalPair_spec hA hcount a i).2.2 c⟩

private theorem pairingLinePoint_zero {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (a : A) (i : Fin n) :
    pairingLinePoint hA hcount a i 0 = a := by
  apply Subtype.ext
  simp [pairingLinePoint]

private theorem pairingLinePoint_injective_coord {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (a : A) (i : Fin n) :
    Function.Injective (fun c : ZMod 5 => (pairingLinePoint hA hcount a i c).val i) := by
  intro c d h
  have heq : a.val i + c * 2 = a.val i + d * 2 := by
    simpa [pairingLinePoint, pairMove, smul_eq_mul] using h
  exact (show ∀ c d : ZMod 5, c * 2 = d * 2 → c = d by decide) c d (add_left_cancel heq)

private theorem pairingLinePoint_label {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (a : A) (i : Fin n) (c : ZMod 5) :
    pairingLineLabel hA hcount i (pairingLinePoint hA hcount a i c) =
      pairingLineLabel hA hcount i a :=
  (pairingLineLabel_eq_iff_mem _ _).mpr (mem_pairingLineSet.mpr ⟨c, rfl⟩)

private theorem exists_pairingLinePoint_of_label_eq {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) {a b : A} {i : Fin n}
    (h : pairingLineLabel hA hcount i b = pairingLineLabel hA hcount i a) :
    ∃ c : ZMod 5, pairingLinePoint hA hcount a i c = b := by
  obtain ⟨c, hc⟩ := mem_pairingLineSet.mp ((pairingLineLabel_eq_iff_mem b a).mp h)
  exact ⟨c, Subtype.ext hc⟩

/-- The first `r` coordinates in the order `e`, padded with zeros. -/
def pairingPrefix {A : Finset (Word n)} (e : Equiv.Perm (Fin n)) (r : ℕ) (a : A) : Word n :=
  fun j => if (e j).val < r then a.val j else 0

private theorem pairingPrefix_linePoint_later {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (e : Equiv.Perm (Fin n)) (a : A) (i : Fin n)
    (h : e i < e (pairingLocalPair hA hcount a i).1) (c : ZMod 5) :
    pairingPrefix e (e i).val (pairingLinePoint hA hcount a i c) =
      pairingPrefix e (e i).val a := by
  funext j
  by_cases hj : (e j).val < (e i).val
  · have hji : j ≠ i := fun he => (lt_irrefl _ (he ▸ hj))
    have hjp : j ≠ (pairingLocalPair hA hcount a i).1 := by
      intro he
      rw [he] at hj
      exact not_lt_of_ge h.le hj
    simp [pairingPrefix, hj, pairingLinePoint, pairMove, hji, hjp]
  · simp [pairingPrefix, hj]

private theorem pairingPrefix_linePoint_earlier {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (e : Equiv.Perm (Fin n)) (a : A) (i : Fin n)
    (h : e (pairingLocalPair hA hcount a i).1 < e i) {c : ZMod 5}
    (hp : pairingPrefix e (e i).val (pairingLinePoint hA hcount a i c) =
      pairingPrefix e (e i).val a) : c = 0 := by
  let p := pairingLocalPair hA hcount a i
  obtain ⟨hji, ht, _⟩ := pairingLocalPair_spec hA hcount a i
  have heq : a.val p.1 + c * p.2 = a.val p.1 := by
    have hp' := congrFun hp p.1
    simpa [pairingPrefix, show (e p.1).val < (e i).val from h, pairingLinePoint, pairMove,
      show p.1 ≠ i from hji, smul_eq_mul, p] using hp'
  have hzero := add_left_cancel (heq.trans (add_zero _).symm)
  exact (show ∀ c t : ZMod 5, IsPentagonSign t → c * t = 0 → c = 0 by decide) c p.2 ht hzero

open Classical in
private def fiberSize {α β : Type*} [Fintype α] (f : α → β) (y : β) : ℕ :=
  (Finset.univ.filter (fun a => f a = y)).card

private theorem pairingLinePrefix_fiberSize {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (e : Equiv.Perm (Fin n)) (a : A) (i : Fin n) :
    let f : A → Finset (Word n) × Word n := fun x =>
      (pairingLineLabel hA hcount i x, pairingPrefix e (e i).val x)
    fiberSize f (f a) = if e i < e (pairingLocalPair hA hcount a i).1 then 5 else 1 := by
  classical
  dsimp only
  let p := pairingLocalPair hA hcount a i
  unfold fiberSize
  let F := @Finset.filter A (fun x : A =>
    (pairingLineLabel hA hcount i x, pairingPrefix e (e i).val x) =
    (pairingLineLabel hA hcount i a, pairingPrefix e (e i).val a))
    (fun _ => Classical.propDecidable _) Finset.univ
  change F.card = if e i < e p.1 then 5 else 1
  by_cases h : e i < e p.1
  · rw [if_pos h]
    have hF : F = Finset.univ.image (pairingLinePoint hA hcount a i) := by
      ext x
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
        Finset.mem_image]
      constructor
      · rintro ⟨hl, _⟩
        exact exists_pairingLinePoint_of_label_eq hA hcount hl
      · rintro ⟨c, rfl⟩
        exact ⟨pairingLinePoint_label hA hcount a i c, pairingPrefix_linePoint_later hA hcount e a i h c⟩
    rw [hF, Finset.card_image_of_injective _]
    · simp
    · intro c d heq
      exact pairingLinePoint_injective_coord hA hcount a i (congrArg (fun x : A => x.val i) heq)
  · rw [if_neg h]
    have hp : e p.1 < e i := lt_of_le_of_ne (le_of_not_gt h) (e.injective.ne (pairingLocalPair_spec hA hcount a i).1)
    have hF : F = {a} := by
      ext x
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_singleton]
      constructor
      · rintro ⟨hl, hpre⟩
        obtain ⟨c, rfl⟩ := exists_pairingLinePoint_of_label_eq hA hcount hl
        have hc := pairingPrefix_linePoint_earlier hA hcount e a i hp hpre
        rw [hc, pairingLinePoint_zero]
      · rintro rfl
        exact ⟨rfl, rfl⟩
    simp [hF]

private theorem uniform_map_pmf {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (f : α → β) (y : β) :
    (ProbDist.uniform.map f).pmf y = (fiberSize f y : ℝ) / Fintype.card α := by
  classical
  unfold ProbDist.map ProbDist.uniform fiberSize
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem uniform_map_entropy {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (f : α → β) :
    shannonEntropy (ProbDist.uniform.map f) =
      log2 (Fintype.card α) - (∑ x, log2 (fiberSize f (f x))) / Fintype.card α := by
  classical
  let P : ProbDist α := ProbDist.uniform
  have hcard : (0 : ℝ) < Fintype.card α := by positivity
  have hterm y : negPLogP ((P.map f).pmf y) = (P.map f).pmf y * (-log2 ((P.map f).pmf y)) := by
    by_cases h : (P.map f).pmf y ≤ 0
    · have hzero := le_antisymm h ((P.map f).nonneg y)
      rw [hzero, zero_mul, Bridge.negPLogP_zero]
    · simp [negPLogP, h]
  unfold shannonEntropy
  simp_rw [show ProbDist.uniform = P by rfl, hterm]
  rw [← Bridge.sum_pmf_mul_comp P f (fun y => -log2 ((P.map f).pmf y))]
  have hcast x : (0 : ℝ) < fiberSize f (f x) := by
    exact_mod_cast (show 0 < fiberSize f (f x) from
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
  have hs x : P.pmf x * -log2 ((P.map f).pmf (f x)) =
      (log2 (Fintype.card α) - log2 (fiberSize f (f x))) / Fintype.card α := by
    change (1 / Fintype.card α) * -log2 ((ProbDist.uniform.map f).pmf (f x)) = _
    rw [uniform_map_pmf, Bridge.log2_div_pos (hcast x) hcard]
    ring
  simp_rw [hs, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hcard.ne']

private theorem map_entropy_eq_of_mutual_recoding {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (P : ProbDist α)
    (f : α → β) (g : α → γ) (toG : β → γ) (toF : γ → β)
    (hf : ∀ x, toF (g x) = f x) (hg : ∀ x, toG (f x) = g x) :
    shannonEntropy (P.map f) = shannonEntropy (P.map g) := by
  apply le_antisymm
  · have h := Bridge.shannonEntropy_map_le toF (P.map g)
    rwa [Bridge.map_comp_eq, show toF ∘ g = f from funext hf] at h
  · have h := Bridge.shannonEntropy_map_le toG (P.map f)
    rwa [Bridge.map_comp_eq, show toG ∘ f = g from funext hg] at h

private theorem pairingPrefix_increment {A : Finset (Word n)} (P : ProbDist A)
    (e : Equiv.Perm (Fin n)) (i : Fin n) :
    shannonEntropy (P.map (fun x : A => (x.val i, pairingPrefix e (e i).val x))) =
      shannonEntropy (P.map (pairingPrefix e ((e i).val + 1))) := by
  let r := (e i).val
  let toG : (ZMod 5 × Word n) → Word n := fun w k => if k = i then w.1 else w.2 k
  let toF : Word n → ZMod 5 × Word n := fun w =>
    (w i, fun k => if (e k).val < r then w k else 0)
  apply map_entropy_eq_of_mutual_recoding _ _ _ toG toF
  · intro x
    apply Prod.ext
    · simp [toF, pairingPrefix, r]
    · funext k
      by_cases hk : (e k).val < r
      · have hk' : (e k).val < r + 1 := by omega
        simp [toF, pairingPrefix, hk, hk', r]
      · simp [toF, pairingPrefix, hk, r]
  · intro x
    funext k
    by_cases hk : k = i
    · subst k
      simp [toG, pairingPrefix, r]
    · have hne : (e k).val ≠ r := fun he => hk (e.injective (Fin.ext he))
      have heq : ((e k).val < r + 1) ↔ (e k).val < r := by omega
      simp [toG, pairingPrefix, hk, heq, r]

private theorem pairingLineCoord_injective {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (i : Fin n) :
    Function.Injective (fun x : A => (x.val i, pairingLineLabel hA hcount i x)) := by
  intro x y heq
  obtain ⟨c, rfl⟩ := exists_pairingLinePoint_of_label_eq hA hcount (Prod.mk.inj heq).2.symm
  have hc : c = 0 := pairingLinePoint_injective_coord hA hcount x i
    (by simpa [pairingLinePoint_zero] using (Prod.mk.inj heq).1.symm)
  rw [hc, pairingLinePoint_zero]

/-- The exact increment of conditional information in the entropy-chain argument. -/
private theorem pairingLine_prefix_CMI_formula {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (ha : A.Nonempty) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    let P := pairingUniformCode A ha
    let H := fun r => shannonEntropy (P.map (pairingPrefix e r))
    pairingLineCMI hA hcount ha i (pairingPrefix e (e i).val) =
      H ((e i).val + 1) - H (e i).val -
        (∑ x : A, if e i < e (pairingLocalPair hA hcount x i).1 then log2 5 else 0) /
          Fintype.card A := by
  letI : Nonempty A := ⟨⟨ha.choose, ha.choose_spec⟩⟩
  dsimp only
  let P := pairingUniformCode A ha
  let r := (e i).val
  let Z := pairingPrefix (A := A) e r
  let L := pairingLineLabel hA hcount i
  let f : A → Finset (Word n) × Word n := fun x => (L x, Z x)
  have hLZ : shannonEntropy (P.map f) = log2 (Fintype.card A) -
      (∑ x : A, if e i < e (pairingLocalPair hA hcount x i).1 then log2 5 else 0) /
        Fintype.card A := by
    change shannonEntropy (ProbDist.uniform.map f) = _
    rw [uniform_map_entropy]
    congr 2
    apply Finset.sum_congr rfl
    intro x _
    rw [show fiberSize f (f x) = if e i < e (pairingLocalPair hA hcount x i).1 then 5 else 1
      from pairingLinePrefix_fiberSize hA hcount e x i]
    split_ifs <;> simp [log2]
  have hJoint : shannonEntropy (P.map (fun x : A => (x.val i, L x, Z x))) =
      log2 (Fintype.card A) := by
    rw [Bridge.shannonEntropy_map_injective P]
    · exact Known.shannonEntropy_uniform
    · intro x y heq
      exact pairingLineCoord_injective hA hcount i
        (congrArg (fun t : ZMod 5 × Finset (Word n) × Word n => (t.1, t.2.1)) heq)
  unfold pairingLineCMI condMutualInfo
  dsimp only
  simp_rw [Bridge.map_comp_eq]
  change shannonEntropy (P.map (fun x : A => (x.val i, Z x))) + shannonEntropy (P.map f) -
    shannonEntropy (P.map (fun x : A => (x.val i, L x, Z x))) - shannonEntropy (P.map Z) = _
  rw [pairingPrefix_increment P e i, hLZ, hJoint]
  ring

private theorem pairing_sum_later {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (a : A) (e : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, if e i < e (pairingLocalPair hA hcount a i).1 then log2 5 else 0) =
      (n : ℝ) / 2 * log2 5 := by
  let mate := fun i => (pairingLocalPair hA hcount a i).1
  let f : Fin n → ℝ := fun i => if e i < e (mate i) then 1 else 0
  have hinv : Function.Involutive mate := pairingLocalPair_involution hA hcount a
  have hpair (i : Fin n) : f i + f (mate i) = 1 := by
    have hne : e i ≠ e (mate i) := e.injective.ne (pairingLocalPair_spec hA hcount a i).1.symm
    rcases lt_or_gt_of_ne hne with h | h
    · simp [f, hinv i, h, not_lt_of_ge h.le]
    · simp [f, hinv i, h, not_lt_of_ge h.le]
  have hcomp : (∑ i, f (mate i)) = ∑ i, f i :=
    Equiv.sum_comp (Function.Involutive.toPerm mate hinv) f
  have hpairSum : (∑ i, f i) + (∑ i, f (mate i)) = n := by
    rw [← Finset.sum_add_distrib]
    simp [hpair]
  have hhalf : (∑ i, f i) = (n : ℝ) / 2 := by
    rw [hcomp] at hpairSum
    linarith
  have hterm (i : Fin n) :
      (if e i < e (mate i) then log2 5 else 0) = f i * log2 5 := by
    by_cases h : e i < e (mate i) <;> simp [f, h]
  change (∑ i, if e i < e (mate i) then log2 5 else 0) = _
  simp_rw [hterm, ← Finset.sum_mul, hhalf]

private theorem pairingPrefix_zero_entropy {A : Finset (Word n)} (e : Equiv.Perm (Fin n))
    (P : ProbDist A) : shannonEntropy (P.map (pairingPrefix e 0)) = 0 := by
  classical
  have hp (a : A) : pairingPrefix e 0 a = 0 := by
    funext k
    exact if_neg (Nat.not_lt_zero _)
  unfold shannonEntropy
  apply Finset.sum_eq_zero
  intro y _
  unfold ProbDist.map
  dsimp only
  simp_rw [hp]
  by_cases hy : (0 : Word n) = y
  · simp only [if_pos hy, P.sum_one]
    norm_num [negPLogP, log2]
  · simp [hy, Bridge.negPLogP_zero]

private theorem pairingPrefix_full_entropy {A : Finset (Word n)} (e : Equiv.Perm (Fin n))
    (P : ProbDist A) : shannonEntropy (P.map (pairingPrefix e n)) = shannonEntropy P := by
  apply Bridge.shannonEntropy_map_injective
  intro a b h
  apply Subtype.ext
  funext k
  have hk := congrFun h k
  change (if (e k).val < n then a.val k else 0) =
    (if (e k).val < n then b.val k else 0) at hk
  simpa only [if_pos (e k).isLt] using hk

/-- The actual prefix-conditioned CMI vanishes in every coordinate of any order. -/
theorem pairing_prefix_CMI_zero {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (ha : A.Nonempty) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    pairingLineCMI hA hcount ha i (pairingPrefix e (e i).val) = 0 := by
  letI : Nonempty A := ⟨⟨ha.choose, ha.choose_spec⟩⟩
  let P := pairingUniformCode A ha
  let H := fun r => shannonEntropy (P.map (pairingPrefix e r))
  have hTel : (∑ k : Fin n, (H ((e k).val + 1) - H (e k).val)) = shannonEntropy P := by
    rw [Equiv.sum_comp e (fun k : Fin n => H (k.val + 1) - H k.val)]
    rw [Fin.sum_univ_eq_sum_range (fun k => H (k + 1) - H k), Finset.sum_range_sub]
    simp [H, pairingPrefix_full_entropy, pairingPrefix_zero_entropy]
  have hP : shannonEntropy P = (n : ℝ) / 2 * log2 5 := by
    change shannonEntropy (ProbDist.uniform : ProbDist A) = _
    rw [Known.shannonEntropy_uniform, Fintype.card_coe, hA.2]
    exact logb_sqrt5_pow
  have hWeights :
      (∑ k : Fin n, (∑ x : A,
        if e k < e (pairingLocalPair hA hcount x k).1 then log2 5 else 0) /
          Fintype.card A) = (n : ℝ) / 2 * log2 5 := by
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [pairing_sum_later hA hcount]
    have hcard : (Fintype.card A : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
  have hsum :
      (∑ k : Fin n, pairingLineCMI hA hcount ha k (pairingPrefix e (e k).val)) = 0 := by
    simp_rw [pairingLine_prefix_CMI_formula, Finset.sum_sub_distrib]
    change (∑ k : Fin n, H ((e k).val + 1)) - (∑ k : Fin n, H (e k).val) - _ = 0
    rw [← Finset.sum_sub_distrib, hTel, hP, hWeights, sub_self]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Bridge.condMutualInfo_nonneg _)).mp hsum
    i (Finset.mem_univ _)

private theorem exists_pairing_order {i j : Fin n} (hji : j ≠ i) :
    ∃ e : Equiv.Perm (Fin n), (e j).val = 0 ∧ (e i).val = 1 := by
  classical
  have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  let z : Fin n := ⟨0, h0⟩
  let o : Fin n := ⟨1, h1⟩
  let e := Equiv.swap j z
  have hej : e j = z := Equiv.swap_apply_left _ _
  have hei : e i ≠ z := fun h => hji (e.injective (hej.trans h.symm))
  have hzo : z ≠ o := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let f := Equiv.swap (e i) o
  have hfz : f z = z := Equiv.swap_apply_of_ne_of_ne hei.symm hzo
  have hfi : f (e i) = o := Equiv.swap_apply_left _ _
  refine ⟨e.trans f, ?_, ?_⟩
  · change (f (e j)).val = 0
    rw [hej, hfz]
  · change (f (e i)).val = 1
    rw [hfi]

/-- The local affine relation of any anchor word holds everywhere on the code. -/
theorem pairing_global_affineRelation {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) (a : A) (i : Fin n) :
    let p := pairingLocalPair hA hcount a i
    ∀ x ∈ A, x i - 2 * p.2 * x p.1 = a.val i - 2 * p.2 * a.val p.1 := by
  let p := pairingLocalPair hA hcount a i
  obtain ⟨e, hj, hi⟩ := exists_pairing_order (pairingLocalPair_spec hA hcount a i).1
  apply pairing_affineRelation_of_CMI_zero hA hcount a i (pairingPrefix e (e i).val) ?_
    (pairing_prefix_CMI_zero hA hcount ⟨a.val, a.property⟩ e i)
  intro x y
  constructor
  · intro h
    simpa [pairingPrefix, show (e p.1).val < (e i).val by rw [hj, hi]; decide] using congrFun h p.1
  · intro h
    funext k
    by_cases hk : k = p.1
    · subst k
      unfold pairingPrefix
      rw [h]
    · have hk0 : (e k).val ≠ 0 := fun h0 => hk (e.injective (Fin.ext (h0.trans hj.symm)))
      have hnot : ¬ (e k).val < (e i).val := by rw [hi]; omega
      simp [pairingPrefix, hnot]

private abbrev lowerPartnerIndex (mate : Fin n → Fin n) :=
  {i : Fin n // i < mate i}

private def fromPartnerPair (mate : Fin n → Fin n) (p : lowerPartnerIndex mate × Fin 2) : Fin n :=
  if p.2 = 0 then p.1.val else mate p.1.val

private theorem fromPartnerPair_bijective (mate : Fin n → Fin n)
    (hi : Function.Involutive mate) (hn : ∀ i, mate i ≠ i) :
    Function.Bijective (fromPartnerPair mate) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, x⟩ ⟨s, y⟩ heq
    fin_cases x <;> fin_cases y
    · simp only [fromPartnerPair, if_pos rfl] at heq
      exact congrArg (fun z => (z, (0 : Fin 2))) (Subtype.ext heq)
    · have h : r.val = mate s.val := by simpa [fromPartnerPair] using heq
      have hh := r.property
      rw [h, hi] at hh
      exact (not_lt_of_ge s.property.le hh).elim
    · have h : mate r.val = s.val := by simpa [fromPartnerPair] using heq
      have hh := s.property
      rw [← h, hi] at hh
      exact (not_lt_of_ge r.property.le hh).elim
    · have h : mate r.val = mate s.val := by simpa [fromPartnerPair] using heq
      exact congrArg (fun z => (z, (1 : Fin 2))) (Subtype.ext (hi.injective h))
  · intro i
    rcases lt_or_gt_of_ne (hn i).symm with h | h
    · exact ⟨(⟨i, h⟩, 0), by simp [fromPartnerPair]⟩
    · have hp : mate i < mate (mate i) := by rw [hi i]; exact h
      exact ⟨(⟨mate i, hp⟩, 1), by simp [fromPartnerPair, hi i]⟩

/-- A slope-one maximum independent set is exactly a product of affine Shannon lines
on a partition of the coordinates into pairs. -/
theorem pairing_global_classification {A : Finset (Word n)} (hA : IsMaxIndep A)
    (hcount : HasTwoShiftCounts A) :
    ∃ (m : ℕ) (e : Fin n ≃ Fin m × Fin 2) (t c : Fin m → ZMod 5),
      (∀ r, IsPentagonSign (t r)) ∧
      ∀ x, x ∈ A ↔ ∀ r, x (e.symm (r, 0)) - 2 * t r * x (e.symm (r, 1)) = c r := by
  classical
  have hcard : (0 : ℝ) < A.card := by rw [hA.2]; positivity
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by exact_mod_cast hcard : 0 < A.card)
  let a₀ : A := ⟨a, ha⟩
  let mate := fun i => (pairingLocalPair hA hcount a₀ i).1
  let R := lowerPartnerIndex mate
  letI : Fintype R := Fintype.ofFinite R
  let m := Fintype.card R
  let rEquiv : R ≃ Fin m := Fintype.equivFin R
  let P : R × Fin 2 ≃ Fin n := Equiv.ofBijective (fromPartnerPair mate)
    (fromPartnerPair_bijective mate (pairingLocalPair_involution hA hcount a₀)
      (fun i => (pairingLocalPair_spec hA hcount a₀ i).1))
  let e : Fin n ≃ Fin m × Fin 2 := P.symm.trans (Equiv.prodCongr rEquiv (Equiv.refl _))
  let r₀ (k : Fin m) := (rEquiv.symm k).val
  let t (k : Fin m) := (pairingLocalPair hA hcount a₀ (r₀ k)).2
  let c (k : Fin m) := a (r₀ k) - 2 * t k * a (mate (r₀ k))
  have he₀ (k) : e.symm (k, 0) = r₀ k := rfl
  have he₁ (k) : e.symm (k, 1) = mate (r₀ k) := rfl
  have ht (k) : IsPentagonSign (t k) := (pairingLocalPair_spec hA hcount a₀ (r₀ k)).2.1
  have hrel {x : Word n} (hx : x ∈ A) (k) :
      x (e.symm (k, 0)) - 2 * t k * x (e.symm (k, 1)) = c k := by
    rw [he₀, he₁]
    exact pairing_global_affineRelation hA hcount a₀ (r₀ k) x hx
  refine ⟨m, e, t, c, ht, fun x => ⟨hrel, ?_⟩⟩
  intro hx
  by_contra hnot
  have hNA := two_le_NA hA hnot
  have hpos : 0 < (A.filter (Compat x)).card := by
    change 0 < NA A x
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  obtain ⟨hyA, hyC⟩ := Finset.mem_filter.mp hy
  have hcompat := (compat_iff x y).mp hyC
  have hpair (k : Fin m) :
      y (e.symm (k, 0)) = x (e.symm (k, 0)) ∧
      y (e.symm (k, 1)) = x (e.symm (k, 1)) := by
    let d₀ := y (e.symm (k, 0)) - x (e.symm (k, 0))
    let d₁ := y (e.symm (k, 1)) - x (e.symm (k, 1))
    have hd : d₀ = 2 * t k * d₁ := by
      dsimp [d₀, d₁]
      linear_combination hrel hyA k - hx k
    have hd₀ : d₀ = 0 ∨ IsPentagonSign d₀ := hcompat (e.symm (k, 0))
    have hd₁ : d₁ = 0 ∨ IsPentagonSign d₁ := hcompat (e.symm (k, 1))
    have hz : d₁ = 0 :=
      (show ∀ t d : ZMod 5, IsPentagonSign t → (d = 0 ∨ IsPentagonSign d) →
        (2 * t * d = 0 ∨ IsPentagonSign (2 * t * d)) → d = 0 by decide)
        (t k) d₁ (ht k) hd₁ (hd ▸ hd₀)
    exact ⟨sub_eq_zero.mp (by simp [hd, hz] : d₀ = 0), sub_eq_zero.mp hz⟩
  have hxy : y = x := by
    funext j
    obtain ⟨⟨k, l⟩, rfl⟩ := e.symm.surjective j
    fin_cases l
    · exact (hpair k).1
    · exact (hpair k).2
  exact hnot (hxy ▸ hyA)

end

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

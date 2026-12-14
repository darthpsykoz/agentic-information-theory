import Mathlib.Data.Nat.Sqrt
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith

/-! Exact-size restricted-triple covering via Bernoulli sampling and monotone extension. -/

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

variable {G : Type*} [Fintype G] [DecidableEq G]

private def containsSet (T : Finset G) : Set (Set G) := {R | (T : Set G) ⊆ R}

private theorem measurableSet_containsSet (T : Finset G) : MeasurableSet (containsSet T) := by
  have he : containsSet T = ⋂ x : T, {R : Set G | x.val ∈ R} := by
    ext R
    simp [containsSet, Set.subset_def]
  rw [he]
  refine MeasurableSet.iInter fun x => ?_
  let e : Set G ≃ᵐ (G → Prop) := MeasurableEquiv.setOfPred.symm
  have hm := (measurable_pi_apply x.val |>.comp e.measurable) (measurableSet_singleton True)
  convert hm using 1
  ext R
  change x.val ∈ R ↔ (x.val ∈ R) = True
  simp

private theorem setBernoulli_containsSet (A T : Finset G) (hT : T ⊆ A) (p : I) :
    setBer((A : Set G), p) (containsSet T) = (unitInterval.toNNReal p : ℝ≥0∞) ^ T.card := by
  have he : (fun a : G → Prop => {i | a i}) ⁻¹' containsSet T =
      Set.pi (T : Set G) (fun _ => {True}) := by
    ext f
    simp [containsSet, Set.subset_def, Set.mem_pi]
  rw [setBernoulli_apply', he]
  calc
    _ = ∏ x ∈ T, bernoulliMeasure (x ∈ (A : Set G)) False p {True} :=
      infinitePi_pi (μ := fun x : G => bernoulliMeasure (x ∈ (A : Set G)) False p)
        (s := T) (t := fun _ => {True}) (fun _ _ => measurableSet_singleton _)
    _ = ∏ _ ∈ T, (unitInterval.toNNReal p : ℝ≥0∞) := by
      apply Finset.prod_congr rfl
      intro x hx
      have hxA : x ∈ A := hT hx
      simp [hxA]
    _ = _ := by simp

private theorem setBernoulli_count (A : Finset G) (p : I) :
    (setBer((A : Set G), p).map Set.ncard) = binomial A.card p := by
  apply Measure.ext_of_singleton
  intro k
  simpa only [binomial_singleton, Set.ncard_coe_finset] using map_ncard_setBernoulli_singleton A.finite_toSet p k

/-- For disjoint triples, the Bernoulli probability that none is contained in the
chosen set is exactly the product of the individual failure probabilities. -/
theorem setBernoulli_no_disjoint_triple (A : Finset G) {L : ℕ}
    (T : Fin L → Finset G) (hT : ∀ l, T l ⊆ A)
    (hcard : ∀ l, (T l).card = 3) (hdisj : Pairwise fun j l => Disjoint (T j) (T l)) (p : I) :
    setBer((A : Set G), p).real (⋂ l, (containsSet (T l))ᶜ) =
      (1 - (p : ℝ)^3)^L := by
  classical
  let P := setBer((A : Set G), p)
  let E := fun l => containsSet (T l)
  have hE (l) : MeasurableSet (E l) := measurableSet_containsSet _
  have hs (s : Finset (Fin L)) : (⋂ l ∈ s, E l) = containsSet (s.biUnion T) := by
    ext R
    simp [E, containsSet, Set.subset_def]
    aesop
  have hInd : iIndepSet E P := (iIndepSet_iff_meas_biInter hE).2 fun s => by
    rw [hs, setBernoulli_containsSet A _ (by
      intro x hx
      obtain ⟨l, _, hxl⟩ := Finset.mem_biUnion.mp hx
      exact hT l hxl)]
    rw [Finset.card_biUnion (fun _ _ _ _ h => hdisj h), ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun l _ => (setBernoulli_containsSet A (T l) (hT l) p).symm
  have hprod := (iIndepSet_iff E P).mp hInd Finset.univ
    (f := fun l => (E l)ᶜ)
    (fun l _ => (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E l))).compl)
  simp only [Finset.mem_univ, Set.iInter_true] at hprod
  change P.real (⋂ l, (E l)ᶜ) = _
  rw [measureReal_def, hprod, ENNReal.toReal_prod]
  trans ∏ _ : Fin L, (1 - (p : ℝ)^3)
  · apply Finset.prod_congr rfl
    intro l _
    change P.real (E l)ᶜ = _
    rw [measureReal_compl (hE l), probReal_univ, measureReal_def,
      setBernoulli_containsSet A _ (hT l), hcard l, ENNReal.toReal_pow]
    rfl
  · simp

private theorem binomial_ae_le (n : ℕ) (p : I) : ∀ᵐ k ∂binomial n p, k ≤ n :=
  ae_le_of_hasLaw_binomial (X := id) ⟨aemeasurable_id, Measure.map_id⟩

/-- Symmetry puts at least half of the fair binomial law at or below the floor of its mean. -/
theorem binomial_half_le_floor (n : ℕ) (p : I) (hp : (p : ℝ) = 1/2) :
    (1 : ℝ)/2 ≤ (binomial n p).real (Set.Iic (n/2)) := by
  let P := binomial n p
  have hs : ∀ᵐ k ∂P, k ≤ n := binomial_ae_le n p
  have hreflect : P.map (fun k : ℕ => n - k) = P := by
    apply Measure.ext_of_singleton
    intro k
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    by_cases hk : k ≤ n
    · have he : (fun a : ℕ => n - a) ⁻¹' ({k} : Set ℕ) =ᵐ[P] {n-k} := by
        filter_upwards [hs] with a ha
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        omega
      rw [measure_congr he]
      change binomial n p {n-k} = binomial n p {k}
      rw [binomial_singleton, binomial_singleton, Nat.choose_symm hk,
        Nat.sub_sub_self hk, hp, show (1 : ℝ) - 1/2 = 1/2 by norm_num]
      congr 1
      ring
    · have hzero : (fun a : ℕ => n - a) ⁻¹' ({k} : Set ℕ) = ∅ := by
        ext a
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
        have hnk : n < k := Nat.lt_of_not_ge hk
        exact iff_false_intro (ne_of_lt ((Nat.sub_le n a).trans_lt hnk))
      rw [hzero, measure_empty]
      symm
      change binomial n p {k} = 0
      rw [binomial_singleton, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
      simp
  have hpre : (fun k : ℕ => n - k) ⁻¹' Set.Ioi (n/2) ⊆ Set.Iic (n/2) := by
    intro a ha
    simp only [Set.mem_preimage, Set.mem_Ioi] at ha
    change a ≤ n/2
    omega
  have hle : P.real (Set.Ioi (n/2)) ≤ P.real (Set.Iic (n/2)) := by
    calc
      P.real (Set.Ioi (n/2)) = P.real ((fun k : ℕ => n - k) ⁻¹' Set.Ioi (n/2)) := by
        conv_lhs => rw [← hreflect]
        simp only [measureReal_def, Measure.map_apply Measurable.of_discrete
          (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi (n/2)))]
      _ ≤ _ := measureReal_mono hpre
  have hsum := measureReal_add_measureReal_compl (μ := P)
    (MeasurableSet.of_discrete : MeasurableSet (Set.Iic (n/2)))
  rw [Set.compl_Iic, probReal_univ] at hsum
  change (1 : ℝ)/2 ≤ P.real _
  linarith

/-- Kaas and Buhrman's bound on the distance from a binomial median to its mean.
Integer weak medians suffice for the exact-size coupling. -/
def CitedKaasBuhrmanBinomialMedian : Prop :=
  ∀ (n : ℕ) (p : I) (k : ℕ),
    (1 : ℝ)/2 ≤ (binomial n p).real (Set.Iic k) →
    (1 : ℝ)/2 ≤ (binomial n p).real (Set.Ici k) →
    |(k : ℝ) - n * (p : ℝ)| ≤ max (p : ℝ) (1 - (p : ℝ))

private theorem exists_binomial_weak_median (n : ℕ) (p : I) :
    ∃ k : ℕ, (1 : ℝ)/2 ≤ (binomial n p).real (Set.Iic k) ∧
      (1 : ℝ)/2 ≤ (binomial n p).real (Set.Ici k) := by
  classical
  let P := binomial n p
  have hs : Set.Iic n =ᵐ[P] Set.univ := by
    filter_upwards [binomial_ae_le n p] with x hx
    simp [hx]
  have hfull : P.real (Set.Iic n) = 1 := (measureReal_congr hs).trans probReal_univ
  have hex : ∃ k : ℕ, (1 : ℝ)/2 ≤ P.real (Set.Iic k) := ⟨n, by rw [hfull]; norm_num⟩
  let k := Nat.find hex
  have hleft : (1 : ℝ)/2 ≤ P.real (Set.Iic k) := Nat.find_spec hex
  refine ⟨k, hleft, ?_⟩
  by_cases hz : k = 0
  · simp [hz, probReal_univ]
    norm_num
  · have hlt : k-1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hz) (by decide)
    have hn := lt_of_not_ge (Nat.find_min hex hlt)
    have he : (Set.Iic (k-1))ᶜ = Set.Ici k := by
      ext x
      simp
      omega
    have hsum := measureReal_add_measureReal_compl (μ := P)
      (MeasurableSet.of_discrete : MeasurableSet (Set.Iic (k-1)))
    rw [he, probReal_univ] at hsum
    change (1 : ℝ)/2 ≤ P.real _
    linarith

/-- The median deviation theorem yields the required half-mass inequality
at the manuscript's sampling parameter. -/
theorem binomial_ratio_le_quota (cited : CitedKaasBuhrmanBinomialMedian) (n m : ℕ)
    (hm : 0 < m) (hmn : m ≤ n) (p : I) (hp : (p : ℝ) = m / (n + 1 : ℝ)) :
    (1 : ℝ)/2 ≤ (binomial n p).real (Set.Iic m) := by
  obtain ⟨k, hk, hright⟩ := exists_binomial_weak_median n p
  have hdev := cited n p k hk hright
  have hpos : 0 < (p : ℝ) := by
    rw [hp]
    positivity
  have hlt : (p : ℝ) < 1 := by
    rw [hp, div_lt_one (by positivity)]
    exact_mod_cast Nat.lt_succ_of_le hmn
  have hmean : (n : ℝ) * (p : ℝ) = m - p := by
    rw [hp]
    field_simp
    ring
  have hdiff := (abs_le.mp hdev).2
  rw [hmean] at hdiff
  have hk' : k ≤ m := by
    by_contra hn
    have hkm : (m + 1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hn)
    rcases le_total (p : ℝ) (1 - (p : ℝ)) with h | h
    · rw [max_eq_right h] at hdiff
      linarith
    · rw [max_eq_left h] at hdiff
      linarith
  exact hk.trans (measureReal_mono (Set.Iic_subset_Iic.mpr hk'))

section RestrictedSums

variable [AddCommGroup G]

/-- Sums of exactly three distinct members of the set. -/
def restrictedTripleSums (A : Finset G) : Set G :=
  {t | ∃ T : Finset G, T ⊆ A ∧ T.card = 3 ∧ ∑ x ∈ T, x = t}

private theorem restrictedTripleSums_mono {A B : Finset G} (h : A ⊆ B) :
    restrictedTripleSums A ⊆ restrictedTripleSums B := by
  rintro t ⟨T, hT, hcard, hsum⟩
  exact ⟨T, hT.trans h, hcard, hsum⟩

/-- A Bernoulli half-mass bound and the disjoint triples imply exact-size covering.
Any successful sample of size at most the quota can be extended to the quota. -/
theorem exists_exactSize_triple_cover (A : Finset G) {m L : ℕ} (hm : m ≤ A.card)
    (p : I) (hhalf : (1 : ℝ)/2 ≤ (binomial A.card p).real (Set.Iic m))
    (hT : ∀ t : G, ∃ T : Fin L → Finset G,
      (∀ l, T l ⊆ A ∧ (T l).card = 3 ∧ ∑ x ∈ T l, x = t) ∧
      Pairwise fun j l => Disjoint (T j) (T l))
    (hbound : 2 * (Fintype.card G : ℝ) * (1 - (p : ℝ)^3)^L < 1) :
    ∃ R : Finset G, R ⊆ A ∧ R.card = m ∧ restrictedTripleSums R = Set.univ := by
  classical
  choose T hproperties hdisj using hT
  let P := setBer((A : Set G), p)
  let bad (t : G) : Set (Set G) := ⋂ l, (containsSet (T t l))ᶜ
  have hbad (t : G) : P.real (bad t) = (1 - (p : ℝ)^3)^L :=
    setBernoulli_no_disjoint_triple A (T t)
      (fun l => (hproperties t l).1) (fun l => (hproperties t l).2.1) (hdisj t) p
  have hunion : P.real (⋃ t, bad t) ≤ (Fintype.card G : ℝ) * (1 - (p : ℝ)^3)^L := by
    calc
      _ ≤ ∑ t, P.real (bad t) := measureReal_iUnion_fintype_le _
      _ = _ := by simp [hbad]
  let small : Set (Set G) := {R | R ⊆ (A : Set G) ∧ R.ncard ≤ m}
  have hcount : P.real small = (binomial A.card p).real (Set.Iic m) := by
    rw [measureReal_def, measureReal_def, ← setBernoulli_count, map_ncard_setBernoulli_apply]
    rfl
  have hex : ∃ R ∈ small, R ∉ ⋃ t, bad t := by
    by_contra! h
    have hh := (hhalf.trans_eq hcount.symm).trans (measureReal_mono (show small ⊆ ⋃ t, bad t from h))
    linarith [hh.trans hunion]
  obtain ⟨R, hR, hgood⟩ := hex
  let r := R.toFinset
  have hsub : r ⊆ A := by
    intro x hx
    exact hR.1 (Set.mem_toFinset.mp hx)
  have hcard : r.card ≤ m := by
    simpa [r, Set.ncard_eq_toFinset_card'] using hR.2
  obtain ⟨W, hrW, hWA, hW⟩ := Finset.exists_subsuperset_card_eq hsub hcard hm
  refine ⟨W, hWA, hW, Set.eq_univ_of_forall fun t => restrictedTripleSums_mono hrW ?_⟩
  have ht : R ∉ bad t := fun h => hgood (Set.mem_iUnion.mpr ⟨t, h⟩)
  have ht' : ¬ ∀ l, R ∈ (containsSet (T t l))ᶜ := fun hall => ht (Set.mem_iInter.mpr hall)
  obtain ⟨l, hl⟩ := not_forall.mp ht'
  simp only [Set.mem_compl_iff, not_not] at hl
  exact ⟨T t l, (fun x hx => Set.mem_toFinset.mpr (hl hx)),
    (hproperties t l).2.1, (hproperties t l).2.2⟩

/-- Lemma 2 for fair sampling, with no external median hypothesis. -/
theorem exists_exactSize_triple_cover_half (A : Finset G) {m L : ℕ}
    (hm : m = A.card/2) (p : I) (hp : (p : ℝ) = 1/2)
    (hT : ∀ t : G, ∃ T : Fin L → Finset G,
      (∀ l, T l ⊆ A ∧ (T l).card = 3 ∧ ∑ x ∈ T l, x = t) ∧
      Pairwise fun j l => Disjoint (T j) (T l))
    (hbound : 2 * (Fintype.card G : ℝ) * (1 - (p : ℝ)^3)^L < 1) :
    ∃ R : Finset G, R ⊆ A ∧ R.card = m ∧ restrictedTripleSums R = Set.univ := by
  subst m
  exact exists_exactSize_triple_cover A (Nat.div_le_self _ _) p
    (binomial_half_le_floor A.card p hp) hT hbound

/-- Lemma 2 for the manuscript's general sampling rule. Only the published
binomial median bound is cited. -/
theorem exists_exactSize_triple_cover_ratio (cited : CitedKaasBuhrmanBinomialMedian)
    (A : Finset G) {m L : ℕ} (hm : 0 < m) (hmn : m ≤ A.card) (p : I)
    (hp : (p : ℝ) = m / (A.card + 1 : ℝ))
    (hT : ∀ t : G, ∃ T : Fin L → Finset G,
      (∀ l, T l ⊆ A ∧ (T l).card = 3 ∧ ∑ x ∈ T l, x = t) ∧
      Pairwise fun j l => Disjoint (T j) (T l))
    (hbound : 2 * (Fintype.card G : ℝ) * (1 - (p : ℝ)^3)^L < 1) :
    ∃ R : Finset G, R ⊆ A ∧ R.card = m ∧ restrictedTripleSums R = Set.univ :=
  exists_exactSize_triple_cover A hmn p (binomial_ratio_le_quota cited A.card m hm hmn p hp)
    hT hbound

/-- Greedy removal yields disjoint representations whenever every remaining set
of sufficient size has a restricted triple for the target. -/
theorem exists_disjoint_triples_of_dense_cover (A : Finset G) (B L : ℕ) (t : G)
    (hroom : ∀ j < L, B + 3*j < A.card)
    (hcover : ∀ S : Finset G, S ⊆ A → B < S.card → t ∈ restrictedTripleSums S) :
    ∃ T : Fin L → Finset G,
      (∀ l, T l ⊆ A ∧ (T l).card = 3 ∧ ∑ x ∈ T l, x = t) ∧
      Pairwise fun j l => Disjoint (T j) (T l) := by
  induction L with
  | zero =>
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ L ih =>
      obtain ⟨T, hT, hd⟩ := ih (fun j hj => hroom j (Nat.lt_succ_of_lt hj))
      let used := Finset.univ.biUnion T
      have hu : used ⊆ A := by
        intro x hx
        obtain ⟨l, _, hx⟩ := Finset.mem_biUnion.mp hx
        exact (hT l).1 hx
      have hucard : used.card = 3*L := by
        rw [show used = Finset.univ.biUnion T from rfl,
          Finset.card_biUnion (fun _ _ _ _ h => hd h)]
        simp [fun l => (hT l).2.1, mul_comm]
      have hleft : B < (A \ used).card := by
        rw [Finset.card_sdiff_of_subset hu, hucard]
        have h := hroom L (Nat.lt_succ_self L)
        omega
      obtain ⟨S, hS, hcardS, hsumS⟩ := hcover (A \ used) Finset.sdiff_subset hleft
      have hdis (i : Fin L) : Disjoint (T i) S := by
        apply Finset.disjoint_left.mpr
        intro x hx hxS
        exact (Finset.mem_sdiff.mp (hS hxS)).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
      refine ⟨Fin.snoc T S, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa only [Fin.snoc_last] using
            And.intro (hS.trans Finset.sdiff_subset) (And.intro hcardS hsumS)
        · simpa only [Fin.snoc_castSucc] using hT i
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i => ?_) i
        · refine Fin.lastCases ?_ (fun j _ => ?_) j
          · exact fun h => False.elim (h rfl)
          · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using (hdis j).symm
        · refine Fin.lastCases (fun _ => ?_) (fun j h => ?_) j
          · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hdis i
          · simpa only [Fin.snoc_castSucc] using hd (fun e => h (congrArg Fin.castSucc e))

/-- If a subset covers by triples, a disjoint prescribed prefix extends the
covering to the higher restricted sumset. -/
theorem exists_restricted_sum_of_triple_cover (A R : Finset G) (hRA : R ⊆ A)
    {j : ℕ} (hj₃ : 3 ≤ j) (hleft : j-3 ≤ (A \ R).card)
    (hcover : restrictedTripleSums R = Set.univ) (t : G) :
    ∃ V : Finset G, V ⊆ A ∧ V.card = j ∧ ∑ x ∈ V, x = t := by
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hleft
  have hmem : t - ∑ x ∈ S, x ∈ restrictedTripleSums R := by rw [hcover]; trivial
  obtain ⟨T, hT, hTcard, hTsum⟩ := hmem
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hxS hxT
    exact (Finset.mem_sdiff.mp (hS hxS)).2 (hT hxT)
  refine ⟨S ∪ T, Finset.union_subset (hS.trans Finset.sdiff_subset) (hT.trans hRA), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd, hcard, hTcard]
    omega
  · rw [Finset.sum_union hd, hTsum]
    abel

end RestrictedSums

/-- The uniform length comparison needed before applying the quadratic-hull
classification at large field size. -/
theorem twice_sqrt_add_three_le_half_field {q : ℕ} (hq : 289 ≤ q) :
    2 * Nat.sqrt q + 3 ≤ (q + 1)/2 := by
  have hq' : (289 : ℝ) ≤ q := by exact_mod_cast hq
  have hs' : (Nat.sqrt q : ℝ)^2 ≤ q := by exact_mod_cast Nat.sqrt_le' q
  have h : 4 * (Nat.sqrt q : ℝ) + 6 ≤ q + 1 := by
    nlinarith [sq_nonneg ((Nat.sqrt q : ℝ) - 4)]
  have h' : 4 * Nat.sqrt q + 6 ≤ q + 1 := by exact_mod_cast h
  omega

open Lean in
run_cmd do
  for result in #[``setBernoulli_no_disjoint_triple, ``binomial_half_le_floor,
      ``CitedKaasBuhrmanBinomialMedian, ``binomial_ratio_le_quota,
      ``exists_exactSize_triple_cover, ``exists_exactSize_triple_cover_half,
      ``exists_exactSize_triple_cover_ratio, ``twice_sqrt_add_three_le_half_field,
      ``exists_disjoint_triples_of_dense_cover, ``exists_restricted_sum_of_triple_cover] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification

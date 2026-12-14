import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.OneSided
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.HoffmanTight

/-! The Kneser graph-noise family in Theorem 4(c) and Table II. -/

open InfoTheory InfoTheory.Known InfoTheory.Problems.ZeroUndetectedErrorCapacity
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity (KneserVertices kneserGraph)
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

private def kneserSubsetEmbedding {n : ℕ} (s : Finset (Fin n)) (k : ℕ) :
    ↥(s.powersetCard k) ↪ KneserVertices n k where
  toFun t := ⟨t.val, (Finset.mem_powersetCard.mp t.property).2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : KneserVertices n k => z.val) h)

private def kneserSubsets {n : ℕ} (s : Finset (Fin n)) (k : ℕ) :
    Finset (KneserVertices n k) :=
  (s.powersetCard k).attach.map (kneserSubsetEmbedding s k)

private theorem mem_kneserSubsets {n k : ℕ} {s : Finset (Fin n)} {x : KneserVertices n k} :
    x ∈ kneserSubsets s k ↔ x.val ⊆ s := by
  simp only [kneserSubsets, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨y,hy⟩
    have h : y.val = x.val := congrArg (fun z : KneserVertices n k => z.val) hy
    rw [← h]
    exact (Finset.mem_powersetCard.mp y.property).1
  · intro hx
    exact ⟨⟨x.val, Finset.mem_powersetCard.mpr ⟨hx, x.property⟩⟩, Subtype.ext rfl⟩

private theorem kneserSubsets_card {n : ℕ} (s : Finset (Fin n)) (k : ℕ) :
    (kneserSubsets s k).card = s.card.choose k := by
  simp [kneserSubsets, Finset.card_powersetCard]

/-- The Kneser vertices are counted by the binomial coefficient for all sizes. -/
theorem kneserGraph_card (n k : ℕ) :
    Fintype.card (KneserVertices n k) = n.choose k := by
  have h : (Finset.univ : Finset (KneserVertices n k)) = kneserSubsets Finset.univ k := by
    ext x
    simp [mem_kneserSubsets]
  rw [← Finset.card_univ, h, kneserSubsets_card]
  simp

theorem kneserGraph_nonempty {n k : ℕ} (hk : k ≤ n) : Nonempty (KneserVertices n k) := by
  apply Fintype.card_pos_iff.mp
  rw [kneserGraph_card]
  exact Nat.choose_pos hk

private theorem kneser_adj_iff_disjoint {n k : ℕ} (hk : 0 < k) (x y : KneserVertices n k) :
    (kneserGraph n k).Adj x y ↔ Disjoint x.val y.val := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro eq
  subst y
  have hz : x.val = ∅ := disjoint_self.mp h
  have hc := congrArg Finset.card hz
  rw [x.property, Finset.card_empty] at hc
  omega

/-- All neighbors of a vertex are the `k`-subsets of its complement. -/
theorem kneserGraph_regular {n k : ℕ} (hk : 0 < k) (x : KneserVertices n k) :
    (Finset.univ.filter ((kneserGraph n k).Adj x)).card = (n-k).choose k := by
  have he : Finset.univ.filter ((kneserGraph n k).Adj x) = kneserSubsets x.valᶜ k := by
    ext y
    simp [mem_kneserSubsets, kneser_adj_iff_disjoint hk,
      Finset.subset_compl_iff_disjoint_left]
  rw [he, kneserSubsets_card, Finset.card_compl, x.property]
  simp

/-- The star of a ground label contains all vertices containing that label. -/
noncomputable def kneserStar {n : ℕ} (k : ℕ) (a : Fin n) : Finset (KneserVertices n k) :=
  Finset.univ.filter fun x => a ∈ x.val

@[simp] theorem mem_kneserStar {n k : ℕ} {a : Fin n} {x : KneserVertices n k} :
    x ∈ kneserStar k a ↔ a ∈ x.val := by
  simp [kneserStar]

private theorem kneserSubsets_with_point_card {n k : ℕ} (hk : 0 < k)
    (s : Finset (Fin n)) (a : Fin n) (ha : a ∈ s) :
    ((kneserSubsets s k).filter fun x => a ∈ x.val).card = (s.card-1).choose (k-1) := by
  let U := (s.erase a).powersetCard (k-1)
  have hsub (t : U) : t.val ⊆ s.erase a := (Finset.mem_powersetCard.mp t.property).1
  have hnot (t : U) : a ∉ t.val := fun h => (Finset.notMem_erase a s) (hsub t h)
  have hcard (t : U) : (insert a t.val).card = k := by
    rw [Finset.card_insert_of_notMem (hnot t), (Finset.mem_powersetCard.mp t.property).2]
    omega
  let e : U ↪ KneserVertices n k := ⟨fun t => ⟨insert a t.val, hcard t⟩, by
    intro u v h
    apply Subtype.ext
    have h' := congrArg (fun t : KneserVertices n k => t.val.erase a) h
    simpa only [Finset.erase_insert (hnot u), Finset.erase_insert (hnot v)] using h'⟩
  have he : (kneserSubsets s k).filter (fun x => a ∈ x.val) = U.attach.map e := by
    ext x
    simp only [Finset.mem_filter, mem_kneserSubsets, Finset.mem_map, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨hxs,hax⟩
      have hmem : x.val.erase a ∈ U := by
        apply Finset.mem_powersetCard.mpr
        exact ⟨Finset.erase_subset_erase _ hxs, by rw [Finset.card_erase_of_mem hax, x.property]⟩
      exact ⟨⟨x.val.erase a,hmem⟩, Subtype.ext (Finset.insert_erase hax)⟩
    · rintro ⟨t,ht⟩
      rw [← ht]
      exact ⟨Finset.insert_subset ha ((hsub t).trans (Finset.erase_subset _ _)), Finset.mem_insert_self _ _⟩
  rw [he, Finset.card_map, Finset.card_attach, Finset.card_powersetCard, Finset.card_erase_of_mem ha]

/-- Removing the common label leaves an arbitrary `(k-1)`-subset. -/
theorem kneserStar_card {n k : ℕ} (hk : 0 < k) (a : Fin n) :
    (kneserStar k a).card = (n-1).choose (k-1) := by
  have he : kneserStar k a = (kneserSubsets Finset.univ k).filter (fun x => a ∈ x.val) := by
    ext x
    simp [mem_kneserSubsets]
  rw [he, kneserSubsets_with_point_card hk _ _ (Finset.mem_univ _)]
  simp

theorem kneserStar_independent {n k : ℕ} (a : Fin n) :
    ∀ x ∈ kneserStar k a, ∀ y ∈ kneserStar k a, ¬ (kneserGraph n k).Adj x y := by
  intro x hx y hy h
  exact (Finset.disjoint_left.mp h.2) (mem_kneserStar.mp hx) (mem_kneserStar.mp hy)

/-- An outside vertex leaves `n-k` labels available, with the star label forced. -/
theorem kneserStar_outsideNeighbors {n k : ℕ} (hk : 0 < k) (a : Fin n)
    (y : KneserVertices n k) (hy : y ∉ kneserStar k a) :
    outsideNeighborCount (kneserGraph n k) (kneserStar k a) y = (n-k-1).choose (k-1) := by
  have ha : a ∈ y.valᶜ := Finset.mem_compl.mpr (fun h => hy (mem_kneserStar.mpr h))
  have he : (kneserStar k a).filter (fun x => (kneserGraph n k).Adj y x) =
      (kneserSubsets y.valᶜ k).filter (fun x => a ∈ x.val) := by
    ext x
    simp only [Finset.mem_filter, mem_kneserStar, mem_kneserSubsets,
      Finset.subset_compl_iff_disjoint_left, kneser_adj_iff_disjoint hk]
    exact and_comm
  rw [outsideNeighborCount, he, kneserSubsets_with_point_card hk _ _ ha, Finset.card_compl, y.property]
  simp

/-- A common neighbor exists exactly when the complement of the union has at least `k` labels. -/
theorem kneserGraph_commonNeighbor_iff {n k : ℕ} (hk : 0 < k) (x y : KneserVertices n k) :
    (∃ z, (kneserGraph n k).Adj x z ∧ (kneserGraph n k).Adj y z) ↔
      k ≤ n - (x.val ∪ y.val).card := by
  have hcard : ((x.val ∪ y.val)ᶜ : Finset (Fin n)).card = n - (x.val ∪ y.val).card := by
    rw [Finset.card_compl, Fintype.card_fin]
  constructor
  · rintro ⟨z,hxz,hyz⟩
    have hz : z.val ⊆ (x.val ∪ y.val)ᶜ := Finset.subset_compl_iff_disjoint_left.mpr
      (Finset.disjoint_union_left.mpr ⟨hxz.2,hyz.2⟩)
    simpa only [hcard, z.property] using Finset.card_le_card hz
  · intro h
    obtain ⟨s,hsub,hs⟩ := Finset.exists_subset_card_eq (by rwa [hcard] : k ≤ (x.val ∪ y.val)ᶜ.card)
    have hd := Finset.disjoint_union_left.mp (Finset.subset_compl_iff_disjoint_left.mp hsub)
    exact ⟨⟨s,hs⟩, (kneser_adj_iff_disjoint hk _ _).mpr hd.1,
      (kneser_adj_iff_disjoint hk _ _).mpr hd.2⟩

/-- The uniform diameter-at-most-two cutoff gives pairwise intersection of closed neighborhoods. -/
theorem kneserGraph_diameter_le_two {n k : ℕ} (hk : 0 < k) (hn : 3*k-1 ≤ n)
    (x y : KneserVertices n k) : x = y ∨ (kneserGraph n k).Adj x y ∨
      ∃ z, (kneserGraph n k).Adj x z ∧ (kneserGraph n k).Adj y z := by
  by_cases he : x = y
  · exact Or.inl he
  by_cases hd : Disjoint x.val y.val
  · exact Or.inr (Or.inl ⟨he,hd⟩)
  apply Or.inr ∘ Or.inr
  apply (kneserGraph_commonNeighbor_iff hk x y).mpr
  have hs := Finset.card_union_add_card_inter x.val y.val
  rw [x.property, y.property] at hs
  have hi : 0 < (x.val ∩ y.val).card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (fun h => hd (Finset.disjoint_iff_inter_eq_empty.mpr h)))
  omega

private theorem kneserGraph_intersection_one {n k : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    ∃ x y : KneserVertices n k, x ≠ y ∧ ¬ (kneserGraph n k).Adj x y ∧
      (x.val ∩ y.val).card = 1 := by
  obtain ⟨x⟩ := kneserGraph_nonempty (show k ≤ n by omega)
  have hx : x.val.Nonempty := Finset.card_pos.mp (by rw [x.property]; omega)
  obtain ⟨a,ha⟩ := hx
  have hcap : k-1 ≤ (x.valᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Fintype.card_fin, x.property]
    omega
  obtain ⟨t,ht,hcard⟩ := Finset.exists_subset_card_eq hcap
  have hat : a ∉ t := fun h => Finset.mem_compl.mp (ht h) ha
  let y : KneserVertices n k := ⟨insert a t,
    by rw [Finset.card_insert_of_notMem hat, hcard]; omega⟩
  have hay : a ∈ y.val := Finset.mem_insert_self _ _
  have hi : x.val ∩ y.val = {a} := by
    ext b
    constructor
    · intro hb
      obtain ⟨hbx,hby⟩ := Finset.mem_inter.mp hb
      rcases Finset.mem_insert.mp hby with eq | hbt
      · exact Finset.mem_singleton.mpr eq
      · exact (Finset.mem_compl.mp (ht hbt) hbx).elim
    · intro hb
      obtain rfl := Finset.mem_singleton.mp hb
      exact Finset.mem_inter.mpr ⟨ha,hay⟩
  have hc : (x.val ∩ y.val).card = 1 := by simp [hi]
  refine ⟨x,y,?_,fun h => (Finset.disjoint_left.mp h.2) ha hay,hc⟩
  intro he
  rw [← he, Finset.inter_self, x.property] at hc
  omega

/-- In the noncomplete range, the diameter is two exactly at the stated cutoff.
The left-hand condition says that all pairs have distance at most two. -/
theorem kneserGraph_diameter_two_iff {n k : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    ((∀ x y, x = y ∨ (kneserGraph n k).Adj x y ∨
      ∃ z, (kneserGraph n k).Adj x z ∧ (kneserGraph n k).Adj y z) ∧
      kneserGraph n k ≠ ⊤) ↔ 3*k-1 ≤ n := by
  obtain ⟨x,y,hne,hnadj,hi⟩ := kneserGraph_intersection_one hk hn
  constructor
  · rintro ⟨h, _⟩
    have hz := ((h x y).resolve_left hne).resolve_left hnadj
    have hcap := (kneserGraph_commonNeighbor_iff (by omega) x y).mp hz
    have hc := Finset.card_union_add_card_inter x.val y.val
    rw [x.property, y.property, hi] at hc
    omega
  · intro h
    refine ⟨kneserGraph_diameter_le_two (by omega) h, ?_⟩
    intro he
    apply hnadj
    rwa [he, SimpleGraph.top_adj]

private theorem kneser_choose_scale {v k : ℕ} (hk : 0 < k) (hv : k ≤ v) :
    (v : ℝ) * ((v-1).choose (k-1) : ℝ) = (k : ℝ) * (v.choose k : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (v-1) (k-1)
  rw [show v-1+1 = v by omega, show k-1+1 = k by omega, Nat.mul_comm (v.choose k) k] at h
  exact_mod_cast h

private theorem kneserRatios {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n) :
    let N : ℝ := n.choose k
    let A : ℝ := (n-1).choose (k-1)
    let D : ℝ := (n-k).choose k
    let L : ℝ := (n-k-1).choose (k-1)
    1 - A/N = ((n-k : ℕ) : ℝ)/n ∧ L = D*A/(N-A) ∧ (N-A)/D = A/L ∧ N*L/(D+L) = A := by
  dsimp only
  set N := (n.choose k : ℝ)
  set A := ((n-1).choose (k-1) : ℝ)
  set D := ((n-k).choose k : ℝ)
  set L := ((n-k-1).choose (k-1) : ℝ)
  set c : ℝ := ((n-k : ℕ) : ℝ)
  have hc : c = (n : ℝ) - k := Nat.cast_sub (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hD : 0 < D := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hL : 0 < L := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hA' : (n : ℝ)*A = k*N := kneser_choose_scale hk (by omega)
  have hL' : c*L = k*D := kneser_choose_scale hk (by omega)
  have hAN : A/N = (k : ℝ)/n := (div_eq_div_iff hN.ne' hn0.ne').mpr (by
    simpa only [mul_comm A (n : ℝ)] using hA')
  have hcut : 1 - A/N = c/n := by
    rw [hAN, hc]
    field_simp
  have hklt : (k : ℝ) < n := by exact_mod_cast (show k < n by omega)
  have hNA : 0 < N-A := by
    exact sub_pos.mpr ((div_lt_one hN).mp (hAN.trans_lt ((div_lt_one hn0).mpr hklt)))
  have hmul : (n : ℝ)*(N-A) = c*N := by
    rw [mul_sub, hA', hc]
    ring
  have hdA : D*A = L*(N-A) := by
    apply (mul_left_inj' hn0.ne').mp
    calc
      D*A*(n : ℝ) = D*((n : ℝ)*A) := by ring
      _ = L*(c*N) := by
        calc
          D*((n : ℝ)*A) = N*(c*L) := by rw [hA', hL']; ring
          _ = _ := by ring
      _ = L*(N-A)*(n : ℝ) := by rw [← hmul]; ring
  refine ⟨hcut, (eq_div_iff hNA.ne').mpr hdA.symm, ?_, ?_⟩
  · apply (div_eq_div_iff hD.ne' hL.ne').mpr
    linear_combination -hdA
  · apply (div_eq_iff (add_pos hD hL).ne').mpr
    linear_combination -hdA

/-- The least adjacency eigenvalue computed in the proof of Theorem 13,
pp. 6–7 of L. Lovász, “On the Shannon capacity of a graph,” IEEE Trans.
Inform. Theory 25(1), 1979, DOI 10.1109/TIT.1979.1055985.
The order condition and attainment refer to the actual real adjacency matrix. -/
def Lovasz1979KneserLeastEigenvalue : Prop :=
  ∀ n k : ℕ, 0 < k → 2*k ≤ n →
    let τ : ℝ := -((n-k-1).choose (k-1) : ℝ)
    (∀ i, τ ≤ (adjacency_isHermitian (kneserGraph n k)).eigenvalues i) ∧
    (∃ i, (adjacency_isHermitian (kneserGraph n k)).eigenvalues i = τ)

/-- A star attains the Hoffman ratio, giving both independence and theta. -/
theorem kneserGraph_indepNumber_and_theta (hLovasz : Lovasz1979KneserLeastEigenvalue)
    {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n) :
    indepNumber (kneserGraph n k) = (n-1).choose (k-1) ∧
      lovaszTheta (kneserGraph n k) = ((n-1).choose (k-1) : ℝ) := by
  letI := kneserGraph_nonempty (show k ≤ n by omega)
  let a : Fin n := ⟨0, by omega⟩
  have hlo := card_le_indepNumber (G := kneserGraph n k) (kneserStar_independent (k := k) a)
  rw [kneserStar_card hk] at hlo
  have hα := indepNumber_le_lovaszTheta (kneserGraph n k)
  let τ : ℝ := -((n-k-1).choose (k-1) : ℝ)
  have hτ : τ < 0 := neg_neg_of_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hpsd := spectralShift_posSemidef_of_eigenvalues (kneserGraph n k) τ (hLovasz n k hk hn).1
  have hup := lovaszTheta_le_hoffmanRatio (kneserGraph n k) ((n-k).choose k) τ
    (kneserGraph_regular hk) hτ hpsd
  rw [kneserGraph_card] at hup
  simp only [τ, neg_neg, sub_neg_eq_add] at hup
  rw [(kneserRatios hk hn).2.2.2] at hup
  exact ⟨le_antisymm (Nat.cast_le.mp (hα.trans hup)) hlo,
    le_antisymm hup ((Nat.cast_le.mpr hlo).trans hα)⟩

/-- The Kneser example of Theorem 3(a). -/
theorem kneserGraph_shannonCapacity_eq_theta (hLovasz : Lovasz1979KneserLeastEigenvalue)
    {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n) :
    shannonCapacity (kneserGraph n k) = lovaszTheta (kneserGraph n k) := by
  obtain ⟨hα, hθ⟩ := kneserGraph_indepNumber_and_theta hLovasz hk hn
  apply (shannonCapacity_le_lovaszTheta _).antisymm
  rw [hθ]
  simpa only [hα] using le_shannonCapacity (kneserGraph n k)

/-- The graph-noise channel whose input alphabet consists of `k`-subsets. -/
noncomputable def kneserGraphNoise {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) : DMC (KneserVertices n k) (KneserVertices n k) := by
  letI := kneserGraph_nonempty (show k ≤ n by omega)
  exact graphNoise (kneserGraph n k) ((n-k).choose k) (kneserGraph_regular hk)
    (Nat.choose_pos (by omega)) ε hε hε₁

private theorem kneserStar_equitable {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n) (a : Fin n) :
    ∀ y ∉ kneserStar k a, (outsideNeighborCount (kneserGraph n k) (kneserStar k a) y : ℝ) =
      ((n-k).choose k : ℝ) * (kneserStar k a).card /
        ((Fintype.card (KneserVertices n k) : ℝ) - (kneserStar k a).card) := by
  intro y hy
  rw [kneserStar_outsideNeighbors hk a y hy, kneserStar_card hk, kneserGraph_card]
  exact (kneserRatios hk hn).2.1

/-- Exact zero-undetected-error capacity and theta for the Kneser family, including the endpoint. -/
theorem kneserGraphNoise_exactCapacity (hForney : ForneyOneLetterLowerBound)
    (hLovasz : Lovasz1979KneserLeastEigenvalue) {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hsmall : ε ≤ ((n-k : ℕ) : ℝ)/n) :
    let W := kneserGraphNoise hk hn ε hε hε₁
    let L := log2 ((n-1).choose (k-1) : ℝ) - ε * log2 ((n-k-1).choose (k-1) : ℝ)
    zeroUndetectedErrorCapacity W = L ∧ thetaCirc W = L := by
  letI := kneserGraph_nonempty (show k ≤ n by omega)
  let a : Fin n := ⟨0, by omega⟩
  let I := kneserStar k a
  have hθ := (kneserGraph_indepNumber_and_theta hLovasz hk hn).2
  have hcall : ε ≤ 1 - lovaszTheta (kneserGraph n k) / (Fintype.card (KneserVertices n k) : ℝ) := by
    rw [hθ, kneserGraph_card, (kneserRatios hk hn).1]
    exact hsmall
  have hI : I.Nonempty := Finset.card_pos.mp (by
    rw [show I.card = _ from kneserStar_card hk a]
    exact Nat.choose_pos (by omega))
  have hIc : (I.card : ℝ) = lovaszTheta (kneserGraph n k) := by
    rw [hθ, show I.card = _ from kneserStar_card hk a]
  have heq := graphNoise_equitableCapacity hForney (kneserGraph n k) ((n-k).choose k)
    (kneserGraph_regular hk) (Nat.choose_pos (by omega)) ε hε hε₁ hcall I hI
    (kneserStar_independent a) hIc (kneserStar_equitable hk hn a)
  have hbranch : (1-ε)*log2 I.card + ε*log2 (((Fintype.card (KneserVertices n k) : ℝ) - I.card) /
      ((n-k).choose k : ℝ)) = log2 ((n-1).choose (k-1) : ℝ) - ε*log2 ((n-k-1).choose (k-1) : ℝ) := by
    rw [kneserGraph_card, show I.card = _ from kneserStar_card hk a, (kneserRatios hk hn).2.2.1]
    have ha : (0 : ℝ) < (n-1).choose (k-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hl : (0 : ℝ) < (n-k-1).choose (k-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    unfold log2
    rw [Real.log_div ha.ne' hl.ne']
    ring
  exact ⟨heq.1.trans hbranch, heq.2.trans hbranch⟩

/-- Uniform inputs yield the ordinary capacity of the Kneser graph-noise channel. -/
theorem kneserGraphNoise_capacity {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε < 1) :
    (kneserGraphNoise hk hn ε hε hε₁).capacity =
      log2 (n.choose k : ℝ) - binaryEntropy ε - ε * log2 ((n-k).choose k : ℝ) := by
  letI := kneserGraph_nonempty (show k ≤ n by omega)
  simpa only [kneserGraph_card, kneserGraphNoise] using graphNoise_capacity (kneserGraph n k) ((n-k).choose k)
    (kneserGraph_regular hk) (Nat.choose_pos (by omega)) hε hε₁

/-- For `k ≥ 2` the ordinary capacity is strictly larger on the open low-noise interval. -/
theorem kneserGraphNoise_strictSeparation (hForney : ForneyOneLetterLowerBound)
    (hLovasz : Lovasz1979KneserLeastEigenvalue) {n k : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hsmall : ε < ((n-k : ℕ) : ℝ)/n) :
    let W := kneserGraphNoise (show 0 < k by omega) hn ε hε hε₁
    0 < zeroUndetectedErrorCapacity W ∧ zeroUndetectedErrorCapacity W < W.capacity := by
  letI := kneserGraph_nonempty (show k ≤ n by omega)
  have hk₀ : 0 < k := by omega
  let a : Fin n := ⟨0, by omega⟩
  let I := kneserStar k a
  obtain ⟨hα,hθ⟩ := kneserGraph_indepNumber_and_theta hLovasz hk₀ hn
  have hcall : ε < 1 - lovaszTheta (kneserGraph n k) / (Fintype.card (KneserVertices n k) : ℝ) := by
    rw [hθ, kneserGraph_card, (kneserRatios hk₀ hn).1]
    exact hsmall
  have hIc : (I.card : ℝ) = lovaszTheta (kneserGraph n k) := by
    rw [hθ, show I.card = _ from kneserStar_card hk₀ a]
  have htop : kneserGraph n k ≠ ⊤ := by
    obtain ⟨x,y,hne,hnadj,_⟩ := kneserGraph_intersection_one hk hn
    intro h
    apply hnadj
    rwa [h, SimpleGraph.top_adj]
  exact graphNoise_equitableCapacity_separation hForney (kneserGraph n k) ((n-k).choose k)
    (kneserGraph_regular hk₀) (Nat.choose_pos (by omega)) ε hε hε₁ hcall I
    ((kneserStar_card hk₀ a).trans hα.symm) htop (kneserStar_independent a) hIc
    (kneserStar_equitable hk₀ hn a)

/-- Under the diameter-two cutoff, ordinary zero-error codes have at most one message. -/
theorem kneserGraphNoise_zeroError_codeSize {n k : ℕ} (hk : 2 ≤ k) (hn : 3*k-1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (b M : ℕ) :
    let W := kneserGraphNoise (show 0 < k by omega) (show 2*k ≤ n by omega) ε hε hε₁
    (∃ (enc : Fin M → Fin b → KneserVertices n k)
      (dec : (Fin b → KneserVertices n k) → Option (Fin M)),
      ∀ m y, 0 < (W.power b).trans (enc m) y → dec y = some m) ↔ M ≤ 1 := by
  letI := kneserGraph_nonempty (show k ≤ n by omega)
  exact graphNoise_zeroError_codeSize (kneserGraph n k) ((n-k).choose k)
    (kneserGraph_regular (by omega)) (Nat.choose_pos (by omega)) hε hε₁
    (kneserGraph_diameter_le_two (by omega) hn) b M

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``kneserGraph_card, ``kneserGraph_nonempty, ``kneserGraph_regular, ``kneserStar_card,
      ``kneserStar_independent, ``kneserStar_outsideNeighbors, ``kneserGraph_commonNeighbor_iff,
      ``kneserGraph_diameter_le_two, ``kneserGraph_diameter_two_iff,
      ``kneserGraph_indepNumber_and_theta, ``kneserGraphNoise_exactCapacity,
      ``kneserGraphNoise_capacity, ``kneserGraphNoise_strictSeparation,
      ``kneserGraphNoise_zeroError_codeSize] do
    let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"
  logInfo "Kneser theorem axiom guard passed."

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

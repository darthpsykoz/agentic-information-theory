import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.CapacityGap

/-! The strict theta gap for regular graphs with a noncomplete component. -/

open InfoTheory InfoTheory.Known InfoTheory.Problems.ZeroUndetectedErrorCapacity
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {V : Type*} [Fintype V]

private noncomputable def closedNeighbors (G : SimpleGraph V) (v : V) : Finset V :=
  insert v (Finset.univ.filter (G.Adj v))

private theorem mem_closedNeighbors (G : SimpleGraph V) {u v : V} :
    u ∈ closedNeighbors G v ↔ u = v ∨ G.Adj v u := by
  simp [closedNeighbors]

private theorem card_closedNeighbors (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (x : V) :
    (closedNeighbors G x).card = d + 1 := by
  unfold closedNeighbors
  rw [Finset.card_insert_of_notMem (by simp), hreg]

private theorem maximumIndepSet_closedNeighbors_cover (G : SimpleGraph V)
    {S : Finset V} (hS : InfoTheory.IsIndepSet G S) (hcard : S.card = indepNumber G) (x : V) :
    ∃ s ∈ S, x ∈ closedNeighbors G s := by
  by_contra hn
  have hx : x ∉ S := fun hx => hn ⟨x, hx, (mem_closedNeighbors G).mpr (Or.inl rfl)⟩
  have hnon (s : V) (hs : s ∈ S) : ¬ G.Adj s x := fun ha =>
    hn ⟨s, hs, (mem_closedNeighbors G).mpr (Or.inr ha)⟩
  have hI : InfoTheory.IsIndepSet G (insert x S) := by
    intro u hu v hv
    rcases Finset.mem_insert.mp hu with he | huS
    · subst u
      rcases Finset.mem_insert.mp hv with he | hvS
      · subst v
        exact G.irrefl
      · exact fun ha => hnon _ hvS ha.symm
    · rcases Finset.mem_insert.mp hv with he | hvS
      · subst v
        exact hnon _ huS
      · exact hS _ huS _ hvS
  have hle := card_le_indepNumber hI
  rw [Finset.card_insert_of_notMem hx, hcard] at hle
  omega

private theorem maximumIndepSet_incidence_count (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    {S : Finset V} (hcard : S.card = indepNumber G) :
    Fintype.card (Σ s : ↥S, ↥(closedNeighbors G s.1)) = indepNumber G * (d + 1) := by
  rw [Fintype.card_sigma]
  simp [card_closedNeighbors G d hreg, hcard]

private theorem maximumIndepSet_incidence_surj (G : SimpleGraph V) {S : Finset V}
    (hS : InfoTheory.IsIndepSet G S) (hcard : S.card = indepNumber G) :
    Function.Surjective (fun v : (Σ s : ↥S, ↥(closedNeighbors G s.1)) => v.2.1) := by
  intro x
  obtain ⟨s, hs, hx⟩ := maximumIndepSet_closedNeighbors_cover G hS hcard x
  exact ⟨⟨⟨s, hs⟩, ⟨x, hx⟩⟩, rfl⟩

private theorem maximumIndepSet_closedNeighbors_unique (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (heq : Fintype.card V = indepNumber G * (d + 1)) {S : Finset V}
    (hS : InfoTheory.IsIndepSet G S) (hcard : S.card = indepNumber G)
    {s t x : V} (hs : s ∈ S) (ht : t ∈ S)
    (hx : x ∈ closedNeighbors G s) (hxt : x ∈ closedNeighbors G t) : s = t := by
  let Incidences := Σ s : ↥S, ↥(closedNeighbors G s.1)
  let f : Incidences → V := fun v => v.2.1
  have hn : Fintype.card Incidences = Fintype.card V :=
    (maximumIndepSet_incidence_count G d hreg hcard).trans heq.symm
  let e : Incidences ≃ V := Fintype.equivOfCardEq hn
  have hi : Function.Injective f :=
    (Finite.injective_iff_surjective_of_equiv e).mpr
      (maximumIndepSet_incidence_surj G hS hcard)
  exact congrArg (fun v : Incidences => v.1.1)
    (hi (a₁ := ⟨⟨s, hs⟩, ⟨x, hx⟩⟩) (a₂ := ⟨⟨t, ht⟩, ⟨x, hxt⟩⟩) rfl)

private theorem closedNeighbors_eq_of_maximumIndepSet_member (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (heq : Fintype.card V = indepNumber G * (d + 1)) {S : Finset V}
    (hS : InfoTheory.IsIndepSet G S) (hcard : S.card = indepNumber G)
    {s u : V} (hs : s ∈ S) (hu : u ∈ closedNeighbors G s) :
    closedNeighbors G u = closedNeighbors G s := by
  by_cases hsu : u = s
  · simp [hsu]
  let T := insert u (S.erase s)
  have huS : u ∉ S := fun huS =>
    hsu (maximumIndepSet_closedNeighbors_unique G d hreg heq hS hcard huS hs
      ((mem_closedNeighbors G).mpr (Or.inl rfl)) hu)
  have hnone (t : V) (ht : t ∈ S.erase s) (h : G.Adj t u) : False := by
    obtain ⟨hts, htS⟩ := Finset.mem_erase.mp ht
    exact hts (maximumIndepSet_closedNeighbors_unique G d hreg heq hS hcard htS hs
      ((mem_closedNeighbors G).mpr (Or.inr h)) hu)
  have hT : InfoTheory.IsIndepSet G T := by
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with he | haS
    · subst a
      rcases Finset.mem_insert.mp hb with he | hbS
      · subst b
        exact G.irrefl
      · exact fun h => hnone _ hbS h.symm
    · rcases Finset.mem_insert.mp hb with he | hbS
      · subst b
        exact hnone _ haS
      · exact hS _ (Finset.mem_of_mem_erase haS) _ (Finset.mem_of_mem_erase hbS)
  have hTc : T.card = indepNumber G := by
    rw [Finset.card_insert_of_notMem (fun h => huS (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one hs, hcard]
  have hsub : closedNeighbors G u ⊆ closedNeighbors G s := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := maximumIndepSet_closedNeighbors_cover G hS hcard x
    by_cases ht' : t = s
    · simpa [ht'] using hxt
    · have htT : t ∈ T := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ht', ht⟩)
      have hut : u = t :=
        maximumIndepSet_closedNeighbors_unique G d hreg heq hT hTc
          (Finset.mem_insert_self _ _) htT hx hxt
      exact False.elim (huS (hut ▸ ht))
  exact Finset.eq_of_subset_of_card_le hsub
    (by rw [card_closedNeighbors G d hreg, card_closedNeighbors G d hreg])

/-- The independence ratio strictly exceeds the reciprocal closed-neighborhood
size if some connected component is noncomplete. At equality the closed
neighborhoods of every maximum independent set form a partition, and replacing
a representative by a neighbor preserves its block. -/
theorem regular_indepNumber_strict_of_nonclique_component (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hnot : ∃ x y, G.Reachable x y ∧ x ≠ y ∧ ¬ G.Adj x y) :
    Fintype.card V < indepNumber G * (d + 1) := by
  obtain ⟨S, hS, hcard⟩ := exists_indepSet_card_eq_indepNumber G
  have hle := Fintype.card_le_of_surjective _
    (maximumIndepSet_incidence_surj G hS hcard)
  rw [maximumIndepSet_incidence_count G d hreg hcard] at hle
  by_contra! hge
  have heq := hle.antisymm hge
  have he {x y : V} (hxy : G.Adj x y) : closedNeighbors G x = closedNeighbors G y := by
    obtain ⟨s, hs, hx⟩ := maximumIndepSet_closedNeighbors_cover G hS hcard x
    have hxs := closedNeighbors_eq_of_maximumIndepSet_member G d hreg heq hS hcard hs hx
    have hy : y ∈ closedNeighbors G s := hxs ▸ (mem_closedNeighbors G).mpr (Or.inr hxy)
    exact hxs.trans (closedNeighbors_eq_of_maximumIndepSet_member G d hreg heq hS hcard hs hy).symm
  have hclosed {x y : V} (h : Relation.ReflTransGen G.Adj x y) :
      closedNeighbors G x = closedNeighbors G y := by
    induction h with
    | refl => rfl
    | tail _ ha ih => exact ih.trans (he ha)
  obtain ⟨x, y, hreach, hne, hna⟩ := hnot
  have hxy := hclosed ((G.reachable_iff_reflTransGen x y).mp hreach)
  have hx : y ∈ closedNeighbors G x := hxy.symm ▸ (mem_closedNeighbors G).mpr (Or.inl rfl)
  exact ((mem_closedNeighbors G).mp hx).elim (fun h => hne h.symm) hna

variable [Nonempty V]

/-- The strict lower bound on Lovász theta in Theorem 3(a), with no appeal to
Brooks's theorem. A disjoint union of cliques is characterized by every two
distinct vertices in the same connected component being adjacent. -/
theorem regular_lovaszTheta_strict_of_nonclique_component (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hnot : ∃ x y, G.Reachable x y ∧ x ≠ y ∧ ¬ G.Adj x y) :
    (Fintype.card V : ℝ) / (d + 1) < lovaszTheta G := by
  refine lt_of_lt_of_le ?_ (indepNumber_le_lovaszTheta G)
  rw [div_lt_iff₀ (by positivity)]
  exact_mod_cast regular_indepNumber_strict_of_nonclique_component G d hreg hnot

/-- The strict decrease of the regular-graph converse, with the manuscript's
explicit positive rate, on the full low-noise interval in Theorem 3(a). -/
theorem graphNoise_strict_linear_bound (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hnot : ∃ x y, G.Reachable x y ∧ x ≠ y ∧ ¬ G.Adj x y)
    (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hsmall : ε ≤ 1 - lovaszTheta G / (Fintype.card V : ℝ)) :
    let T := lovaszTheta G
    let N : ℝ := Fintype.card V
    let rate := log2 (d * T / (N - T))
    0 < rate ∧
      zeroUndetectedErrorCapacity (graphNoise G d hreg hd ε hε hε₁) ≤
        thetaCirc (graphNoise G d hreg hd ε hε hε₁) ∧
      thetaCirc (graphNoise G d hreg hd ε hε hε₁) ≤ log2 T - ε * rate ∧
      log2 T - ε * rate < log2 T := by
  intro T N rate
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNT : T < N := (div_lt_one hN).mp (by linarith : T / N < 1)
  have hgap := regular_lovaszTheta_strict_of_nonclique_component G d hreg hnot
  have hratio : 1 < d * T / (N - T) := by
    rw [lt_div_iff₀ (sub_pos.mpr hNT)]
    have h := (div_lt_iff₀ (show (0 : ℝ) < d + 1 by positivity)).mp hgap
    linarith
  have hr : 0 < rate := by
    exact div_pos (Real.log_pos hratio) (Real.log_pos (by norm_num))
  have hT : 0 < T := (div_pos hN (by positivity)).trans hgap
  have hlog : rate = log2 T - log2 ((N - T) / d) := by
    have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    dsimp only [rate, log2]
    rw [Real.log_div (mul_ne_zero hd0 hT.ne') (sub_pos.mpr hNT).ne',
      Real.log_mul hd0 hT.ne', Real.log_div (sub_pos.mpr hNT).ne' hd0]
    ring
  have hbound := graphNoise_thetaCirc_le_linear G d hreg hd ε hε hε₁ hsmall
  refine ⟨hr, zeroUndetectedErrorCapacity_le_thetaCirc _, ?_, ?_⟩
  · have heq : (1 - ε) * log2 T + ε * log2 ((N - T) / d) = log2 T - ε * rate := by
      rw [hlog]
      ring
    exact hbound.trans_eq heq
  · exact sub_lt_self _ (mul_pos hε hr)

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConfigurationDimensions
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp

/-! Coordinate charts for the incidence dimension count. Choose a minimal
set of coordinates separating the points of a complex subspace. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module Finset
open scoped Classical

variable {n d : ℕ}

abbrev Pivot (n d : ℕ) := {s : Finset (Fin n) // s.card = d}

def separates (V : Submodule ℂ (Fin n → ℂ)) (s : Finset (Fin n)) :=
  ∀ v ∈ V, (∀ i ∈ s, v i = 0) → v = 0

theorem pivot_vectors (V : Submodule ℂ (Fin n → ℂ)) :
    ∃ s : Finset (Fin n), separates V s ∧
      ∀ i : ↥s, ∃ v ∈ V, ∀ j : ↥s, v j.val = if j = i then 1 else 0 := by
  let S := univ.filter (separates V)
  have hS : S.Nonempty := by
    refine ⟨univ,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro v _ hv
    exact funext fun i => hv i (mem_univ _)
  obtain ⟨s,hs,hmin⟩ := exists_min_image S Finset.card hS
  have hsep := (mem_filter.mp hs).2
  refine ⟨s,hsep,?_⟩
  intro i
  have he : ¬ separates V (s.erase i.val) := by
    intro h
    have := hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (card_erase_lt_of_mem i.property).not_ge this
  unfold separates at he
  push Not at he
  obtain ⟨v,hv,hz,hne⟩ := he
  have hi : v i.val ≠ 0 := by
    intro h0
    apply hne
    refine hsep _ hv ?_
    intro j hj
    by_cases e : j = i.val
    · rwa [e]
    · exact hz _ (mem_erase.mpr ⟨e,hj⟩)
  refine ⟨(v i.val)⁻¹ • v,V.smul_mem _ hv,?_⟩
  intro j
  by_cases hj : j = i
  · subst j; simp [hi]
  · have h := hz _ (mem_erase.mpr ⟨show j.val ≠ i.val from fun h => hj (Subtype.ext h),
        j.property⟩)
    simp [hj,h]

def graphVector (s : Finset (Fin n)) (A : ↥s → ↥(sᶜ) → ℂ) (i : ↥s) :=
  (Pi.single i.val 1 : Fin n → ℂ) + ∑ r : ↥(sᶜ), Pi.single r.val (A i r)

theorem graphVector_eq (s : Finset (Fin n)) (b : ↥s → Fin n → ℂ)
    (hb : ∀ i j : ↥s, b i j.val = if j = i then 1 else 0) (i : ↥s) :
    graphVector s (fun i r => b i r.val) i = b i := by
  funext r
  simp only [graphVector,Pi.add_apply,Finset.sum_apply]
  rw [Pi.single_apply]
  by_cases hr : r ∈ s
  · have hz : (∑ t : ↥(sᶜ), (Pi.single t.val (b i t.val) : Fin n → ℂ) r) = 0 := by
      apply sum_eq_zero
      intro t _
      have ht : r ≠ t.val := fun e => (mem_compl.mp t.property) (e ▸ hr)
      simp [ht]
    rw [hz,add_zero,hb i ⟨r,hr⟩]
    simp [Subtype.ext_iff]
  · let u : ↥(sᶜ) := ⟨r,mem_compl.mpr hr⟩
    have hri : r ≠ i.val := fun h => hr (h.symm ▸ i.property)
    rw [ite_eq_right hri,zero_add,sum_eq_single u]
    · simp [u]
    · intro t _ ht
      have hne : r ≠ t.val := fun h => ht (Subtype.ext h.symm)
      simp [hne]
    · simp

/-- Every d-plane is the graph of a (n-d) × d matrix after a
permutation of the ambient coordinates. -/
theorem graph_chart (V : Submodule ℂ (Fin n → ℂ)) (hd : finrank ℂ V = d) :
    ∃ (s : Pivot n d) (A : ↥s.val → ↥(s.valᶜ) → ℂ),
      (∀ i, graphVector s.val A i ∈ V) ∧
      ∀ v ∈ V, v = ∑ i : ↥s.val, v i.val • graphVector s.val A i := by
  obtain ⟨s,hsep,h⟩ := pivot_vectors V
  choose b hb he using h
  let F : V →ₗ[ℂ] (↥s → ℂ) :=
    { toFun := fun v i => v.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective F := by
    intro v w heq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hsep _ (V.sub_mem v.property w.property)
    intro i hmem
    exact sub_eq_zero.mpr (congrFun heq ⟨i,hmem⟩)
  have hsum (y : ↥s → ℂ) : (∑ i, y i • b i) ∈ V :=
    V.sum_mem (fun i _ => V.smul_mem _ (hb i))
  have hr (y : ↥s → ℂ) : F ⟨∑ i, y i • b i,hsum y⟩ = y := by
    funext j
    change (∑ i, y i • b i) j.val = y j
    simp [he]
  have hbi : Function.Bijective F := ⟨hi,fun y => ⟨_,hr y⟩⟩
  have hs : s.card = d := by
    have hdim := (LinearEquiv.ofBijective F hbi).finrank_eq
    rw [hd,finrank_pi,Fintype.card_coe] at hdim
    exact hdim.symm
  refine ⟨⟨s,hs⟩,fun i r => b i r.val,?_,?_⟩
  · intro i
    exact (graphVector_eq s b he i).symm ▸ hb i
  · intro v hv
    have hvec := congrArg Subtype.val (hi (hr (F ⟨v,hv⟩)))
    change v = ∑ i : ↥s, v i.val • graphVector s (fun i r => b i r.val) i
    simp only [graphVector_eq s b he]
    exact hvec.symm

variable {K M N x y : ℕ}

abbrev LinkIndex (K : ℕ) := Σ j : Fin K, {i : Fin K // i ≠ j}
abbrev Columns (M N : ℕ) := Fin M → Fin N → ℂ
abbrev LinkData (K M N : ℕ) := LinkIndex K → Columns M N

def linkMap (H : Columns M N) : (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun v := ∑ i, v i • H i
  map_add' v w := by simp [add_smul,sum_add_distrib]
  map_smul' c v := by simp [mul_smul,smul_sum]

theorem linkMap_single (H : Columns M N) (i : Fin M) (z : ℂ) :
    linkMap H (Pi.single i z) = z • H i := by
  change ∑ a, (Pi.single i z : Fin M → ℂ) a • H a = _
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Free entries at one link, consisting of the columns outside the
transmit pivots and the receive pivot coordinates on the graph basis. -/
abbrev FreeEntries (s : Finset (Fin M)) (t : Finset (Fin N)) :=
  (↥(sᶜ) → Fin N → ℂ) × (↥s → ↥t → ℂ)

def chartLink (s : Finset (Fin M)) (t : Finset (Fin N))
    (A : ↥s → ↥(sᶜ) → ℂ) (B : ↥t → ↥(tᶜ) → ℂ) (F : FreeEntries s t) :
    Columns M N := fun i =>
  if hi : i ∈ s then
    (∑ j : ↥t, F.2 ⟨i,hi⟩ j • graphVector t B j) -
      ∑ r : ↥(sᶜ), A ⟨i,hi⟩ r • F.1 r
  else F.1 ⟨i,mem_compl.mpr hi⟩

theorem chartLink_covers (s : Finset (Fin M)) (t : Finset (Fin N))
    (A : ↥s → ↥(sᶜ) → ℂ) (B : ↥t → ↥(tᶜ) → ℂ) (H : Columns M N)
    (h : ∀ i : ↥s, linkMap H (graphVector s A i) =
      ∑ j : ↥t, linkMap H (graphVector s A i) j.val • graphVector t B j) :
    ∃ F, chartLink s t A B F = H := by
  refine ⟨⟨fun r => H r.val, fun i j => linkMap H (graphVector s A i) j.val⟩,?_⟩
  funext i
  unfold chartLink
  split
  · rename_i hi
    rw [← h ⟨i,hi⟩,graphVector,map_add,map_sum]
    simp only [linkMap_single,one_smul,add_sub_cancel_right]
  · rfl

abbrev Charts (K M N x y : ℕ) :=
  (Fin K → Pivot M x) × (Fin K → Pivot N y)

abbrev ChartData (s : Charts K M N x y) :=
  (∀ i, ↥(s.1 i).val → ↥((s.1 i).valᶜ) → ℂ) ×
  (∀ j, ↥(s.2 j).val → ↥((s.2 j).valᶜ) → ℂ) ×
  (∀ l : LinkIndex K, FreeEntries (s.1 l.2.val).val (s.2 l.1).val)

def chart (s : Charts K M N x y) (u : ChartData s) : LinkData K M N := fun l =>
  chartLink _ _ (u.1 l.2.val) (u.2.1 l.1) (u.2.2 l)

/-- Universal attainability forces the finite union of graph charts to
cover the entire space of cross-link coefficients. -/
theorem chart_cover {p : DimensionPair M N} (hp : Attainable K M N p)
    (H : LinkData K M N) : ∃ s : Charts K M N p.1.val p.2.val, H ∈ Set.range (chart s) := by
  let G : CrossLink K M N := fun j i => if h : i ≠ j then linkMap (H ⟨j,i,h⟩) else 0
  obtain ⟨V,W,hV,hW,hmap⟩ := hp G
  choose s A hv _ using fun i => graph_chart (V i) (hV i)
  choose t B _ hw using fun j => graph_chart (W j) (hW j)
  have hh (l : LinkIndex K) (i : ↥(s l.2.val).val) :
      linkMap (H l) (graphVector _ (A l.2.val) i) ∈ W l.1 := by
    have h := hmap l.2.val l.1 l.2.property (Submodule.mem_map.mpr
      ⟨_,hv l.2.val i,rfl⟩)
    simpa [G,l.2.property] using h
  choose F hF using fun l : LinkIndex K =>
    chartLink_covers _ _ (A l.2.val) (B l.1) (H l) (fun i => hw _ _ (hh l i))
  exact ⟨(s,t),⟨A,B,F⟩,funext hF⟩

theorem linkIndex_card (K : ℕ) : Fintype.card (LinkIndex K) = K*(K-1) := by
  have h (j : Fin K) : Fintype.card {i : Fin K // i ≠ j} = K-1 := by
    rw [Fintype.card_subtype_compl (fun i : Fin K => i = j),Fintype.card_subtype_eq,
      Fintype.card_fin]
  simp [LinkIndex,Fintype.card_sigma,h]

theorem link_dimension (K M N : ℕ) :
    finrank ℂ (LinkData K M N) = K*(K-1)*(M*N) := by
  simp only [LinkData,Columns,finrank_pi_fintype,Module.finrank_self,
    sum_const,card_univ,Fintype.card_fin,linkIndex_card,smul_eq_mul,mul_one]

theorem chart_dimension (s : Charts K M N x y) :
    finrank ℂ (ChartData s) =
      K*(x*(M-x)) + (K*(y*(N-y)) + K*(K-1)*((M-x)*N + x*y)) := by
  have hs (i : Fin K) : (s.1 i).val.card = x := (s.1 i).property
  have ht (j : Fin K) : (s.2 j).val.card = y := (s.2 j).property
  simp only [ChartData,FreeEntries,finrank_prod,finrank_pi_fintype,Module.finrank_self,
    sum_const,card_univ,Fintype.card_fin,linkIndex_card,Fintype.card_coe,
    card_compl,hs,ht,smul_eq_mul,mul_one]

run_cmd do
  for result in #[``pivot_vectors, ``graphVector_eq, ``graph_chart, ``linkMap_single, ``chartLink_covers, ``chart_cover, ``linkIndex_card, ``link_dimension, ``chart_dimension] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof

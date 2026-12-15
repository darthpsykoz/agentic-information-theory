import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeBasics
import Mathlib.Order.Interval.Set.Monotone

/-! The dimension functional on the configuration lattice in Lemma 2. -/

open scoped BigOperators
open Module

namespace InfoTheory.PaperProofs.MimoIcConstantDof

variable {K M N : ℕ}

/-- Transmit and receive subspaces satisfying all off-diagonal cross-link containments. -/
structure Configuration (H : CrossLink K M N) where
  V : Fin K → Submodule ℂ (Fin M → ℂ)
  W : Fin K → Submodule ℂ (Fin N → ℂ)
  feasible : ∀ i j, i ≠ j → (V i).map (H j i) ≤ W j

namespace Configuration

variable {H : CrossLink K M N}

/-- The componentwise order on configurations. -/
def Included (C D : Configuration H) : Prop :=
  (∀ i, C.V i ≤ D.V i) ∧ (∀ j, C.W j ≤ D.W j)

/-- The componentwise sum of two configurations. -/
def join (C D : Configuration H) : Configuration H where
  V i := C.V i ⊔ D.V i
  W j := C.W j ⊔ D.W j
  feasible i j hij := by
    rw [Submodule.map_sup]
    exact sup_le_sup (C.feasible i j hij) (D.feasible i j hij)

/-- The componentwise intersection of two configurations. -/
def meet (C D : Configuration H) : Configuration H where
  V i := C.V i ⊓ D.V i
  W j := C.W j ⊓ D.W j
  feasible i j hij :=
    le_inf ((Submodule.map_mono inf_le_left).trans (C.feasible i j hij))
      ((Submodule.map_mono inf_le_right).trans (D.feasible i j hij))

private def zero (H : CrossLink K M N) : Configuration H where
  V _ := ⊥
  W _ := ⊥
  feasible _ _ _ := by simp

/-- The span of all off-diagonal images of the transmit tuple at receiver j. -/
def interference (H : CrossLink K M N) (V : Fin K → Submodule ℂ (Fin M → ℂ))
    (j : Fin K) : Submodule ℂ (Fin N → ℂ) :=
  ⨆ i : {i : Fin K // i ≠ j}, (V i).map (H j i)

private theorem interference_mono {V V' : Fin K → Submodule ℂ (Fin M → ℂ)}
    (h : ∀ i, V i ≤ V' i) (j : Fin K) :
    interference H V j ≤ interference H V' j :=
  iSup_mono fun i => Submodule.map_mono (h i)

theorem interference_le (C : Configuration H) (j : Fin K) :
    interference H C.V j ≤ C.W j :=
  iSup_le fun i => C.feasible i j i.property

private def tighten (C : Configuration H) : Configuration H where
  V := C.V
  W := interference H C.V
  feasible i j hij := le_iSup (fun u : {u : Fin K // u ≠ j} => (C.V u).map (H j u)) ⟨i, hij⟩

noncomputable def transmitDim (C : Configuration H) : ℝ :=
  ∑ i, (finrank ℂ (C.V i) : ℝ)

noncomputable def receiveDim (C : Configuration H) : ℝ :=
  ∑ j, (finrank ℂ (C.W j) : ℝ)

/-- The real-valued dimension functional of the paper. -/
noncomputable def functional (s : ℝ) (C : Configuration H) : ℝ :=
  C.receiveDim - s * C.transmitDim

def Minimizes (s : ℝ) (C : Configuration H) : Prop :=
  ∀ D : Configuration H, C.functional s ≤ D.functional s

private theorem sum_finrank_modular {n : ℕ}
    (P Q : Fin K → Submodule ℂ (Fin n → ℂ)) :
    (∑ i, (finrank ℂ ↥(P i ⊔ Q i : Submodule ℂ (Fin n → ℂ)) : ℝ)) + (∑ i, (finrank ℂ ↥(P i ⊓ Q i : Submodule ℂ (Fin n → ℂ)) : ℝ)) =
      (∑ i, (finrank ℂ (P i) : ℝ)) + (∑ i, (finrank ℂ (Q i) : ℝ)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (P i) (Q i)

/-- Modularity holds on the full set of configurations at every real slope. -/
theorem functional_modular (s : ℝ) (C D : Configuration H) :
    (C.join D).functional s + (C.meet D).functional s = C.functional s + D.functional s := by
  have hV := sum_finrank_modular C.V D.V
  have hW := sum_finrank_modular C.W D.W
  change (C.join D).transmitDim + (C.meet D).transmitDim = C.transmitDim + D.transmitDim at hV
  change (C.join D).receiveDim + (C.meet D).receiveDim = C.receiveDim + D.receiveDim at hW
  unfold functional
  linarith [congrArg (fun x : ℝ => s * x) hV]

private theorem sum_finrank_mono {n : ℕ}
    {P Q : Fin K → Submodule ℂ (Fin n → ℂ)} (h : ∀ i, P i ≤ Q i) :
    (∑ i, (finrank ℂ (P i) : ℝ)) ≤ ∑ i, (finrank ℂ (Q i) : ℝ) :=
  Finset.sum_le_sum fun i _ => by exact_mod_cast Submodule.finrank_mono (h i)

private theorem sum_finrank_strict {n : ℕ}
    {P Q : Fin K → Submodule ℂ (Fin n → ℂ)} (h : ∀ i, P i ≤ Q i)
    {i : Fin K} (hi : P i < Q i) :
    (∑ i, (finrank ℂ (P i) : ℝ)) < ∑ i, (finrank ℂ (Q i) : ℝ) :=
  Finset.sum_lt_sum (fun j _ => by exact_mod_cast Submodule.finrank_mono (h j))
    ⟨i, Finset.mem_univ i, by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hi⟩

/-- Every minimizing configuration uses exactly the interference span at every receiver. -/
theorem minimizes_receive (C : Configuration H) {s : ℝ} (hC : C.Minimizes s) (j : Fin K) :
    C.W j = interference H C.V j := by
  apply le_antisymm _ (C.interference_le j)
  by_contra hn
  have hlt : (C.tighten).receiveDim < C.receiveDim :=
    sum_finrank_strict C.interference_le (lt_of_le_not_ge (C.interference_le j) hn)
  have hm := hC C.tighten
  change C.receiveDim - s * C.transmitDim ≤ (C.tighten).receiveDim - s * C.transmitDim at hm
  linarith

/-- Every minimizer at the smaller slope is included in every minimizer at the larger slope. -/
theorem minimizes_nested {C D : Configuration H} {s t : ℝ} (hst : s < t)
    (hC : C.Minimizes s) (hD : D.Minimizes t) : C.Included D := by
  have hmC := hC (C.meet D)
  have hmD := hD (C.join D)
  have hmod := functional_modular s C D
  have hchange (E : Configuration H) : E.functional t =
      E.functional s - (t - s) * E.transmitDim := by unfold functional; ring
  rw [hchange D, hchange (C.join D)] at hmD
  have hnonpos : (t-s) * ((C.join D).transmitDim - D.transmitDim) ≤ 0 := by
    linarith
  have hV (i : Fin K) : C.V i ≤ D.V i := by
    by_contra hn
    have hle (j : Fin K) : D.V j ≤ (C.join D).V j := le_sup_right
    have hlt : D.V i < (C.join D).V i := by
      refine lt_of_le_not_ge (hle i) ?_
      exact fun h => hn (le_sup_left.trans h)
    have hdim : D.transmitDim < (C.join D).transmitDim := sum_finrank_strict hle hlt
    exact (not_lt_of_ge hnonpos) (mul_pos (sub_pos.mpr hst) (sub_pos.mpr hdim))
  refine ⟨hV, fun j => ?_⟩
  rw [C.minimizes_receive hC, D.minimizes_receive hD]
  exact interference_mono hV j

private noncomputable def dimensionTuple (C : Configuration H) :
    (Fin K → Fin (M+1)) × (Fin K → Fin (N+1)) :=
  (fun i => ⟨finrank ℂ (C.V i), Nat.lt_succ_of_le (by simpa using Submodule.finrank_le (C.V i))⟩,
   fun j => ⟨finrank ℂ (C.W j), Nat.lt_succ_of_le (by simpa using Submodule.finrank_le (C.W j))⟩)

private noncomputable def tupleValue (s : ℝ)
    (p : (Fin K → Fin (M+1)) × (Fin K → Fin (N+1))) : ℝ :=
  (∑ j, (p.2 j : ℝ)) - s * ∑ i, (p.1 i : ℝ)

private theorem exists_minimizer (H : CrossLink K M N) (s : ℝ) :
    ∃ C : Configuration H, C.Minimizes s := by
  let tuples := Set.range (dimensionTuple (H := H))
  have hne : tuples.Nonempty := ⟨_, ⟨zero H, rfl⟩⟩
  obtain ⟨p, ⟨C, hp⟩, hC⟩ := Set.exists_min_image tuples (tupleValue s) (Set.toFinite _) hne
  refine ⟨C, fun D => ?_⟩
  change tupleValue s (dimensionTuple C) ≤ tupleValue s (dimensionTuple D)
  rw [hp]
  exact hC _ ⟨D, rfl⟩

private theorem join_minimizes {C D : Configuration H} {s : ℝ}
    (hC : C.Minimizes s) (hD : D.Minimizes s) : (C.join D).Minimizes s := by
  intro E
  have hc := hC E
  have hm := hD (C.meet D)
  linarith [functional_modular s C D]

/-- The minimizing configurations have a largest member. -/
theorem exists_largest_minimizer (H : CrossLink K M N) (s : ℝ) :
    ∃ C : Configuration H, C.Minimizes s ∧ ∀ D : Configuration H, D.Minimizes s → D.Included C := by
  obtain ⟨Z, hZ⟩ := exists_minimizer H s
  let tuples := dimensionTuple '' {C : Configuration H | C.Minimizes s}
  let total (p : (Fin K → Fin (M+1)) × (Fin K → Fin (N+1))) : ℝ :=
    (∑ i, (p.1 i : ℝ)) + ∑ j, (p.2 j : ℝ)
  obtain ⟨_, ⟨C, hC, rfl⟩, hmax⟩ := Set.exists_max_image tuples total (Set.toFinite _)
    ⟨_, ⟨Z, hZ, rfl⟩⟩
  have hCc : C.Minimizes s := hC
  refine ⟨C, hCc, fun D hD => ?_⟩
  let E := C.join D
  have hEm : E.Minimizes s := join_minimizes hCc hD
  have hle : E.transmitDim + E.receiveDim ≤ C.transmitDim + C.receiveDim :=
    hmax (dimensionTuple E) ⟨E, hEm, rfl⟩
  have hV (i : Fin K) : C.V i ≤ E.V i := le_sup_left
  have hW (j : Fin K) : C.W j ≤ E.W j := le_sup_left
  have hv : C.transmitDim ≤ E.transmitDim := sum_finrank_mono hV
  have hw : C.receiveDim ≤ E.receiveDim := sum_finrank_mono hW
  refine ⟨fun i => ?_, fun j => ?_⟩
  · by_contra hn
    have hlt : C.V i < E.V i := lt_of_le_not_ge (hV i) fun h => hn (le_sup_right.trans h)
    have hd : C.transmitDim < E.transmitDim := sum_finrank_strict hV hlt
    linarith
  · by_contra hn
    have hlt : C.W j < E.W j := lt_of_le_not_ge (hW j) fun h => hn (le_sup_right.trans h)
    have hd : C.receiveDim < E.receiveDim := sum_finrank_strict hW hlt
    linarith


/-- The fixed-channel consequence of Lemma 1(1): every feasible dimension tuple
is feasible at every cross-link array. -/
def UniversalTuples (H : CrossLink K M N) : Prop :=
  ∀ (C : Configuration H) (G : CrossLink K M N), ∃ D : Configuration G,
    (∀ i, finrank ℂ (D.V i) = finrank ℂ (C.V i)) ∧
      (∀ j, finrank ℂ (D.W j) = finrank ℂ (C.W j))


/-- The feasible dimension-tuple set Fτ from Lemma 1, for the supplied transmit
and receive sizes. -/
def feasibleCrossLinks (v w : Fin K → ℕ) : Set (CrossLink K M N) :=
  {H | ∃ C : Configuration H, (∀ i, finrank ℂ (C.V i) = v i) ∧
    (∀ j, finrank ℂ (C.W j) = w j)}

/-- The exceptional set Z is the union of the nonuniversal Fτ. Only tuples
within the ambient dimension bounds can contribute nonempty sets. -/
def exceptionalCrossLinks (K M N : ℕ) : Set (CrossLink K M N) :=
  {H | ∃ v w : Fin K → ℕ, H ∈ feasibleCrossLinks v w ∧
    feasibleCrossLinks (M := M) (N := N) v w ≠ Set.univ}

theorem universalTuples_of_not_mem_exceptional (hH : H ∉ exceptionalCrossLinks K M N) :
    UniversalTuples H := by
  intro C G
  let v (i : Fin K) := finrank ℂ (C.V i)
  let w (j : Fin K) := finrank ℂ (C.W j)
  have he : (feasibleCrossLinks v w : Set (CrossLink K M N)) = Set.univ := by
    by_contra hn
    exact hH ⟨v, w, ⟨C, fun _ => rfl, fun _ => rfl⟩, hn⟩
  have hG : G ∈ feasibleCrossLinks v w := he.symm ▸ Set.mem_univ G
  exact hG

/-- A configuration with common transmit and receive dimensions given by p. -/
def Uniform (C : Configuration H) (p : DimensionPair M N) : Prop :=
  (∀ i, finrank ℂ (C.V i) = p.1.val) ∧ (∀ j, finrank ℂ (C.W j) = p.2.val)

theorem exists_permuted_configuration (hH : UniversalTuples H) (C : Configuration H)
    (σ : Equiv.Perm (Fin K)) :
    ∃ D : Configuration H,
      (∀ i, finrank ℂ (D.V i) = finrank ℂ (C.V (σ i))) ∧
        (∀ j, finrank ℂ (D.W j) = finrank ℂ (C.W (σ j))) := by
  let G : CrossLink K M N := fun j i => H (σ.symm j) (σ.symm i)
  obtain ⟨C', hV, hW⟩ := hH C G
  have hmap (i j : Fin K) (hij : i ≠ j) :
      (C'.V (σ i)).map (H j i) ≤ C'.W (σ j) := by
    simpa [G] using C'.feasible (σ i) (σ j) (σ.injective.ne hij)
  exact ⟨⟨fun i => C'.V (σ i), fun j => C'.W (σ j), hmap⟩,
    fun i => hV (σ i), fun j => hW (σ j)⟩

private theorem uniform_value {p : DimensionPair M N} {C : Configuration H}
    (hC : C.Uniform p) (s : ℝ) :
    C.functional s = K * ((p.2.val : ℝ) - s * (p.1.val : ℝ)) := by
  simp [functional, transmitDim, receiveDim, hC.1, hC.2, Finset.sum_const, nsmul_eq_mul]
  ring

theorem exists_uniform_configuration {p : DimensionPair M N}
    (hp : Attainable K M N p) (H : CrossLink K M N) :
    ∃ C : Configuration H, C.Uniform p := by
  obtain ⟨V, W, hV, hW, hVW⟩ := hp H
  exact ⟨⟨V, W, hVW⟩, hV, hW⟩

theorem uniform_attainable {p : DimensionPair M N} {C : Configuration H}
    (hH : UniversalTuples H) (hC : C.Uniform p) : Attainable K M N p := by
  intro G
  obtain ⟨D, hV, hW⟩ := hH C G
  exact ⟨D.V, D.W, fun i => (hV i).trans (hC.1 i), fun j => (hW j).trans (hC.2 j), D.feasible⟩

/-- With the generic dimension-tuple property, the largest minimizer is uniform. -/
theorem largest_minimizer_uniform (hK : 0 < K) (hH : UniversalTuples H)
    {s : ℝ} {C : Configuration H} (hC : C.Minimizes s)
    (hmax : ∀ D : Configuration H, D.Minimizes s → D.Included C) :
    ∃ p : DimensionPair M N, Attainable K M N p ∧ C.Uniform p := by
  classical
  have hle (i j : Fin K) :
      finrank ℂ (C.V i) ≤ finrank ℂ (C.V j) ∧
      finrank ℂ (C.W i) ≤ finrank ℂ (C.W j) := by
    let σ := Equiv.swap i j
    obtain ⟨D, hV, hW⟩ := exists_permuted_configuration hH C σ
    have hp (f : Fin K → ℝ) : (∑ a, f (σ a)) = ∑ a, f a := Equiv.sum_comp σ f
    have hv : D.transmitDim = C.transmitDim := by
      unfold transmitDim
      simp_rw [hV]
      exact hp (fun i => (finrank ℂ (C.V i) : ℝ))
    have hw : D.receiveDim = C.receiveDim := by
      unfold receiveDim
      simp_rw [hW]
      exact hp (fun j => (finrank ℂ (C.W j) : ℝ))
    have hd : D.Minimizes s := by
      intro E
      have hCE := hC E
      simpa only [functional, hv, hw] using hCE
    have hiV := Submodule.finrank_mono ((hmax D hd).1 j)
    have hiW := Submodule.finrank_mono ((hmax D hd).2 j)
    have hσ : σ j = i := Equiv.swap_apply_right i j
    rw [hV, hσ] at hiV
    rw [hW, hσ] at hiW
    exact ⟨hiV, hiW⟩
  let j : Fin K := ⟨0, hK⟩
  let p : DimensionPair M N := (C.dimensionTuple.1 j, C.dimensionTuple.2 j)
  have hp : C.Uniform p :=
    ⟨fun i => le_antisymm (hle i j).1 (hle j i).1,
      fun i => le_antisymm (hle i j).2 (hle j i).2⟩
  exact ⟨p, uniform_attainable hH hp, hp⟩

/-- A supporting line at an attainable pair makes every uniform configuration
with those dimensions a minimizer among all configurations, including nonuniform ones. -/
theorem uniform_minimizes_of_support (hK : 0 < K) (hH : UniversalTuples H)
    {p : DimensionPair M N} {s : ℝ} {C : Configuration H}
    (hC : C.Uniform p)
    (hs : ∀ q : DimensionPair M N, Attainable K M N q →
      (p.2.val : ℝ) - s * p.1.val ≤ (q.2.val : ℝ) - s * q.1.val) :
    C.Minimizes s := by
  obtain ⟨D, hd, hdmax⟩ := exists_largest_minimizer H s
  obtain ⟨q, hq, hdq⟩ := largest_minimizer_uniform hK hH hd hdmax
  intro E
  refine le_trans ?_ (hd E)
  rw [uniform_value hC, uniform_value hdq]
  exact mul_le_mul_of_nonneg_left (hs q hq) (by positivity)

/-- A strictly supporting line picks out the corresponding uniform dimensions
for the largest minimizing configuration. -/
theorem exists_minimizer_of_strict_support (hK : 0 < K) (hH : UniversalTuples H)
    {p : DimensionPair M N} {s : ℝ} (hp : Attainable K M N p)
    (hs : ∀ q : DimensionPair M N, Attainable K M N q → q ≠ p →
      (p.2.val : ℝ) - s * p.1.val < (q.2.val : ℝ) - s * q.1.val) :
    ∃ C : Configuration H, C.Uniform p ∧ C.Minimizes s := by
  obtain ⟨D, hd, hdmax⟩ := exists_largest_minimizer H s
  obtain ⟨q, hq, hdq⟩ := largest_minimizer_uniform hK hH hd hdmax
  obtain ⟨C, hc⟩ := exists_uniform_configuration hp H
  have hqp : q = p := by
    by_contra hn
    have hlt := hs q hq hn
    have hm := hd C
    rw [uniform_value hdq, uniform_value hc] at hm
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_left hlt hK')
  exact ⟨D, hqp ▸ hdq, hd⟩


/-- The slope between two distinct abscissas of the dimension grid. -/
noncomputable def edgeSlope (p q : DimensionPair M N) : ℝ :=
  ((q.2.val : ℝ) - p.2.val) / ((q.1.val : ℝ) - p.1.val)

private theorem equal_edge_values {p q : DimensionPair M N} (hx : p.1 < q.1) :
    (p.2.val : ℝ) - edgeSlope p q * p.1.val =
      (q.2.val : ℝ) - edgeSlope p q * q.1.val := by
  have hx' : (p.1.val : ℝ) < q.1.val := by exact_mod_cast hx
  have h := div_mul_cancel₀ ((q.2.val : ℝ) - p.2.val) (sub_pos.mpr hx').ne'
  change edgeSlope p q * ((q.1.val : ℝ) - p.1.val) = _ at h
  linarith

/-- The flag construction in Lemma 2 from universal feasibility of the fixed
channel's dimension tuples and supporting lines at the supplied hull vertices.
The family is specified on indices 0 through L. -/
theorem hull_flag_of_support (hK : 0 < K) (hH : UniversalTuples H) {L : ℕ}
    (p : ℕ → DimensionPair M N) (t : ℕ → ℝ)
    (hstart : p 0 = origin M N) (hend : (p L).1 = Fin.last M)
    (hAtt : ∀ i ≤ L, Attainable K M N (p i))
    (hx : ∀ i < L, (p i).1 < (p (i+1)).1)
    (ht : ∀ i j, i < j → j ≤ L → t i < t j)
    (hvertex : ∀ i ≤ L, ∀ q : DimensionPair M N, Attainable K M N q → q ≠ p i →
      ((p i).2.val : ℝ) - t i * (p i).1.val < (q.2.val : ℝ) - t i * q.1.val)
    (hedge : ∀ i < L, ∀ q : DimensionPair M N, Attainable K M N q →
      ((p i).2.val : ℝ) - edgeSlope (p i) (p (i+1)) * (p i).1.val ≤
        (q.2.val : ℝ) - edgeSlope (p i) (p (i+1)) * q.1.val) :
    ∃ C : ℕ → Configuration H,
      (∀ i ≤ L, (C i).Uniform (p i)) ∧
      (∀ i j, i < j → j ≤ L → (C i).Included (C j)) ∧
      (∀ i, (C 0).V i = ⊥ ∧ (C L).V i = ⊤) ∧
      (∀ i ≤ L, ∀ j, (C i).W j = interference H (C i).V j) ∧
      (∀ j, (C L).W j = ⨆ i : {i : Fin K // i ≠ j}, LinearMap.range (H j i)) ∧
      ∀ i < L, let s := edgeSlope (p i) (p (i+1))
        (C i).Minimizes s ∧ (C (i+1)).Minimizes s ∧
          (C i).functional s = K * (((p i).2.val : ℝ) - s * (p i).1.val) := by
  classical
  have hex (i : ℕ) (hi : i ≤ L) := exists_minimizer_of_strict_support hK hH
    (hAtt i hi) (hvertex i hi)
  let C (i : ℕ) : Configuration H := if hi : i ≤ L then (hex i hi).choose else zero H
  have hC (i : ℕ) (hi : i ≤ L) : (C i).Uniform (p i) ∧ (C i).Minimizes (t i) := by
    simpa only [C, dite_eq_left hi] using (hex i hi).choose_spec
  have htop (i : Fin K) : (C L).V i = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [hend] using (hC L le_rfl).1.1 i
  have hW (i : ℕ) (hi : i ≤ L) (j : Fin K) : (C i).W j = interference H (C i).V j :=
    (C i).minimizes_receive (hC i hi).2 j
  refine ⟨C, fun i hi => (hC i hi).1, fun i j hij hj => ?_,
    fun i => ⟨?_, htop i⟩, hW, fun j => ?_, fun i hi => ?_⟩
  · exact minimizes_nested (ht i j hij hj) (hC i (hij.le.trans hj)).2 (hC j hj).2
  · apply Submodule.finrank_eq_zero.mp
    simpa [hstart, origin] using (hC 0 (Nat.zero_le L)).1.1 i
  · simp [hW L le_rfl, interference, htop, Submodule.map_top]
  · let s := edgeSlope (p i) (p (i+1))
    have hu := (hC i hi.le).1
    have hu' := (hC (i+1) (by omega)).1
    have he := equal_edge_values (hx i hi)
    refine ⟨uniform_minimizes_of_support hK hH hu (hedge i hi),
      uniform_minimizes_of_support hK hH hu' (fun q hq => ?_), uniform_value hu s⟩
    rw [← he]
    exact hedge i hi q hq


private theorem convex_edge_support {f : ℝ → ℝ} {S : Set ℝ} (hf : ConvexOn ℝ S f)
    {a b z : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hz : z ∈ S) (hab : a < b)
    (hline : ∀ x ∈ Set.Icc a b, f x = f a + ((f b - f a) / (b-a)) * (x-a)) :
    f a + ((f b - f a) / (b-a)) * (z-a) ≤ f z := by
  by_cases hza : z < a
  · have h := hf.slope_mono_adjacent hz hb hza hab
    have h' := (div_le_iff₀ (sub_pos.mpr hza)).mp h
    linarith only [h']
  · by_cases hbz : b < z
    · have h := hf.slope_mono_adjacent ha hz hab hbz
      have h' := (le_div_iff₀ (sub_pos.mpr hbz)).mp h
      have he := div_mul_cancel₀ (f b - f a) (sub_pos.mpr hab).ne'
      linarith only [h', he]
    · exact (hline z ⟨le_of_not_gt hza, le_of_not_gt hbz⟩).ge

/-- Lemma 2's flag, given the fixed channel's generic feasibility property.
The vertices are represented by their ordered grid points, affine edges on the
paper's lower envelope, and the strict ordering of the edge slopes. -/
theorem hull_flag (hK : 2 ≤ K) (hM : 0 < M)
    (hH : H ∉ exceptionalCrossLinks K M N) {L : ℕ}
    (p : ℕ → DimensionPair M N) (hL : 0 < L)
    (hstart : p 0 = origin M N)
    (hend : p L = (Fin.last M, ⟨min N ((K-1)*M), by omega⟩))
    (hgraph : ∀ i ≤ L, envelope K M N (p i).1.val = (p i).2.val)
    (hx : ∀ i < L, (p i).1 < (p (i+1)).1)
    (hedges : ∀ i < L, ∀ z ∈ Set.Icc ((p i).1.val : ℝ) ((p (i+1)).1.val : ℝ),
      envelope K M N z = (p i).2.val + edgeSlope (p i) (p (i+1)) * (z - (p i).1.val))
    (hslopes : ∀ i, i+1 < L → edgeSlope (p i) (p (i+1)) < edgeSlope (p (i+1)) (p (i+2))) :
    ∃ C : ℕ → Configuration H,
      (∀ i ≤ L, (C i).Uniform (p i)) ∧
      (∀ i j, i < j → j ≤ L → (C i).Included (C j)) ∧
      (∀ i, (C 0).V i = ⊥ ∧ (C L).V i = ⊤) ∧
      (∀ i ≤ L, ∀ j, (C i).W j = interference H (C i).V j) ∧
      (∀ j, (C L).W j = ⨆ i : {i : Fin K // i ≠ j}, LinearMap.range (H j i)) ∧
      ∀ i < L, let s := edgeSlope (p i) (p (i+1))
        (C i).Minimizes s ∧ (C (i+1)).Minimizes s ∧
          (C i).functional s = K * (((p i).2.val : ℝ) - s * (p i).1.val) := by
  let s (i : ℕ) := edgeSlope (p i) (p (i+1))
  let t (i : ℕ) := if i = 0 then s 0 - 1 else
    if i = L then s (i-1) + 1 else (s (i-1) + s i) / 2
  have hleft (i : ℕ) (hi : i < L) : t i < s i := by
    by_cases hzero : i = 0
    · subst i
      simp [t]
    · have hprev : s (i-1) < s i := by
        have hn : i-1+1 = i := by omega
        have hn' : i-1+2 = i+1 := by omega
        have he := hslopes (i-1) (by omega)
        rw [hn, hn'] at he
        simpa only [s, hn] using he
      simp [t, hzero, hi.ne]
      linarith
  have hright (i : ℕ) (hi : i < L) : s i < t (i+1) := by
    by_cases hlast : i+1 = L
    · have hn : i+1 ≠ 0 := by omega
      simp only [t, ite_eq_right hn, ite_eq_left hlast, Nat.add_sub_cancel]
      linarith
    · have hnext : s i < s (i+1) := hslopes i (by omega)
      simp [t, hlast]
      linarith
  have ht : StrictMonoOn t (Set.Iic L) := strictMonoOn_Iic_of_lt_succ
    (fun i hi => by
      rw [Nat.succ_eq_succ, Nat.succ_eq_add_one]
      exact (hleft i hi).trans (hright i hi))
  have hs (i : ℕ) (hi : i < L) (q : DimensionPair M N) (hq : Attainable K M N q) :
      ((p i).2.val : ℝ) - s i * (p i).1.val ≤ (q.2.val : ℝ) - s i * q.1.val := by
    have h_ab : ((p i).1.val : ℝ) < (p (i+1)).1.val := by exact_mod_cast hx i hi
    have he := convex_edge_support (envelope_convex (K := K) (N := N) hM)
      (abscissa_in_interval (p i)) (abscissa_in_interval (p (i+1))) (abscissa_in_interval q) h_ab
      (by simpa only [hgraph i hi.le, hgraph (i+1) (by omega), edgeSlope] using hedges i hi)
    rw [hgraph i hi.le, hgraph (i+1) (by omega)] at he
    change ((p i).2.val : ℝ) + s i * ((q.1.val : ℝ) - (p i).1.val) ≤ _ at he
    linarith only [he, envelope_le_attainable hM hq]
  have hstrict (i : ℕ) (hi : i ≤ L) (q : DimensionPair M N)
      (hq : Attainable K M N q) (hne : q ≠ p i) :
      ((p i).2.val : ℝ) - t i * (p i).1.val < (q.2.val : ℝ) - t i * q.1.val := by
    rcases lt_trichotomy (q.1.val : ℝ) (p i).1.val with hlt | heq | hgt
    · have hi₀ : 0 < i := by
        by_contra hn
        have hz : i = 0 := by omega
        subst i
        have := (abscissa_in_interval q).1
        simp [hstart, origin] at hlt
        linarith
      have hni : i-1+1 = i := by omega
      have hsupport := hs (i-1) (by omega) q hq
      have he : ((p (i-1)).2.val : ℝ) - s (i-1) * (p (i-1)).1.val =
          ((p i).2.val : ℝ) - s (i-1) * (p i).1.val := by
        have he := equal_edge_values (hx (i-1) (by omega))
        change _ - s (i-1) * _ = _ - s (i-1) * _ at he
        simpa only [hni] using he
      rw [he] at hsupport
      have hsr : s (i-1) < t i := by simpa only [hni] using hright (i-1) (by omega)
      have hd := mul_pos (sub_pos.mpr hsr) (sub_pos.mpr hlt)
      linarith only [hsupport, hd]
    · have hle : ((p i).2.val : ℝ) ≤ q.2.val := by
        rw [← hgraph i hi, ← heq]
        exact envelope_le_attainable hM hq
      have hpx : q.1 = (p i).1 := Fin.ext (by exact_mod_cast heq)
      have hne_y : (q.2.val : ℝ) ≠ (p i).2.val := by
        intro hy
        exact hne (Prod.ext hpx (Fin.ext (by exact_mod_cast hy)))
      rw [heq]
      exact sub_lt_sub_right (lt_of_le_of_ne hle hne_y.symm) _
    · have hiL : i < L := by
        by_contra hn
        have he : i = L := by omega
        subst i
        have hb : (q.1.val : ℝ) ≤ M := (abscissa_in_interval q).2
        have hg : (M : ℝ) < q.1.val := by simpa only [hend, Fin.val_last] using hgt
        exact (not_lt_of_ge hb) hg
      have he := hs i hiL q hq
      have hd := mul_pos (sub_pos.mpr (hleft i hiL)) (sub_pos.mpr hgt)
      linarith only [he, hd]

  have hAtt (i : ℕ) (hi : i ≤ L) : Attainable K M N (p i) := by
    by_contra hn
    obtain ⟨w, hw, hwzero, hwone, hwx, hwy⟩ :=
      envelope_minimum (K := K) (N := N) hM (abscissa_in_interval (p i))
    have hne : (∑ q, w q) ≠ 0 := by rw [hwone]; exact one_ne_zero
    obtain ⟨q, hqu, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    let val (q : DimensionPair M N) : ℝ := (q.2.val : ℝ) - t i * q.1.val
    have hcomp (q : DimensionPair M N) (hq : Attainable K M N q) : val (p i) < val q :=
      hstrict i hi q hq (fun he => hn (he ▸ hq))
    have hsum : (∑ q, w q * val (p i)) < ∑ q, w q * val q := by
      apply Finset.sum_lt_sum
      · intro a _
        by_cases ha : Attainable K M N a
        · exact mul_le_mul_of_nonneg_left (hcomp a ha).le (hw a)
        · simp [hwzero a ha]
      · have hqa : Attainable K M N q := by
          by_contra hq
          exact hqne (hwzero q hq)
        exact ⟨q, hqu, mul_lt_mul_of_pos_left (hcomp q hqa) (lt_of_le_of_ne (hw q) hqne.symm)⟩
    rw [← Finset.sum_mul, hwone, one_mul] at hsum
    have he (q : DimensionPair M N) :
        w q * val q = w q * q.2.val - t i * (w q * q.1.val) := by unfold val; ring
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    rw [hwx, hwy, hgraph i hi] at hsum
    exact (lt_irrefl (val (p i))) hsum
  exact hull_flag_of_support (by omega) (universalTuples_of_not_mem_exceptional hH)
    p t hstart (by simp [hend]) hAtt hx
    (fun i j hij hj => ht (hij.le.trans hj) hj hij) hstrict hs

run_cmd do
  for result in #[``exists_permuted_configuration, ``exists_uniform_configuration,
      ``uniform_attainable, ``hull_flag] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end Configuration
end InfoTheory.PaperProofs.MimoIcConstantDof

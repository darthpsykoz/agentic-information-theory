import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Basic.Complex.Basic

/-! Alignment configurations and their attainable endpoint dimensions. -/

open scoped BigOperators
open Module

namespace InfoTheory.PaperProofs.MimoIcConstantDof

abbrev DimensionPair (M N : ℕ) := Fin (M+1) × Fin (N+1)
abbrev CrossLink (K M N : ℕ) :=
  Fin K → Fin K → (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ)

/-- A dimension pair is attainable if uniform subspaces with that pair exist for
every cross-link array. Diagonal entries of the array are ignored. -/
def Attainable (K M N : ℕ) (p : DimensionPair M N) : Prop :=
  ∀ H : CrossLink K M N,
    ∃ (V : Fin K → Submodule ℂ (Fin M → ℂ)) (W : Fin K → Submodule ℂ (Fin N → ℂ)),
      (∀ i, finrank ℂ (V i) = p.1.val) ∧ (∀ j, finrank ℂ (W j) = p.2.val) ∧
        ∀ i j, i ≠ j → (V i).map (H j i) ≤ W j

def origin (M N : ℕ) : DimensionPair M N := (0, 0)
def full (M N : ℕ) : DimensionPair M N := (Fin.last M, Fin.last N)

theorem attainable_origin (K M N : ℕ) : Attainable K M N (origin M N) := by
  intro H
  refine ⟨fun _ => ⊥, fun _ => ⊥, ?_, ?_, fun i j _ => ?_⟩
  · simp [origin, finrank_bot]
  · simp [origin, finrank_bot]
  · simp

theorem attainable_full (K M N : ℕ) : Attainable K M N (full M N) := by
  intro H
  exact ⟨fun _ => ⊤, fun _ => ⊤, fun _ => by simp [full], fun _ => by simp [full],
    fun _ _ _ => le_top⟩

private abbrev OtherUsers {K : ℕ} (j : Fin K) := { i : Fin K // i ≠ j }

private def jointCrossMap {K M N : ℕ} (H : CrossLink K M N) (j : Fin K) :
    (OtherUsers j → Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
  LinearMap.lsum ℂ (fun _ : OtherUsers j => Fin M → ℂ) ℂ (fun i => H j i)

private theorem jointCrossMap_single {K M N : ℕ} (H : CrossLink K M N) (j : Fin K)
    (i : OtherUsers j) (v : Fin M → ℂ) :
    jointCrossMap H j (Pi.single i v) = H j i v :=
  LinearMap.lsum_piSingle ℂ _ ℂ _ _ _

private theorem otherUsers_finrank {K M : ℕ} (j : Fin K) :
    finrank ℂ (OtherUsers j → Fin M → ℂ) = (K - 1) * M := by
  rw [finrank_pi_fintype]
  simp only [finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [Fintype.card_subtype_compl (fun i : Fin K => i = j), Fintype.card_subtype_eq,
    Fintype.card_fin]
  simp

/-- Enlarge a subspace to any prescribed dimension between its rank and the ambient rank. -/
theorem exists_larger_subspace {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module.Finite ℂ E] {q : ℕ} (V : Submodule ℂ E)
    (hV : finrank ℂ V ≤ q) (hq : q ≤ finrank ℂ E) :
    ∃ W : Submodule ℂ E, V ≤ W ∧ finrank ℂ W = q := by
  induction q generalizing V with
  | zero =>
    exact ⟨V, le_rfl, Nat.le_zero.mp hV⟩
  | succ q ih =>
    by_cases h : finrank ℂ V = q + 1
    · exact ⟨V, le_rfl, h⟩
    have hV' : finrank ℂ V ≤ q := by omega
    obtain ⟨W, hVW, hW⟩ := ih V hV' (by omega)
    obtain ⟨v, hv⟩ := W.exists_of_finrank_lt (by omega)
    have hvW : v ∉ W := by simpa using hv (1 : ℂ) one_ne_zero
    refine ⟨W ⊔ Submodule.span ℂ {v}, hVW.trans le_sup_left, ?_⟩
    rw [Submodule.finrank_sup_span_singleton hvW, hW]

/-- With full receive space, every allowable transmit dimension is attainable. -/
theorem attainable_fullReceive (K M N : ℕ) (x : Fin (M+1)) :
    Attainable K M N (x, Fin.last N) := by
  obtain ⟨V, _, hV⟩ := exists_larger_subspace (⊥ : Submodule ℂ (Fin M → ℂ))
    (q := x.val) (by simp [finrank_bot]) (by simpa using Nat.le_of_lt_succ x.isLt)
  intro H
  exact ⟨fun _ => V, fun _ => ⊤, fun _ => hV, fun _ => by simp, fun _ _ _ => le_top⟩

/-- At full transmit dimension, the attainable receive dimensions are exactly
those at least the maximum rank of the joint cross links. -/
theorem attainable_fullTransmit_iff {K M N : ℕ} (hK : 1 ≤ K) (y : Fin (N+1)) :
    Attainable K M N (Fin.last M, y) ↔ min N ((K-1)*M) ≤ y.val := by
  classical
  let r := min N ((K-1)*M)
  constructor
  · intro h
    let j : Fin K := ⟨0, by omega⟩
    obtain ⟨e, he⟩ := (finrank_le_iff_exists_linearMap (R := ℂ)
      (M := Fin r → ℂ) (M' := OtherUsers j → Fin M → ℂ)).mp (by
        rw [otherUsers_finrank]
        simp [r])
    obtain ⟨a, ha⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
    obtain ⟨b, hb⟩ := (finrank_le_iff_exists_linearMap (R := ℂ)
      (M := Fin r → ℂ) (M' := Fin N → ℂ)).mp (by
        simp [r])
    let T := b.comp a
    let H : CrossLink K M N := fun _ i => if hi : i ≠ j then
      T.comp (LinearMap.single ℂ (fun _ : OtherUsers j => Fin M → ℂ) ⟨i, hi⟩) else 0
    obtain ⟨V, W, hV, hW, hmap⟩ := h H
    have hfull (i : Fin K) : V i = ⊤ := Submodule.eq_top_of_finrank_eq (by
      simpa using hV i)
    have hT (u : OtherUsers j → Fin M → ℂ) : T u ∈ W j := by
      rw [← Finset.univ_sum_single u, map_sum]
      apply Submodule.sum_mem
      intro i _
      have hi := hmap i.val j i.prop (Submodule.mem_map_of_mem (p := V i.val)
        (f := H j i.val) (r := u i) (by simp [hfull]))
      simpa [H, i.prop] using hi
    have hle : LinearMap.range b ≤ W j := by
      rintro _ ⟨z, rfl⟩
      have hz : a (e z) = z := DFunLike.congr_fun ha z
      simpa [T, hz] using hT (e z)
    have hdim := Submodule.finrank_mono hle
    rw [LinearMap.finrank_range_of_inj hb, hW j] at hdim
    simpa [r] using hdim
  · intro hy H
    have hr (j : Fin K) : finrank ℂ (LinearMap.range (jointCrossMap H j)) ≤ y.val := by
      refine le_trans ?_ hy
      apply le_min
      · simpa only [finrank_pi, Fintype.card_fin] using
          Submodule.finrank_le (LinearMap.range (jointCrossMap H j))
      · rw [← otherUsers_finrank (M := M) j]
        exact (jointCrossMap H j).finrank_range_le
    have hyN : y.val ≤ finrank ℂ (Fin N → ℂ) := by
      simpa using Nat.le_of_lt_succ y.isLt
    choose W hW hdim using fun j => exists_larger_subspace
      (LinearMap.range (jointCrossMap H j)) (hr j) hyN
    refine ⟨fun _ => ⊤, W, fun _ => by simp, hdim, ?_⟩
    intro i j hij
    rw [Submodule.map_top]
    refine le_trans ?_ (hW j)
    rintro _ ⟨v, rfl⟩
    exact ⟨Pi.single (⟨i, hij⟩ : OtherUsers j) v, jointCrossMap_single H j ⟨i, hij⟩ v⟩

/-- The attainable endpoint pairs and all full-receive pairs in Proposition 1(1). -/
theorem attainableEndpoints {K M N : ℕ} (hK : 2 ≤ K) :
    Attainable K M N (0, 0) ∧
      (∀ x : Fin (M+1), Attainable K M N (x, Fin.last N)) ∧
      (∀ y : Fin (N+1), Attainable K M N (Fin.last M, y) ↔ min N ((K-1)*M) ≤ y.val) :=
  ⟨attainable_origin K M N, attainable_fullReceive K M N,
    attainable_fullTransmit_iff (by omega)⟩

/-- The ordinate of the lower convex hull at the given abscissa, expressed
with one coefficient per integer dimension pair. -/
noncomputable def envelope (K M N : ℕ) (x : ℝ) : ℝ :=
  sInf {y | ∃ w : DimensionPair M N → ℝ,
    (∀ p, 0 ≤ w p) ∧ (∀ p, ¬ Attainable K M N p → w p = 0) ∧
      (∑ p, w p) = 1 ∧ (∑ p, w p * p.1.val) = x ∧ (∑ p, w p * p.2.val) = y}

/-- The per-user intersection of the envelope with the available dimensions. -/
noncomputable def envelopeDoF (K M N : ℕ) : ℝ :=
  sSup {x | x ∈ Set.Icc 0 (M : ℝ) ∧ x + envelope K M N x ≤ N}

/-- The dimension count in Proposition 3(2), kept explicit while the geometric
argument from attainability to the count is unformalized. -/
def AttainableDimensionCount (K M N : ℕ) : Prop :=
  ∀ p : DimensionPair M N, Attainable K M N p →
    1 ≤ p.1.val → p.2.val < N →
      let x : ℝ := p.1.val
      let y : ℝ := p.2.val
      ((K : ℝ) - 1)*x*((N : ℝ) - y) ≤ x*((M : ℝ) - x) + y*((N : ℝ) - y)

end InfoTheory.PaperProofs.MimoIcConstantDof

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! Unordered labeled sample compression with fixed-length side information. -/

namespace InfoTheory.PaperProofs.SampleCompressionSideBits

/-- A deduplicated sample has a finite domain and a single binary label at each point. -/
structure Sample (X : Type*) where
  points : Finset X
  label : points → Bool

/-- Agreement with all labels in a sample. -/
def Consistent {X : Type*} (h : X → Bool) (S : Sample X) : Prop :=
  ∀ x : S.points, h x = S.label x

/-- Every selected labeled point occurs in the original sample. -/
def Subsample {X : Type*} (T S : Sample X) : Prop :=
  ∃ h : T.points ⊆ S.points, ∀ x : T.points, T.label x = S.label ⟨x, h x.2⟩

/-- A single decoder works for every realizable sample. Choosing a witness
for each sample gives the compressor in Definition 1. -/
def AdmitsCompression {X : Type*} (C : Set (X → Bool)) (k b : ℕ) : Prop :=
  ∃ decode : {T : Sample X // T.points.card ≤ k} → Fin (2 ^ b) → X → Bool,
    ∀ S : Sample X, (∃ c ∈ C, Consistent c S) →
      ∃ (T : {T : Sample X // T.points.card ≤ k}) (j : Fin (2 ^ b)),
        Subsample T.1 S ∧ Consistent (decode T j) S

end InfoTheory.PaperProofs.SampleCompressionSideBits

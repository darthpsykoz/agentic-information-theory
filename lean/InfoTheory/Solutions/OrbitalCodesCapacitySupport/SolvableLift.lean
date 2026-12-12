import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Solvable
import Mathlib.Order.WellFounded
import Lean.Util.CollectAxioms

/-!
# Solvable lifts of finite quotient groups

The bounded-coordinate-orbit reduction passes through a faithful action on
projected words. A solvable subgroup of that image can be lifted to a solvable
group acting on the original coordinates.
-/

namespace InfoTheory.Solutions.OrbitalCodesCapacitySupport

/-- A surjection from a finite group onto a solvable group restricts to a
surjection from some solvable subgroup of its domain. -/
theorem exists_solvable_subgroup_map_eq_top {G H : Type*} [Group G] [Finite G]
    [Group H] [Group.IsSolvable H] (φ : G →* H) (hφ : Function.Surjective φ) :
    ∃ L : Subgroup G, L.map φ = ⊤ ∧ Group.IsSolvable L := by
  let S : Set (Subgroup G) := {L | L.map φ = ⊤}
  have hS : S.Nonempty := ⟨⊤, Subgroup.map_top_of_surjective φ hφ⟩
  let L := Function.argminOn (fun K : Subgroup G => Nat.card K) S hS
  have hL : L.map φ = ⊤ := Function.argminOn_mem _ S hS
  let ψ := φ.comp L.subtype
  have hψ : (⊤ : Subgroup L).map ψ = ⊤ := by
    rw [← Subgroup.map_map, ← MonoidHom.range_eq_map, L.range_subtype, hL]
  have hker : ψ.ker ≤ frattini L := by
    rw [frattini, Order.radical]
    refine le_iInf fun K => le_iInf fun hK => ?_
    change IsCoatom K at hK
    by_contra h
    have hsup : K ⊔ ψ.ker = ⊤ :=
      hK.2 _ (lt_of_le_not_ge le_sup_left fun hle => h (le_sup_right.trans hle))
    have hmap : K.map ψ = ⊤ := by
      have himage := congrArg (Subgroup.map ψ) hsup
      simpa only [Subgroup.map_sup, Subgroup.map_ker_self, sup_bot_eq, hψ] using himage
    have hKS : K.map L.subtype ∈ S := by
      change (K.map L.subtype).map φ = ⊤
      rw [Subgroup.map_map]
      exact hmap
    have hlt : K.map L.subtype < L := by
      calc
        K.map L.subtype < (⊤ : Subgroup L).map L.subtype :=
          Subgroup.map_subtype_lt_map_subtype.2 hK.lt_top
        _ = L := (MonoidHom.range_eq_map L.subtype).symm.trans L.range_subtype
    exact Function.not_lt_argminOn (fun M : Subgroup G => Nat.card M) S hKS
      (Subgroup.card_lt_of_lt hlt)
  have : Group.IsNilpotent (frattini L) := frattini_nilpotent
  have : Group.IsSolvable ψ.ker :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hker)
  refine ⟨L, hL, Group.isSolvable_of_ker_le_range ψ.ker.subtype ψ ?_⟩
  rw [ψ.ker.range_subtype]

open Lean Elab Command in
run_cmd do
  let extra := (← Lean.collectAxioms ``exists_solvable_subgroup_map_eq_top).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "unexpected axioms in exists_solvable_subgroup_map_eq_top: {extra}"

end InfoTheory.Solutions.OrbitalCodesCapacitySupport

import InfoTheory.Problems.NoisyInteractiveCommunicationRate

/-! The depth-three binary multiplying channel payload, implemented using the frozen
`runAdaptiveNoisyViews` local observation interface. The policy is from
`2026-12-12-claude-opus-5-5-bmc-beats-rate-one.md`, Claim 1. -/

namespace InfoTheory.Solutions.NoisyInteractiveCommunicationRateSupport.DepthThreePayload

open InfoTheory.Problems.NoisyInteractiveCommunicationRate
open scoped BigOperators

def firstBit (x : Fin 8) : Bool := x.val / 4 == 1
def lastBit (x : Fin 8) (reply : Bool) : Bool :=
  if reply then x.val % 2 == 1 else x.val / 2 % 2 == 1
def replyBit (y : Fin 4) (first : Bool) : Bool :=
  if first then y.val % 2 == 1 else y.val / 2 == 1

def targetAlice (t : ℕ) (x : Fin 8) (history : Fin t → Bool) : Bool :=
  if h : 1 < t then lastBit x (history ⟨1, h⟩) else firstBit x

def targetBob (t : ℕ) (y : Fin 4) (history : Fin t → Bool) : Bool :=
  if h : 0 < t then replyBit y (history ⟨0, h⟩) else false

/-- The public histories of a completed chunk. Histories are stored in time order. -/
def terminal : List Bool → Bool
  | [true, true] | [true, false, false] | [true, false, true, _] | [false, _, _] => true
  | _ => false

private def aliceListens (x : Fin 8) : List Bool → Bool
  | [] => !firstBit x
  | [true] => !lastBit x false
  | [true, false] => lastBit x false || !lastBit x true
  | [true, false, true] => !lastBit x true
  | [false] => firstBit x
  | [false, z] => !lastBit x (z || !firstBit x)
  | _ => true

private def bobListens (y : Fin 4) : List Bool → Bool
  | [] => !(replyBit y false && replyBit y true)
  | [true] => !replyBit y false
  | [true, false] => replyBit y false && !replyBit y true
  | [false] => replyBit y true
  | _ => true

/-- A sender of `true` records AND output zero. A listener complements the received bit.
After the first terminal history the local state is held fixed. -/
def publicHistory (view : List (Option Bool)) : List Bool :=
  view.foldl (fun history obs =>
    if terminal history then history else history ++ [!(obs.getD true)]) []

def alice (t : ℕ) (x : Fin 8) (_ : Fin 1) (view : Fin t → Option Bool) : Option Bool :=
  if aliceListens x (publicHistory (List.ofFn view)) then none else some true

def bob (t : ℕ) (y : Fin 4) (_ : Fin 1) (view : Fin t → Option Bool) : Option Bool :=
  if bobListens y (publicHistory (List.ofFn view)) then none else some true

def decodeAlice (x : Fin 8) : List Bool → Option (List Bool)
  | [true, true] => some [false, false, false]
  | [true, false, false] => some [false, !lastBit x false, true]
  | [true, false, true, z] => some [false, true, !z]
  | [false, z, w] => some [firstBit x, z || !firstBit x, !w]
  | _ => none

def decodeBob (y : Fin 4) : List Bool → Option (List Bool)
  | [true, true] => some [false, false, false]
  | [true, false, false] => some [false, replyBit y false, true]
  | [true, false, true, z] => some [false, true, !z]
  | [false, z, w] =>
    let a := z || !(replyBit y false && replyBit y true)
    some [a, replyBit y a, !w]
  | _ => none

/-- Common stopping time of the clean chunk. -/
def rounds (x : Fin 8) (y : Fin 4) : ℕ :=
  if !firstBit x && !(replyBit y false && replyBit y true) then
    if !lastBit x false && !replyBit y false then 2
    else if aliceListens x [true, false] && bobListens y [true, false] then 4
    else 3
  else 3

/-- On all 32 inputs the two local decoders, applied to the frozen channel's clean
views, stop together in rounds 2–4 and return the frozen noiseless transcript. -/
theorem clean_chunk_correct (x : Fin 8) (y : Fin 4) (t : Fin 5) :
    let views := runAdaptiveNoisyViews alice bob x y 0 (fun _ : Fin 4 => false) t.val
    let expected := if rounds x y ≤ t.val then
      some (List.ofFn (runNoiseless targetAlice targetBob x y 3)) else none
    decodeAlice x (publicHistory (List.ofFn views.1)) = expected ∧
      decodeBob y (publicHistory (List.ofFn views.2)) = expected := by
  have checked : ∀ (x : Fin 8) (y : Fin 4) (t : Fin 5),
      let views := runAdaptiveNoisyViews alice bob x y 0 (fun _ : Fin 4 => false) t.val
      let expected := if rounds x y ≤ t.val then
        some (List.ofFn (runNoiseless targetAlice targetBob x y 3)) else none
      decodeAlice x (publicHistory (List.ofFn views.1)) = expected ∧
        decodeBob y (publicHistory (List.ofFn views.2)) = expected := by decide
  exact checked x y t

theorem rounds_bounds (x : Fin 8) (y : Fin 4) : 2 ≤ rounds x y ∧ rounds x y ≤ 4 := by
  have checked : ∀ (x : Fin 8) (y : Fin 4), 2 ≤ rounds x y ∧ rounds x y ≤ 4 := by decide
  exact checked x y

/-- Across the 32 uniform input pairs there are 95 rounds in total, giving mean `95/32`. -/
theorem sum_rounds : (∑ x : Fin 8, ∑ y : Fin 4, rounds x y) = 95 := by decide

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.Solutions.NoisyInteractiveCommunicationRateSupport.DepthThreePayload
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "axiom guard found no theorems"
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.Solutions.NoisyInteractiveCommunicationRateSupport.DepthThreePayload

/-!
The pivotal antichain used in the variance-rank estimate for monotone
Boolean gates with ordered coordinates.
-/

namespace InfoTheory.Solutions.LogSobolevHypercubeSharpSupport

universe u

/-- Set one Boolean coordinate, retaining the other coordinates. -/
def setBit {ι : Type u} [DecidableEq ι] (x : ι → Bool) (j : ι) (b : Bool) : ι → Bool :=
  fun i => if i = j then b else x i

/-- Whether the two restrictions at coordinate `j` change a monotone gate's output. -/
def Pivotal {ι : Type u} [DecidableEq ι] (f : (ι → Bool) → Bool) (j : ι) (x : ι → Bool) : Prop :=
  f (setBit x j false) = false ∧ f (setBit x j true) = true

/-- On any fiber of the predecessors of `j`, the pivotal assignments for `j`
form an antichain. Desirability means that exchanging the positive bit at `j`
with a negative predecessor preserves a positive output. -/
theorem pivotal_fiber_antichain {ι : Type u} [DecidableEq ι]
    (f : (ι → Bool) → Bool) (j : ι) (pred : ι → Prop)
    (hj : ¬ pred j)
    (hmon : ∀ x y, (∀ i, x i = true → y i = true) → f x = true → f y = true)
    (hdes : ∀ i, pred i → ∀ x,
      f (setBit (setBit x j true) i false) = true →
        f (setBit (setBit x j false) i true) = true)
    {x y : ι → Bool} (hx : Pivotal f j x) (hy : Pivotal f j y)
    (hfixed : ∀ i, ¬ pred i → x i = y i) (hxy : ∀ i, x i = true → y i = true) :
    x = y := by
  classical
  funext i
  by_cases hpi : pred i
  · have hij : i ≠ j := fun h => hj (h ▸ hpi)
    cases hxi : x i with
    | true => exact (hxy i hxi).symm
    | false =>
      cases hyi : y i with
      | false => rfl
      | true =>
        have hset : setBit (setBit x j true) i false = setBit x j true := by
          funext l
          by_cases hl : l = i
          · subst l
            simp [setBit, hij, hxi]
          · simp [setBit, hl]
        have hswap : f (setBit (setBit x j false) i true) = true :=
          hdes i hpi x (by rw [hset]; exact hx.2)
        have hle : ∀ l, setBit (setBit x j false) i true l = true →
            setBit y j false l = true := by
          intro l hl
          by_cases hli : l = i
          · subst l
            simp [setBit, hij, hyi]
          · by_cases hlj : l = j
            · subst l
              simp [setBit, Ne.symm hij] at hl
            · simpa [setBit, hlj] using hxy l (by simpa [setBit, hli, hlj] using hl)
        have hbad := hmon _ _ hle hswap
        rw [hy.1] at hbad
        contradiction
  · exact hfixed i hpi

#print axioms pivotal_fiber_antichain

end InfoTheory.Solutions.LogSobolevHypercubeSharpSupport

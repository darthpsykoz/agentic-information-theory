import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiFineAccounting
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTraversal

/-! Literal gap slices and the common fine-cell records of Section IV-A. -/
noncomputable section
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation
open Finset

variable {B f N M : ℕ}

def slices (xs : List ℕ) (f N : ℕ) :=
  List.ofFn fun i : Fin N => (xs.drop (i.val*f)).take f

def fields (xs : List ℕ) (f N : ℕ) := (slices xs f N).map List.sum

theorem slices_flatten (xs : List ℕ) (f N : ℕ) :
    (slices xs f N).flatten = xs.take (N*f) := by
  induction N with
  | zero => simp [slices]
  | succ N ih =>
    unfold slices at *
    rw [List.ofFn_succ',List.concat_eq_append,List.flatten_append]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,Fin.val_castSucc,Fin.val_last]
    rw [ih,Nat.succ_mul,List.take_add]

theorem fields_sum (xs : List ℕ) (f N : ℕ) :
    (fields xs f N).sum = (xs.take (N*f)).sum := by
  rw [← slices_flatten,List.sum_flatten]
  rfl

theorem slice_mass (xs : List ℕ) (a b : ℕ) : ((xs.drop a).take b).sum ≤ xs.sum := by
  have h (ys : List ℕ) (n : ℕ) : (ys.take n).sum + (ys.drop n).sum = ys.sum := by
    rw [← List.sum_append,List.take_append_drop]
  have := h xs a
  have := h (xs.drop a) b
  omega

theorem fields_grid (xs : List ℕ) (f B : ℕ) :
    gridRecord (fun x => xs.getD x 0) f B =
      (fields xs f (B/f)).map (fun z => (f,z)) := by
  simp only [gridRecord,fields,slices,List.map_ofFn,Function.comp_def]
  congr 1
  funext i
  have h := windowZeroCount_list xs (i.val*f) f
  rw [windowZeroCount,← Nat.cast_sum] at h
  rw [Nat.cast_injective (R:=ℝ) h]

theorem fields_eq {xs ys : List ℕ} (hf : f ∣ B)
    (he : fields xs f (B/f) = fields ys f (B/f)) :
    (xs.take B).sum = (ys.take B).sum ∧
    fine (fun i => (xs.getD i 0:ℝ)) f B = fine (fun i => (ys.getD i 0:ℝ)) f B := by
  have h := congrArg List.sum he
  rw [fields_sum,fields_sum,Nat.div_mul_cancel hf] at h
  refine ⟨h,?_⟩
  rw [← grid_deficit (fun i => xs.getD i 0),← grid_deficit (fun i => ys.getD i 0),
    fields_grid,fields_grid,he]

def tiled (xs : List ℕ) (f B : ℕ) :=
  (slices xs f (B/f)).map (unitGapWord false)

private theorem flat_units (ys : List (List ℕ)) :
    (ys.map (unitGapWord false)).flatten = unitGapWord false ys.flatten := by
  induction ys with
  | nil => rfl
  | cons a ys ih => simp only [List.map_cons,List.flatten_cons,ih]; simp [unitGapWord]

theorem tiled_word (xs : List ℕ) (hf : f ∣ B) :
    (tiled xs f B).flatten = unitGapWord false (xs.take B) := by
  rw [tiled,flat_units,slices_flatten,Nat.div_mul_cancel hf]

theorem tiled_counts (xs : List ℕ) (f : ℕ) (hB : B ≤ xs.length) :
    (tiled xs f B).map tally = gridRecord (fun x => xs.getD x 0) f B := by
  rw [fields_grid]
  simp only [tiled,fields,slices,List.map_ofFn,Function.comp_def,tally,unitGapWord_count_one,
    unitGapWord_count_zero,List.length_take,List.length_drop]
  congr 1
  funext i
  have h := (Nat.mul_le_mul_right f i.isLt).trans ((Nat.div_mul_le_self B f).trans hB)
  rw [Nat.succ_mul] at h
  rw [min_eq_left (by omega : f ≤ xs.length - i.val*f)]

def suffixAt (xs : List ℕ) (B : ℕ) (i : ℕ) := xs.drop (i*B)

def blockGrid (xs : List ℕ) (B N : ℕ) (i : Fin N) (x : ℕ) :=
  (suffixAt xs B i.val).getD x 0

def wordPieces (xs : List ℕ) (lead f B N : ℕ) :=
  List.replicate lead false ::
    ((List.ofFn fun i : Fin N => tiled (suffixAt xs B i.val) f B).flatten ++
      [unitGapWord false (suffixAt xs B N)])

theorem wordPieces_expand (xs : List ℕ) (lead N : ℕ) (hf : f ∣ B) :
    (wordPieces xs lead f B N).flatten =
      List.replicate lead false ++ unitGapWord false xs := by
  have h : (List.ofFn fun i : Fin N => tiled (suffixAt xs B i.val) f B).flatten.flatten =
      unitGapWord false (xs.take (N*B)) := by
    rw [List.flatten_flatten,List.map_ofFn,← slices_flatten,← flat_units]
    simp only [slices,List.map_ofFn,Function.comp_def,tiled_word _ hf,suffixAt]
  rw [wordPieces,List.flatten_cons,List.flatten_append,h]
  simp [suffixAt,unitGapWord,← List.flatMap_append]

theorem suffixAt_length {xs : List ℕ} (hN : N*B ≤ xs.length) (i : Fin N) :
    B ≤ (suffixAt xs B i.val).length := by
  have h := (Nat.mul_le_mul_right B i.isLt).trans hN
  rw [Nat.succ_mul] at h
  rw [suffixAt,List.length_drop]
  omega

theorem wordPieces_counts {xs ys : List ℕ} (lead : ℕ) (hN : N*B ≤ xs.length)
    (he : ∀ i : Fin N, fields (suffixAt xs B i.val) f (B/f) =
      fields (suffixAt ys B i.val) f (B/f)) :
    (wordPieces xs lead f B N).map tally = allPieces (blockGrid ys B N) f B lead
      (xs.length-N*B) (suffixAt xs B N).sum := by
  have hgrid (i : Fin N) : (tiled (suffixAt xs B i.val) f B).map tally =
      gridRecord (blockGrid ys B N i) f B := by
    rw [tiled_counts _ _ (suffixAt_length hN i),fields_grid,he]
    exact (fields_grid (suffixAt ys B i.val) f B).symm
  simp only [wordPieces,allPieces,List.map_cons,List.map_append,List.map_flatten,List.map_ofFn,
    Function.comp_def,hgrid,List.map_nil]
  simp [tally,List.count_replicate,suffixAt]

theorem mass_partition (xs : List ℕ) (B N : ℕ) :
    (∑ i : Fin N, ((suffixAt xs B i.val).take B).sum) + (suffixAt xs B N).sum =
      xs.sum := by
  have h := fields_sum xs B N
  simp only [fields,slices,List.map_ofFn,Function.comp_def,Fin.sum_ofFn] at h
  unfold suffixAt
  rw [h,← List.sum_append,List.take_append_drop]

run_cmd do
  for result in #[``slices_flatten, ``fields_sum, ``slice_mass, ``fields_grid, ``fields_eq, ``tiled_word, ``tiled_counts, ``wordPieces_expand, ``suffixAt_length, ``wordPieces_counts, ``mass_partition] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

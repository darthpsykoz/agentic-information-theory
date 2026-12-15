import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiSchedule
import Mathlib.Algebra.BigOperators.Fin
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PhaseExcess

/-! Section IV-A. Charge a fine cell's deficit at its right endpoint.
An arbitrary interval misses at most two partial fine cells. -/

noncomputable section
open Finset
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

variable {g : ℕ → ℝ} {f B v : ℕ}

def fine (g : ℕ → ℝ) (f x : ℕ) : ℝ :=
  ∑ i ∈ range (x/f), max ((f:ℝ) - windowZeroCount g (i*f) f) 0

theorem fine_mono (g : ℕ → ℝ) (f : ℕ) : Monotone (fine g f) := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_le_div_right hab))
    (fun _ _ _ => le_max_right _ _)

theorem fine_nonneg (g : ℕ → ℝ) (f x : ℕ) : 0 ≤ fine g f x :=
  sum_nonneg fun _ _ => le_max_right _ _

private theorem prefix_split (g : ℕ → ℝ) (x v : ℕ) :
    windowZeroCount g 0 (x+v) = windowZeroCount g 0 x + windowZeroCount g x v := by
  simp [windowZeroCount,sum_range_add]

private def adjusted (g : ℕ → ℝ) (f x : ℕ) := windowZeroCount g 0 x + fine g f x

private theorem adjusted_mono (hg : ∀ i, 0 ≤ g i) (f : ℕ) :
    Monotone (adjusted g f) := by
  intro x y h
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun i _ _ => hg (0+i))) (fine_mono g f h)

private theorem aligned (g : ℕ → ℝ) (hf : 0 < f) :
    Monotone (fun i : ℕ => adjusted g f (i*f) - (↑(i*f):ℝ)) := by
  apply monotone_nat_of_le_succ
  intro i
  have hs : fine g f (i.succ*f) = fine g f (i*f) +
      max ((f:ℝ)-windowZeroCount g (i*f) f) 0 := by
    simp only [fine,Nat.mul_div_cancel _ hf,sum_range_succ]
  unfold adjusted
  rw [hs,Nat.succ_mul,prefix_split,Nat.cast_add]
  linarith only [le_max_left ((f:ℝ)-windowZeroCount g (i*f) f) 0]

/-- The interval bound with the deficit charged only to cells ending inside. -/
theorem fine_interval (hg : ∀ i, 0 ≤ g i) (hf : 0 < f) (x v : ℕ) :
    max ((v:ℝ) - windowZeroCount g x v) 0 ≤ fine g f (x+v) - fine g f x + 2*f := by
  have hmono := fine_mono g f (show x ≤ x+v by omega)
  apply max_le _ (by linarith [(Nat.cast_nonneg (α := ℝ) f)])
  by_cases ht : v ≤ 2*f
  · have hn : 0 ≤ windowZeroCount g x v := sum_nonneg fun i _ => hg _
    have : (v:ℝ) ≤ 2*f := by exact_mod_cast ht
    linarith
  let a := x/f+1
  let b := (x+v)/f
  have hxa : x ≤ a*f := by
    unfold a
    rw [Nat.succ_mul]
    have := Nat.mod_add_div x f
    rw [Nat.mul_comm f] at this
    have := Nat.mod_lt x hf
    omega
  have ha : a*f ≤ x+f := by unfold a; rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hb : b*f ≤ x+v := Nat.div_mul_le_self _ _
  have hby : x+v ≤ b*f+f := by
    have h := Nat.mod_add_div (x+v) f
    rw [Nat.mul_comm f] at h
    unfold b
    have := Nat.mod_lt (x+v) hf
    omega
  have hab : a ≤ b := Nat.le_of_mul_le_mul_right (by omega) hf
  have h := aligned g hf hab
  have h1 := adjusted_mono hg f hxa
  have h2 := adjusted_mono hg f hb
  have h3 : (↑(a*f):ℝ) ≤ x+(f:ℝ) := by exact_mod_cast ha
  have h4 : (x:ℝ)+v ≤ (↑(b*f):ℝ)+f := by exact_mod_cast hby
  unfold adjusted at h h1 h2
  rw [prefix_split] at h2
  linarith only [h,h1,h2,h3,h4]

private theorem slide_sum (u : ℕ → ℝ) (K v : ℕ) :
    (∑ x ∈ range K, (u (x+v) - u x)) = ∑ i ∈ range v, (u (K+i) - u i) := by
  rw [sum_sub_distrib,sum_sub_distrib]
  have h := sum_range_add u K v
  rw [Nat.add_comm K, sum_range_add] at h
  simp_rw [Nat.add_comm v] at h
  linarith

theorem fine_sliding (hg : ∀ i, 0 ≤ g i) (hf : 0 < f) (hv : 0 < v) (hvB : v ≤ B) :
    slidingDeficit g B 1 v ≤ fine g f B + 2*f*B/(v:ℝ) := by
  let K := B+1-v
  have hv' : 0 < (v:ℝ) := by positivity
  have hs : (∑ x ∈ range K, (fine g f (x+v)-fine g f x)) ≤ v * fine g f B := by
    rw [slide_sum]
    have h : (∑ i ∈ range v, (fine g f (K+i)-fine g f i)) ≤ ∑ _ ∈ range v, fine g f B := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have hle : K+i ≤ B := by unfold K; omega
      exact (sub_le_self _ (fine_nonneg g f i)).trans (fine_mono g f hle)
    simpa using h
  have hK : (K:ℝ) ≤ B := by exact_mod_cast (show K ≤ B by unfold K; omega)
  have hu := sum_le_sum (s := range K) fun x _ => fine_interval hg hf x v
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hu
  rw [slidingDeficit_eq_total _ _ _ hv]
  simp only [one_mul]
  apply (div_le_iff₀ hv').mpr
  rw [add_mul,div_mul_cancel₀ _ hv'.ne']
  unfold K at *
  linarith only [hu,hs,mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) f)]


/-- A large-deficit window width forces a corresponding deficit in the fine grid. -/
theorem discarded_charge {D η : ℝ} (hg : ∀ i, 0 ≤ g i) (hf : 0 < f)
    (hη : 0 ≤ η) (hsmall : (f:ℝ) ≤ η^2*B)
    (hv : 0 < v) (hvB : v ≤ B) (hlarge : η*B ≤ v)
    (hbad : D*B ≤ slidingDeficit g B 1 v) :
    (D-2*η)*B ≤ fine g f B := by
  have h : 2*(f:ℝ)*B/v ≤ 2*η*B := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < v)).mpr
    linarith only [mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) B),
      mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ η*B)]
  linarith only [hbad,h,fine_sliding hg hf hv hvB]

/-- The sum of the signed excesses of all windows can be read by offsets
inside a window. At fixed offset the samples form one contiguous interval. -/
theorem phase_average (hg : ∀ i, 0 ≤ g i) (hf : 0 < f)
    {a N : ℕ} (hsub : a+N ≤ B) (hv : 0 < v) (hvN : v ≤ N) :
    slidingDeficit (fun i => g (a+i)) N 1 v - fine g f B - 2*f ≤
      pairPhaseExcess g a N v 0 := by
  let K := N+1-v
  have hS : (∑ x ∈ range K, windowZeroCount g (a+x) v) =
      ∑ i ∈ range v, windowZeroCount g (a+i) K := by
    unfold windowZeroCount
    rw [sum_comm]
    simp only [Nat.add_left_comm,Nat.add_comm]
  have hlow : ∑ _ ∈ range v, ((K:ℝ)-fine g f B-2*f) ≤
      ∑ i ∈ range v, windowZeroCount g (a+i) K := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hiB : a+i+K ≤ B := by unfold K; omega
    have ht := (le_max_left _ _).trans (fine_interval hg hf (a+i) K)
    linarith only [ht,fine_mono g f hiB,fine_nonneg g f (a+i)]
  rw [sum_const,card_range,nsmul_eq_mul,← hS] at hlow
  rw [pairPhaseExcess_window_identity _ _ _ hv (le_refl 0),add_zero,one_mul,
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  have h : -(fine g f B)-2*f ≤
      ((∑ x ∈ range K, windowZeroCount g (a+x) v) - K*(v:ℝ))/v := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < v)).mpr
    linarith only [hlow]
  unfold K at h
  linarith only [h]

def phaseTotal (g : ℕ → ℝ) (a N v φ : ℕ) :=
  ∑ x ∈ phaseWindowStarts N v φ, pairCellExcess g (a+x) v

/-- Both inequalities of Lemma 3(3) for any maximizing phase. -/
theorem phase_lower {m D η : ℝ} (hg : ∀ i, 0 ≤ g i) (hf : 0 < f)
    {a N φ : ℕ} (hsub : a+N ≤ B) (hv : 0 < v) (hvN : v ≤ N)
    (hm : 0 ≤ m) (hη : η ≤ 1) (hsmall : (f:ℝ) ≤ η^2*B)
    (hdef : D*B ≤ slidingDeficit g B 1 v)
    (hreg : m*slidingDeficit g B 1 v - (2*m+3)*η*B -
      2*(1+m)*η*windowZeroCount g 0 B ≤ slidingDeficit (fun i => g (a+i)) N 1 v)
    (hφ : ∀ i < v, phaseTotal g a N v i ≤ phaseTotal g a N v φ)
    (hη' : 0 ≤ η) :
    let R := slidingDeficit (fun i => g (a+i)) N 1 v - fine g f B - 2*f
    R ≤ phaseTotal g a N v φ ∧
      m*D*B - fine g f B - (2*m+5)*η*B - 2*(1+m)*η*windowZeroCount g 0 B ≤ R := by
  constructor
  · refine (phase_average hg hf hsub hv hvN).trans ?_
    rw [pairPhaseExcess,div_le_iff₀ (by positivity : (0:ℝ) < v)]
    have h : (∑ i ∈ range v, phaseTotal g a N v i) ≤ ∑ _ ∈ range v, phaseTotal g a N v φ :=
      sum_le_sum fun i hi => hφ i (mem_range.mp hi)
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at h
    simpa only [phaseTotal,pairCellExcess,zero_mul,sub_zero,max_assoc,max_self] using h
  · have he := mul_le_mul_of_nonneg_right (show η^2 ≤ η by nlinarith) (Nat.cast_nonneg (α := ℝ) B)
    linarith only [he,hsmall,hreg,mul_le_mul_of_nonneg_left hdef hm]


/-- Lemma 3(2). Each nonexceptional discarded block has a witness width
at least ηB. No disjointness of the two reasons for discarding is needed. -/
theorem surviving_width {ι : Type} [DecidableEq ι] (full ex surv : Finset ι)
    {M : ℕ} {D η U : ℝ} (g : ι → ℕ → ℝ) (hg : ∀ i x, 0 ≤ g i x)
    (hf : 0 < f) (hη : 0 ≤ η) (hsmall : (f:ℝ) ≤ η^2*B)
    (hD : 2*η < D) (hrem : M - η*M ≤ (full.card:ℝ)*B)
    (hex : (ex.card:ℝ)*B ≤ η*M)
    (hd : ∀ i ∈ full, i ∉ ex → i ∉ surv → ∃ v : ℕ,
      0 < v ∧ v ≤ B ∧ η*B ≤ v ∧ D*B ≤ slidingDeficit (g i) B 1 v)
    (hU : ∑ i ∈ full, fine (g i) f B ≤ U) :
    M - 2*η*M - U/(D-2*η) ≤ (surv.card:ℝ)*B := by
  let bad := (full \ ex) \ surv
  have hp := sub_pos.mpr hD
  have hb : (bad.card:ℝ)*B ≤ U/(D-2*η) := by
    apply (le_div_iff₀ hp).mpr
    have h : (∑ _ ∈ bad, (D-2*η)*B) ≤ ∑ i ∈ bad, fine (g i) f B := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi',hn⟩ := mem_sdiff.mp hi
      obtain ⟨hfull,hne⟩ := mem_sdiff.mp hi'
      obtain ⟨v,hv,hvB,hlarge,hbad⟩ := hd i hfull hne hn
      exact discarded_charge (hg i) hf hη hsmall hv hvB hlarge hbad
    have hin : bad ⊆ full := fun i hi => (mem_sdiff.mp (mem_sdiff.mp hi).1).1
    have h' := (h.trans (sum_le_sum_of_subset_of_nonneg hin
      (fun i _ _ => fine_nonneg (g i) f B))).trans hU
    rw [sum_const,nsmul_eq_mul] at h'
    linarith only [h']
  have hcov : full ⊆ (ex ∪ surv) ∪ bad := by
    intro i hi
    simp only [bad,mem_union,mem_sdiff]
    tauto
  have hc : (full.card:ℝ) ≤ ex.card + (surv.card:ℝ) + bad.card := by
    exact_mod_cast (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  linarith only [hrem,hex,hb,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) B)]

/-- Lemma 3(4), with nonempty gaps counted directly. -/
theorem zero_scale {m k D : ℝ} (g : ℕ → ℕ) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (hside : D ≤ k*(1-D))
    (hcut : slidingDeficit (fun i => (g i:ℝ)) B 1 1 < D*B) :
    m*D*B ≤ m*k*((range B).filter (fun i => 1 ≤ g i)).card := by
  have heq : (B:ℝ) - slidingDeficit (fun i => (g i:ℝ)) B 1 1 =
      ((range B).filter (fun i => 1 ≤ g i)).card := by
    simp only [slidingDeficit, Nat.add_sub_cancel,windowZeroCount,sum_range_one,add_zero,
      Nat.cast_one,div_one]
    conv_lhs => lhs; rw [show (B:ℝ) = ∑ _ ∈ range B, (1:ℝ) by simp]
    rw [← sum_sub_distrib, ← sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases h : 1 ≤ g i
    · rw [ite_eq_left h,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]
      ring
    · have h0 : g i = 0 := by omega
      simp [h0]
  rw [← heq]
  linarith only [mul_le_mul_of_nonneg_left hcut.le (by positivity : 0 ≤ m*k),
    mul_le_mul_of_nonneg_left hside (by positivity : 0 ≤ m*B)]


def tally (w : List Bool) := (w.count true, w.count false)

def runs : List (ℕ × ℕ) → List Bool
  | [] => []
  | (a,z)::ps =>
    (if a ≤ z then List.replicate z false else List.replicate a true) ++ runs ps

def pieceDeficit (ps : List (ℕ × ℕ)) := (ps.map (fun u => u.1 - u.2)).sum

private theorem count_bits (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp <;> omega

theorem majority_runs (pieces : List (List Bool)) :
    (runs (pieces.map tally)).Sublist pieces.flatten ∧
    pieceDeficit (pieces.map tally) + pieces.flatten.length ≤ 2*(runs (pieces.map tally)).length := by
  induction pieces with
  | nil => simp [runs,pieceDeficit]
  | cons w ws ih =>
    have hw := count_bits w
    simp only [List.map_cons,tally,runs,List.flatten_cons,List.length_append,
      pieceDeficit,List.sum_cons] at ih ⊢
    split
    · rename_i h
      exact ⟨List.Sublist.append (List.replicate_sublist_iff.mpr (le_refl _)) ih.1,
        by rw [List.length_replicate]; omega⟩
    · rename_i h
      exact ⟨List.Sublist.append (List.replicate_sublist_iff.mpr (le_refl _)) ih.1,
        by rw [List.length_replicate]; omega⟩

/-- Lemma 3(1), for arbitrary common piece counts. In the manuscript the
pieces are the leading zeros, all full fine cells, and the remainder. -/
theorem piece_deficit_bound {j M n : ℕ} (hj : 0 < j) (hM : n ≤ 2*M)
    (w : Fin j → List Bool) (pieces : Fin j → List (List Bool)) (ps : List (ℕ × ℕ))
    (hlen : ∀ i, (w i).length = n) (hpieces : ∀ i, (pieces i).flatten = w i)
    (htally : ∀ i, (pieces i).map tally = ps)
    {r : ℝ} (hr : 0 ≤ r)
    (hno : ∀ u : List Bool, (∀ i, u.Sublist (w i)) → (u.length:ℝ) < (1+r)*n/2) :
    (pieceDeficit ps:ℝ) < r*n ∧ r*n ≤ 2*r*M := by
  have h (i : Fin j) := majority_runs (pieces i)
  simp only [htally,hpieces,hlen] at h
  have ht := hno (runs ps) fun i => (h i).1
  have hu : (pieceDeficit ps:ℝ)+n ≤ 2*((runs ps).length:ℝ) := by
    exact_mod_cast (h ⟨0,hj⟩).2
  have hm : (n:ℝ) ≤ 2*M := by exact_mod_cast hM
  constructor
  · linarith only [ht,hu]
  · linarith only [mul_le_mul_of_nonneg_left hm hr]


def gridRecord (g : ℕ → ℕ) (f B : ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun i : Fin (B/f) => (f, ∑ u ∈ range f, g (i.val*f+u))

theorem grid_deficit (g : ℕ → ℕ) (f B : ℕ) :
    (pieceDeficit (gridRecord g f B) : ℝ) = fine (fun i => (g i:ℝ)) f B := by
  simp only [gridRecord,pieceDeficit,List.map_ofFn,Fin.sum_ofFn,Function.comp_apply,
    Nat.cast_sum, fine, Finset.sum_range,windowZeroCount]
  apply sum_congr rfl
  intro i _
  rw [← Nat.cast_sum]
  generalize (∑ t : Fin f, g (i.val*f+t.val)) = z
  rcases le_total z f with h | h
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

private theorem grid_total {N : ℕ} (g : Fin N → ℕ → ℕ) (f B : ℕ) :
    pieceDeficit (List.ofFn (fun i => gridRecord (g i) f B)).flatten =
      ∑ i, pieceDeficit (gridRecord (g i) f B) := by
  induction N with
  | zero => simp [pieceDeficit]
  | succ N ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,List.flatten_cons]
    have ha (a b : List (ℕ × ℕ)) :
        pieceDeficit (a++b) = pieceDeficit a + pieceDeficit b := by simp [pieceDeficit]
    rw [ha,ih]

def allPieces {N : ℕ} (g : Fin N → ℕ → ℕ) (f B lead rem z : ℕ) :=
  (0,lead) :: ((List.ofFn fun i => gridRecord (g i) f B).flatten ++ [(rem,z)])

/-- The remainder contributes its own nonnegative deficit and the leading
zeros contribute none. -/
theorem allPieces_deficit {N : ℕ} (g : Fin N → ℕ → ℕ) (f B lead rem z : ℕ) :
    (pieceDeficit (allPieces g f B lead rem z) : ℝ) =
      (∑ i, fine (fun t => (g i t:ℝ)) f B) + ((rem-z:ℕ):ℝ) := by
  have h : pieceDeficit (allPieces g f B lead rem z) =
      pieceDeficit (List.ofFn (fun i => gridRecord (g i) f B)).flatten + (rem-z) := by
    simp [pieceDeficit,allPieces]
  rw [h,grid_total,Nat.cast_add,Nat.cast_sum]
  simp_rw [grid_deficit]

/-- Lemma 3(1–2) for a common ordered partition into the leading zeros,
the full blocks of fine cells, and the final remainder. -/
theorem fine_accounting {j n M N lead rem z : ℕ} {r η D : ℝ}
    (hj : 0 < j) (hM : n ≤ 2*M) (hr : 0 ≤ r)
    (w : Fin j → List Bool) (pieces : Fin j → List (List Bool)) (g : Fin N → ℕ → ℕ)
    (hlen : ∀ i, (w i).length = n) (hpieces : ∀ i, (pieces i).flatten = w i)
    (htally : ∀ i, (pieces i).map tally = allPieces g f B lead rem z)
    (hno : ∀ u : List Bool, (∀ i, u.Sublist (w i)) → (u.length:ℝ) < (1+r)*n/2)
    (ex surv : Finset (Fin N)) (hf : 0 < f) (hη : 0 ≤ η)
    (hsmall : (f:ℝ) ≤ η^2*B) (hD : 2*η < D)
    (hpart : N*B+rem = M) (hrem : (rem:ℝ) ≤ η*M) (hex : (ex.card:ℝ)*B ≤ η*M)
    (hd : ∀ i ∉ ex, i ∉ surv → ∃ v : ℕ,
      0 < v ∧ v ≤ B ∧ η*B ≤ v ∧ D*B ≤ slidingDeficit (fun t => (g i t:ℝ)) B 1 v) :
    let U := (pieceDeficit (allPieces g f B lead rem z) : ℝ)
    U < r*n ∧ r*n ≤ 2*r*M ∧
    (∑ i, fine (fun t => (g i t:ℝ)) f B) ≤ U ∧
    M - 2*η*M - U/(D-2*η) ≤ (surv.card:ℝ)*B := by
  intro U
  obtain ⟨h1,h2⟩ := piece_deficit_bound hj hM w pieces _ hlen hpieces htally hr hno
  have h3 : (∑ i, fine (fun t => (g i t:ℝ)) f B) ≤ U := by
    unfold U
    rw [allPieces_deficit]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨h1,h2,h3,surviving_width univ ex surv (fun i t => (g i t:ℝ))
    (fun i t => by positivity) hf hη hsmall hD ?_ hex (fun i _ => hd i) h3⟩
  rw [card_univ,Fintype.card_fin]
  have ha : (N:ℝ)*B+rem = M := by exact_mod_cast hpart
  linarith


/-- Local signature data from Section IV-A. A positive cutoff supplies the
bad scale, a regular middle interval and a maximizing phase, with the two
cell sums recorded literally. For scale zero the cutoff gives F₁ < DB.
The arrays of gaps may differ across the selected words. -/
structure Survivor {j : ℕ} (m D η k : ℝ) (f B : ℕ) (I : Block j) : Prop where
  disjoint : I.cells.length * I.v ≤ B
  zero : I.v = 0 → I.cells = [] ∧ ∃ g : ℕ → ℕ,
    slidingDeficit (fun i => (g i:ℝ)) B 1 1 < D*B ∧
    I.L = m*k*((range B).filter (fun i => 1 ≤ g i)).card
  pos : 0 < I.v → ∀ l : Fin j,
    (I.cells.map (credit l I.v k)).sum = I.L ∧
    ∃ (g : ℕ → ℝ) (a N φ : ℕ), (∀ i, 0 ≤ g i) ∧ I.U = fine g f B ∧
      windowZeroCount g 0 B = I.z ∧ a+N ≤ B ∧ I.v ≤ N ∧ D*B ≤ slidingDeficit g B 1 I.v ∧
      m*slidingDeficit g B 1 I.v - (2*m+3)*η*B - 2*(1+m)*η*windowZeroCount g 0 B ≤
        slidingDeficit (fun i => g (a+i)) N 1 I.v ∧
      (∀ i < I.v, phaseTotal g a N I.v i ≤ phaseTotal g a N I.v φ) ∧
      (I.cells.map (fun c => (c.excess l:ℝ))).sum = phaseTotal g a N I.v φ

theorem Survivor.account {j : ℕ} {I : Block j} {m D η k : ℝ}
    (hs : Survivor m D η k f B I) (hu : 0 ≤ I.U)
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hside : D ≤ k*(1-D))
    (hf : 0 < f) (hη : 0 ≤ η) (hη' : η ≤ 1) (hsmall : (f:ℝ) ≤ η^2*B) :
    Account m D η k B I := by
  refine ⟨hs.disjoint,hu,?_,?_⟩
  · intro hv
    obtain ⟨hcs,g,hcut,hL⟩ := hs.zero hv
    exact ⟨hcs,(zero_scale g hm hk hside hcut).trans_eq hL.symm⟩
  · intro hv l
    obtain ⟨hL,g,a,N,φ,hg,hU,hz,hsub,hvN,hdef,hreg,hφ,hP⟩ := hs.pos hv l
    refine ⟨hL,?_⟩
    rw [hP,hU,← hz]
    have h := phase_lower hg hf hsub hv hvN hm hη' hsmall hdef hreg hφ hη
    exact h.2.trans h.1

/-- Lemma 5 for the signature class of Lemma 3. All three estimates are
derived from the common piece records and the local cutoff, regularity and
phase choices. The surviving block IDs may be scanned in any fixed order. -/
theorem signature_schedule {j n M N lead rem z : ℕ} [NeZero j] {r η D m k : ℝ}
    (hM : n ≤ 2*M) (hr : 0 ≤ r)
    (w : Fin j → List Bool) (pieces : Fin j → List (List Bool)) (g : Fin N → ℕ → ℕ)
    (hlen : ∀ i, (w i).length = n) (hpieces : ∀ i, (pieces i).flatten = w i)
    (htally : ∀ i, (pieces i).map tally = allPieces g f B lead rem z)
    (hno : ∀ u : List Bool, (∀ i, u.Sublist (w i)) → (u.length:ℝ) < (1+r)*n/2)
    (hm : 0 ≤ m) (hD : 0 < D) (hS : m*D ≤ 1) (hk : 0 ≤ k) (hside : D ≤ k*(1-D))
    (hf : 0 < f) (hB : 0 < B) (hη : 0 ≤ η) (hη' : η ≤ 1) (hsmall : (f:ℝ) ≤ η^2*B)
    (hetaD : η < D/4) (hpart : N*B+rem = M) (hrem : (rem:ℝ) ≤ η*M)
    (ex : Finset (Fin N)) (hex : (ex.card:ℝ)*B ≤ η*M)
    (ids : List (Fin N)) (hids : ids.Nodup)
    (hd : ∀ i ∉ ex, i ∉ ids → ∃ v : ℕ,
      0 < v ∧ v ≤ B ∧ η*B ≤ v ∧ D*B ≤ slidingDeficit (fun t => (g i t:ℝ)) B 1 v)
    (blocks : Fin N → Block j)
    (hz : lead + (∑ i, (blocks i).z) + z = n-M)
    (hu : ∀ i ∈ ids, (blocks i).U = fine (fun t => (g i t:ℝ)) f B)
    (hs : ∀ i ∈ ids, Survivor m D η k f B (blocks i)) :
    let Is := ids.map blocks
    let b := ⌊m*D*B⌋₊
    let es := schedule k b (fun _ => 0) Is
    (∀ t, Spread b (advance (fun _ => 0) (es.take t))) ∧
    (b:ℝ) ≤ m*D*B ∧ ((es.map Event.h).sum : ℝ) ≤ (1+m*D)*M ∧
    (1+m*D)*M ≤ 2*(M:ℝ) ∧
    (m*D - (2*m+2)*r - (2*m*D + 8*m*r/D + 4*m+7)*η)*M -
      (Is.map Block.L).sum - ((M / B : ℕ) : ℝ) ≤ (es.map (Event.net k)).sum := by
  have hbad : ∀ i ∉ ex, i ∉ ids.toFinset → ∃ v : ℕ, 0 < v ∧ v ≤ B ∧ η*B ≤ v ∧
      D*B ≤ slidingDeficit (fun t => (g i t:ℝ)) B 1 v := by simpa using hd
  obtain ⟨h1,h2,h3,h4⟩ := fine_accounting (NeZero.pos j) hM hr w pieces g hlen hpieces
    htally hno ex ids.toFinset hf hη hsmall (by linarith : 2*η < D) hpart hrem hex hbad
  refine schedule_bounds hm hD hS hk hη hetaD (Nat.cast_nonneg _) (h1.le.trans h2)
    (ids.map blocks) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hI
    exact (hs i hi).account (by rw [hu i hi]; apply fine_nonneg) hm hk hside hf hη hη' hsmall
  · rw [List.length_map,← List.toFinset_card_of_nodup hids]
    apply (Nat.le_div_iff_mul_le hB).mpr
    have hcard := card_le_univ ids.toFinset
    rw [Fintype.card_fin] at hcard
    exact (Nat.mul_le_mul_right _ hcard).trans (by omega)
  · rw [List.map_map,← List.sum_toFinset _ hids]
    have hx : (∑ i ∈ ids.toFinset, (blocks i).z) ≤ ∑ i, (blocks i).z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    exact hx.trans (by omega)
  · rw [List.map_map,← List.sum_toFinset _ hids]
    apply le_trans _ h3
    exact (sum_congr rfl (fun i hi => hu i (List.mem_toFinset.mp hi))).le.trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => fine_nonneg _ _ _))
  · simpa only [List.length_map,List.toFinset_card_of_nodup hids] using h4


run_cmd do
  for result in #[``fine_mono, ``fine_nonneg, ``fine_interval, ``fine_sliding, ``discarded_charge, ``phase_average, ``phase_lower, ``surviving_width, ``zero_scale, ``majority_runs, ``piece_deficit_bound, ``grid_deficit, ``allPieces_deficit, ``fine_accounting, ``Survivor.account, ``signature_schedule] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

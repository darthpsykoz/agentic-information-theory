import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The deterministic leader rotation in Section V-A. We work with lists in scan
order, retaining the location of each selected cell for the virtual clock. -/

noncomputable section
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold
namespace Rotation

variable {j : ℕ}

/-- Cell location and the integer excesses of the words at that cell. -/
structure Cell (j : ℕ) where
  left : ℕ
  x : ℕ
  excess : Fin j → ℕ

structure Event (j : ℕ) where
  leader : Fin j
  left : ℕ
  x : ℕ
  v : ℕ
  s : ℕ

def Event.h (e : Event j) := e.v + e.s
def Event.net (k : ℝ) (e : Event j) : ℝ := e.s - k * e.v

/-- Only heavy cells with positive remaining budget are recorded. -/
def scan (l : Fin j) (v : ℕ) (k : ℝ) : ℕ → List (Cell j) → List (Event j)
  | _, [] => []
  | b, c :: cs =>
    if k * v < (c.excess l : ℝ) ∧ 0 < b then
      let s := min (c.excess l) b
      ⟨l, c.left, c.x, v, s⟩ :: scan l v k (b-s) cs
    else scan l v k b cs

def credit (l : Fin j) (v : ℕ) (k : ℝ) (c : Cell j) : ℝ :=
  min (c.excess l : ℝ) (k * v)

theorem scan_control (l : Fin j) (v : ℕ) {k : ℝ} (hk : 0 ≤ k)
    (b : ℕ) (cs : List (Cell j)) :
    let es := scan l v k b cs
    (es.map Event.s).sum ≤ b ∧ (es.map Event.h).sum ≤ cs.length*v + b ∧
      ∀ e ∈ es, e.leader = l ∧ e.v = v ∧ 0 < e.s := by
  induction cs generalizing b with
  | nil => simp [scan]
  | cons c cs ih =>
    simp only [scan, List.length_cons, Nat.succ_mul]
    split
    · rename_i h
      have hp : 0 < c.excess l := by
        exact_mod_cast lt_of_le_of_lt (by positivity : (0:ℝ) ≤ k*v) h.1
      obtain ⟨hs,hh,he⟩ := ih (b - min (c.excess l) b)
      simp only [List.map_cons,List.sum_cons,List.forall_mem_cons,Event.h]
      exact ⟨by omega,by omega,⟨trivial,trivial,by omega⟩,he⟩
    · obtain ⟨hs,hh,he⟩ := ih b
      exact ⟨hs,by omega,he⟩

/-- Event net plus all capped credits covers the smaller of the raw
excess and the integer budget, even if the last saving is truncated. -/
theorem scan_net (l : Fin j) (v : ℕ) {k : ℝ} (hk : 0 ≤ k)
    (b : ℕ) (cs : List (Cell j)) :
    min (cs.map (fun c => (c.excess l : ℝ))).sum (b : ℝ) ≤
      ((scan l v k b cs).map (Event.net k)).sum + (cs.map (credit l v k)).sum := by
  induction cs generalizing b with
  | nil => simp [scan]
  | cons c cs ih =>
    simp only [scan,List.map_cons,List.sum_cons]
    split
    · rename_i h
      let s := min (c.excess l) b
      have hs : s ≤ b := min_le_right _ _
      have hcredit : credit l v k c = k*v := min_eq_right h.1.le
      rw [List.map_cons, List.sum_cons, hcredit]
      have ht := ih (b-s)
      rw [Nat.cast_sub hs] at ht
      change _ ≤ ((s : ℝ) - k*v + ((scan l v k (b-s) cs).map (Event.net k)).sum) + _
      apply le_trans _ (show (s:ℝ) + min (cs.map (fun c => (c.excess l : ℝ))).sum
        (b-s : ℝ) ≤ _ by linarith only [ht])
      rw [add_min, add_sub_cancel]
      refine le_min ?_ (min_le_right _ _)
      by_cases he : c.excess l ≤ b
      · rw [show s = c.excess l from min_eq_left he]
        exact min_le_left _ _
      · rw [show s = b from min_eq_right (lt_of_not_ge he).le]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right
          (List.sum_nonneg fun x hx => by
            obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
            positivity))
    · rename_i h
      have ht := ih b
      by_cases he : (c.excess l : ℝ) ≤ k*v
      · rw [show credit l v k c = c.excess l from min_eq_left he]
        apply le_trans _ (show (c.excess l:ℝ) +
          min (cs.map (fun c => (c.excess l : ℝ))).sum (b : ℝ) ≤ _ by linarith only [ht])
        rw [add_min]
        exact le_min (min_le_left _ _) ((min_le_right _ _).trans (by simp))
      · have hb : b = 0 := Nat.eq_zero_of_not_pos fun hb => h ⟨lt_of_not_ge he,hb⟩
        have hnn : 0 ≤ (cs.map (fun c => (c.excess l : ℝ))).sum :=
          List.sum_nonneg fun x hx => by
            obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
            positivity
        have hc : 0 ≤ credit l v k c := le_min (by positivity) (by positivity)
        rw [hb,Nat.cast_zero,min_eq_right hnn] at ht
        rw [hb,Nat.cast_zero]
        exact (min_le_right _ _).trans (by linarith only [ht,hc])

/-- One surviving block, with its shared recorded credit and fine deficit.
The list is empty at scale zero. -/
structure Block (j : ℕ) where
  left : ℕ
  v : ℕ
  cells : List (Cell j)
  L : ℝ
  U : ℝ
  z : ℕ

def Event.gain (i : Fin j) (e : Event j) := if e.leader = i then e.s else 0

def advance (a : Fin j → ℕ) (es : List (Event j)) (i : Fin j) :=
  a i + (es.map (Event.gain i)).sum

def Spread (b : ℕ) (a : Fin j → ℕ) : Prop := ∀ i u, a i ≤ a u + b

private theorem advance_append (a : Fin j → ℕ) (xs ys : List (Event j)) :
    advance a (xs ++ ys) = advance (advance a xs) ys := by
  funext i
  simp [advance, Nat.add_assoc]

/-- The spread bound holds even in the middle of a truncated scan. -/
theorem scan_spread (a : Fin j → ℕ) (l : Fin j) (hl : ∀ i, a l ≤ a i)
    (v : ℕ) {k : ℝ} (hk : 0 ≤ k) (b : ℕ) (ha : Spread b a)
    (cs : List (Cell j)) (r : ℕ) :
    Spread b (advance a ((scan l v k b cs).take r)) := by
  obtain ⟨hs,_,he⟩ := scan_control l v hk b cs
  let es := scan l v k b cs
  have hu (e : Event j) (h : e ∈ es.take r) : e.leader = l :=
    (he e (List.mem_of_mem_take h)).1
  have htotal : ((es.take r).map Event.s).sum ≤ b := by
    have hadd := congrArg (fun t : List (Event j) => (t.map Event.s).sum)
      (List.take_append_drop r es)
    simp only [List.map_append,List.sum_append] at hadd
    exact le_trans (Nat.le.intro hadd) hs
  intro i u
  change advance a (es.take r) i ≤ advance a (es.take r) u + b
  unfold advance
  by_cases hi : l = i
  · have heq : (es.take r).map (Event.gain i) = (es.take r).map Event.s :=
      List.map_congr_left fun e h => ite_eq_left ((hu e h).trans hi)
    rw [heq, ← hi]
    have := hl u
    omega
  · have hzero : (es.take r).map (Event.gain i) = (es.take r).map (fun _ => (0:ℕ)) :=
      List.map_congr_left fun e h => ite_eq_right (by rw [hu e h]; exact hi)
    rw [hzero,List.sum_map_zero]
    have := ha i u
    omega

variable [NeZero j]

private theorem minimum_exists (a : Fin j → ℕ) :
    ∃ l, (∀ i, a l ≤ a i) ∧ ∀ i, a i = a l → l ≤ i := by
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let s := Finset.univ.filter fun i => a i = a t
  have hs : s.Nonempty := ⟨t,by simp [s]⟩
  have hl := (Finset.mem_filter.mp (s.min'_mem hs)).2
  exact ⟨s.min' hs,fun i => hl.trans_le (ht i (Finset.mem_univ _)),
    fun i hi => s.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.trans hl⟩)⟩

def leader (a : Fin j → ℕ) := (minimum_exists a).choose

theorem leader_min (a : Fin j → ℕ) :
    (∀ i, a (leader a) ≤ a i) ∧ ∀ i, a i = a (leader a) → leader a ≤ i :=
  (minimum_exists a).choose_spec

def schedule (k : ℝ) (b : ℕ) : (Fin j → ℕ) → List (Block j) → List (Event j)
  | _, [] => []
  | a, I :: Is =>
    let es := scan (leader a) I.v k b I.cells
    es ++ schedule k b (advance a es) Is

theorem schedule_spread {k : ℝ} (hk : 0 ≤ k) {b : ℕ} (a : Fin j → ℕ)
    (ha : Spread b a) (Is : List (Block j)) (r : ℕ) :
    Spread b (advance a ((schedule k b a Is).take r)) := by
  induction Is generalizing a r with
  | nil => simpa [schedule, show advance a [] = a by funext i; simp [advance]] using ha
  | cons I Is ih =>
    let es := scan (leader a) I.v k b I.cells
    have h := scan_spread a (leader a) (leader_min a).1 I.v hk b ha I.cells
    change Spread b (advance a ((es ++ schedule k b (advance a es) Is).take r))
    rw [List.take_append]
    by_cases hr : r ≤ es.length
    · rw [Nat.sub_eq_zero_of_le hr,List.take_zero,List.append_nil]
      exact h r
    · rw [List.take_of_length_le (le_of_not_ge hr),advance_append]
      have he : Spread b (advance a es) := by
        simpa only [es,List.take_length] using h es.length
      exact ih _ he _


/-- The data used from fine-cell accounting (Lemma 3) for a surviving block.
Every possible leader sees the same L but may have a different raw sum. -/
structure Account (m D η k : ℝ) (B : ℕ) (I : Block j) : Prop where
  width : I.cells.length * I.v ≤ B
  nonneg : 0 ≤ I.U
  zero : I.v = 0 → I.cells = [] ∧ m * D * B ≤ I.L
  pos : 0 < I.v → ∀ l : Fin j,
    (I.cells.map (credit l I.v k)).sum = I.L ∧
    m*D*B - I.U - (2*m+5)*η*B - 2*(1+m)*η*I.z ≤
      (I.cells.map (fun c => (c.excess l : ℝ))).sum

omit [NeZero j] in
theorem block_net {m D η k : ℝ} {B : ℕ} {I : Block j}
    (hm : 0 ≤ m) (hη : 0 ≤ η) (hk : 0 ≤ k) (hI : Account m D η k B I)
    (l : Fin j) :
    m*D*B - I.L - I.U - (2*m+5)*η*B - 2*(1+m)*η*I.z - 1 ≤
      ((scan l I.v k ⌊m*D*B⌋₊ I.cells).map (Event.net k)).sum := by
  have h1 : 0 ≤ (2*m+5)*η*B := by positivity
  have h2 : 0 ≤ 2*(1+m)*η*I.z := by positivity
  have h3 := hI.nonneg
  by_cases hv : I.v = 0
  · obtain ⟨hnil,hL⟩ := hI.zero hv
    simp only [hnil,scan,List.map_nil,List.sum_nil]
    linarith
  · obtain ⟨hc,hp⟩ := hI.pos (Nat.pos_of_ne_zero hv) l
    have hs := scan_net l I.v hk ⌊m*D*B⌋₊ I.cells
    rw [hc] at hs
    have hf := Nat.lt_floor_add_one (m*D*B)
    have hh := le_trans (le_min (show m*D*B - I.U - (2*m+5)*η*B - 2*(1+m)*η*I.z - 1 ≤ _
      by linarith only [hp]) (by linarith only [h1,h2,h3,hf])) hs
    linarith only [hh]

theorem schedule_totals {m D η k : ℝ} {B : ℕ}
    (hm : 0 ≤ m) (hη : 0 ≤ η) (hk : 0 ≤ k)
    (Is : List (Block j)) (ha : ∀ I ∈ Is, Account m D η k B I)
    (a : Fin j → ℕ) :
    let es := schedule k ⌊m*D*B⌋₊ a Is
    (es.map Event.h).sum ≤ Is.length * (B + ⌊m*D*B⌋₊) ∧
    m*D*(Is.length*B : ℝ) - (Is.map Block.L).sum - (Is.map Block.U).sum -
      (2*m+5)*η*(Is.length*B : ℝ) - 2*(1+m)*η*((Is.map Block.z).sum : ℝ) - Is.length ≤
      (es.map (Event.net k)).sum := by
  induction Is generalizing a with
  | nil => simp [schedule]
  | cons I Is ih =>
    have hI := ha I (by simp)
    let es := scan (leader a) I.v k ⌊m*D*B⌋₊ I.cells
    obtain ⟨hh, hn⟩ := ih (fun J hJ => ha J (by simp [hJ])) (advance a es)
    have hs := (scan_control (leader a) I.v hk ⌊m*D*B⌋₊ I.cells).2.1
    have hb := block_net hm hη hk hI (leader a)
    simp only [schedule,List.map_append,List.sum_append,List.length_cons,List.map_cons,
      List.sum_cons,Nat.cast_add,Nat.cast_one]
    constructor
    · rw [Nat.succ_mul]
      dsimp only [es] at hh
      have := hI.width
      omega
    · dsimp only [es] at hn
      linarith only [hn,hb]

private theorem charge_discarded {D m η r M U : ℝ}
    (hm : 0 ≤ m) (hD : 0 < D) (hη : 0 ≤ η) (hsmall : η < D/4)
    (hU : 0 ≤ U) (hU' : U ≤ 2*r*M) :
    m*D*(U/(D-2*η)) + U ≤ (2*m+2)*r*M + 8*m*r/D*η*M := by
  have hd : 0 < D - 2*η := by linarith
  have hc : m*D/(D-2*η) ≤ m + 4*m*η/D := by
    field_simp
    nlinarith only [mul_nonneg (show 0 ≤ 2*m*η by positivity)
      (show 0 ≤ D-4*η by linarith)]
  calc
    _ = (m*D/(D-2*η)+1)*U := by field_simp
    _ ≤ (m + 4*m*η/D + 1)*(2*r*M) :=
      mul_le_mul (add_le_add_left hc _) hU' hU (by positivity)
    _ = _ := by ring


/-- The reservation estimate needs no deficit or LCS assumption. -/
theorem schedule_reservation {k S : ℝ} {B M : ℕ} (hk : 0 ≤ k) (hS : S ∈ Set.Icc (0:ℝ) 1)
    (Is : List (Block j)) (hw : ∀ I ∈ Is, I.cells.length * I.v ≤ B)
    (hc : Is.length * B ≤ M) (a : Fin j → ℕ) :
    (((schedule k ⌊S*B⌋₊ a Is).map Event.h).sum : ℝ) ≤ (1+S)*M ∧
    (1+S)*M ≤ 2*(M:ℝ) := by
  have ht (Js : List (Block j)) (hJ : ∀ I ∈ Js, I.cells.length * I.v ≤ B) (u : Fin j → ℕ) :
      ((schedule k ⌊S*B⌋₊ u Js).map Event.h).sum ≤ Js.length * (B+⌊S*B⌋₊) := by
    induction Js generalizing u with
    | nil => simp [schedule]
    | cons I Js ih =>
      have hI := hJ I (by simp)
      have hs := (scan_control (leader u) I.v hk ⌊S*B⌋₊ I.cells).2.1
      rw [schedule,List.map_append,List.sum_append,List.length_cons,Nat.succ_mul,add_comm _ (B+_)]
      exact Nat.add_le_add (hs.trans (Nat.add_le_add_right hI _))
        (ih (fun J h => hJ J (by simp [h])) _)
  have h0 := hS.1
  have hh := Nat.cast_le (α := ℝ) |>.mpr (ht Is hw a)
  rw [Nat.cast_mul,Nat.cast_add] at hh
  have h1 := mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ S*B by positivity))
    (Nat.cast_nonneg (α := ℝ) Is.length)
  have h2 := mul_le_mul_of_nonneg_left (show (Is.length:ℝ)*B ≤ M by exact_mod_cast hc)
    (by positivity : 0 ≤ 1+S)
  exact ⟨by linarith only [hh,h1,h2],mul_le_mul_of_nonneg_right (by linarith [hS.2]) (by positivity)⟩

/-- Lemma 5, using precisely the surviving-width, deficit and local estimates
from Lemma 3. Spread is expressed for every ordered pair at every prefix.
The list of blocks contains only survivors, including scale-zero blocks. -/
theorem schedule_bounds {m D η k r U : ℝ} {B M : ℕ}
    (hm : 0 ≤ m) (hD : 0 < D) (hS : m*D ≤ 1) (hk : 0 ≤ k)
    (hη : 0 ≤ η) (hsmall : η < D/4) (hU : 0 ≤ U) (hU' : U ≤ 2*r*M)
    (Is : List (Block j)) (ha : ∀ I ∈ Is, Account m D η k B I)
    (hcount : Is.length ≤ M / B) (hz : (Is.map Block.z).sum ≤ M)
    (hdef : (Is.map Block.U).sum ≤ U)
    (hwidth : M - 2*η*M - U/(D-2*η) ≤ (Is.length:ℝ)*B) :
    let b := ⌊m*D*B⌋₊
    let es := schedule k b (fun _ => 0) Is
    (∀ t, Spread b (advance (fun _ => 0) (es.take t))) ∧
    (b : ℝ) ≤ m*D*B ∧
    ((es.map Event.h).sum : ℝ) ≤ (1+m*D)*M ∧ (1+m*D)*M ≤ 2*(M : ℝ) ∧
    (m*D - (2*m+2)*r - (2*m*D + 8*m*r/D + 4*m+7)*η)*M -
      (Is.map Block.L).sum - ((M / B : ℕ) : ℝ) ≤ (es.map (Event.net k)).sum := by
  have hbudget := Nat.floor_le (show 0 ≤ m*D*B by positivity)
  have hw : (Is.length:ℝ)*B ≤ M := by
    exact_mod_cast (Nat.mul_le_mul_right B hcount).trans (Nat.div_mul_le_self M B)
  obtain ⟨hh,hn⟩ := schedule_totals hm hη hk Is ha (fun _ => 0)
  refine ⟨schedule_spread hk _ (fun _ _ => by simp) Is,hbudget,?_,?_,?_⟩
  · have hh' := Nat.cast_le (α := ℝ) |>.mpr hh
    rw [Nat.cast_mul,Nat.cast_add] at hh'
    have ht := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg (α := ℝ) Is.length)
    have hu := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 1+m*D)
    exact hh'.trans (by linarith only [ht,hu])
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h1 := mul_le_mul_of_nonneg_left hwidth (by positivity : 0 ≤ m*D)
    have h2 := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (2*m+5)*η)
    have h3 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hz)
      (by positivity : 0 ≤ 2*(1+m)*η)
    have h4 := Nat.cast_le (α := ℝ) |>.mpr hcount
    have h5 := charge_discarded hm hD hη hsmall hU hU'
    linarith only [h1,h2,h3,h4,h5,hn,hdef]


run_cmd do
  for result in #[``scan_control, ``scan_net, ``scan_spread, ``leader_min, ``schedule_spread, ``block_net, ``schedule_totals, ``schedule_bounds, ``schedule_reservation] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end Rotation
end InfoTheory.PaperProofs.AdversarialDeletionThreshold

import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiClock
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! The two finite shift laws of Section V-B. The event sequence is fixed
before the shifts. All bounds below are on unnormalized finite sums. -/

noncomputable section
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation
open Finset

variable {Ω : Type} [Fintype Ω] {j T A B : ℕ}

def AtomBound (q : Ω → Fin j → ℕ) (A : ℕ) :=
  ∀ i l, i ≠ l → ∀ z : ℤ,
    (univ.filter (fun w => (q w i:ℤ) - q w l = z)).card * A ≤ Fintype.card Ω

def iid (w : Fin j → Fin (T+1)) (i : Fin j) : ℕ := w i

theorem iid_atoms (j T : ℕ) : AtomBound (iid (j:=j) (T:=T)) (T+1) := by
  intro i l hil z
  let F := univ.filter (fun w : Fin j → Fin (T+1) => (iid w i:ℤ) - iid w l = z)
  let e (x : ↥F × Fin (T+1)) (t : Fin j) := if t=i then x.2 else x.1.val t
  have he : Function.Injective e := by
    rintro ⟨w,u⟩ ⟨w',u'⟩ hh
    have hu : u = u' := by simpa [e] using congrFun hh i
    have hrest (t) (ht : t ≠ i) : w.val t = w'.val t := by simpa [e,ht] using congrFun hh t
    refine Prod.ext (Subtype.ext ?_) hu
    funext t
    by_cases ht : t = i
    · subst t
      have h1 := (mem_filter.mp w.property).2
      have h2 := (mem_filter.mp w'.property).2
      unfold iid at h1 h2
      rw [hrest l hil.symm] at h1
      change w.val i = w'.val i
      apply Fin.ext
      omega
    · exact hrest t ht
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
    Fintype.card_le_of_injective e he

def pairShift {T : ℕ} (w : Fin (2*T+1)) (i : Fin 2) :=
  if i.val = 0 then T-w.val else w.val-T

theorem pair_atoms (T : ℕ) : AtomBound (pairShift (T:=T)) (2*T+1) := by
  intro i l hil z
  have hc : (univ.filter fun w : Fin (2*T+1) => (pairShift w i:ℤ) - pairShift w l = z).card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw u hu
    have h1 := (mem_filter.mp hw).2
    have h2 := (mem_filter.mp hu).2
    unfold pairShift at h1 h2
    apply Fin.ext
    split_ifs at h1 h2 <;> omega
  simpa only [Fintype.card_fin,one_mul] using Nat.mul_le_mul_right (2*T+1) hc

/-- Existence of the manuscript's finite uniform sample space with its
exact difference-atom bound. -/
theorem shifts (hj : 2 ≤ j) (T : ℕ) :
    ∃ (Ω : Type) (_inst : Fintype Ω) (_ : Nonempty Ω) (q : Ω → Fin j → ℕ),
      (∀ w i, q w i ≤ T) ∧ @AtomBound Ω _inst j q (if j=2 then 2*T+1 else T+1) := by
  by_cases h : j = 2
  · subst j
    refine ⟨Fin (2*T+1),inferInstance,inferInstance,pairShift,?_,by simpa using pair_atoms T⟩
    intro w i
    unfold pairShift
    split <;> omega
  · have : 3 ≤ j := by omega
    refine ⟨Fin j → Fin (T+1),inferInstance,inferInstance,iid,?_,by simpa [h] using iid_atoms j T⟩
    intro w i
    exact Nat.le_of_lt_succ (w i).isLt

/-- Any deterministic offset of a shift difference inherits its atom
bound, provided the start has not been clipped by natural subtraction. -/
theorem atom_sum {q : Ω → Fin j → ℕ} (hq : AtomBound q A) (i l : Fin j) (hil : i ≠ l)
    (s : Ω → ℕ) (c : ℤ) (hs : ∀ w, (s w:ℤ) = c + (q w i:ℤ) - q w l)
    (N : ℕ) (hn : ∀ w, s w < N) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ w, f (s w)) * A ≤ Fintype.card Ω * ∑ x ∈ range N, f x := by
  have hmap : ∀ w ∈ (univ : Finset Ω), s w ∈ range N :=
    fun w _ => mem_range.mpr (hn w)
  rw [← sum_fiberwise_of_maps_to' hmap f,sum_mul,mul_sum]
  apply sum_le_sum
  intro x hx
  have hsub : (univ.filter fun w => s w = x) ⊆
      univ.filter (fun w => (q w i:ℤ) - q w l = x-c) := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,by have := (mem_filter.mp hw).2; have := hs w; omega⟩
  have hc := (Nat.mul_le_mul_right A (card_le_card hsub)).trans (hq i l hil (x-c))
  rw [sum_const,nsmul_eq_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hf _)


def deficitAt (xs : List ℕ) (h x : ℕ) := h - ((xs.drop x).take h).sum

theorem deficit_total (xs : List ℕ) (B h : ℕ) (hh : 0 < h) :
    (∑ x ∈ range (B+1-h), (deficitAt xs h x : ℝ)) =
    h * slidingDeficit (fun i => (xs.getD i 0 : ℝ)) B 1 h := by
  rw [slidingDeficit_eq_total _ _ _ hh,mul_div_cancel₀ _ (by positivity : (h:ℝ) ≠ 0)]
  refine sum_congr rfl fun x _ => ?_
  rw [one_mul,windowZeroCount_list]
  unfold deficitAt
  by_cases hle : ((xs.drop x).take h).sum ≤ h
  · rw [Nat.cast_sub hle,max_eq_left (sub_nonneg.mpr (by exact_mod_cast hle))]
  · have hle' := le_of_not_ge hle
    rw [Nat.sub_eq_zero_of_le hle',Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast hle'))]

def miss (g : Fin j → List ℕ) (q a : Fin j → ℕ) (e : Event j) (i : Fin j) :=
  deficitAt (g i) e.h (pos q a (start q a e) i)

theorem follower_sum {q : Ω → Fin j → ℕ} (hq : AtomBound q A)
    (g : Fin j → List ℕ) (a : Fin j → ℕ) (e : Event j) (i : Fin j) (hi : i ≠ e.leader)
    (hx : ∀ w, q w e.leader ≤ e.x) (hr : ∀ w, Reserved (q w) a B e) (hh : 0 < e.h)
    {D : ℝ} (hc : slidingDeficit (fun n => (((g i).drop e.left).getD n 0 : ℝ)) B 1 e.h ≤ D*B) :
    (∑ w, (miss g (q w) a e i : ℝ)) * A ≤ Fintype.card Ω * (e.h * (D * B)) := by
  let s (w : Ω) := pos (q w) a (start (q w) a e) i - e.left
  let c : ℤ := (e.x:ℤ) + a e.leader - a i - e.left
  let xs := (g i).drop e.left
  have hs (w) : (s w:ℤ) = c + (q w i:ℤ) - q w e.leader := by
    obtain ⟨hu,hl,_⟩ := (hr w).2.2.2.2 i
    have := hx w
    unfold s c pos start at *
    omega
  have hn (w) : s w < B+1-e.h := by
    obtain ⟨_,hl,he,hu⟩ := (hr w).2.2.2.2 i
    rw [width,ite_eq_right (Ne.symm hi)] at he
    unfold s
    omega
  have h := atom_sum hq i e.leader hi s c hs _ hn
    (fun x => (deficitAt xs e.h x : ℝ)) (by intros; positivity)
  rw [deficit_total _ _ _ hh] at h
  have heq (w) : deficitAt xs e.h (s w) = miss g (q w) a e i := by
    unfold miss deficitAt xs s
    rw [List.drop_drop,Nat.add_sub_of_le ((hr w).2.2.2.2 i).2.1]
  simp only [heq] at h
  exact h.trans (by gcongr)

variable [NeZero j]

theorem event_loss_le (g : Fin j → List ℕ) (q a : Fin j → ℕ) (e : Event j)
    (hr : Reserved q a B e) (hl : e.h ≤ (((g e.leader).drop e.x).take e.v).sum) :
    e.h - zeros g q a e ≤ ∑ i ∈ univ.erase e.leader, miss g q a e i := by
  rw [tsub_le_iff_left]
  apply tsub_le_iff_right.mp
  rw [zeros,le_min_iff,le_inf'_iff]
  refine ⟨Nat.sub_le _ _,?_⟩
  intro i _
  by_cases hi : i = e.leader
  · subst i
    rw [hr.2.2.2.1,width,ite_eq_left rfl]
    exact (Nat.sub_le _ _).trans hl
  rw [width,ite_eq_right (Ne.symm hi)]
  have h := single_le_sum (f := miss g q a e) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hi,mem_univ i⟩)
  unfold miss deficitAt at h ⊢
  omega

/-- The leader has enough zeros and every follower is beyond its last
bad scale. Neither condition depends on the realization of the shifts. -/
def Cutoff (g : Fin j → List ℕ) (T B : ℕ) (D : ℝ) (e : Event j) :=
  T ≤ e.x ∧ e.h ≤ (((g e.leader).drop e.x).take e.v).sum ∧
  ∀ i, i ≠ e.leader →
    slidingDeficit (fun n => (((g i).drop e.left).getD n 0 : ℝ)) B 1 e.h ≤ D*B

theorem event_average [Nonempty Ω] {q : Ω → Fin j → ℕ} (hq : AtomBound q A)
    (ht : ∀ w i, q w i ≤ T) (g : Fin j → List ℕ) (a : Fin j → ℕ) (e : Event j)
    (hr : ∀ w, Reserved (q w) a B e) {D : ℝ} (hc : Cutoff g T B D e) :
    (∑ w, ((e.h - zeros g (q w) a e : ℕ) : ℝ)) * A ≤
      (Fintype.card Ω:ℝ) * (j-1:ℕ) * (D * B) * e.h := by
  let F := univ.erase e.leader
  have hh : 0 < e.h := Nat.lt_of_le_of_lt (Nat.zero_le _) (hr (Classical.arbitrary Ω)).1
  calc
    _ ≤ (∑ w, ∑ i ∈ F, (miss g (q w) a e i : ℝ)) * A := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact sum_le_sum fun w _ => by exact_mod_cast event_loss_le g (q w) a e (hr w) hc.2.1
    _ ≤ ∑ _i ∈ F, (Fintype.card Ω:ℝ) * (e.h * (D * B)) := by
      rw [sum_comm,sum_mul]
      exact sum_le_sum fun i hi => follower_sum hq g a e i (mem_erase.mp hi).1
        (fun w => (ht w _).trans hc.1) hr hh (hc.2.2 i (mem_erase.mp hi).1)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,show F.card = j-1 by simp [F,card_erase_of_mem]]
      ring

/-- Unnormalized expectation over all shifts. The rotation and all of
its savings vectors are fixed before taking the sum. -/
theorem loss_average [Nonempty Ω] {q : Ω → Fin j → ℕ} (hq : AtomBound q A)
    (ht : ∀ w i, q w i ≤ T) (g : Fin j → List ℕ) (a : Fin j → ℕ) (es : List (Event j))
    {M : ℕ} (p : Ω → ℕ) (hv : ∀ w, Valid M B (q w) a (p w) es)
    {D : ℝ} (hc : ∀ e ∈ es, Cutoff g T B D e) :
    (∑ w, (loss g (q w) a es : ℝ)) * A ≤
      (Fintype.card Ω:ℝ) * (j-1:ℕ) * (D * B) * (es.map Event.h).sum := by
  induction es generalizing a p with
  | nil => simp [loss]
  | cons e es ih =>
    simp only [Valid] at hv
    have he := event_average hq ht g a e (fun w => (hv w).2.2.1) (hc e (by simp))
    have hs := ih (step a e) (fun w => start (q w) a e + e.h)
      (fun w => (hv w).2.2.2) (fun f hf => hc f (List.mem_cons_of_mem _ hf))
    simp only [loss,Nat.cast_add,sum_add_distrib,add_mul,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add he hs

omit [NeZero j] in
theorem total_savings (es : List (Event j)) :
    ∑ i, advance (fun _ => 0) es i = (es.map Event.s).sum := by
  simp only [advance,zero_add]
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]
    simp [Event.gain]

theorem stopping_bound {M b : ℕ} (q : Fin j → ℕ) (ht : ∀ i, q i ≤ T)
    (es : List (Event j)) (ha : Spread b (advance (fun _ => 0) es)) :
    (M:ℝ) - T - b + ((es.map Event.s).sum : ℝ) / j ≤
      stop M q (advance (fun _ => 0) es) := by
  let a := advance (fun _ => 0) es
  let f (i) := M + a i - q i
  obtain ⟨i,hi,hi'⟩ := exists_min_image univ f univ_nonempty
  have hs : M + a i ≤ stop M q a + T := by
    have he : f i ≤ stop M q a := by rw [stop,le_inf'_iff]; exact hi'
    unfold f at he
    have := ht i
    omega
  have hsum : (es.map Event.s).sum ≤ j * (a i + b) := by
    rw [← total_savings]
    simpa using sum_le_sum (s := univ) (fun u _ => ha u i)
  have hdiv : ((es.map Event.s).sum:ℝ) / j ≤ (a i:ℝ) + b := by
    apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne j) : (0:ℝ) < j)).mpr
    rw [mul_comm]
    exact_mod_cast hsum
  have hs' : (M:ℝ) + a i ≤ stop M q a + (T:ℝ) := by exact_mod_cast hs
  change _ ≤ (stop M q a : ℝ)
  linarith

open scoped List

/-- A deterministic common word attaining the mean lower bound. No
independence is needed beyond the two-coordinate atom estimate. -/
theorem shifted_word {M b : ℕ} (hj : 2 ≤ j) (hT : T ≤ M)
    {k D : ℝ} (hk : 0 ≤ k) (Is : List (Block j)) (hfit : ∀ I ∈ Is, Fits M B T b I)
    (hord : Is.Pairwise fun I J => I.left+B ≤ J.left)
    (lead : Fin j → ℕ) (g : Fin j → List ℕ) (hg : ∀ i, (g i).length = M)
    (hc : ∀ e ∈ schedule k b (fun _ => 0) Is, Cutoff g T B D e) :
    let es := schedule k b (fun _ => 0) Is
    let den := if j=2 then 2*T+1 else T+1
    ∃ y : List Bool, (∀ i, y <+ (List.replicate (lead i) false ++ unitGapWord false (g i))) ∧
      (M:ℝ) - T - b + ((es.map Event.s).sum : ℝ) / j -
        ((j-1:ℕ):ℝ) * (D * B) * (es.map Event.h).sum / den ≤ y.length := by
  let a : Fin j → ℕ := fun _ => 0
  let es := schedule k b a Is
  let den := if j=2 then 2*T+1 else T+1
  obtain ⟨Ω,inst,hn,q,ht,hq⟩ := shifts hj T
  have hv (w) := virtual_clock (ht w) hT hk Is hfit hord lead g hg
  let L (w : Ω) : ℝ := loss g (q w) a es
  obtain ⟨u,_,hu⟩ := exists_min_image univ L univ_nonempty
  have h := loss_average hq ht g a es (fun _ => 0) (fun w => (hv w).1) hc
  have hmin : (Fintype.card Ω:ℝ) * L u ≤ ∑ w, L w := by
    simpa using sum_le_sum (s := univ) (fun w hw => hu w hw)
  have hl : L u ≤ ((j-1:ℕ):ℝ) * (D * B) * (es.map Event.h).sum / den := by
    have hd : 0 < den := by unfold den; split <;> omega
    apply (le_div_iff₀ (by positivity : (0:ℝ) < den)).mpr
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card Ω)
    simp only [← mul_assoc] at h ⊢
    exact (mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg den)).trans h
  have ha : Spread b (advance a es) := by
    have hsp := schedule_spread hk a (b:=b) (by intro i t; simp [a]) Is es.length
    change Spread b (advance a (es.take es.length)) at hsp
    rwa [List.take_length] at hsp
  have hs := stopping_bound (M:=M) (q u) (ht u) es ha
  obtain ⟨y,hy,hy'⟩ := (hv u).2
  refine ⟨y,hy',?_⟩
  have he : (y.length:ℝ) + L u = stop M (q u) (advance a es) := by
    unfold L
    exact_mod_cast hy
  change (M:ℝ) - T - b + ((es.map Event.s).sum : ℝ) / j -
    ((j-1:ℕ):ℝ) * (D * B) * (es.map Event.h).sum / den ≤ y.length
  change _ ≤ (stop M (q u) (advance a es):ℝ) at hs
  linarith only [hl,he,hs]

run_cmd do
  for result in #[``iid_atoms, ``pair_atoms, ``shifts, ``atom_sum, ``deficit_total, ``follower_sum, ``event_loss_le, ``event_average, ``loss_average, ``total_savings, ``stopping_bound, ``shifted_word] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

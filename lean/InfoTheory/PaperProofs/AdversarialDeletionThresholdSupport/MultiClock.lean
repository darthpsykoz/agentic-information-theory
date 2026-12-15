import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiSchedule
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTraversal

/-! Section V-B, the virtual clock and the common word it emits. -/

noncomputable section
open scoped List
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold
namespace Rotation

variable {j : ℕ} {M B T b : ℕ}

/-- Blocks of width B and complete phase cells, with enough margin for
a shift difference T plus the savings budget b. -/
structure Fits (M B T b : ℕ) (I : Block j) : Prop where
  right : I.left + B ≤ M
  cells : ∀ c ∈ I.cells, c.left = I.left ∧ 0 < I.v ∧
    I.left + (T+b) ≤ c.x ∧ c.x + I.v + (T+b) ≤ I.left+B
  order : I.cells.Pairwise fun c d => c.x + I.v ≤ d.x

def Inside (M B T b : ℕ) (e : Event j) :=
  e.left + B ≤ M ∧ e.left + (T+b) ≤ e.x ∧ e.x + e.v + (T+b) ≤ e.left+B ∧
    0 < e.v ∧ 0 < e.s ∧ e.s ≤ b

def Before (B : ℕ) (e f : Event j) :=
  (e.leader = f.leader ∧ e.x + e.v ≤ f.x) ∨ e.left + B ≤ f.left

private theorem selected {k : ℝ} (hk : 0 ≤ k) (l : Fin j) (v d : ℕ)
    (cs : List (Cell j)) :
    (∀ e ∈ scan l v k d cs, e.leader = l ∧ e.v = v ∧ 0 < e.s ∧ e.s ≤ d ∧
      ∃ c ∈ cs, e.left = c.left ∧ e.x = c.x) ∧
    ((cs.Pairwise fun c f => c.x + v ≤ f.x) → (scan l v k d cs).Pairwise (Before B)) := by
  induction cs generalizing d with
  | nil => simp [scan]
  | cons c cs ih =>
    rw [scan,List.pairwise_cons]
    split
    · rename_i h
      have hp : 0 < c.excess l := by
        exact_mod_cast lt_of_le_of_lt (by positivity : (0:ℝ) ≤ k*v) h.1
      obtain ⟨hs,ho⟩ := ih (d-min (c.excess l) d)
      constructor
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨rfl,rfl,lt_min hp h.2,min_le_right _ _,c,by simp,rfl,rfl⟩
        · obtain ⟨hl,hv,hp',hd,a,ha,heq⟩ := hs e he
          exact ⟨hl,hv,hp',by omega,a,List.mem_cons_of_mem _ ha,heq⟩
      · rintro ⟨hc,ht⟩
        refine List.pairwise_cons.mpr ⟨?_,ho ht⟩
        intro e he
        obtain ⟨hl,_,_,_,a,ha,_,hx⟩ := hs e he
        exact Or.inl ⟨hl.symm,(hc a ha).trans_eq hx.symm⟩
    · obtain ⟨hs,ho⟩ := ih d
      refine ⟨?_,fun ht => ho ht.2⟩
      intro e he
      obtain ⟨hl,hv,hp',hd,a,ha,heq⟩ := hs e he
      exact ⟨hl,hv,hp',hd,a,List.mem_cons_of_mem _ ha,heq⟩

theorem schedule_geometry [NeZero j] {k : ℝ} (hk : 0 ≤ k) (a : Fin j → ℕ)
    (Is : List (Block j)) (hfit : ∀ I ∈ Is, Fits M B T b I)
    (hord : Is.Pairwise fun I J => I.left+B ≤ J.left) :
    let es := schedule k b a Is
    (∀ e ∈ es, Inside M B T b e ∧ ∃ I ∈ Is, e.left = I.left) ∧ es.Pairwise (Before B) := by
  induction Is generalizing a with
  | nil => simp [schedule]
  | cons I Is ih =>
    have hI := hfit I (by simp)
    obtain ⟨hbefore,ht⟩ := List.pairwise_cons.mp hord
    let es := scan (leader a) I.v k b I.cells
    obtain ⟨hs,ho⟩ := selected (B := B) hk (leader a) I.v b I.cells
    obtain ⟨hts,hto⟩ := ih (advance a es) (fun J hJ => hfit J (by simp [hJ])) ht
    have hlocal (e : Event j) (he : e ∈ es) : Inside M B T b e ∧ e.left = I.left := by
      obtain ⟨_,hv,hp,hd,c,hc,hl,hx⟩ := hs e he
      obtain ⟨hl',hv',hx',hr⟩ := hI.cells c hc
      rw [hl'] at hl
      unfold Inside
      rw [hl,hx,hv]
      exact ⟨⟨hI.right,hx',hr,hv',hp,hd⟩,rfl⟩
    rw [schedule]
    constructor
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact ⟨(hlocal e he).1,I,by simp,(hlocal e he).2⟩
      · obtain ⟨he',J,hJ,hl⟩ := hts e he
        exact ⟨he',J,List.mem_cons_of_mem _ hJ,hl⟩
    · refine List.pairwise_append.mpr ⟨ho hI.order,hto,?_⟩
      intro e he f hf
      obtain ⟨_,J,hJ,hf'⟩ := hts f hf
      right
      rw [(hlocal e he).2,hf']
      exact hbefore J hJ


def step (a : Fin j → ℕ) (e : Event j) (i : Fin j) := a i + e.gain i

def start (q a : Fin j → ℕ) (e : Event j) :=
  e.x + a e.leader - q e.leader

def pos (q a : Fin j → ℕ) (p : ℕ) (i : Fin j) := p + q i - a i

def width (e : Event j) (i : Fin j) := if e.leader = i then e.v else e.h

def Reserved (q a : Fin j → ℕ) (B : ℕ) (e : Event j) : Prop :=
  e.v < e.h ∧ e.h ≤ B ∧ start q a e < start q a e + e.h ∧
  pos q a (start q a e) e.leader = e.x ∧
  ∀ i, a i ≤ start q a e + q i ∧
    e.left ≤ pos q a (start q a e) i ∧
    pos q a (start q a e) i + width e i =
      pos q (step a e) (start q a e + e.h) i ∧
    pos q (step a e) (start q a e + e.h) i ≤ e.left + B

theorem event_reservation {e : Event j} {q a : Fin j → ℕ}
    (hq : ∀ i, q i ≤ T) (he : Inside M B T b e)
    (ha : Spread b a) (ha' : Spread b (step a e)) :
    Reserved q a B e := by
  obtain ⟨_,hx,hr,hv,hs,hb⟩ := he
  have hl := hq e.leader
  refine ⟨by unfold Event.h; omega,by unfold Event.h; omega,
    by unfold Event.h; omega,by unfold pos start; omega,?_⟩
  intro i
  have hi := hq i
  have h1 := ha i e.leader
  have h2 := ha' e.leader i
  simp only [pos,start,Event.h,step,Event.gain,ite_true,width] at h2 ⊢
  by_cases h : e.leader = i <;> simp only [h, ↓reduceIte] at h2 ⊢ <;> omega

theorem event_order {e f : Event j} {q a : Fin j → ℕ}
    (h : Before B e f) (he : Reserved q a B e)
    (hf : Reserved q (step a e) B f) :
    start q a e + e.h ≤ start q (step a e) f := by
  let i := f.leader
  obtain ⟨h0,_,hw,hr⟩ := he.2.2.2.2 i
  obtain ⟨h1,hl,_,_⟩ := hf.2.2.2.2 i
  have hle : pos q (step a e) (start q a e + e.h) i ≤
      pos q (step a e) (start q (step a e) f) i := by
    rcases h with ⟨hl',hx⟩ | ht
    · rw [← hw,show i = e.leader from hl'.symm,he.2.2.2.1,
        show width e e.leader = e.v by simp [width],hl',hf.2.2.2.1]
      exact hx
    · exact hr.trans (ht.trans hl)
  unfold pos at hle
  omega

variable [NeZero j]

def stop (M : ℕ) (q a : Fin j → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => M+a i-q i)

theorem le_stop_iff {q a : Fin j → ℕ} {p : ℕ} (hq : ∀ i, q i ≤ M) :
    p ≤ stop M q a ↔ ∀ i, p + q i ≤ M + a i := by
  simp only [stop,Finset.le_inf'_iff,Finset.mem_univ,true_implies]
  exact forall_congr' fun i => by have := hq i; omega

def zeros (g : Fin j → List ℕ) (q a : Fin j → ℕ) (e : Event j) :=
  min e.h (Finset.univ.inf' Finset.univ_nonempty fun i =>
    (((g i).drop (pos q a (start q a e) i)).take (width e i)).sum)

def loss (g : Fin j → List ℕ) (q : Fin j → ℕ) :
    (Fin j → ℕ) → List (Event j) → ℕ
  | _, [] => 0
  | a, e :: es => (e.h - zeros g q a e) + loss g q (step a e) es

/-- Each event starts after the preceding end, its reservations are valid
and the final end is bounded by the stopping time. -/
def Valid (M B : ℕ) (q : Fin j → ℕ) :
    (Fin j → ℕ) → ℕ → List (Event j) → Prop
  | a, p, [] => p ≤ stop M q a
  | a, p, e :: es => p ≤ start q a e ∧ e.left + B ≤ M ∧ Reserved q a B e ∧
      Valid M B q (step a e) (start q a e + e.h) es


omit [NeZero j] in
private theorem advance_cons (a : Fin j → ℕ) (e : Event j) (es : List (Event j)) :
    advance a (e::es) = advance (step a e) es := by
  funext i
  simp [advance,step,Nat.add_assoc]

omit [NeZero j] in
private theorem spread_step {a : Fin j → ℕ} {e : Event j} {es : List (Event j)}
    (hs : ∀ r, Spread b (advance a ((e :: es).take r))) :
    ∀ r, Spread b (advance (step a e) (es.take r)) := by
  intro r
  simpa only [List.take_succ_cons, advance_cons] using hs (r+1)

omit [NeZero j] in
private theorem initial_spread {a : Fin j → ℕ} {es : List (Event j)}
    (hs : ∀ r, Spread b (advance a (es.take r))) : Spread b a := by
  simpa [show advance a [] = a by funext i; simp [advance]] using hs 0

private theorem valid_aux {q a : Fin j → ℕ} {p : ℕ} (hq : ∀ i, q i ≤ T)
    (hT : T ≤ M) (es : List (Event j)) (he : ∀ e ∈ es, Inside M B T b e)
    (ho : es.Pairwise (Before B))
    (hs : ∀ r, Spread b (advance a (es.take r)))
    (hp : p ≤ stop M q a) (hfirst : ∀ e es', es = e :: es' → p ≤ start q a e) :
    Valid M B q a p es := by
  induction es generalizing a p with
  | nil => exact hp
  | cons e es ih =>
    obtain ⟨hbef,ht⟩ := List.pairwise_cons.mp ho
    have hi := he e (by simp)
    have hs' := spread_step hs
    have hr := event_reservation hq hi (initial_spread hs) (initial_spread hs')
    refine ⟨hfirst e es rfl,hi.1,hr,ih (fun f hf => he f (by simp [hf])) ht hs' ?_ ?_⟩
    · apply (le_stop_iff (fun i => (hq i).trans hT)).mpr
      intro i
      have h := (hr.2.2.2.2 i).2.2.2.trans hi.1
      unfold pos at h
      omega
    · rintro f fs rfl
      have hf := he f (by simp)
      have hr' := event_reservation hq hf (initial_spread hs') (initial_spread (spread_step hs'))
      exact event_order (hbef f (by simp)) hr hr'

theorem schedule_valid {q : Fin j → ℕ} (hq : ∀ i, q i ≤ T) (hT : T ≤ M)
    {k : ℝ} (hk : 0 ≤ k) (Is : List (Block j)) (hfit : ∀ I ∈ Is, Fits M B T b I)
    (hord : Is.Pairwise fun I J => I.left+B ≤ J.left) :
    Valid M B q (fun _ => 0) 0 (schedule k b (fun _ => 0) Is) := by
  obtain ⟨he,ho⟩ := schedule_geometry hk (fun _ => 0) Is hfit hord
  exact valid_aux hq hT _ (fun e h => (he e h).1) ho
    (schedule_spread hk _ (fun _ _ => by simp) Is) (Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)


private theorem append_run {g : List ℕ} {x d n : ℕ} {c : Bool} {w : List Bool}
    (hr : n ≤ (unitGapWord false ((g.drop x).take d)).count c)
    (hw : w <+ unitGapWord false (g.drop (x+d))) :
    List.replicate n c ++ w <+ unitGapWord false (g.drop x) := by
  rw [← List.drop_drop] at hw
  have h := (List.replicate_sublist_iff.mpr hr).append hw
  simpa only [show ∀ a b : List ℕ, unitGapWord false a ++ unitGapWord false b =
    unitGapWord false (a ++ b) from fun a b => by simp [unitGapWord],List.take_append_drop] using h

/-- Emit an actual Boolean word. The equality with the loss on the left also
proves that the schedule never calls for a negative output length. -/
theorem clock_word {q a : Fin j → ℕ} {p : ℕ} (g : Fin j → List ℕ)
    (hg : ∀ i, (g i).length = M) (hq : ∀ i, q i ≤ M)
    (es : List (Event j)) (hv : Valid M B q a p es)
    (hp : ∀ i, a i ≤ p + q i) :
    ∃ w : List Bool, w.length + p + loss g q a es = stop M q (advance a es) ∧
      ∀ i, w <+ unitGapWord false ((g i).drop (pos q a p i)) := by
  induction es generalizing p a with
  | nil =>
    change p ≤ stop M q a at hv
    refine ⟨List.replicate (stop M q a - p) true,?_,?_⟩
    · simp [show advance a [] = a by funext i; simp [advance],loss,hv]
    · intro i
      have h := (le_stop_iff hq).mp (le_refl (stop M q a)) i
      have := hp i
      rw [List.replicate_sublist_iff,unitGapWord_count_one,List.length_drop,hg,pos]
      omega
  | cons e es ih =>
    obtain ⟨ht,hM,hr,hrest⟩ := hv
    have hnext (i : Fin j) : step a e i ≤ start q a e + e.h + q i := by
      have h := (hr.2.2.2.2 i).1
      unfold step Event.gain Event.h
      split <;> omega
    obtain ⟨w,hlen,hw⟩ := ih hrest hnext
    let d := start q a e - p
    let z := zeros g q a e
    refine ⟨List.replicate d true ++ (List.replicate z false ++ w),?_,?_⟩
    · simp only [List.length_append,List.length_replicate,loss,advance_cons]
      have hz : zeros g q a e ≤ e.h := min_le_left _ _
      unfold d z
      omega
    · intro i
      obtain ⟨h0,_,hwidth,hend⟩ := hr.2.2.2.2 i
      have hd : pos q a p i + d = pos q a (start q a e) i := by
        have := hp i
        unfold d pos
        omega
      have hcap : pos q a (start q a e) i ≤ M := by omega
      apply append_run (d := d)
      · rw [unitGapWord_count_one,List.length_take,List.length_drop,hg]
        omega
      · rw [hd]
        apply append_run (d := width e i)
        · rw [unitGapWord_count_zero]
          exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
        · rw [hwidth]
          exact hw i


/-- Lemma 6. No distributional condition on the shifts is needed.
The inputs may have arbitrary leading zeros, and the proof works even with
arbitrary recorded excesses, since the shortfall uses actual reserved gaps. -/
theorem virtual_clock {q : Fin j → ℕ} (hq : ∀ i, q i ≤ T) (hT : T ≤ M)
    {k : ℝ} (hk : 0 ≤ k) (Is : List (Block j)) (hfit : ∀ I ∈ Is, Fits M B T b I)
    (hord : Is.Pairwise fun I J => I.left+B ≤ J.left)
    (lead : Fin j → ℕ) (g : Fin j → List ℕ) (hg : ∀ i, (g i).length = M) :
    let a : Fin j → ℕ := fun _ => 0
    let es := schedule k b a Is
    Valid M B q a 0 es ∧
    ∃ w : List Bool, w.length + loss g q a es = stop M q (advance a es) ∧
      ∀ i, w <+ (List.replicate (lead i) false ++ unitGapWord false (g i)) := by
  have hv := schedule_valid hq hT hk Is hfit hord
  obtain ⟨w,hw,hs⟩ := clock_word g hg (fun i => (hq i).trans hT) _ hv (fun _ => Nat.zero_le _)
  refine ⟨hv,w,by simpa only [Nat.add_zero] using hw,?_⟩
  intro i
  have hs' : w <+ unitGapWord false ((g i).drop (q i)) := by simpa [pos] using hs i
  have ht : w <+ unitGapWord false (g i) := by
    have hu := hs'.trans (List.sublist_append_right (unitGapWord false ((g i).take (q i))) _)
    simpa only [show ∀ a b : List ℕ, unitGapWord false a ++ unitGapWord false b =
      unitGapWord false (a ++ b) from fun a b => by simp [unitGapWord],List.take_append_drop] using hu
  exact ht.trans (List.sublist_append_right _ _)

run_cmd do
  for result in #[``schedule_geometry, ``event_reservation, ``event_order, ``le_stop_iff, ``schedule_valid, ``clock_word, ``virtual_clock] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end Rotation
end InfoTheory.PaperProofs.AdversarialDeletionThreshold

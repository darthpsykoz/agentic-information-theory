import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiGrid
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiSignatureCount
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiDirectLayout

/-! Choosing and recording the last bad scale and a maximizing phase of a block. -/
noncomputable section
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation
open Finset
open scoped Classical

variable {n B a J f v φ : ℕ} {m k η D : ℝ}

def dataOf (u : BlockRecord) := u.2.2.2.getD (0,none,0)
def scaleOf (u : BlockRecord) := (dataOf u).1
def phaseOf (u : BlockRecord) := (dataOf u).2.1.getD 0
def paid (u : BlockRecord) := (dataOf u).2.2
def live (u : BlockRecord) := u.1 = false ∧ u.2.1 = false

def zone (B a J v φ : ℕ) : Region :=
  if v = 0 then .zero B else .phase B a J v φ

def blockZone (B a J : ℕ) (u : BlockRecord) : Region :=
  if live u then zone B a J (scaleOf u) (phaseOf u) else .skip B

def array (xs : List ℕ) (i : ℕ) : ℝ := xs.getD i 0

def LargeDeficit (xs : List ℕ) (B : ℕ) (η D : ℝ) :=
  ∃ v : ℕ, 0 < v ∧ v ≤ B ∧ η*B ≤ v ∧ D*B ≤ slidingDeficit (array xs) B 1 v

structure Chosen (xs : List ℕ) (B a J : ℕ) (η D : ℝ) (v φ : ℕ) : Prop where
  small : (v:ℝ) < η*B
  fits : v ≤ J
  cutoff : ∀ h, v < h → h ≤ B → slidingDeficit (array xs) B 1 h < D*B
  pos : 0 < v → D*B ≤ slidingDeficit (array xs) B 1 v ∧ φ < v ∧
    ∀ x < v, phaseTotal (array xs) a J v x ≤ phaseTotal (array xs) a J v φ

theorem choose_scale (xs : List ℕ) (a : ℕ) (hB : 0 < B) (hη : 0 < η)
    (hj : η*B ≤ J) (h : ¬ LargeDeficit xs B η D) :
    ∃ v φ, Chosen xs B a J η D v φ := by
  let F := insert 0 ((range (B+1)).filter fun h => D*B ≤ slidingDeficit (array xs) B 1 h)
  have hn : F.Nonempty := ⟨0,mem_insert_self ..⟩
  let v := F.max' hn
  have hv : v ∈ F := max'_mem _ _
  have hpos (hp : 0 < v) : v ≤ B ∧ D*B ≤ slidingDeficit (array xs) B 1 v := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ((mem_insert.mp hv).resolve_left hp.ne')
    exact ⟨Nat.le_of_lt_succ (mem_range.mp h₁),h₂⟩
  have hs : (v:ℝ) < η*B := by
    by_contra! hle
    have hp : 0 < v := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < η*B) hle)
    exact h ⟨v,hp,(hpos hp).1,hle,(hpos hp).2⟩
  have hf : v ≤ J := by exact_mod_cast hs.le.trans hj
  have hc : ∀ t, v < t → t ≤ B → slidingDeficit (array xs) B 1 t < D*B := by
    intro t ht ht'
    by_contra! hh
    exact ht.not_ge (le_max' F t (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩)))
  by_cases hp : 0 < v
  · obtain ⟨φ,hφ,hm⟩ := exists_max_image (range v) (phaseTotal (array xs) a J v)
      ⟨0,mem_range.mpr hp⟩
    exact ⟨v,φ,hs,hf,hc,fun _ => ⟨(hpos hp).2,mem_range.mp hφ,
      fun i hi => hm i (mem_range.mpr hi)⟩⟩
  · exact ⟨v,0,hs,hf,hc,fun hv => (hp hv).elim⟩

theorem zone_record (xs : List ℕ) (hxs : xs.sum ≤ n)
    (ha : a+J ≤ B) (hv : Chosen xs B a J η D v φ) (m k : ℝ) :
    let payload := (v, if v = 0 then none else some φ, (zone B a J v φ).value k (m*k) xs)
    payload.1 ≤ B ∧
      ((payload.1 = 0 ∧ payload.2.1 = none ∧ ∃ g : List ℕ, g.length = B ∧
        payload.2.2 = m*k*(g.filter (fun z => decide (1 ≤ z))).length) ∨
      (0 < payload.1 ∧ ∃ p < payload.1, payload.2.1 = some p ∧ ∃ zs : List ℕ,
        zs.sum ≤ n ∧ zs.length*payload.1 ≤ B ∧
        payload.2.2 = (zs.map (fun z : ℕ => min ((z-payload.1 : ℕ):ℝ) (k*payload.1))).sum)) := by
  have hfit := hv.fits
  refine ⟨by dsimp; omega,?_⟩
  by_cases h : v = 0
  · let c := ((range B).filter (fun i => 1 ≤ xs.getD i 0)).card
    have hc : c ≤ B := (card_filter_le _ _).trans_eq (card_range B)
    left
    refine ⟨h,by simp [h],List.replicate c 1 ++ List.replicate (B-c) 0,?_,?_⟩
    · simp only [List.length_append,List.length_replicate]; omega
    · simp [zone,h,Region.value,List.filter_append,c]
  · have hp := Nat.pos_of_ne_zero h
    have hφ := (hv.pos hp).2.1
    let zs := fields (xs.drop (a+φ)) v ((J-φ)/v)
    right
    refine ⟨hp,φ,hφ,by simp [h],zs,?_,?_,?_⟩
    · unfold zs
      rw [fields_sum]
      exact (slice_mass _ _ _).trans hxs
    · have := Nat.div_mul_le_self (J-φ) v
      simp only [zs,fields,List.length_map,slices,List.length_ofFn]
      omega
    · simp only [zone,ite_eq_right h,Region.value,phaseWindowStarts_eq_map hp hφ,
        Finset.sum_map,zs,fields,slices,List.map_ofFn,Function.comp_def,Fin.sum_ofFn,
        Finset.sum_range,List.drop_drop,Nat.add_assoc]
      rfl

/-- The block record is shared, while the suffix supplying its counts can
vary from word to word. The exceptional bit is set by the regularity step. -/
structure Stamped (xs : List ℕ) (B f a J : ℕ) (m k η D : ℝ) (u : BlockRecord) : Prop where
  grid : u.2.2.1 = fields xs f (B/f)
  flag : u.2.1 = true ↔ LargeDeficit xs B η D
  choice : live u → Chosen xs B a J η D (scaleOf u) (phaseOf u)
  value : (blockZone B a J u).value k (m*k) xs = paid u
  skipped : ¬ live u → paid u = 0

theorem make_stamp (xs : List ℕ) (e : Bool) (hxs : xs.sum ≤ n) (ha : a+J ≤ B)
    (hB : 0 < B) (hf : f ∣ B) (hη : 0 < η) (hj : η*B ≤ J) (m k D : ℝ) :
    ∃ u : BlockRecord, u.1 = e ∧ RecordedBlock n B f m k u ∧ Stamped xs B f a J m k η D u := by
  let zs := fields xs f (B/f)
  have hz : zs.length * f = B := by simp [zs,fields,slices,Nat.div_mul_cancel hf]
  have hn : zs.sum ≤ n := by
    unfold zs
    rw [fields_sum]
    simpa using (slice_mass xs 0 (B/f*f)).trans hxs
  let bad := decide (LargeDeficit xs B η D)
  have hb : bad = true ↔ LargeDeficit xs B η D := by simp [bad]
  by_cases hl : e = false ∧ bad = false
  · obtain ⟨v,φ,hv⟩ := choose_scale (D:=D) xs a hB hη hj (by
      intro h
      have := hb.mpr h
      simp [hl.2] at this)
    let p := (v,if v = 0 then none else some φ,(zone B a J v φ).value k (m*k) xs)
    let u : BlockRecord := (e,bad,zs,some p)
    have h : live u := hl
    have he : scaleOf u = v := rfl
    have hφ : phaseOf u = if v = 0 then 0 else φ := by
      by_cases hx : v = 0 <;> simp [phaseOf,dataOf,u,p,hx]
    refine ⟨u,rfl,⟨hz,hn,?_⟩,rfl,hb,?_,?_,fun h' => (h' h).elim⟩
    · intro w hw
      have hw' : p = w := by simpa [u] using hw
      subst w
      exact zone_record xs hxs ha hv m k
    · intro _
      rw [he,hφ]
      refine ⟨hv.small,hv.fits,hv.cutoff,fun hp => ?_⟩
      rw [ite_eq_right hp.ne']
      exact hv.pos hp
    · rw [blockZone,ite_eq_left h,he,hφ]
      change _ = (zone B a J v φ).value k (m*k) xs
      by_cases hx : v = 0 <;> simp [zone,hx]
  · let u : BlockRecord := (e,bad,zs,none)
    have h : ¬ live u := hl
    refine ⟨u,rfl,⟨hz,hn,by simp [u]⟩,rfl,hb,fun h' => (h h').elim,?_,fun _ => rfl⟩
    rw [blockZone,ite_eq_right h]
    rfl

variable {N : ℕ}

theorem blockZone_size (B a J : ℕ) (u : BlockRecord) : (blockZone B a J u).size = B := by
  unfold blockZone zone
  split_ifs <;> rfl

theorem blockZone_fits {xs : List ℕ} {u : BlockRecord}
    (h : Stamped xs B f a J m k η D u) (ha : a+J ≤ B) (hm : (J:ℝ) = m*B) :
    (blockZone B a J u).fits m := by
  unfold blockZone zone
  split
  · rename_i hl
    split
    · trivial
    · rename_i hp
      have hv := h.choice hl
      have hp' := Nat.pos_of_ne_zero hp
      exact ⟨hp',(hv.pos hp').2.1,hv.fits,ha,hm.le⟩
  · trivial

def allZones (B a J rem : ℕ) (u : Fin N → BlockRecord) :=
  (List.ofFn fun i => blockZone B a J (u i)) ++ [Region.skip rem]

theorem zones_size (B a J rem : ℕ) (u : Fin N → BlockRecord) :
    ((allZones B a J rem u).map Region.size).sum = N*B + rem := by
  simp only [allZones,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,List.map_ofFn,Function.comp_def,
    blockZone_size,Fin.sum_ofFn]
  simp [Region.size]

theorem zones_value (xs : List ℕ) (B a J rem : ℕ) (u : Fin N → BlockRecord) (m k : ℝ) :
    raw k (m*k) (allZones B a J rem u) xs =
      ∑ i, (blockZone B a J (u i)).value k (m*k) (suffixAt xs B i.val) := by
  induction N generalizing xs with
  | zero => simp [allZones,raw,Region.value]
  | succ N ih =>
    rw [Fin.sum_univ_succ,allZones,List.ofFn_succ,List.cons_append,raw,blockZone_size]
    have h := ih (xs.drop B) (fun i => u i.succ)
    unfold allZones at h
    rw [h]
    simp only [suffixAt,Fin.val_zero,zero_mul,List.drop_zero,Fin.val_succ,Nat.succ_mul,
      List.drop_drop,Nat.add_comm B]

theorem common_value (xs : List ℕ) (rem : ℕ) (u : Fin N → BlockRecord)
    (h : ∀ i, Stamped (suffixAt xs B i.val) B f a J m k η D (u i)) :
    raw k (m*k) (allZones B a J rem u) xs =
      ∑ i ∈ univ.filter (fun i => live (u i)), paid (u i) := by
  rw [zones_value,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [(h i).value]
  split
  · rfl
  · exact (h i).skipped ‹_›

run_cmd do
  for result in #[``choose_scale, ``zone_record, ``make_stamp, ``blockZone_size, ``blockZone_fits, ``zones_size, ``zones_value, ``common_value] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

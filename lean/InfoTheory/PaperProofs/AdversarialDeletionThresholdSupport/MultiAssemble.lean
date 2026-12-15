import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiRealize
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiClassWord
import Mathlib.Data.Finset.Sort

/-! Recover the entire layout from the shared block records. -/
noncomputable section
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation
open Finset
open scoped Classical

variable {N n M B f a J j lead z : ℕ} {m k η D t : ℝ}

def exceptions (u : Fin N → BlockRecord) := univ.filter fun i => (u i).1 = true

/-- A single word, with its leading and trailing counts, common block
fields, and the middle-interval estimate on nonexceptional blocks. -/
structure WordFields (w : List Bool) (M B f a J lead z : ℕ) (m k η D : ℝ)
    (u : Fin N → BlockRecord) : Prop where
  header : (pairParseUnits w).1 = lead
  length : (pairParseUnits w).2.length = M
  tail : (suffixAt (pairParseUnits w).2 B N).sum = z
  stamped : ∀ i, Stamped (suffixAt (pairParseUnits w).2 B i.val) B f a J m k η D (u i)
  regular : ∀ i, (u i).1 = false → RegularAt (suffixAt (pairParseUnits w).2 B i.val) B a J m η

theorem assemble_class (hj : 2 ≤ j) (C : Finset (List Bool)) (hc : j ≤ C.card)
    (u : Fin N → BlockRecord) (hM : 0 < M) (hmj : n ≤ 2*M) (hB : 0 < B)
    (hsmall : (B:ℝ) ≤ η*M) (hf : 0 < f) (hdiv : f ∣ B) (hfs : (f:ℝ) ≤ η^2*B)
    (hN : N = M/B) (ha : a+J+a = B) (hJ : (J:ℝ) = m*B)
    (hT : ⌊t*B⌋₊ + ⌊m*D*B⌋₊ ≤ a)
    (hex : ((exceptions u).card:ℝ)*B ≤ η*M)
    (hw : ∀ w ∈ C, w.length = n ∧ WordFields w M B f a J lead z m k η D u) :
    ∃ layout : ClassLayout C n j m D t k η, layout.B = B := by
  have hcard : Fintype.card (Fin j) ≤ Fintype.card ↥C := by simpa using hc
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le hcard
  let w₀ := pick ⟨0,by omega⟩
  let gaps (w : ↥C) := (pairParseUnits w.val).2
  let base := gaps w₀
  let g := fun i => gaps (pick i)
  let alive := univ.filter (fun i => live (u i))
  let ids := alive.sort (· ≤ ·)
  let block := fun (i : Fin N) => assembled g base (i.val*B) B f a J (u i)
  have hword (w : ↥C) := (hw w.val w.property).2
  have hs (w : ↥C) (i : Fin N) : Stamped (suffixAt (gaps w) B i.val) B f a J m k η D (u i) :=
    (hword w).stamped i
  have hd : ids.Nodup := sort_nodup _ _
  have hl (i : Fin N) : i ∈ ids ↔ live (u i) := by simp [ids,alive]
  have hnb : N*B ≤ M := by rw [hN]; exact Nat.div_mul_le_self M B
  have hbound (i : Fin N) : i.val*B+B ≤ M := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right B i.isLt).trans hnb
  have hlen (w : ↥C) : (gaps w).length = M := (hword w).length
  have htail : ((M-N*B:ℕ):ℝ) ≤ η*M := by
    have h := Nat.mod_lt M hB
    have he := Nat.mod_add_div M B
    rw [← hN,mul_comm B] at he
    exact le_trans (by exact_mod_cast (show M-N*B ≤ B by omega)) hsmall
  have expand (w : ↥C) : w.val = List.replicate lead false ++ unitGapWord false (gaps w) := by
    rw [← (hword w).header]
    exact pairParseUnits_expand _
  refine ⟨⟨M,B,N,f,lead,M-N*B,z,gaps,pick,(fun i => wordPieces (g i) lead f B N),
    blockGrid base B N,exceptions u,ids,block,allZones B a J (M-N*B) u,hmj,hM,hlen,expand,
    ?_,?_,hB,hsmall,hf,hfs,by omega,htail,hex,hd,?_,?_,fun _ _ => rfl,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i
    exact (wordPieces_expand (g i) lead N hdiv).trans (expand (pick i)).symm
  · intro i
    have he (l : Fin N) := (hs (pick i) l).grid.symm.trans (hs w₀ l).grid
    have h := wordPieces_counts lead (hnb.trans_eq (hlen (pick i)).symm) he
    rw [hlen (pick i),show (suffixAt (gaps (pick i)) B N).sum = z from (hword (pick i)).tail] at h
    exact h
  · intro i hi hi'
    have h1 : (u i).1 = false := by simpa [exceptions] using hi
    have h2 : (u i).2.1 = true := by
      by_contra h
      exact hi' ((hl i).mpr ⟨h1,by simpa using h⟩)
    exact (hs w₀ i).flag.mp h2
  · change lead + (∑ i : Fin N, ((suffixAt base B i.val).take B).sum) + z = n-M
    have he := mass_partition base B N
    rw [show (suffixAt base B N).sum = z from (hword w₀).tail] at he
    have hh : lead + base.sum = w₀.val.count false := by
      rw [← (hword w₀).header]
      exact (pairParseUnits_counts _).2
    have h1 : w₀.val.count true = M := (pairParseUnits_counts _).1.symm.trans (hlen w₀)
    have h2 := pairCountBits w₀.val
    have h3 := (hw _ w₀.property).1
    omega
  · intro i hi
    have hl' := (hl i).mp hi
    exact assembled_survivor hB hdiv (by omega) hl' (hs w₀ i) (fun l => hs (pick l) i)
      (fun l => (hword (pick l)).regular i hl'.1)
  · intro I hI
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hI
    exact assembled_fits g base ((hs w₀ i).choice ((hl i).mp hi)) (hbound i) ha hT
  · rw [List.pairwise_map]
    have hsort : ids.Pairwise (· < ·) := alive.sortedLT_sort.pairwise
    refine hsort.imp ?_
    intro i l hil
    change i.val*B+B ≤ l.val*B
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hil
  · intro I hI
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hI
    exact assembled_realized base ((hl i).mp hi) (fun l => hs (pick l) i)
  · intro R hR
    rcases List.mem_append.mp hR with hR | hR
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hR
      exact blockZone_fits (hs w₀ i) (by omega) hJ
    · simp only [List.mem_singleton] at hR
      rw [hR]
      trivial
  · rw [zones_size]; omega
  · intro w
    rw [common_value _ _ u (hs w),List.map_map,← List.sum_toFinset _ hd]
    have he : ids.toFinset = alive := by simp [ids]
    rw [he]
    rfl

def fineSize (η : ℝ) (B : ℕ) := (2:ℕ)^⌊Real.logb 2 (η^2*B)⌋₊

def readRows (N : ℕ) (s : Signature) (i : Fin N) : BlockRecord :=
  s.2[i.val]?.getD (false,false,[],none)

theorem readRows_encode (u : Fin N → BlockRecord) (h) :
    readRows N (h,List.ofFn u) = u := by
  funext i
  simp [readRows,i.isLt]

/-- All shape parameters are recovered from the signature header and
fixed theorem parameters, independently of the original word. -/
def Prepared (n r x y : ℕ) (m D t k η : ℝ) (w : List Bool) (s : Signature) :=
  let M := s.1.2.1
  let d := s.1.2.2.1
  let T := Nat.clog 2 M
  let B := 2^(T-d)
  let a := x*2^(T-(d+r))
  let J := y*2^(T-(d+r))
  let f := fineSize η B
  let u := readRows (M/B) s
  Recorded n r m η k s ∧ 0 < M ∧ n ≤ 2*M ∧ 2^T ≤ 2*n ∧
  d ≤ depthLimit r m η (2^T) ∧ 2^T = 2^d*B ∧ (B:ℝ) ≤ η*M ∧
  0 < f ∧ f ∣ B ∧ (f:ℝ) ≤ η^2*B ∧ a+J+a = B ∧ (J:ℝ) = m*B ∧
  ⌊t*B⌋₊ + ⌊m*D*B⌋₊ ≤ a ∧ ((exceptions u).card:ℝ)*B ≤ η*M ∧
  WordFields (pairOrientWord s.1.1 w) M B f a J s.1.2.2.2.1 s.1.2.2.2.2 m k η D u

theorem compatible_of_prepared {r x y : ℕ} (hj : 2 ≤ j)
    (h : ∀ w : List Bool, w.length = n → ∃ s, Prepared n r x y m D t k η w s) :
    Compatible r n j m D t k η := by
  have h' (w : List Bool) : ∃ s, w.length = n → Prepared n r x y m D t k η w s := by
    by_cases hw : w.length = n
    · obtain ⟨s,hs⟩ := h w hw
      exact ⟨s,fun _ => hs⟩
    · exact ⟨((false,0,0,0,0),[]),fun he => (hw he).elim⟩
  choose sg hsg using h'
  refine ⟨sg,fun w hw => (hsg w hw).1,?_⟩
  intro s U hu hall
  have hh (w) (hw : w ∈ U) : Prepared n r x y m D t k η w s := by
    rw [← (hall w hw).2]
    exact hsg w (hall w hw).1
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨_,hM,hmj,hP,hd,he,hsmall,hf,hdiv,hfs,ha,hJ,hT,hex,_⟩ := hh w hw
  let M := s.1.2.1
  let P := 2^Nat.clog 2 M
  let B := (2:ℕ)^(Nat.clog 2 M-s.1.2.2.1)
  let C := U.image (pairOrientWord s.1.1)
  have hc : j ≤ C.card := by
    have hi : Function.Injective (pairOrientWord s.1.1) :=
      (show Function.LeftInverse (pairOrientWord s.1.1) (pairOrientWord s.1.1) from
        pairOrientWord_involutive s.1.1).injective
    rwa [show C = _ from rfl,card_image_of_injective _ hi]
  obtain ⟨a,ha'⟩ := assemble_class (lead:=s.1.2.2.2.1) (z:=s.1.2.2.2.2)
    hj C hc (readRows (M/B) s) hM hmj (show 0 < B by unfold B; positivity) hsmall
    hf hdiv hfs rfl ha hJ hT hex (by
      intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hz'⟩ := hh z hz
      exact ⟨by rw [pairOrientWord_length]; exact (hall z hz).1,hz'⟩)
  have hMP : M ≤ P := Nat.le_pow_clog (by decide) M
  exact ⟨a,P,hmj.trans (Nat.mul_le_mul_left 2 hMP),hP,hd,by rwa [ha']⟩

run_cmd do
  for result in #[``assemble_class, ``readRows_encode, ``compatible_of_prepared] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

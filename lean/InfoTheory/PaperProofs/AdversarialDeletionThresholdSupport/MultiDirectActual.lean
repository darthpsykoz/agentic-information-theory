import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiDirectMean

/-! Actual j-word matches of the cells used by the single-ended alignment. -/

open scoped BigOperators List

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- An uncovered run of units, a complete phase cell, or one unit of a
surviving zero-scale block. -/
inductive ClockDirectPiece
  | uncovered (width : ℕ)
  | phaseCell (width : ℕ)
  | zeroScaleUnit

def ClockDirectPiece.width : ClockDirectPiece → ℕ
  | .uncovered v => v
  | .phaseCell v => v
  | .zeroScaleUnit => 1

noncomputable def ClockDirectPiece.capacity (k S : ℝ) : ClockDirectPiece → ℝ
  | .uncovered _ => 0
  | .phaseCell v => k*v
  | .zeroScaleUnit => S

noncomputable def ClockDirectPiece.credit (k S : ℝ) (p : ClockDirectPiece) (g : List ℕ) : ℝ :=
  match p with
  | .uncovered _ => 0
  | .phaseCell v => min ((g.sum-v : ℕ) : ℝ) (p.capacity k S)
  | .zeroScaleUnit => if 0<g.sum then S else 0

private theorem multiDirect_capacity_nonneg (p : ClockDirectPiece) {k S : ℝ}
    (hk : 0≤k) (hS : 0≤S) : 0≤p.capacity k S := by
  cases p <;> simp [ClockDirectPiece.capacity, mul_nonneg, hk, hS]

private theorem multiDirect_credit_bounds (p : ClockDirectPiece) (g : List ℕ) {k S : ℝ}
    (hk : 0≤k) (hS : 0≤S) : p.credit k S g ∈ Set.Icc 0 (p.capacity k S) := by
  have hp := multiDirect_capacity_nonneg p hk hS
  cases p <;> simp only [ClockDirectPiece.credit, Set.mem_Icc] at *
  · simp [ClockDirectPiece.capacity]
  · exact ⟨le_min (Nat.cast_nonneg _) hp,min_le_right _ _⟩
  · simp only [ClockDirectPiece.capacity]
    split_ifs <;> simp [hS]

/-- Every finite family of equally wide phase cells has a single common
subsequence realizing its minimum capped contribution. -/
theorem multiDirect_cell_witness {j : ℕ} (hj : 0<j) (p : ClockDirectPiece) (g : Fin j → List ℕ)
    (hg : ∀ i, (g i).length=p.width) {k S : ℝ} (hk : 0≤k) (hS : S ∈ Set.Ioc 0 1) :
    ∃ z : List Bool, (p.width : ℝ)+p.capacity k S*(∏ a, p.credit k S (g a)/p.capacity k S)≤z.length ∧
        ∀ a, z.Sublist (unitGapWord false (g a)) := by
  let c := p.capacity k S
  let u (a : Fin j) := p.credit k S (g a)/c
  have hc : 0≤c := multiDirect_capacity_nonneg p hk hS.1.le
  have hu (a : Fin j) : u a∈Set.Icc 0 1 := by
    have h := multiDirect_credit_bounds p (g a) hk hS.1.le
    by_cases h0 : c=0
    · simp [u,h0]
    · exact ⟨div_nonneg h.1 hc,(div_le_one (lt_of_le_of_ne hc (Ne.symm h0))).mpr h.2⟩
  have hcredit (a : Fin j) : c*(∏ b, u b)≤p.credit k S (g a) := by
    by_cases h0 : c=0
    · simpa only [h0,zero_mul] using (multiDirect_credit_bounds p (g a) hk hS.1.le).1
    · have hp : ∏ b, u b≤u a := by
        have hh := Finset.prod_le_prod_of_subset_of_le_one₀
          (Finset.subset_univ ({a} : Finset (Fin j))) (fun b _ => (hu b).1) (fun b _ _ => (hu b).2)
        simpa only [Finset.prod_singleton] using hh
      refine (mul_le_mul_of_nonneg_left hp hc).trans_eq ?_
      dsimp only [u]
      field_simp
  have hones : ∀ a, (List.replicate p.width true).Sublist (unitGapWord false (g a)) :=
    fun a => by simp [List.replicate_sublist_iff,hg a]
  cases p with
  | uncovered v =>
    refine ⟨List.replicate v true,?_,hones⟩
    simp [ClockDirectPiece.width, ClockDirectPiece.capacity]
  | phaseCell v =>
    haveI : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
    obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin j))
      (fun b => (g b).sum) Finset.univ_nonempty
    have hmin' (b : Fin j) : (g a).sum≤(g b).sum := hmin b (Finset.mem_univ _)
    by_cases hv : v < (g a).sum
    · refine ⟨List.replicate (g a).sum false,?_,?_⟩
      · rw [List.length_replicate]
        have ht := (hcredit a).trans (min_le_left (( (g a).sum-v : ℕ) : ℝ) c)
        change c*(∏ b, u b) ≤ (( (g a).sum-v : ℕ) : ℝ) at ht
        have hV : (v : ℝ)+(((g a).sum-v : ℕ) : ℝ)=((g a).sum : ℝ) := by
          rw [← Nat.cast_add,Nat.add_sub_cancel' hv.le]
        change (v : ℝ)+c*(∏ b,u b)≤((g a).sum : ℝ)
        linarith only [ht,hV]
      · intro b
        simpa [List.replicate_sublist_iff] using hmin' b
    · refine ⟨List.replicate v true,?_,hones⟩
      rw [List.length_replicate]
      have ht := (hcredit a).trans (min_le_left (((g a).sum-v : ℕ) : ℝ) c)
      rw [Nat.sub_eq_zero_of_le (le_of_not_gt hv),Nat.cast_zero] at ht
      change (v : ℝ)+c*(∏ b,u b)≤v
      linarith
  | zeroScaleUnit =>
    by_cases hz : ∀ a, 0<(g a).sum
    · refine ⟨[true,false],?_,?_⟩
      · haveI : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
        let a : Fin j := Classical.choice inferInstance
        have ht := hcredit a
        simp only [ClockDirectPiece.credit,if_pos (hz a)] at ht
        change 1+c*(∏ b,u b)≤(2 : ℝ)
        linarith [hS.2]
      · intro a
        obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp (hg a)
        have hpos : 0<x := by simpa [hx] using hz a
        have hz' : (List.replicate 1 false).Sublist (List.replicate x false) := by
          apply List.replicate_sublist_iff.mpr
          simpa only [List.count_replicate_self] using Nat.succ_le_of_lt hpos
        simpa [hx,unitGapWord] using hz'.cons_cons true
    · push_neg at hz
      obtain ⟨a,ha⟩ := hz
      refine ⟨[true],?_,hones⟩
      have ht := hcredit a
      simp only [ClockDirectPiece.credit,if_neg (not_lt_of_ge ha)] at ht
      change 1+c*(∏ b,u b)≤(1 : ℝ)
      linarith

private theorem multiDirect_flatten_sublist {d : ℕ} {f g : Fin d → List Bool}
    (h : ∀ i, (f i).Sublist (g i)) : (List.ofFn f).flatten.Sublist (List.ofFn g).flatten := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [List.ofFn_succ,List.flatten_cons]
    exact (h 0).append (ih fun i => h i.succ)

private theorem multiDirect_flatten_length {d : ℕ} (f : Fin d → List Bool) :
    (List.ofFn f).flatten.length = ∑ i,(f i).length := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [List.ofFn_succ,List.flatten_cons,List.length_append,Fin.sum_univ_succ]
    rw [ih]

/-- The coded truncated excess from the actual pieces of a signature
class obeys the printed strict bound, with the given common capacity. -/
theorem multiDirect_signature_bound {j d M : ℕ} (hj : 2≤j) (hM : 0<M) (C : Finset (List Bool))
    (hC : j≤C.card) (p : Fin d → ClockDirectPiece) (g : ↥C → Fin d → List ℕ)
    (commonLead : List Bool) (hlen : ∀ w i, (g w i).length=(p i).width)
    (hword : ∀ w : ↥C, w.val=commonLead++(List.ofFn fun i => unitGapWord false (g w i)).flatten)
    (hwidth : ∑ i, (p i).width = M)
    {m k r L : ℝ} (hk : 0≤k) (hmk : m*k ∈ Set.Ioc 0 1) (hr : 0<r)
    (hcap : ∑ i, (p i).capacity k (m*k) ≤ (m*k)*M)
    (hL : ∀ w, ∑ i, (p i).credit k (m*k) (g w i)=L)
    (hbad : ∀ f : Fin j → ↥C, Function.Injective f →
      ∀ z : List Bool, (∀ i, z.Sublist (f i).val) → (z.length : ℝ)<(1+r)*M) :
    L/M < (m*k)^(1-1/(j : ℝ)) * (r+(j.choose 2 : ℝ)/(C.card : ℝ))^(1/(j : ℝ)) := by
  classical
  haveI : Nonempty ↥C := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by omega))
  let c i := (p i).capacity k (m*k)
  let u (w : ↥C) i := (p i).credit k (m*k) (g w i)/c i
  have hc (i : Fin d) : 0≤c i := multiDirect_capacity_nonneg (p i) hk hmk.1.le
  have hu (w : ↥C) (i : Fin d) : u w i ∈ Set.Icc 0 1 := by
    have h := multiDirect_credit_bounds (p i) (g w i) hk hmk.1.le
    by_cases h0 : c i=0
    · simp [u,h0]
    · exact ⟨div_nonneg h.1 (hc i),(div_le_one (lt_of_le_of_ne (hc i) (Ne.symm h0))).mpr h.2⟩
  have he (w : ↥C) (i : Fin d) : c i*u w i=(p i).credit k (m*k) (g w i) := by
    by_cases h0 : c i=0
    · have h := multiDirect_credit_bounds (p i) (g w i) hk hmk.1.le
      exact (by rw [h0,zero_mul] : c i*u w i=0).trans
        (le_antisymm (h0 ▸ h.2) h.1).symm
    · dsimp only [u]
      field_simp
  have hL' (w : ↥C) : ∑ i, c i*u w i=L := by simp_rw [he,hL]
  have hlt (f : Fin j → ↥C) (hf : Function.Injective f) :
      (∑ i, c i * ∏ a, u (f a) i) < r*M := by
    choose z hlenZ hsub using fun i => multiDirect_cell_witness (by omega : 0<j) (p i)
      (fun a => g (f a) i) (fun a => hlen (f a) i) hk hmk
    let Z := (List.ofFn z).flatten
    have hsub' (a : Fin j) : Z.Sublist (f a).val := by
      rw [hword (f a)]
      exact (multiDirect_flatten_sublist fun i => hsub i a).trans (List.sublist_append_right _ _)
    have hlt' := hbad f hf Z hsub'
    have hle := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hlenZ i)
    rw [Finset.sum_add_distrib,← Nat.cast_sum, hwidth,← Nat.cast_sum,← multiDirect_flatten_length] at hle
    change (M : ℝ)+∑ i, c i*(∏ a, u (f a) i)≤Z.length at hle
    linarith
  simpa only [Fintype.card_coe] using multiDirect_truncatedTotal_bound
    (by omega : 0<j) hmk hr (Nat.cast_pos.mpr hM) c u hc hu hcap hL' hlt

/-- The complete cells of a recorded phase use at most the middle
interval's capacity. -/
theorem multiDirect_phase_capacity {J B v phi : ℕ} {m k : ℝ}
    (hv : 0<v) (hphi : phi<v) (hk : 0≤k) (hJ : (J : ℝ)≤m*B) :
    (∑ _ ∈ phaseWindowStarts J v phi, (ClockDirectPiece.phaseCell v).capacity k (m*k)) ≤ (m*k)*B := by
  rw [phaseWindowStarts_eq_map hv hphi,Finset.sum_const,Finset.card_map,Finset.card_range,nsmul_eq_mul]
  have hcount : ((J-phi)/v)*v≤J := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hcount' : ((((J-phi)/v)*v : ℕ) : ℝ) ≤ J := Nat.cast_le.mpr hcount
  push_cast at hcount'
  have h := mul_le_mul_of_nonneg_left (hcount'.trans hJ) hk
  dsimp [ClockDirectPiece.capacity]
  nlinarith

/-- The indicator cells of a surviving zero-scale block use exactly its
prescribed capacity. -/
theorem multiDirect_zeroScale_capacity (B : ℕ) (m k : ℝ) :
    (∑ _ : Fin B, ClockDirectPiece.zeroScaleUnit.capacity k (m*k)) = (m*k)*B := by
  simp [ClockDirectPiece.capacity,nsmul_eq_mul,mul_comm]

end InfoTheory.PaperProofs.AdversarialDeletionThreshold

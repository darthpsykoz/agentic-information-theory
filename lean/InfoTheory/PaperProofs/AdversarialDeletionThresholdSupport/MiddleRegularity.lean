import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityFull
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiSignatureCount

/-! Proposition 1, using the entropy budget of the actual translated label
law. We test the sum of child divergences instead of controlling the worst
child. This retains the factor m, even for a large middle run of children. -/

noncomputable section
open Finset InfoTheory InfoTheory.Bridge
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

variable {X : Type} [Fintype X]

private theorem event_pinsker (P Q : ProbDist X) (hac : AbsCont P Q)
    (S : Finset X) {η : ℝ} (hη : 0 ≤ η) :
    4*η*(regularityEventMass Q S - regularityEventMass P S) ≤
      klDivergence P Q + 2*η^2 := by
  have h := (abs_le.mp (regularityEventMass_diff_le_tv P Q S)).1
  have hp := pinsker_inequality P Q hac
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hl := mul_le_mul_of_nonneg_right hlog (klDivergence_nonneg P Q hac)
  linarith only [hl,hp,sq_nonneg (η-tvDistance P Q),mul_le_mul_of_nonneg_left h hη]

/-- A run of u children has event mass at least the parent mass minus η
whenever the total KL cost of all the children is at most 2uη². -/
theorem middle_mass {n u : ℕ} (hu : 0 < u) (Q : ProbDist X)
    (p : Fin n → ProbDist X) (e : Fin u ↪ Fin n)
    (hac : ∀ i, AbsCont (p i) Q) {η : ℝ} (hη : 0 < η)
    (hcost : (∑ i, klDivergence (p i) Q) ≤ 2*u*η^2) (S : Finset X) :
    regularityEventMass Q S - η ≤ regularityEventMass (dyadicLawMean hu (p ∘ e)) S := by
  have hd : ∑ i : Fin u, klDivergence (p (e i)) Q ≤ 2*u*η^2 := by
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map e))
      (f := fun i => klDivergence (p i) Q) (fun i _ _ => klDivergence_nonneg _ _ (hac i))
    rw [sum_map] at h
    exact h.trans hcost
  have h := sum_le_sum (s := univ) fun i _ => event_pinsker (p (e i)) Q (hac (e i)) S hη.le
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have heq : regularityEventMass (dyadicLawMean hu (p ∘ e)) S =
      (∑ i, regularityEventMass (p (e i)) S)/(u:ℝ) := by
    unfold regularityEventMass dyadicLawMean
    simp only [Function.comp_apply,← sum_div]
    rw [sum_comm]
  rw [heq,le_div_iff₀ (by positivity : (0:ℝ)<u)]
  apply le_of_mul_le_mul_left _ hη
  linarith only [hd,h]

def bases (T K : ℕ) (i : Fin K) : RegularityLabelCoordinate where
  numerator := 1
  denominator := 1
  base := i.val+1
  last := ((2^T)/(i.val+1)).log2
  numerator_pos := by decide
  denominator_pos := by decide
  base_pos := by omega

theorem bases_last (T K : ℕ) (i : Fin K) : (bases T K i).last ≤ T := by
  change ((2^T)/(i.val+1)).log2 ≤ T
  have h := Nat.log_mono_right (b:=2) (Nat.div_le_self (2^T) (i.val+1))
  simpa only [← Nat.log2_eq_log_two,Nat.log2_two_pow] using h

variable {T K d r : ℕ}

def childCost (g : ℤ → ℕ) (T K d r : ℕ) (i : Fin (2^d)) : ℝ :=
  ∑ j : Fin (2^r), klDivergence
    (regularityDyadicLabelLaw g (bases T K) (bases_last T K) T (d+r) (regularityChildIndex i j))
    (regularityDyadicLabelLaw g (bases T K) (bases_last T K) T d i)

private theorem child_ac (g : ℤ → ℕ) (h : d+r ≤ T) (i : Fin (2^d)) (j : Fin (2^r)) :
    AbsCont (regularityDyadicLabelLaw g (bases T K) (bases_last T K) T (d+r)
      (regularityChildIndex i j))
      (regularityDyadicLabelLaw g (bases T K) (bases_last T K) T d i) := by
  rw [regularityDyadicLabelLaw_refine g _ _ h i]
  exact dyadicLawMean_absCont _ _ j

def ent (g : ℤ → ℕ) (T K : ℕ) := regularityConditionalLabelEntropy g (bases T K) (bases_last T K) T

theorem middle_exception (g : ℤ → ℕ) (h : d+r ≤ T) {η m : ℝ}
    (hη : 0 < η) (hm : 0 < m)
    (hcost : ent g T K d - ent g T K (d+r) ≤ m*η^3) :
    regularityParentMass (fun i => 2*m*(2:ℝ)^r*η^2 < childCost g T K d r i) ≤ η/2 := by
  classical
  unfold ent at hcost
  rw [regularityConditionalLabelEntropy_drop _ _ _ h] at hcost
  let A := 2*m*(2:ℝ)^r*η^2
  have hp : 0 < A := by unfold A; positivity
  have hsum : (∑ i, if A < childCost g T K d r i then (1:ℝ) else 0)*A ≤
      ∑ i, childCost g T K d r i := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    split
    · rename_i hx
      simpa using hx.le
    · rw [zero_mul]
      exact sum_nonneg fun j _ => klDivergence_nonneg _ _ (child_ac g h i j)
  change (∑ i, childCost g T K d r i/(2:ℝ)^r)/(2:ℝ)^d ≤ _ at hcost
  rw [← sum_div,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at hcost
  unfold regularityParentMass
  rw [← sum_div,Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  apply (hsum.trans hcost).trans_eq
  unfold A
  ring


private theorem telescope (E : ℕ → ℝ) (s r N : ℕ) (H c : ℝ) (hE : E s ≤ H)
    (hn : ∀ d, 0 ≤ E d) (hc : H < (N+1:ℝ)*c) :
    ∃ d, s ≤ d ∧ d ≤ s+r*N ∧ E d - E (d+r) ≤ c := by
  by_contra! h
  have hi (i : ℕ) (hi : i ≤ N+1) : (i:ℝ)*c + E (s+r*i) ≤ E s := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hd := h (s+r*i) (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : i ≤ N)) _)
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.cast_succ]
      linarith only [ih (by omega),hd]
  have hf := hi (N+1) le_rfl
  rw [Nat.cast_add,Nat.cast_one] at hf
  linarith only [hf,hE,hc,hn (s+r*(N+1))]

theorem middle_depth (g : ℤ → ℕ) (T r : ℕ) {η m : ℝ} (hη : 0 < η) (hm : 0 < m) :
    ∃ d, ⌈Real.logb 2 (2/η)⌉₊ ≤ d ∧ d ≤ depthLimit r m η (2^T) ∧
      ent g T ⌈2/η⌉₊ d - ent g T ⌈2/η⌉₊ (d+r) ≤ m*η^3 := by
  let K := ⌈2/η⌉₊
  let H := (K:ℝ)*Real.logb 2 (2+Real.logb 2 (↑(2^T:ℕ)))
  have hup (d : ℕ) : ent g T K d ≤ H := by
    have he : H = (K:ℝ) * log2 (↑(T+2:ℕ)) := by
      unfold H
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one]
      unfold Real.logb log2
      push_cast
      rw [add_comm (2:ℝ)]
    rw [he]
    unfold ent regularityConditionalLabelEntropy
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^d)).mpr
    have h := sum_le_sum (s := univ) fun i =>
      fun _ => regularity_labelEntropy_le K (show 0 < T+2 by omega)
        (regularityDyadicLabelLaw g (bases T K) (bases_last T K) T d i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm] at h
    exact h
  have hc : 0 < m*η^3 := by positivity
  exact telescope (ent g T K) _ r ⌊H/(m*η^3)⌋₊ H _ (hup _)
    (fun _ => div_nonneg (sum_nonneg fun _ _ => shannonEntropy_nonneg _) (by positivity))
    ((div_lt_iff₀ hc).mp (Nat.lt_floor_add_one _))

/-- The progression rounding works directly with real η. -/
theorem middle_round {η : ℝ} {v : ℕ} (hη : 0 < η) (hη' : η < 1)
    (hv : 0 < v) :
    ∃ a k, 0 < a ∧ a ≤ ⌈2/η⌉₊ ∧ pairingWidth a k ≤ v ∧
      (v:ℝ) - pairingWidth a k ≤ η*v := by
  by_cases hsmall : v ≤ ⌈2/η⌉₊
  · exact ⟨v,0,hv,hsmall,by simp [pairingWidth],by simp [pairingWidth]; positivity⟩
  have hbig : 2 < η*v := by
    have h : 2/η < (v:ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast lt_of_not_ge hsmall)
    linarith only [(div_lt_iff₀ hη).mp h]
  let t := ⌊η*v⌋₊
  let k := t.log2
  let b := 2^k
  have ht : 0 < t := Nat.floor_pos.mpr (by linarith)
  have hb : 0 < b := by unfold b; positivity
  have hlo : (b:ℝ) ≤ η*v := (Nat.cast_le.mpr (Nat.log2_self_le ht.ne')).trans
    (Nat.floor_le (by positivity))
  have hhi : η*v < 2*(b:ℝ) := by
    have h : t < 2*b := by
      unfold b
      rw [mul_comm,← pow_succ]
      exact (Nat.log2_lt ht.ne').mp (Nat.lt_succ_self k)
    exact (Nat.lt_floor_add_one (η*v)).trans_le (by exact_mod_cast h)
  have hv' : b ≤ v := by
    have hh := hlo.trans (mul_le_of_le_one_left (Nat.cast_nonneg v) hη'.le)
    exact_mod_cast hh
  have ha : 0 < v/b := Nat.div_pos hv' hb
  have hw := Nat.div_mul_le_self v b
  have hw' : ((v/b:ℕ):ℝ)*b ≤ v := by exact_mod_cast hw
  refine ⟨v/b,k,ha,?_,hw,?_⟩
  · have h : ((v/b:ℕ):ℝ) ≤ 2/η := by
      apply (le_div_iff₀ hη).mpr
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hb : 0 < (b:ℝ))
      linarith only [mul_le_mul_of_nonneg_left hw' hη.le,hhi]
    exact_mod_cast h.trans (Nat.le_ceil _)
  · have h : v ≤ v/b*b+b := by
      have he := Nat.mod_add_div v b
      rw [Nat.mul_comm b] at he
      have := Nat.mod_lt v hb
      omega
    have h' : (v:ℝ) ≤ (↑(v/b*b):ℝ)+b := by exact_mod_cast h
    change (v:ℝ) - (↑(v/b*b):ℝ) ≤ η*v
    linarith


private def runIndex {u a N : ℕ} (h : a+u ≤ N) : Fin u ↪ Fin N where
  toFun i := ⟨a+i.val,by omega⟩
  inj' := fun i j he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

theorem middle_event (g : ℤ → ℕ) (h : d+r ≤ T) (i : Fin (2^d)) {a u : ℕ}
    (hu : 0 < u) (ha : a+u ≤ 2^r) {η : ℝ} (hη : 0 < η)
    (hcost : childCost g T K d r i ≤ 2*u*η^2) (S : Finset (Fin K → Fin (T+2))) :
    let b : ℕ := 2^(T-(d+r))
    regularityEventMass (regularityDyadicLabelLaw g (bases T K) (bases_last T K) T d i) S - η ≤
      regularityEventMass (regularityIntervalLabelLaw g (bases T K) (bases_last T K)
        (len:=u*b) (by positivity) (regularityBlockStart T d i + (↑(a*b):ℤ))) S := by
  let b : ℕ := 2^(T-(d+r))
  let left := regularityBlockStart T d i
  let p := fun j : Fin (2^r) => regularityDyadicLabelLaw g (bases T K) (bases_last T K)
    T (d+r) (regularityChildIndex i j)
  have hp := middle_mass hu _ p (runIndex ha) (child_ac g h i) hη hcost S
  dsimp only
  rw [regularityIntervalLabelLaw_refine _ _ _ hu (show 0<b by unfold b; positivity)]
  have he : p ∘ runIndex ha = fun j : Fin u =>
      regularityIntervalLabelLaw g (bases T K) (bases_last T K) (len:=b)
        (by unfold b; positivity) (left + (↑(a*b):ℤ) + (↑(j.val*b):ℤ)) := by
    funext j
    unfold p
    simp only [Function.comp_apply,regularityDyadicLabelLaw,regularityBlockStart_child h]
    congr 1
    change left + (↑((a+j.val)*b):ℤ) = _
    push_cast
    ring
  rw [he] at hp
  exact hp

def deficit (g : ℤ → ℕ) (x : ℤ) (n v : ℕ) :=
  slidingDeficit (fun i => (g (x+(i:ℤ)):ℝ)) n 1 v

private theorem sandwich (g : ℤ → ℕ) (T K : ℕ) (x : ℤ) {n : ℕ} (hn : 0<n)
    (j : Fin K) {k : ℕ} (hk : k ≤ (bases T K j).last) :
    let S := univ.filter fun y : Fin K → Fin (T+2) => k < (y j).val
    let mass := (n:ℝ) * regularityEventMass
      (regularityIntervalLabelLaw g (bases T K) (bases_last T K) hn x) S
    let w := pairingWidth (j.val+1) k
    deficit g x n w ≤ mass ∧ mass ≤ deficit g x n w + 2*w := by
  dsimp only
  rw [regularityIntervalLabelLaw_tail_eq g _ _ hn x j hk]
  exact nestedTokenDemandSandwich g _ k _ (Nat.succ_pos j.val) hk x n hn

theorem middle_progression (g : ℤ → ℕ) (h : d+r ≤ T) (i : Fin (2^d)) {a u : ℕ}
    (hu : 0 < u) (ha : a+u ≤ 2^r) {η m : ℝ} (hη : 0 < η) (hm : 0 ≤ m)
    (hmu : (u:ℝ) = m*2^r) (hcost : childCost g T K d r i ≤ 2*u*η^2)
    {t k : ℕ} (ht : 0<t) (htK : t ≤ K) (hfit : pairingWidth t k ≤ 2^T)
    (hw : (pairingWidth t k : ℝ) ≤ η*(2:ℝ)^(T-d)) :
    let b : ℕ := 2^(T-(d+r))
    let x := regularityBlockStart T d i
    let w := pairingWidth t k
    m*deficit g x (2^(T-d)) w - (m+2)*η*2^(T-d) ≤
      deficit g (x+(↑(a*b):ℤ)) (u*b) w := by
  let j : Fin K := ⟨t-1,by omega⟩
  have hj : j.val+1 = t := by dsimp only [j]; omega
  have hk : k ≤ (bases T K j).last := by
    change k ≤ ((2^T)/(j.val+1)).log2
    rw [hj]
    have hp : 2^k ≤ (2^T)/t := (Nat.le_div_iff_mul_le ht).mpr
      (by simpa [pairingWidth,Nat.mul_comm] using hfit)
    simpa only [← Nat.log2_eq_log_two,Nat.log2_two_pow] using Nat.log_mono_right (b:=2) hp
  let b : ℕ := 2^(T-(d+r))
  let x := regularityBlockStart T d i
  let S := univ.filter fun y : Fin K → Fin (T+2) => k < (y j).val
  have he := middle_event g h i hu ha hη hcost S
  have hi := (sandwich g T K x (show 0 < 2^(T-d) by positivity) j hk).1
  have hmj := (sandwich g T K (x+(↑(a*b):ℤ)) (show 0 < u*b by unfold b; positivity) j hk).2
  have heq : (↑(u*b):ℝ) = m*2^(T-d) := by
    have hB := congrArg (fun n : ℕ => (n:ℝ)) (regularityWidth_split h)
    unfold b
    push_cast at hB ⊢
    rw [hB,hmu]
    ring
  rw [hj,Nat.cast_pow,Nat.cast_ofNat] at hi
  rw [hj,heq] at hmj
  dsimp only [regularityDyadicLabelLaw,S,x,b] at he hi hmj ⊢
  linarith only [hmj,hw,mul_le_mul_of_nonneg_left hi hm,
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ m*2^(T-d))]


private theorem round_error (g : ℤ → ℕ) (x : ℤ) (n B : ℕ) {v w : ℕ} {η : ℝ}
    (hη : 0 < η) (hw : 0 < w) (hwv : w ≤ v) (hvB : v ≤ B)
    (hd : (v:ℝ) - w ≤ η*v) :
    |deficit g x n v - deficit g x n w| ≤ η*B + 2*η*gapCount g x n := by
  have h := integerIntervalDeficitLipschitz g (left:=x) (right:=x+(n:ℤ))
    (by omega) (by norm_num : (0:ℝ) < 1) hw hwv
  have hlen : (x+(n:ℤ)-x).toNat = n := by omega
  have hz : windowZeroCount (fun i => (g (x+(i:ℤ)):ℝ)) 0 n = (gapCount g x n : ℝ) := by
    simp [windowZeroCount,gapCount,Nat.cast_sum]
  dsimp only at h
  rw [hlen,hz,one_mul] at h
  have he : 2*((v:ℝ)-w)/v ≤ 2*η := by
    have hv : 0 < v := hw.trans_le hwv
    apply (div_le_iff₀ (by positivity : (0:ℝ) < v)).mpr
    linarith
  exact h.trans (add_le_add (hd.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hvB) hη.le)) (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)))

theorem middle_local (g : ℤ → ℕ) (h : d+r ≤ T) (i : Fin (2^d)) {a u : ℕ}
    (hu : 0 < u) (ha : a+u ≤ 2^r) {η m : ℝ} (hη : 0 < η) (hη' : η < 1)
    (hm : 0 ≤ m) (hmu : (u:ℝ) = m*2^r)
    (hcost : childCost g T ⌈2/η⌉₊ d r i ≤ 2*u*η^2)
    (v : ℕ) (hv : 0 < v) (hvη : (v:ℝ) ≤ η*(2:ℝ)^(T-d)) :
    let b : ℕ := 2^(T-(d+r))
    let x := regularityBlockStart T d i
    m*deficit g x (2^(T-d)) v - (2*m+3)*η*2^(T-d) -
      2*(1+m)*η*gapCount g x (2^(T-d)) ≤ deficit g (x+(↑(a*b):ℤ)) (u*b) v := by
  let b : ℕ := 2^(T-(d+r))
  let x := regularityBlockStart T d i
  obtain ⟨t,k,ht,htK,hwv,hr⟩ := middle_round hη hη' hv
  have hw : 0 < pairingWidth t k := Nat.mul_pos ht (by positivity)
  have hvB : v ≤ 2^(T-d) := by
    exact_mod_cast hvη.trans (mul_le_of_le_one_left (by positivity) hη'.le)
  have hfit := (hwv.trans hvB).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le T d))
  have hp := middle_progression g h i hu ha hη hm hmu hcost ht htK hfit
    ((Nat.cast_le.mpr hwv).trans hvη)
  have hi := (abs_le.mp (round_error g x (2^(T-d)) _ hη hw hwv hvB hr)).2
  have hj := (abs_le.mp (round_error g (x+(↑(a*b):ℤ)) (u*b) _ hη hw hwv hvB hr)).1
  have hsub : a*b+u*b ≤ 2^(T-d) := by
    rw [← Nat.add_mul,regularityWidth_split h]
    exact Nat.mul_le_mul_right b ha
  have hz := Nat.cast_le (α := ℝ) |>.mpr (regularityGapCount_inner_le g x hsub)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hi hj
  dsimp only [b,x] at hi hj hz hp ⊢
  linarith only [hp,hj,mul_le_mul_of_nonneg_left hi hm,mul_le_mul_of_nonneg_left hz hη.le]


/-- Proposition 1. Write the dyadic subdivision as a + u + a children
and m = u / 2^r. Here r is the manuscript's a₀ and T = log₂ P.
The array can be arbitrary outside the padded range as well. -/
theorem middle_regularity (g : ℤ → ℕ) {M T r a u : ℕ} {η m : ℝ}
    (hM : 2^T < 2*M) (hmid : a+u+a = 2^r) (hu : 0 < u)
    (hm : 0 < m) (hmu : (u:ℝ) = m*2^r)
    (hη : 0 < η) (hη' : η < 1)
    (hfit : depthLimit r m η (2^T) + r ≤ T) :
    ∃ d, ⌈Real.logb 2 (2/η)⌉₊ ≤ d ∧ d ≤ depthLimit r m η (2^T) ∧
      let B : ℕ := 2^(T-d)
      let b : ℕ := 2^(T-(d+r))
      2^d * B = 2^T ∧ 2^r ∣ B ∧ (B:ℝ) ≤ η*M ∧
      (↑(a*b):ℝ) = (1-m)/2*B ∧ (↑(u*b):ℝ) = m*B ∧
      ∃ ex : Finset (Fin (2^d)), ex.card*(B:ℝ) ≤ η*M ∧
        ∀ i ∉ ex, ∀ v : ℕ, 0 < v → (v:ℝ) ≤ η*B →
          let x := regularityBlockStart T d i
          m*deficit g x B v - (2*m+3)*η*B - 2*(1+m)*η*gapCount g x B ≤
            deficit g (x+(↑(a*b):ℤ)) (u*b) v := by
  classical
  obtain ⟨d,hd0,hd,he⟩ := middle_depth g T r hη hm
  have hr : d+r ≤ T := by omega
  let B : ℕ := 2^(T-d)
  let b : ℕ := 2^(T-(d+r))
  have hB : 2^d*B = 2^T := by
    unfold B
    rw [← pow_add,Nat.add_sub_of_le (by omega : d ≤ T)]
  have hBr : B = 2^r*b := regularityWidth_split hr
  have hB' : (2:ℝ)^d * B = 2^T := by exact_mod_cast hB
  have hM' : (2:ℝ)^T < 2*M := by exact_mod_cast hM
  have hb : (B:ℝ) ≤ η*M := by
    have hh : 2/η ≤ (2:ℝ)^d := by
      have hlog : Real.logb 2 (2/η) ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd0)
      have hx := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hlog
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),Real.rpow_natCast] at hx
    have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hh) (Nat.cast_nonneg (α := ℝ) B)
    linarith only [ht, mul_lt_mul_of_pos_right (hB'.trans_lt hM') hη]
  have huB : (↑(u*b):ℝ) = m*B := by
    rw [hBr]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hmu]
    ring
  have haB : (↑(a*b):ℝ) = (1-m)/2*B := by
    have h : a*b+u*b+a*b=B := by rw [← Nat.add_mul,← Nat.add_mul,hmid,hBr]
    have hx : (↑(a*b):ℝ)+(↑(u*b):ℝ)+(↑(a*b):ℝ) = B := by exact_mod_cast h
    linarith only [huB,hx]
  let bad := fun i => 2*m*(2:ℝ)^r*η^2 < childCost g T ⌈2/η⌉₊ d r i
  let ex := univ.filter bad
  refine ⟨d,hd0,hd,hB,⟨b,hBr⟩,hb,haB,huB,ex,?_,?_⟩
  · have hx : regularityParentMass bad ≤ η/2 := middle_exception g hr hη hm he
    have heq : regularityParentMass bad = (ex.card:ℝ)/(2:ℝ)^d := by
      unfold regularityParentMass ex
      rw [← sum_div,Nat.cast_pow,Nat.cast_ofNat,sum_boole]
    rw [heq, div_le_iff₀ (by positivity)] at hx
    have h1 := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) B)
    linarith only [h1,mul_lt_mul_of_pos_left (hB'.trans_lt hM') hη]
  · intro i hi v hv hvB
    have hgood : childCost g T ⌈2/η⌉₊ d r i ≤ 2*u*η^2 := by
      have hn : ¬ bad i := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [hmu,← mul_assoc]
      exact le_of_not_gt hn
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using middle_local g hr i hu (by omega : a+u ≤ 2^r) hη hη' hm.le hmu hgood v hv
      (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hvB)

run_cmd do
  for result in #[``middle_mass, ``bases_last, ``middle_exception, ``middle_depth, ``middle_round, ``middle_event, ``middle_progression, ``middle_local, ``middle_regularity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

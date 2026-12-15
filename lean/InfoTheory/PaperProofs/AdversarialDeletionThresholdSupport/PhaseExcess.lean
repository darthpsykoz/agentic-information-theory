import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.SlidingDeficit
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Complete phase cells, the sliding-window identity, and Lemma 9. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Left endpoints of complete cells in a half-open interval, measured from
the interval's own left endpoint. -/
def phaseWindowStarts (length width phase : ℕ) : Finset ℕ :=
  (Finset.range (length + 1 - width)).filter fun x => x % width = phase

theorem mem_phaseWindowStarts {length width phase x : ℕ} (_hw : 0 < width)
    (hφ : phase < width) :
    x ∈ phaseWindowStarts length width phase ↔
      ∃ i : ℕ, x = phase + i * width ∧ x + width ≤ length := by
  simp only [phaseWindowStarts, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hx, hmod⟩
    refine ⟨x / width, ?_, by omega⟩
    simpa [hmod, Nat.mul_comm] using (Nat.mod_add_div x width).symm
  · rintro ⟨i, rfl, hx⟩
    refine ⟨by omega, ?_⟩
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hφ]

/-- Every full window belongs to one phase, including intervals too short to
contain a window. -/
theorem sum_phaseWindowStarts {length width : ℕ} (hw : 0 < width) (f : ℕ → ℝ) :
    (∑ phase ∈ Finset.range width, ∑ x ∈ phaseWindowStarts length width phase, f x) =
      ∑ x ∈ Finset.range (length + 1 - width), f x := by
  simp only [phaseWindowStarts, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (x % width)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · exact fun h => (h (Finset.mem_range.mpr (Nat.mod_lt _ hw))).elim

/-- The chosen scale is the largest width with deficit at least a quarter
of the block, or zero when the set of such widths is empty. -/
noncomputable def pairSelectedWidth (g : ℕ → ℝ) (B : ℕ) : ℕ := by
  classical
  exact ((Finset.range (B+1)).filter fun h => 0 < h ∧
    (B : ℝ)/4 ≤ slidingDeficit g B 1 h).sup id

theorem pairSelectedWidth_spec (g : ℕ → ℝ) (B : ℕ) :
    pairSelectedWidth g B ≤ B ∧
      (0 < pairSelectedWidth g B → (B : ℝ)/4 ≤ slidingDeficit g B 1 (pairSelectedWidth g B)) ∧
      (∀ h : ℕ, pairSelectedWidth g B < h → h ≤ B → slidingDeficit g B 1 h < (B : ℝ)/4) := by
  classical
  let S := (Finset.range (B+1)).filter fun h => 0 < h ∧
    (B : ℝ)/4 ≤ slidingDeficit g B 1 h
  change S.sup id ≤ B ∧ _ ∧ _
  have hB : S.sup id ≤ B := by
    apply Finset.sup_le
    intro h hh
    have := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
    exact Nat.le_of_lt_succ this
  refine ⟨hB, ?_, ?_⟩
  · intro hp
    have hS : S.Nonempty := by
      by_contra H
      have he := Finset.not_nonempty_iff_eq_empty.mp H
      change 0 < S.sup id at hp
      simp [he] at hp
    have hm : S.sup id ∈ S := by
      obtain ⟨m,hm,hmax⟩ := Finset.exists_mem_eq_sup S hS id
      rwa [hmax]
    exact (Finset.mem_filter.mp hm).2.2
  · intro h hh hle
    by_contra! H
    have hm : h ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), lt_of_le_of_lt (Nat.zero_le _) hh,H⟩
    exact (not_le_of_gt hh) (Finset.le_sup (f := id) hm)

noncomputable def pairBlockDensity (g : ℕ → ℝ) (B : ℕ) : ℝ :=
  windowZeroCount g 0 B / B

noncomputable def pairNormalizedExcess (g : ℕ → ℝ) (B v : ℕ) (β : ℝ) : ℝ :=
  pairBlockDensity g B - 1 - β + slidingDeficit g B (1+β) v / B

noncomputable def pairPhaseError (B l v : ℕ) (β : ℝ) : ℝ :=
  (34+5*β)*(B : ℝ)/l + (8+4*β)*(v : ℝ)

noncomputable def pairCellExcess (g : ℕ → ℝ) (a v : ℕ) : ℝ :=
  max (windowZeroCount g a v - v) 0

noncomputable def pairPhaseExcess (g : ℕ → ℝ) (a length width : ℕ) (β : ℝ) : ℝ :=
  (∑ phase ∈ Finset.range width, ∑ x ∈ phaseWindowStarts length width phase,
    max (pairCellExcess g (a+x) width - β*(width : ℝ)) 0) / width

private theorem windowZeroCount_shift (g : ℕ → ℝ) (a x v : ℕ) :
    windowZeroCount (fun i => g (a+i)) x v = windowZeroCount g (a+x) v := by
  simp only [windowZeroCount, Nat.add_assoc]

theorem pairPhaseExcess_window_identity (g : ℕ → ℝ) (a N : ℕ) {v : ℕ} (hv : 0 < v)
    {β : ℝ} (hβ : 0 ≤ β) :
    pairPhaseExcess g a N v β =
      (∑ x ∈ Finset.range (N+1-v), (windowZeroCount g (a+x) v-(1+β)*v))/(v : ℝ) +
        slidingDeficit (fun i => g (a+i)) N (1+β) v := by
  unfold pairPhaseExcess
  rw [sum_phaseWindowStarts hv,slidingDeficit_eq_total _ _ _ hv]
  simp only [windowZeroCount_shift]
  rw [← add_div,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  let z := windowZeroCount g (a+x) v
  have hβv : 0 ≤ β*(v : ℝ) := by positivity
  change max (max (z-v) 0-β*v) 0 =
    (z-(1+β)*v)+max ((1+β)*v-z) 0
  rcases le_total (z-(v : ℝ)) 0 with h | h
  · rw [max_eq_right h,max_eq_right (by linarith),max_eq_left (by nlinarith)]
    ring
  · rw [max_eq_left h]
    rcases le_total z ((1+β)*(v : ℝ)) with h' | h'
    · rw [max_eq_right (by nlinarith), max_eq_left (sub_nonneg.mpr h')]
      ring
    · rw [max_eq_left (by nlinarith), max_eq_right (sub_nonpos.mpr h')]
      ring

private theorem windowZeroCount_append (g : ℕ → ℝ) (a p q : ℕ) :
    windowZeroCount g a (p+q) = windowZeroCount g a p + windowZeroCount g (a+p) q := by
  unfold windowZeroCount
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc, Nat.add_comm p]

private theorem windowZeroCount_nonneg (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (a N : ℕ) :
    0 ≤ windowZeroCount g a N := Finset.sum_nonneg fun i _ => hg (a+i)

private theorem phaseLinear_error (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) {B l : ℕ}
    (ρ : ℝ) (hρ : ρ ≤ 2) (hZ : ∀ a N, a+N≤B →
      |windowZeroCount g a N-ρ*N| ≤ 7*(B : ℝ)/l)
    {a N v : ℕ} (hQ : a+N ≤ B) (hv : 0 < v) {c : ℝ} (hc : 0 ≤ c) :
    |(∑ x ∈ Finset.range (N+1-v), (windowZeroCount g (a+x) v-c*v))/(v : ℝ)
      -(windowZeroCount g a N-c*N)| ≤ 4*(v : ℝ)+14*(B : ℝ)/l+c*v := by
  let K := N+1-v
  let Z := windowZeroCount g a N
  let S := (∑ x ∈ Finset.range K, windowZeroCount g (a+x) v)
  let D : ℝ := 4*(v : ℝ)+14*(B : ℝ)/l
  have hv' : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have hSsum : S = ∑ i ∈ Finset.range v, windowZeroCount g (a+i) K := by
    unfold S windowZeroCount
    rw [Finset.sum_comm]
    simp only [Nat.add_left_comm, Nat.add_comm]
  have hZle (p q : ℕ) (hpq : p+q ≤ B) : windowZeroCount g p q ≤ 2*q+7*(B : ℝ)/l := by
    have h := (abs_le.mp (hZ p q hpq)).2
    have h' := mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg q)
    linarith only [h,h']
  have hDnn : 0 ≤ D := by dsimp [D]; positivity
  have hgSum : (v : ℝ)*(Z-D) ≤ S ∧ S ≤ (v : ℝ)*Z := by
    by_cases hNv : v ≤ N
    · have hrow (i : ℕ) (hi : i ∈ Finset.range v) :
        Z-D ≤ windowZeroCount g (a+i) K ∧ windowZeroCount g (a+i) K ≤ Z := by
        have hi' := Finset.mem_range.mp hi
        let j := N-(i+K)
        have hiK : i+K ≤ N := by dsimp [K]; omega
        have hj : j ≤ v := by dsimp [j,K]; omega
        have hsplit : i+K+j = N := by dsimp [j]; omega
        have hsum : Z = windowZeroCount g a i + windowZeroCount g (a+i) K +
            windowZeroCount g (a+i+K) j := by
          rw [← windowZeroCount_append g a i K, Nat.add_assoc a i K,
            ← windowZeroCount_append g a (i+K) j, hsplit]
        have hp := hZle a i (by omega)
        have hq := hZle (a+i+K) j (by omega)
        have hpre := windowZeroCount_nonneg g hg a i
        have hpost := windowZeroCount_nonneg g hg (a+i+K) j
        have hin : (i : ℝ) ≤ v := by exact_mod_cast hi'.le
        have hjn : (j : ℝ) ≤ v := by exact_mod_cast hj
        constructor
        · dsimp only [D]
          ring_nf at hp hq ⊢
          linarith only [hsum,hp,hq,hin,hjn]
        · linarith only [hsum,hpre,hpost]
      rw [hSsum]
      constructor
      · simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
          (Finset.sum_le_sum fun i hi => (hrow i hi).1)
      · simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
          (Finset.sum_le_sum fun i hi => (hrow i hi).2)
    · have hK : K=0 := by dsimp [K]; omega
      have hS : S=0 := by simp [S,hK]
      have hN : (N : ℝ) ≤ v := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hNv)
      have hZ₀ : 0 ≤ Z := windowZeroCount_nonneg g hg a N
      have hb : 0 ≤ 7*(B : ℝ)/l := by positivity
      have hZD : Z ≤ D := by
        have hzn := hZle a N hQ
        change Z ≤ _ at hzn
        dsimp only [D]
        ring_nf at hzn hb ⊢
        linarith only [hzn,hN,hb,hv']
      rw [hS]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos hv'.le (sub_nonpos.mpr hZD),mul_nonneg hv'.le hZ₀⟩
  have hKS : (K : ℝ) ≤ N := by dsimp [K]; exact_mod_cast (show N+1-v≤N by omega)
  have hKI : (N : ℝ)-(v : ℝ) ≤ K := by
    have hh : N ≤ K+v := by dsimp [K]; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hh)
  have hlo : Z-D ≤ S/(v : ℝ) := (le_div_iff₀ hv').mpr (by simpa only [mul_comm] using hgSum.1)
  have hhi : S/(v : ℝ) ≤ Z := (div_le_iff₀ hv').mpr (by simpa only [mul_comm] using hgSum.2)
  have hcount₀ := mul_le_mul_of_nonneg_left hKS hc
  have hcount₁ := mul_le_mul_of_nonneg_left hKI hc
  have hlin : (∑ x ∈ Finset.range K, (windowZeroCount g (a+x) v-c*v))/(v : ℝ) =
      S/(v : ℝ)-c*K := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div]
    congr 1
    field_simp
  change |(∑ x ∈ Finset.range K, (windowZeroCount g (a+x) v-c*v))/(v : ℝ)-(Z-c*N)| ≤ D+c*v
  rw [hlin]
  have hcv : 0 ≤ c*(v : ℝ) := mul_nonneg hc hv'.le
  exact abs_le.mpr ⟨by nlinarith only [hlo,hcount₀,hcv],by nlinarith only [hhi,hcount₁,hDnn]⟩

private theorem slidingDeficit_threshold_diff (g : ℕ → ℝ) {B v : ℕ} (hv : 0 < v)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    0 ≤ slidingDeficit g B c₂ v-slidingDeficit g B c₁ v ∧
      slidingDeficit g B c₂ v-slidingDeficit g B c₁ v ≤ (B : ℝ)*(c₂-c₁) := by
  unfold slidingDeficit
  rw [← Finset.sum_sub_distrib]
  have hcount : ((B+1-v : ℕ) : ℝ) ≤ B := by exact_mod_cast (show B+1-v≤B by omega)
  constructor
  · exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · calc
      _ ≤ ∑ _ ∈ Finset.range (B+1-v), (c₂-c₁) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sub_le_iff_le_add]
        apply max_le
        · have hh := le_max_left (c₁-windowZeroCount g i v/v) 0
          linarith
        · have hh := le_max_right (c₁-windowZeroCount g i v/v) 0
          linarith
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcount (sub_nonneg.mpr hc)

private theorem pairNorm_threshold_diff (g : ℕ → ℝ) {B v : ℕ}
    (hB : 0 < B) (hv : 0 < v) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    pairNormalizedExcess g B v β₁ - (β₂-β₁) ≤ pairNormalizedExcess g B v β₂ ∧
      pairNormalizedExcess g B v β₂ ≤ pairNormalizedExcess g B v β₁ := by
  have hB' : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  obtain ⟨hl,hu⟩ := slidingDeficit_threshold_diff g (B:=B) hv
    (show 1+β₁ ≤ 1+β₂ by linarith)
  have hlo : 0 ≤ (slidingDeficit g B (1+β₂) v - slidingDeficit g B (1+β₁) v)/(B : ℝ) :=
    div_nonneg hl hB'.le
  have hhi : (slidingDeficit g B (1+β₂) v - slidingDeficit g B (1+β₁) v)/(B : ℝ) ≤ β₂-β₁ :=
    (div_le_iff₀ hB').mpr (by nlinarith only [hu])
  rw [sub_div] at hlo hhi
  unfold pairNormalizedExcess
  exact ⟨by linarith only [hlo],by linarith only [hhi]⟩

private theorem pairWidth_lt_of_density (g : ℕ → ℝ) {B l v : ℕ} (hB : 0 < B)
    (hv : 0 < v) (hvB : v ≤ B) (hl : 110 ≤ l) (ρ : ℝ) (hρ : ρ-1 > -(181/1000 : ℝ))
    (hZ : ∀ a N, a+N≤B → |windowZeroCount g a N-ρ*N| ≤ 7*(B : ℝ)/l)
    (hcut : (B : ℝ)/4 ≤ slidingDeficit g B 1 v) : (v : ℝ) < 110*(B : ℝ)/l := by
  by_contra! hbig
  have hBp : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hlf : 0 < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvf : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have hbound : 7*(B : ℝ)/l ≤ (7/110 : ℝ)*(v : ℝ) := by
    ring_nf at hbig ⊢
    linarith only [hbig]
  have hcount : ((B+1-v : ℕ) : ℝ) ≤ B := by exact_mod_cast (show B+1-v≤B by omega)
  have hcap : slidingDeficit g B 1 v ≤ (B : ℝ)*(181/1000+7/110) := by
    unfold slidingDeficit
    calc
      _ ≤ ∑ _ ∈ Finset.range (B+1-v), (181/1000+7/110 : ℝ) := by
        refine Finset.sum_le_sum fun x hx => max_le ?_ (by norm_num)
        have hx' := Finset.mem_range.mp hx
        have hz := (abs_le.mp (hZ x v (by omega))).1
        have hz' : (ρ-7/110)*(v : ℝ) ≤ windowZeroCount g x v := by
          nlinarith only [hz,hbound]
        have hdiv : ρ-7/110 ≤ windowZeroCount g x v/(v : ℝ) := (le_div_iff₀ hvf).mpr hz'
        linarith only [hdiv,hρ]
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcount (by norm_num)
  nlinarith only [hcut,hcap,hBp]

/-- Lemma 9 on the exact complete-cell phase average. The local assumptions
are the two printed estimates of all-subinterval regularity. -/
theorem pairPhaseAveragedExcess (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    {B l : ℕ} (hB : 0 < B) (hl : 2 ≤ l) (Γ : Set ℝ)
    (hv : 0 < pairSelectedWidth g B) (hρ : pairBlockDensity g B ≤ 2)
    (hZ : ∀ a N, a+N≤B → |windowZeroCount g a N-pairBlockDensity g B*N| ≤ 7*(B : ℝ)/l)
    (hF : ∀ a N, a+N≤B → ∀ c ∈ Γ, ∀ h, 0 < h → h ≤ B →
      |slidingDeficit (fun i => g (a+i)) N c h - (N : ℝ)/B*slidingDeficit g B c h|
        ≤ (5*c+8)*(B : ℝ)/l + 3*c*h) :
    let v := pairSelectedWidth g B
    let H := pairNormalizedExcess g B v
    (∀ β ≥ 0, 1+β ∈ Γ → ∀ a N, a+N≤B →
      |pairPhaseExcess g a N v β - (N : ℝ)*H β| ≤ pairPhaseError B l v β) ∧
    AntitoneOn H (Set.Ici 0) ∧ LipschitzOnWith 1 H (Set.Ici 0) ∧
    pairBlockDensity g B-1+1/4 ≤ H 0 ∧ H 0 ≤ pairBlockDensity g B ∧
    (pairBlockDensity g B-1 > -(181/1000 : ℝ) → 110 ≤ l → (v : ℝ) < 110*(B : ℝ)/l) := by
  let v := pairSelectedWidth g B
  have hvB : v ≤ B := (pairSelectedWidth_spec g B).1
  have hcut : (B : ℝ)/4 ≤ slidingDeficit g B 1 v := (pairSelectedWidth_spec g B).2.1 hv
  have hBp : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro β hβ hΓ a N hQ
    have hc : 0 ≤ 1+β := by linarith
    have he := phaseLinear_error g hg (pairBlockDensity g B) hρ hZ hQ hv hc
    have hZ' := hZ a N hQ
    have hF' := hF a N hQ (1+β) hΓ v hv hvB
    rw [pairPhaseExcess_window_identity g a N hv hβ]
    unfold pairNormalizedExcess pairPhaseError
    apply abs_le.mpr
    have he₁ := abs_le.mp he
    have he₂ := abs_le.mp hZ'
    have he₃ := abs_le.mp hF'
    obtain ⟨ha₁,ha₂⟩ := he₁
    obtain ⟨hb₁,hb₂⟩ := he₂
    obtain ⟨hc₁,hc₂⟩ := he₃
    dsimp only [v] at hc₁ hc₂
    ring_nf at ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ ⊢
    exact ⟨by linarith only [ha₁,hb₁,hc₁],by linarith only [ha₂,hb₂,hc₂]⟩
  · exact fun _ _ _ _ h => (pairNorm_threshold_diff g hB hv h).2
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    simp only [NNReal.coe_one,one_mul,Real.dist_eq]
    rcases le_total a b with hab | hba
    · obtain ⟨hl,hu⟩ := pairNorm_threshold_diff g hB hv hab
      rw [abs_of_nonneg (sub_nonneg.mpr hu), abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith
    · obtain ⟨hl,hu⟩ := pairNorm_threshold_diff g hB hv hba
      rw [abs_of_nonpos (sub_nonpos.mpr hu), abs_of_nonneg (sub_nonneg.mpr hba)]
      linarith
  · have h := (le_div_iff₀ hBp).mpr (by linarith only [hcut] :
        (1/4 : ℝ)*(B : ℝ) ≤ slidingDeficit g B 1 v)
    simpa [pairNormalizedExcess] using add_le_add_left h (pairBlockDensity g B-1)
  · have hcount : ((B+1-v : ℕ) : ℝ) ≤ B := by exact_mod_cast (show B+1-v≤B by omega)
    have h : slidingDeficit g B 1 v ≤ (B : ℝ) := by
      unfold slidingDeficit
      calc
        _ ≤ ∑ _ ∈ Finset.range (B+1-v), (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => max_le ?_ zero_le_one
          linarith only [div_nonneg (windowZeroCount_nonneg g hg x v) (Nat.cast_nonneg v)]
        _ ≤ _ := by simpa using hcount
    have hd : slidingDeficit g B 1 v/(B : ℝ) ≤ 1 :=
      (div_le_iff₀ hBp).mpr (by simpa using h)
    simp only [pairNormalizedExcess,add_zero,sub_zero]
    linarith only [hd]
  · exact fun hρ' hl' => pairWidth_lt_of_density g hB hv hvB hl' _ hρ' hZ hcut

end InfoTheory.PaperProofs.AdversarialDeletionThreshold

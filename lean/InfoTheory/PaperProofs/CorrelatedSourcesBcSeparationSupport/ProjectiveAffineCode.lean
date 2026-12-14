import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.ProjectiveInterpolation

/-! An exact two-use affine incidence code for the projective-plane lower bound. -/

open InfoTheory.Bridge InfoTheory.Known.Operational Filter
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation.ProjectivePlane

variable {F : Type*} [Field F] [Fintype F]

private def affineCoordinates : (F × F) ⊕ Option F → F × F
  | .inl z => z
  | .inr _ => (0,0)

/-- First use of the affine code for a common triple and receiver 2's symbol. -/
def affineCodeFirst (m : F × F × F) (s : F) : ↥(edges F) :=
  ⟨(.inl (m.1,m.2.1), .inl (s,m.2.1-s*m.1)), (mem_edges _ _).mpr (by
    change m.2.1 = s*m.1 + (m.2.1-s*m.1)
    ring)⟩

/-- Second use of the affine code for a common triple and receiver 1's symbol. -/
def affineCodeSecond (m : F × F × F) (x : F) : ↥(edges F) :=
  ⟨(.inl (x,m.1*x+m.2.2), .inl (m.1,m.2.2)), (mem_edges _ _).mpr rfl⟩

/-- Receiver 1 decodes the common triple and its private symbol from both points. -/
def affineDecodePoint (p₁ p₂ : Point F) : (F × F × F) × F :=
  let a := affineCoordinates p₁
  let b := affineCoordinates p₂
  ((a.1,a.2,b.2-a.1*b.1), b.1)

/-- Receiver 2 decodes the common triple and its private symbol from both lines. -/
def affineDecodeLine (l₁ l₂ : Line F) : (F × F × F) × F :=
  let a := affineCoordinates l₁
  let b := affineCoordinates l₂
  ((b.1,a.2+a.1*b.1,b.2), a.1)

/-- Both decoders are exact for every common and private message. -/
theorem affineCode_decodes (m : F × F × F) (x s : F) :
    affineDecodePoint (affineCodeFirst m s).val.1 (affineCodeSecond m x).val.1 = (m,x) ∧
      affineDecodeLine (affineCodeFirst m s).val.2 (affineCodeSecond m x).val.2 = (m,s) := by
  rcases m with ⟨a,b,c⟩
  constructor <;> simp [affineDecodePoint, affineDecodeLine, affineCoordinates,
    affineCodeFirst, affineCodeSecond, add_sub_cancel_left]

private theorem size_messageCount_le_blocks (q b : ℕ) (hq : 2 ≤ q) (hb : 0 < b)
    (r : ℝ) (hr : r < ((b : ℝ) / 2) * log2 (q : ℝ)) :
    ∃ N : ℕ, ∀ n ≥ N, messageCount n r ≤ q ^ (b * (n / 2)) := by
  let L := log2 (q : ℝ)
  let K := (b : ℝ) * L
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq₁ : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hL : 0 < L := div_pos (Real.log_pos hq₁) (Real.log_pos (by norm_num))
  have hK : 0 < K := mul_pos (Nat.cast_pos.mpr hb) hL
  have hd : 0 < K/2 - r := by
    change r < ((b : ℝ) / 2) * L at hr
    dsimp only [K]
    linarith
  obtain ⟨N,hN⟩ := exists_nat_ge (K / (K/2 - r))
  refine ⟨N,fun n hn => ?_⟩
  have hdiv : (n : ℝ) / 2 - 1 ≤ ((n/2 : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (n/2) + 1 := by omega
    have hcast : (n : ℝ) ≤ 2 * ((n/2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hn' : K / (K/2-r) ≤ n := hN.trans (by exact_mod_cast hn)
  have hlog : (n : ℝ)*r ≤ ((n/2 : ℕ) : ℝ)*K := by
    have h₀ := (div_le_iff₀ hd).mp hn'
    have h₁ := mul_le_mul_of_nonneg_right hdiv hK.le
    linarith
  have hpow : (2 : ℝ) ^ ((n : ℝ)*r) ≤ (q : ℝ) ^ (b * (n / 2) : ℕ) := by
    calc
      _ ≤ (2 : ℝ) ^ (((n/2 : ℕ) : ℝ)*K) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      _ = (q : ℝ) ^ (b * (n / 2) : ℕ) := by
        rw [← Real.rpow_natCast, Nat.cast_mul]
        have he : (2 : ℝ) ^ L = (q : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hq₀
        rw [← he, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        dsimp only [K]
        congr 1
        ring
  rw [← Nat.cast_pow] at hpow
  have hf := Nat.floor_mono hpow
  rw [Nat.floor_natCast] at hf
  apply max_le _ hf
  exact Nat.one_le_pow _ _ (by omega)

private def phaseOneIndex {n : ℕ} (i : Fin (n/2)) : Fin n :=
  ⟨i.val, by have := i.isLt; omega⟩

private def phaseTwoIndex {n : ℕ} (i : Fin (n/2)) : Fin n :=
  ⟨n/2 + i.val, by have := i.isLt; omega⟩

private noncomputable def affineWord {n : ℕ}
    (m : Fin (n/2) → F × F × F) (x s : Fin (n/2) → F) (i : Fin n) : ↥(edges F) :=
  if h₁ : i.val < n/2 then affineCodeFirst (m ⟨i.val,h₁⟩) (s ⟨i.val,h₁⟩)
  else if h₂ : i.val < n/2+n/2 then
    let j : Fin (n/2) := ⟨i.val-n/2, by omega⟩
    affineCodeSecond (m j) (x j)
  else affineCodeFirst (0,0,0) 0

private theorem affineWord_one {n : ℕ} (m : Fin (n/2) → F × F × F)
    (x s : Fin (n/2) → F) (i : Fin (n/2)) :
    affineWord m x s (phaseOneIndex i) = affineCodeFirst (m i) (s i) := by
  unfold affineWord phaseOneIndex
  rw [dite_eq_left i.isLt]

private theorem affineWord_two {n : ℕ} (m : Fin (n/2) → F × F × F)
    (x s : Fin (n/2) → F) (i : Fin (n/2)) :
    affineWord m x s (phaseTwoIndex i) = affineCodeSecond (m i) (x i) := by
  unfold affineWord phaseTwoIndex
  have h₁ : ¬n/2+i.val < n/2 := by omega
  have h₂ : n/2+i.val < n/2+n/2 := by have := i.isLt; omega
  rw [dite_eq_right h₁, dite_eq_left h₂]
  have he : (⟨n/2+i.val-n/2, by omega⟩ : Fin (n/2)) = i := Fin.ext (by simp)
  rw [he]

set_option maxHeartbeats 1100000 in
/-- Strictly inside the rate box of the two-use zero-error affine code, any
three prescribed message counts can be realized for all sufficiently large
blocklengths. The unpaired final channel use is filled with a fixed edge. -/
theorem affine_rate_box_achievable [DecidableEq F] (hq : 2 ≤ Fintype.card F)
    (r : Rates) (hr : ∀ i, 0 ≤ r i)
    (h₀ : r 0 < (3/2) * log2 (Fintype.card F : ℝ))
    (h₁ : r 1 < (1/2) * log2 (Fintype.card F : ℝ))
    (h₂ : r 2 < (1/2) * log2 (Fintype.card F : ℝ)) :
    IsCommonPrivateAchievable (graphChannel (edges F)) r := by
  let q := Fintype.card F
  obtain ⟨N₀,hN₀⟩ := size_messageCount_le_blocks q 3 hq (by norm_num) (r 0) (by simpa using h₀)
  obtain ⟨N₁,hN₁⟩ := size_messageCount_le_blocks q 1 hq (by norm_num) (r 1) (by simpa using h₁)
  obtain ⟨N₂,hN₂⟩ := size_messageCount_le_blocks q 1 hq (by norm_num) (r 2) (by simpa using h₂)
  refine ⟨hr, fun ε hε => ⟨max N₀ (max N₁ N₂), fun n hn => ?_⟩⟩
  let k := n/2
  let M₀ := messageCount n (r 0)
  let M₁ := messageCount n (r 1)
  let M₂ := messageCount n (r 2)
  have hk₀ : M₀ ≤ Fintype.card (Fin k → F × F × F) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    change M₀ ≤ (q * (q*q))^k
    rw [← show q^3 = q * (q*q) by ring, ← pow_mul]
    exact hN₀ n ((le_max_left _ _).trans hn)
  have hk₁ : M₁ ≤ Fintype.card (Fin k → F) := by
    simpa only [Fintype.card_fun, Fintype.card_fin, one_mul] using
      hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right _ _).trans hn))
  have hk₂ : M₂ ≤ Fintype.card (Fin k → F) := by
    simpa only [Fintype.card_fun, Fintype.card_fin, one_mul] using
      hN₂ n ((le_max_right N₁ N₂).trans ((le_max_right _ _).trans hn))
  have hM (x : ℝ) : 0 < messageCount n x := Nat.zero_lt_one.trans_le (le_max_left _ _)
  let : Nonempty (Fin M₀) := ⟨⟨0,hM _⟩⟩
  let : Nonempty (Fin M₁) := ⟨⟨0,hM _⟩⟩
  let : Nonempty (Fin M₂) := ⟨⟨0,hM _⟩⟩
  obtain ⟨e₀⟩ : Nonempty (Fin M₀ ↪ (Fin k → F × F × F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hk₀)
  obtain ⟨e₁⟩ : Nonempty (Fin M₁ ↪ (Fin k → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hk₁)
  obtain ⟨e₂⟩ : Nonempty (Fin M₂ ↪ (Fin k → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hk₂)
  let C : CommonPrivateCode (graphChannel (edges F)) n M₀ M₁ M₂ :=
    ⟨fun m => affineWord (e₀ m.1) (e₁ m.2.1) (e₂ m.2.2),
     fun y =>
      let m := fun i => affineDecodePoint (y (phaseOneIndex i)) (y (phaseTwoIndex i))
      (Function.invFun e₀ (fun i => (m i).1), Function.invFun e₁ (fun i => (m i).2)),
     fun y =>
      let m := fun i => affineDecodeLine (y (phaseOneIndex i)) (y (phaseTwoIndex i))
      (Function.invFun e₀ (fun i => (m i).1), Function.invFun e₂ (fun i => (m i).2))⟩
  refine ⟨C, ?_⟩
  have herr (m : Fin M₀ × Fin M₁ × Fin M₂) : C.errorAt m = 0 := by
    let y (i : Fin n) := (C.encode m i).val
    have hpoint (i : Fin k) :
        affineDecodePoint (y (phaseOneIndex i)).1 (y (phaseTwoIndex i)).1 =
          (e₀ m.1 i, e₁ m.2.1 i) := by
      simp only [y, C, affineWord_one, affineWord_two]
      exact (affineCode_decodes (e₀ m.1 i) (e₁ m.2.1 i) (e₂ m.2.2 i)).1
    have hline (i : Fin k) :
        affineDecodeLine (y (phaseOneIndex i)).2 (y (phaseTwoIndex i)).2 =
          (e₀ m.1 i, e₂ m.2.2 i) := by
      simp only [y, C, affineWord_one, affineWord_two]
      exact (affineCode_decodes (e₀ m.1 i) (e₁ m.2.1 i) (e₂ m.2.2 i)).2
    have hdecoded₁ : C.decode₁ (fun i => (y i).1) = (m.1, m.2.1) := by
      dsimp only [C]
      simp only [hpoint]
      exact Prod.ext (Function.leftInverse_invFun e₀.injective m.1)
        (Function.leftInverse_invFun e₁.injective m.2.1)
    have hdecoded₂ : C.decode₂ (fun i => (y i).2) = (m.1, m.2.2) := by
      dsimp only [C]
      simp only [hline]
      exact Prod.ext (Function.leftInverse_invFun e₀.injective m.1)
        (Function.leftInverse_invFun e₂.injective m.2.2)
    unfold CommonPrivateCode.errorAt
    simp_rw [graphChannel_power]
    rw [Finset.sum_eq_single y]
    · exact ite_eq_left ⟨hdecoded₁,hdecoded₂⟩
    · intro z _ hne
      have he : (fun i => (C.encode m i).val) ≠ z := hne.symm
      split_ifs <;> rfl
    · simp
  simpa only [CommonPrivateCode.averageError, herr, Finset.sum_const_zero, zero_div] using hε.le

private theorem point_edge_marginal_uniform [DecidableEq F] (hG : (edges F).Nonempty) :
    (edgeSource (edges F) hG).fst = ProbDist.uniform := by
  apply probDist_eq_of_pmf
  intro p
  let q := Fintype.card F
  let M := q^2+q+1
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 < (M : ℝ) := by dsimp [M]; positivity
  change (∑ l : Line F, if (p,l) ∈ edges F then 1/((edges F).card : ℝ) else 0) =
    1/(Fintype.card (Point F) : ℝ)
  simp_rw [mem_edges]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_linesAtPoint,
    card_edges, card_point]
  change ((q+1 : ℕ) : ℝ) * (1 / ((M * (q+1) : ℕ) : ℝ)) = 1/(M : ℝ)
  push_cast
  field_simp

private theorem line_edge_marginal_uniform [DecidableEq F] (hG : (edges F).Nonempty) :
    (edgeSource (edges F) hG).snd = ProbDist.uniform := by
  apply probDist_eq_of_pmf
  intro l
  let q := Fintype.card F
  let M := q^2+q+1
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 < (M : ℝ) := by dsimp [M]; positivity
  change (∑ p : Point F, if (p,l) ∈ edges F then 1/((edges F).card : ℝ) else 0) =
    1/(Fintype.card (Line F) : ℝ)
  simp_rw [mem_edges]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_pointsOnLine,
    card_edges, card_line]
  change ((q+1 : ℕ) : ℝ) * (1 / ((M * (q+1) : ℕ) : ℝ)) = 1/(M : ℝ)
  push_cast
  field_simp

/-- The two marginal entropies and joint entropy of the project's uniform
edge law have the exact regular-graph values. -/
theorem edgeSource_entropies [DecidableEq F] (hG : (edges F).Nonempty) :
    let q : ℝ := Fintype.card F
    shannonEntropy (edgeSource (edges F) hG).fst = log2 (planeOrder q) ∧
      shannonEntropy (edgeSource (edges F) hG).snd = log2 (planeOrder q) ∧
      shannonEntropy (edgeSource (edges F) hG) = log2 (planeOrder q * (q+1)) := by
  intro q
  constructor
  · rw [point_edge_marginal_uniform, InfoTheory.Known.shannonEntropy_uniform, card_point]
    push_cast
    rfl
  constructor
  · rw [line_edge_marginal_uniform, InfoTheory.Known.shannonEntropy_uniform, card_line]
    push_cast
    rfl
  · rw [shannonEntropy_edgeSource, card_edges]
    push_cast
    rfl

set_option maxHeartbeats 1000000 in
/-- The exact affine lower bound for the trivial separation ratio of the
projective plane. -/
theorem affineSeparationLower_le_trivial [DecidableEq F] (hG : (edges F).Nonempty)
    (hq : 2 ≤ Fintype.card F) :
    affineSeparationLower (Fintype.card F) ≤
      trivialSeparationRatio (edgeSource (edges F) hG) (graphChannel (edges F)) := by
  let : Nonempty ↥(edges F) := ⟨⟨hG.choose,hG.choose_spec⟩⟩
  let q : ℝ := Fintype.card F
  let P := edgeSource (edges F) hG
  let W := graphChannel (edges F)
  let L := log2 q
  let h := log2 (planeOrder q)
  let b := log2 (q+1)
  let r := rates ((12/13)*h) ((h+6*b)/13) ((h+6*b)/13)
  have hq₂ : (2 : ℝ) ≤ q := by
    change (2 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast hq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < L := div_pos (Real.log_pos (by linarith)) hlog
  have hplane : 1 < planeOrder q := by unfold planeOrder; linarith [sq_nonneg q]
  have hh : 0 < h := div_pos (Real.log_pos hplane) hlog
  have hb : 0 < b := div_pos (Real.log_pos (by linarith)) hlog
  obtain ⟨hP₁,hP₂,hP⟩ := edgeSource_entropies hG
  change shannonEntropy P.fst = h at hP₁
  change shannonEntropy P.snd = h at hP₂
  change shannonEntropy P = log2 (planeOrder q * (q+1)) at hP
  have hPb : shannonEntropy P = h+b := by
    rw [hP]
    unfold h b log2
    rw [Real.log_mul (by linarith) (by linarith), add_div]
  have hp : 0 < shannonEntropy P := hPb ▸ add_pos hh hb
  have hr : r ∈ trivialSplitRegion P := by
    let w : Rates := ![1/13,6/13,6/13]
    refine ⟨w, fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i <;> norm_num [w]
    · norm_num [w, Fin.sum_univ_three]
    · fin_cases i <;>
        simp only [r, w, Fin.sum_univ_three, trivialVertices, rates, hP₁, hP₂, hPb] <;>
        norm_num <;> linarith
  have hrpos (i : Fin 3) : 0 < r i := by
    fin_cases i <;> simp [r,rates] <;> linarith
  have hrat₀ : (3/2)*L / r 0 = ((3/2)*Real.log q) / ((12/13)*Real.log (planeOrder q)) := by
    change ((3/2)*(Real.log q / Real.log 2)) / ((12/13)*(Real.log (planeOrder q)/Real.log 2)) = _
    rw [← mul_div_assoc, ← mul_div_assoc, div_div_div_cancel_right₀ hlog.ne']
  have hrat₁ : (1/2)*L / r 1 =
      ((1/2)*Real.log q) / ((Real.log (planeOrder q) + 6*Real.log (q+1))/13) := by
    change ((1/2)*(Real.log q / Real.log 2)) /
      ((Real.log (planeOrder q)/Real.log 2 + 6*(Real.log (q+1)/Real.log 2))/13) = _
    have he : (Real.log (planeOrder q)/Real.log 2 + 6*(Real.log (q+1)/Real.log 2))/13 =
        ((Real.log (planeOrder q) + 6*Real.log (q+1))/13) / Real.log 2 := by ring
    rw [he, ← mul_div_assoc, div_div_div_cancel_right₀ hlog.ne']
  have hr12 : r 1 = r 2 := rfl
  let B := affineSeparationLower q
  have hB₀ : B ≤ (3/2)*L / r 0 := by rw [hrat₀]; exact min_le_left _ _
  have hB₁ : B ≤ (1/2)*L / r 1 := by rw [hrat₁]; exact min_le_right _ _
  have hf : BddAbove (feasibleRatios (trivialSplitRegion P) (commonPrivateCapacity W)) :=
    (separationRatios_bddAbove P W hp).mono
      (fun ρ hρ => by
        obtain ⟨hρ,r',hr',hc⟩ := hρ
        exact ⟨hρ,r',trivialSplitRegion_subset_grayWynerRegion P hr',hc⟩)
  have hz : (0 : ℝ) ≤ trivialSeparationRatio P W := by
    apply le_csSup hf
    refine ⟨le_rfl,trivialVertices P 0,trivialVertex_mem_trivialSplitRegion P 0,?_⟩
    simpa using zero_mem_commonPrivateCapacity W
  change B ≤ trivialSeparationRatio P W
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_between h
  have ht₀ : 0 ≤ t := hz.trans ht.le
  have hx₀ := (lt_div_iff₀ (hrpos 0)).mp (ht'.trans_le hB₀)
  have hx₁ := (lt_div_iff₀ (hrpos 1)).mp (ht'.trans_le hB₁)
  have hx₂ := hx₁
  rw [hr12] at hx₂
  apply (not_lt_of_ge _ ) ht
  apply le_csSup hf
  refine ⟨ht₀, r, hr, subset_closure ?_⟩
  exact affine_rate_box_achievable hq (t • r) (fun i => mul_nonneg ht₀ (hrpos i).le)
    hx₀ hx₁ hx₂

/-- Theorem 3, equation (pg2q-limit), for any family of finite projective
planes whose orders tend to infinity. Both are the actual operational
separation ratios for the uniform edge source and incidence channel. -/
theorem tendsto_separation_ratios {ι : Type*} {l : Filter ι} (K : ι → Type*)
    [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (hG : ∀ i, (edges (K i)).Nonempty)
    (hq : Tendsto (fun i => (Fintype.card (K i) : ℝ)) l atTop) :
    Tendsto (fun i => separationRatio (edgeSource (edges (K i)) (hG i))
      (graphChannel (edges (K i)))) l (𝓝 (13/16)) ∧
    Tendsto (fun i => trivialSeparationRatio (edgeSource (edges (K i)) (hG i))
      (graphChannel (edges (K i)))) l (𝓝 (13/16)) := by
  let q (i : ι) : ℝ := Fintype.card (K i)
  let P (i : ι) := edgeSource (edges (K i)) (hG i)
  let W (i : ι) := graphChannel (edges (K i))
  let Rsep (i : ι) := separationRatio (P i) (W i)
  let Rtriv (i : ι) := trivialSeparationRatio (P i) (W i)
  let lo (i : ι) := affineSeparationLower (q i)
  let hi (i : ι) := 13/16 + ((119/32)*Real.log 3) / Real.log (q i)
  have hna : ∀ᶠ i in l, 2 ≤ Fintype.card (K i) := by
    filter_upwards [hq.eventually (eventually_ge_atTop (2 : ℝ))] with i hi
    exact_mod_cast hi
  have hlo : Tendsto lo l (𝓝 (13/16)) := tendsto_affineSeparationLower.comp hq
  have hrem : Tendsto (fun i => ((119/32) * Real.log 3) / Real.log (q i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hq)
  have hhi : Tendsto hi l (𝓝 (13/16)) := by
    simpa only [hi, add_zero] using tendsto_const_nhds.add hrem
  have hlow : ∀ᶠ i in l, lo i ≤ Rtriv i := by
    filter_upwards [hna] with i h
    exact affineSeparationLower_le_trivial (hG i) h
  have hupp : ∀ᶠ i in l, Rsep i ≤ hi i := by
    filter_upwards [hna] with i h
    exact separation_le_thirteen_sixteen_remainder (K i) (hG i) h
  have hcompare : ∀ᶠ i in l, Rtriv i ≤ Rsep i := by
    filter_upwards [hna] with i h
    let : Nonempty ↥(edges (K i)) := ⟨⟨(hG i).choose,(hG i).choose_spec⟩⟩
    apply trivialSeparationRatio_le (P i) (W i)
    rw [show shannonEntropy (P i) = _ from (edgeSource_entropies (hG i)).2.2]
    have hq₂ : (2 : ℝ) ≤ q i := by
      change (2 : ℝ) ≤ (Fintype.card (K i) : ℝ)
      exact_mod_cast h
    exact div_pos (Real.log_pos (show 1 < planeOrder (q i) * (q i + 1) by
      unfold planeOrder
      nlinarith [mul_nonneg (sq_nonneg (q i)) (show 0 ≤ q i by linarith)]))
      (Real.log_pos (by norm_num))
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (hlow.mp (hcompare.mono (fun _ h₁ h₂ => h₂.trans h₁))) hupp,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi hlow
      (hupp.mp (hcompare.mono (fun _ h₁ h₂ => h₁.trans h₂)))⟩

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation.ProjectivePlane

import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Scalar
import InfoTheory.Bridge.MethodOfTypes

/-! The fixed-weight slice, its swap energy, and the projection onto two sites. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Finset Real

/-- The state space of the Johnson graph: all (k)-subsets of the (n) sites. -/
abbrev Slice (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- Relative entropy in nats, with zero mass terms contributing zero. -/
noncomputable def klNats {α : Type*} [Fintype α] (P Q : ProbDist α) : ℝ :=
  ∑ x, P.pmf x * log (P.pmf x / Q.pmf x)

theorem klNats_eq {α : Type*} [Fintype α] (P Q : ProbDist α) :
    klNats P Q = log 2 * klDivergence P Q := by
  have hlog : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  rw [klNats, klDivergence, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : P.pmf i = 0
  · simp [hi]
  have hpi : 0 < P.pmf i := lt_of_le_of_ne (P.nonneg i) (Ne.symm hi)
  simp only [if_neg (not_le.mpr hpi), log2]
  field_simp [hlog] <;> ring

/-- Transpose sites (i) and (j) while preserving Hamming weight. -/
def sliceSwap {n k : ℕ} (i j : Fin n) : Equiv.Perm (Slice n k) :=
  Function.Involutive.toPerm
    (fun s => ⟨s.val.map (Equiv.swap i j).toEmbedding, by simpa using s.property⟩)
    (by
      intro s
      apply Subtype.ext
      ext x
      simp [Finset.mem_map_equiv])

@[simp] private theorem sliceSwap_symm {n k : ℕ} (i j : Fin n) :
    (sliceSwap (k := k) i j).symm = sliceSwap i j := rfl

private theorem swap_mem_left {n k : ℕ} (s : Slice n k) (i j : Fin n) :
    i ∈ (sliceSwap i j s).val ↔ j ∈ s.val := by
  change i ∈ s.val.map (Equiv.swap i j).toEmbedding ↔ _
  simp [Finset.mem_map_equiv]

private theorem swap_mem_right {n k : ℕ} (s : Slice n k) (i j : Fin n) :
    j ∈ (sliceSwap i j s).val ↔ i ∈ s.val := by
  change j ∈ s.val.map (Equiv.swap i j).toEmbedding ↔ _
  simp [Finset.mem_map_equiv]

/-- Law after transposing the two named sites. -/
noncomputable def swapped {n k : ℕ} (P : ProbDist (Slice n k)) (i j : Fin n) :
    ProbDist (Slice n k) where
  pmf s := P.pmf (sliceSwap i j s)
  nonneg s := P.nonneg _
  sum_one := ((Fintype.sum_equiv (sliceSwap i j) _ _ (fun _ => rfl)) :
    (∑ s, P.pmf (sliceSwap i j s)) = ∑ s, P.pmf s).trans P.sum_one

/-- Uniform probability on the Boolean slice, provided the slice is nonempty. -/
noncomputable def uniformSlice {n k : ℕ} [Nonempty (Slice n k)] :
    ProbDist (Slice n k) := ProbDist.uniform

/-- The rescaled energy (I_n) on the slice, using both orientations of every pair. -/
noncomputable def swapEnergy {n k : ℕ} (P : ProbDist (Slice n k)) : ℝ :=
  (∑ i, ∑ j, klNats P (swapped P i j)) / (2 * n)

/-- Marginal probability that a site is occupied. -/
noncomputable def siteMass {n k : ℕ} (P : ProbDist (Slice n k)) (i : Fin n) : ℝ :=
  ∑ s, if i ∈ s.val then P.pmf s else 0

/-- Probability that site `i` is occupied and site `j` is unoccupied. -/
noncomputable def siteFlux {n k : ℕ} (P : ProbDist (Slice n k)) (i j : Fin n) : ℝ :=
  ∑ s, if i ∈ s.val ∧ j ∉ s.val then P.pmf s else 0

private def sitePair {n k : ℕ} (i j : Fin n) (s : Slice n k) : Bool × Bool :=
  (decide (i ∈ s.val), decide (j ∈ s.val))

private theorem swapped_pair_pmf {n k : ℕ} (P : ProbDist (Slice n k)) (i j : Fin n)
    (a b : Bool) :
    ((swapped P i j).map (sitePair i j)).pmf (a, b) =
      (P.map (sitePair i j)).pmf (b, a) := by
  simp only [ProbDist.map, swapped]
  calc
    _ = ∑ s, if sitePair i j (sliceSwap i j s) = (a, b) then P.pmf s else 0 := by
      apply Fintype.sum_equiv (sliceSwap i j)
      intro s
      rw [show sliceSwap i j (sliceSwap i j s) = s from (sliceSwap i j).symm_apply_apply s]
      split_ifs <;> rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      simp [sitePair, swap_mem_left, swap_mem_right, Prod.mk.injEq, and_comm]

private theorem pair_pmf_true_false {n k : ℕ} (P : ProbDist (Slice n k)) (i j : Fin n) :
    (P.map (sitePair i j)).pmf (true, false) = siteFlux P i j := by
  simp [ProbDist.map, sitePair, siteFlux, Prod.mk.injEq]

/-- Data processing on the actual two-site projection of a positive slice law. -/
theorem twoSite_projection {n k : ℕ} (P : ProbDist (Slice n k))
    (hP : ∀ s, 0 < P.pmf s) (i j : Fin n) :
    siteFlux P i j * log (siteFlux P i j / siteFlux P j i) +
      siteFlux P j i * log (siteFlux P j i / siteFlux P i j) ≤ klNats P (swapped P i j) := by
  have hac : AbsCont P (swapped P i j) := fun s h => ((hP (sliceSwap i j s)).ne' h).elim
  have h := InfoTheory.Bridge.klDivergence_map_le (sitePair i j) P (swapped P i j) hac
  have hnat := mul_le_mul_of_nonneg_left h (log_nonneg (by norm_num : 1 ≤ (2 : ℝ)))
  rw [← klNats_eq, ← klNats_eq] at hnat
  have htf := pair_pmf_true_false P i j
  have hft : (P.map (sitePair i j)).pmf (false, true) = siteFlux P j i := by
    simp [ProbDist.map, sitePair, siteFlux, Prod.mk.injEq, and_comm]
  unfold klNats at hnat
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at hnat
  simp only [Fintype.sum_bool, swapped_pair_pmf, htf, hft] at hnat
  have hzero (a : ℝ) : a * log (a / a) = 0 := by
    by_cases ha : a = 0 <;> simp [ha]
  simp only [hzero, add_zero, zero_add] at hnat
  unfold klNats
  linarith only [hnat]

/-- A row of two-site flux has precisely (n-k) possible destination sites. -/
theorem sum_siteFlux_row {n k : ℕ} (P : ProbDist (Slice n k)) (i : Fin n) :
    (∑ j, siteFlux P i j) = ((n : ℝ) - k) * siteMass P i := by
  unfold siteFlux siteMass
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : i ∈ s.val
  · simp only [hi, true_and, if_true]
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter fun j => j ∉ s.val).card = n - k := by
      have hf : (Finset.univ.filter fun j => j ∉ s.val) = s.valᶜ := by ext; simp
      rw [hf, Finset.card_compl, Fintype.card_fin, s.property]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub]
    exact s.property ▸ (Finset.card_le_univ s.val).trans_eq (Fintype.card_fin n)
  · simp [hi]

/-- A column of two-site flux has precisely (k) possible source sites. -/
theorem sum_siteFlux_col {n k : ℕ} (P : ProbDist (Slice n k)) (i : Fin n) :
    (∑ j, siteFlux P j i) = (k : ℝ) * (1 - siteMass P i) := by
  unfold siteFlux siteMass
  rw [← P.sum_one, ← Finset.sum_sub_distrib, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : i ∈ s.val
  · simp [hi]
  · simp only [hi, not_false_eq_true, and_true, if_false, sub_zero]
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter fun j => j ∈ s.val) = s.val := by ext; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul, s.property]

private theorem flux_nonneg {n k : ℕ} (P : ProbDist (Slice n k)) (i j : Fin n) :
    0 ≤ siteFlux P i j := by
  apply Finset.sum_nonneg
  intro s _
  split_ifs
  · exact P.nonneg s
  · exact le_rfl

@[simp] private theorem flux_self {n k : ℕ} (P : ProbDist (Slice n k)) (i : Fin n) :
    siteFlux P i i = 0 := by simp [siteFlux]

private theorem flux_pos {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (P : ProbDist (Slice n k)) (hP : ∀ s, 0 < P.pmf s) {i j : Fin n} (hij : i ≠ j) :
    0 < siteFlux P i j := by
  let available := (Finset.univ.erase i).erase j
  have hc : available.card = n - 2 := by
    have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [hij.symm]
    simp only [available, Finset.card_erase_of_mem hj,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq
    (show k - 1 ≤ available.card by rw [hc]; omega)
  have hni : i ∉ s := fun hi => by simpa [available] using hs hi
  have hnj : j ∉ s := fun hj => by simpa [available] using hs hj
  let state : Slice n k := ⟨insert i s, by rw [Finset.card_insert_of_notMem hni, hcard]; omega⟩
  apply Finset.sum_pos' (fun t _ => by split_ifs; exact P.nonneg t; exact le_rfl)
  refine ⟨state, Finset.mem_univ _, ?_⟩
  have hstate : i ∈ state.val ∧ j ∉ state.val := by simp [state, hij.symm, hnj]
  simpa only [if_pos hstate] using hP state

private theorem sum_kl_log {α : Type*} (s : Finset α) (a b : α → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hac : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) * log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * log (a i / b i) := by
  have hL : 0 < log 2 := log_pos (by norm_num)
  have h := mul_le_mul_of_nonneg_left (InfoTheory.Bridge.log_sum_inequality s a b ha hb hac) hL.le
  rw [Finset.mul_sum] at h
  have hconvert (a b : ℝ) : log 2 * (a * log2 (a / b)) = a * log (a / b) := by
    unfold log2
    field_simp [hL.ne'] <;> ring
  rw [hconvert] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  by_cases hzero : a i ≤ 0
  · have hz := le_antisymm hzero (ha i hi)
    simp [hz]
  · simp only [if_neg hzero, hconvert]

/-- The sum of ordered-pair log ratios is bounded by (nI_n), the first inequality in Lemma 3. -/
theorem twoSite_projection_sum {n k : ℕ} (P : ProbDist (Slice n k)) (hP : ∀ s, 0 < P.pmf s) :
    (∑ i, ∑ j, siteFlux P i j * log (siteFlux P i j / siteFlux P j i)) ≤
      (n : ℝ) * swapEnergy P := by
  let L : Fin n → Fin n → ℝ := fun i j => siteFlux P i j * log (siteFlux P i j / siteFlux P j i)
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => twoSite_projection P hP i j))
  change (∑ i, ∑ j, (L i j + L j i)) ≤ ∑ i, ∑ j, klNats P (swapped P i j) at h
  simp_rw [Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun i j => L j i)] at h
  by_cases hn : n = 0
  · subst n
    simp [swapEnergy]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  change (∑ i, ∑ j, L i j) ≤ _
  calc
    _ ≤ (∑ i, ∑ j, klNats P (swapped P i j)) / 2 := by linarith only [h]
    _ = (n : ℝ) * swapEnergy P := by unfold swapEnergy; field_simp [hnr]

private theorem sliceSwap_comm {n k : ℕ} (i j : Fin n) :
    sliceSwap (k := k) i j = sliceSwap j i := by
  apply Equiv.ext
  intro s
  apply Subtype.ext
  change s.val.map (Equiv.swap i j).toEmbedding = s.val.map (Equiv.swap j i).toEmbedding
  rw [Equiv.swap_comm]

private theorem sliceSwap_self {n k : ℕ} (i : Fin n) (s : Slice n k) :
    sliceSwap i i s = s := by
  apply Subtype.ext
  change s.val.map (Equiv.swap i i).toEmbedding = s.val
  simp

/-- The energy agrees with the manuscript's sum over (i<j), with rate (1/n). -/
theorem swapEnergy_eq_unordered {n k : ℕ} (P : ProbDist (Slice n k)) :
    swapEnergy P = (∑ i, ∑ j, if i < j then klNats P (swapped P i j) else 0) / n := by
  let E : Fin n → Fin n → ℝ := fun i j => klNats P (swapped P i j)
  have hsym (i j : Fin n) : E i j = E j i := by
    have heq : swapped P i j = swapped P j i := by
      simp only [swapped, ProbDist.mk.injEq]
      funext s
      rw [sliceSwap_comm]
    exact congrArg (klNats P) heq
  have hself (i : Fin n) : E i i = 0 := by
    unfold E klNats
    apply Finset.sum_eq_zero
    intro s _
    change P.pmf s * log (P.pmf s / P.pmf (sliceSwap i i s)) = 0
    rw [sliceSwap_self]
    by_cases h : P.pmf s = 0 <;> simp [h]
  have hsplit (i j : Fin n) : E i j =
      (if i < j then E i j else 0) + (if j < i then E j i else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp [hself]
    · simp [h, h.not_gt, hsym]
  unfold swapEnergy
  change (∑ i, ∑ j, E i j) / (2 * n) = _
  rw [show (∑ i, ∑ j, E i j) = (∑ i, ∑ j,
      ((if i < j then E i j else 0) + (if j < i then E j i else 0))) from
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hsplit i j))]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then E j i else 0)]
  by_cases hn : n = 0
  · subst n
    simp
  · have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    change _ = (∑ i, ∑ j, if i < j then E i j else 0) / n
    field_simp [hnr] <;> ring

/-- The sum of the one-bit divergences of the slice marginals from the uniform reference. -/
noncomputable def marginalKL {n k : ℕ} (P : ProbDist (Slice n k)) : ℝ :=
  ∑ i, binaryKL (siteMass P i) ((k : ℝ) / n)

private theorem siteMass_interior {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (P : ProbDist (Slice n k)) (hP : ∀ s, 0 < P.pmf s) (i : Fin n) :
    siteMass P i ∈ Set.Ioo (0 : ℝ) 1 := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j, hji⟩ := exists_ne i
  have hrow : 0 < ∑ j, siteFlux P i j :=
    Finset.sum_pos' (fun j _ => flux_nonneg P i j)
      ⟨j, Finset.mem_univ j, flux_pos hk hkn P hP hji.symm⟩
  have hcol : 0 < ∑ j, siteFlux P j i :=
    Finset.sum_pos' (fun j _ => flux_nonneg P j i)
      ⟨j, Finset.mem_univ j, flux_pos hk hkn P hP hji⟩
  rw [sum_siteFlux_row] at hrow
  rw [sum_siteFlux_col] at hcol
  have hnk : 0 < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkn)
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  exact ⟨pos_of_mul_pos_right hrow hnk.le, sub_pos.mp (pos_of_mul_pos_right hcol hkr.le)⟩

/-- The factor-two inequality in Lemma 3 for every strictly positive law on a nonforced slice. -/
theorem marginalKL_le_two_swapEnergy {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (P : ProbDist (Slice n k)) (hP : ∀ s, 0 < P.pmf s) :
    marginalKL P ≤ 2 * swapEnergy P := by
  let L : Fin n → Fin n → ℝ := fun i j => siteFlux P i j * log (siteFlux P i j / siteFlux P j i)
  let O : Fin n → ℝ := fun i => ∑ j, siteFlux P i j
  let N : Fin n → ℝ := fun i => ∑ j, siteFlux P j i
  have hRow i : O i * log (O i / N i) ≤ ∑ j, L i j :=
    sum_kl_log Finset.univ _ _ (fun j _ => flux_nonneg P i j) (fun j _ => flux_nonneg P j i)
      (fun j _ hz => by
        by_cases h : j = i
        · simp [h]
        · exact ((flux_pos hk hkn P hP h).ne' hz).elim)
  have hCol i : N i * log (N i / O i) ≤ ∑ j, L j i :=
    sum_kl_log Finset.univ _ _ (fun j _ => flux_nonneg P j i) (fun j _ => flux_nonneg P i j)
      (fun j _ hz => by
        by_cases h : i = j
        · simp [h]
        · exact ((flux_pos hk hkn P hP h).ne' hz).elim)
  have hsum := add_le_add (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hRow i)
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hCol i)
  rw [← Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => L j i)] at hsum
  let q : ℝ := (k : ℝ) / n
  have hn : 0 < (n : ℝ) := by exact_mod_cast (hk.trans hkn)
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hknr : (k : ℝ) < n := by exact_mod_cast hkn
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hkr hn, (div_lt_one hn).mpr hknr⟩
  have htarget (i : Fin n) :
      (n : ℝ) * binaryKL (siteMass P i) q ≤ O i * log (O i / N i) + N i * log (N i / O i) := by
    let x := siteMass P i
    have hx := siteMass_interior hk hkn P hP i
    have hO : O i = ((n : ℝ) - k) * x := sum_siteFlux_row P i
    have hN : N i = (k : ℝ) * (1 - x) := sum_siteFlux_col P i
    have ho : 0 < O i := by rw [hO]; exact mul_pos (sub_pos.mpr hknr) hx.1
    have hν : 0 < N i := by rw [hN]; exact mul_pos hkr (sub_pos.mpr hx.2)
    have hdiff : O i - N i = (n : ℝ) * (x - q) := by
      rw [hO, hN]
      dsimp [q]
      field_simp [hn.ne'] <;> ring
    have hratio : O i / N i = (x / (1 - x)) / (q / (1 - q)) := by
      rw [hO, hN]
      dsimp [q]
      field_simp [hn.ne', hkr.ne', (sub_pos.mpr hknr).ne', (sub_pos.mpr hx.2).ne'] <;> ring
    have hlog : log (O i / N i) = logOdds x - logOdds q := by
      rw [hratio, log_div (div_pos hx.1 (sub_pos.mpr hx.2)).ne'
        (div_pos hq.1 (sub_pos.mpr hq.2)).ne']
      rfl
    have hlogrev : log (N i / O i) = -log (O i / N i) := by
      rw [log_div hν.ne' ho.ne', log_div ho.ne' hν.ne']
      ring
    calc
      _ ≤ (n : ℝ) * (binaryKL x q + binaryKL q x) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          ((mul_nonneg (by norm_num) (sq_nonneg (q - x))).trans (binaryKL_quadratic_lower hq hx).1))
          hn.le
      _ = _ := by
        rw [← binaryKL_symmetrized hx hq, hlogrev]
        rw [show O i * log (O i / N i) + N i * -log (O i / N i) =
          (O i - N i) * log (O i / N i) by ring, hdiff, hlog]
        ring
  have hs := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htarget i).trans hsum
  rw [← Finset.mul_sum] at hs
  have hd := twoSite_projection_sum P hP
  change (∑ i, ∑ j, L i j) ≤ _ at hd
  exact (le_of_mul_le_mul_left (show (n : ℝ) * marginalKL P ≤ (n : ℝ) * (2 * swapEnergy P) by
    unfold marginalKL
    linarith only [hs, hd]) hn)

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi

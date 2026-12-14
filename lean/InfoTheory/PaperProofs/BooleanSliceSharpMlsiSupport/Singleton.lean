import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Slice

/-! The sparse estimate on the singleton slice and the uniform reverse-KL step. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Finset Real

/-- The uniform-reference KL comparison used in Theorem 1(b). -/
theorem klNats_uniform_le_reverse {α : Type*} [Fintype α] [Nonempty α]
    (P : ProbDist α) (hp : ∀ i, 0 < P.pmf i) :
    klNats P ProbDist.uniform ≤
      (1 + log (Fintype.card α : ℝ)) * klNats (ProbDist.uniform : ProbDist α) P := by
  let M := (Fintype.card α : ℝ)
  have hM : 1 ≤ M := by
    change 1 ≤ (Fintype.card α : ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := α)))
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hpmf (i : α) : P.pmf i ≤ 1 := by
    rw [← P.sum_one]
    exact Finset.single_le_sum (fun j _ => P.nonneg j) (Finset.mem_univ i)
  have hterm (i : α) := scalar_reverse_to_forward_KL hM
    (mul_pos hM0 (hp i)) (by linarith [mul_le_mul_of_nonneg_left (hpmf i) hM0.le])
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hsum : (∑ i, M * P.pmf i) = M := by rw [← Finset.mul_sum, P.sum_one, mul_one]
  have hU (i : α) : (ProbDist.uniform : ProbDist α).pmf i = 1 / M := rfl
  have hlog (i : α) : log (P.pmf i / (1 / M)) = log (M * P.pmf i) := by
    congr 1
    field_simp [hM0.ne']
  have hrev (i : α) : log ((1 / M) / P.pmf i) = -log (M * P.pmf i) := by
    rw [← log_inv]
    congr 1
    field_simp [hM0.ne', (hp i).ne']
  have hone : (∑ _ : α, (1 : ℝ)) = M := by simp [M]
  have hforward_sum :
      (∑ i, (M * P.pmf i * log (M * P.pmf i) - M * P.pmf i + 1)) =
        M * klNats P ProbDist.uniform := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, hone, sub_add_cancel]
    unfold klNats
    rw [Finset.mul_sum]
    simp_rw [hU, hlog, mul_assoc]
  have hreverse_sum :
      (∑ i, (1 + log M) * (M * P.pmf i - 1 - log (M * P.pmf i))) =
        M * ((1 + log M) * klNats (ProbDist.uniform : ProbDist α) P) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum, hone, sub_self,
      zero_sub]
    unfold klNats
    simp_rw [hU, hrev, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
    field_simp [hM0.ne'] <;> ring
  rw [hforward_sum, hreverse_sum] at h
  exact le_of_mul_le_mul_left h hM0

private def singleton {n : ℕ} (i : Fin n) : Slice n 1 := ⟨{i}, Finset.card_singleton i⟩

private noncomputable def singletonEquiv (n : ℕ) : Fin n ≃ Slice n 1 :=
  Equiv.ofBijective singleton ⟨by
    intro i j h
    simpa [singleton] using congrArg Subtype.val h, by
    intro s
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.property
    exact ⟨i, Subtype.ext hi.symm⟩⟩

private theorem singleton_card (n : ℕ) : Fintype.card (Slice n 1) = n :=
  (Fintype.card_congr (singletonEquiv n)).symm.trans (Fintype.card_fin n)

private theorem singleton_flux {n : ℕ} (P : ProbDist (Slice n 1)) {i j : Fin n} (h : i ≠ j) :
    siteFlux P i j = P.pmf (singleton i) := by
  unfold siteFlux
  rw [Finset.sum_eq_single (singleton i)]
  · simp [singleton, h.symm]
  · intro s _ hs
    have hn : i ∉ s.val := by
      intro hi
      apply hs
      apply Subtype.ext
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi)
        (by simp [s.property])).symm
    simp [hn]
  · simp

private theorem singleton_pair_sum {n : ℕ} [Nonempty (Slice n 1)]
    (hn : 0 < n) (P : ProbDist (Slice n 1)) (hp : ∀ s, 0 < P.pmf s) :
    (∑ i, ∑ j, siteFlux P i j * log (siteFlux P i j / siteFlux P j i)) =
      (n : ℝ) * (klNats P uniformSlice + klNats uniformSlice P) := by
  let a : Fin n → ℝ := fun i => P.pmf (singleton i)
  let u : ℝ := 1 / n
  let H : ℝ := ∑ i, a i * log (a i)
  let S : ℝ := ∑ i, log (a i)
  have hu : 0 < u := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    positivity
  have ha (i : Fin n) : 0 < a i := hp (singleton i)
  have hasum : ∑ i, a i = 1 :=
    ((Fintype.sum_equiv (singletonEquiv n) a P.pmf (fun i => rfl)).trans P.sum_one)
  have huni (s : Slice n 1) : (uniformSlice : ProbDist (Slice n 1)).pmf s = u := by
    change 1 / (Fintype.card (Slice n 1) : ℝ) = u
    rw [singleton_card]
  have hL (i j : Fin n) :
      siteFlux P i j * log (siteFlux P i j / siteFlux P j i) =
        a i * (log (a i) - log (a j)) := by
    by_cases hij : i = j
    · subst j
      simp [siteFlux]
    · rw [singleton_flux P hij, singleton_flux P (Ne.symm hij)]
      exact congrArg (a i * ·) (log_div (ha i).ne' (ha j).ne')
  have hfor : klNats P uniformSlice = H - log u := by
    unfold klNats
    have h := Fintype.sum_equiv (singletonEquiv n)
      (fun i => a i * (log (a i) - log u))
      (fun s => P.pmf s * log (P.pmf s / (uniformSlice : ProbDist (Slice n 1)).pmf s))
      (fun i => by
        rw [huni]
        change a i * (log (a i) - log u) = a i * log (a i / u)
        rw [log_div (ha i).ne' hu.ne'])
    rw [← h]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hasum, one_mul]
    rfl
  have hnu : (n : ℝ) * u = 1 := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp [u]
    field_simp [hn']
  have hrev : klNats uniformSlice P = log u - u * S := by
    unfold klNats
    have h := Fintype.sum_equiv (singletonEquiv n)
      (fun i => u * (log u - log (a i)))
      (fun s => (uniformSlice : ProbDist (Slice n 1)).pmf s * log ((uniformSlice :
        ProbDist (Slice n 1)).pmf s / P.pmf s))
      (fun i => by
        rw [huni]
        change u * (log u - log (a i)) = u * log (u / a i)
        rw [log_div hu.ne' (ha i).ne'])
    rw [← h]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [← mul_assoc, hnu, one_mul]
  rw [hfor, hrev]
  simp_rw [hL, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  change (n : ℝ) * H - (∑ i, a i * S) = _
  rw [← Finset.sum_mul, hasum, one_mul]
  linear_combination S * hnu

/-- The sparse lower bound in Theorem 1(b), for all positive laws on the (k=1) slice. -/
theorem sparse_bound_singleton {n : ℕ} [Nonempty (Slice n 1)] (hn : 2 ≤ n)
    (P : ProbDist (Slice n 1)) (hp : ∀ s, 0 < P.pmf s) :
    (1 + 1 / (1 + log (n : ℝ))) * klNats P uniformSlice ≤ swapEnergy P := by
  have hn' : 0 < n := by omega
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hsum := twoSite_projection_sum P hp
  rw [singleton_pair_sum hn' P hp] at hsum
  have hs := le_of_mul_le_mul_left hsum hnr
  have hrev := klNats_uniform_le_reverse P hp
  rw [singleton_card] at hrev
  change klNats P uniformSlice ≤ (1 + log (n : ℝ)) * klNats uniformSlice P at hrev
  have hL : 0 < 1 + log (n : ℝ) := by
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith [log_nonneg hn1]
  have hdiv := (div_le_iff₀ hL).mpr (show klNats P uniformSlice ≤
    klNats uniformSlice P * (1 + log (n : ℝ)) by simpa [mul_comm] using hrev)
  rw [add_mul, one_mul, one_div_mul_eq_div]
  linarith only [hs, hdiv]

/-- The manuscript's variational rescaled mLSI constant (R(n,k)). -/
noncomputable def rescaledMlsi (n k : ℕ) [Nonempty (Slice n k)] : ℝ :=
  sInf {r : ℝ | ∃ P : ProbDist (Slice n k), (∀ s, 0 < P.pmf s) ∧
    P ≠ uniformSlice ∧ r = swapEnergy P / klNats P uniformSlice}

private theorem exists_positive_nonuniform_singleton {n : ℕ} [Nonempty (Slice n 1)]
    (hn : 2 ≤ n) :
    ∃ P : ProbDist (Slice n 1), (∀ s, 0 < P.pmf s) ∧ P ≠ uniformSlice := by
  let s₀ := singleton (⟨0, by omega⟩ : Fin n)
  let U : ProbDist (Slice n 1) := uniformSlice
  have hU (s : Slice n 1) : U.pmf s = 1 / (n : ℝ) := by
    change 1 / (Fintype.card (Slice n 1) : ℝ) = _
    rw [singleton_card]
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu (s : Slice n 1) : 0 < U.pmf s := by rw [hU]; positivity
  let w : Slice n 1 → ℝ := fun s => if s = s₀ then 1 else 0
  have hnonneg (s : Slice n 1) : 0 ≤ w s := by by_cases h : s = s₀ <;> simp [w, h]
  have hsum : (∑ s, w s) = 1 := by simp [w]
  let P : ProbDist (Slice n 1) :=
    { pmf := fun s => (U.pmf s + w s) / 2
      nonneg := fun s => div_nonneg (add_nonneg (U.nonneg s) (hnonneg s)) (by norm_num)
      sum_one := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, U.sum_one, hsum]
        norm_num }
  refine ⟨P, fun s => div_pos (add_pos_of_pos_of_nonneg (hu s) (hnonneg s)) (by norm_num), ?_⟩
  intro heq
  have h := congrArg (fun V : ProbDist (Slice n 1) => V.pmf s₀) heq
  change (U.pmf s₀ + w s₀) / 2 = U.pmf s₀ at h
  have hw : w s₀ = 1 := by simp [w]
  rw [hw, hU] at h
  have hlt : 1 / (n : ℝ) < 1 := (div_lt_one hnr).2
    (by exact_mod_cast (show 1 < n by omega))
  linarith

/-- The exact variational lower bound of Theorem 1(b) when (k=1). -/
theorem rescaledMlsi_sparse_singleton {n : ℕ} [Nonempty (Slice n 1)] (hn : 2 ≤ n) :
    1 + 1 / (1 + log (n : ℝ)) ≤ rescaledMlsi n 1 := by
  unfold rescaledMlsi
  apply le_csInf
  · obtain ⟨P, hp, hne⟩ := exists_positive_nonuniform_singleton hn
    exact ⟨_, P, hp, hne, rfl⟩
  · rintro _ ⟨P, hp, hne, rfl⟩
    have hU (s : Slice n 1) : 0 < (uniformSlice : ProbDist (Slice n 1)).pmf s := by
      change 0 < 1 / (Fintype.card (Slice n 1) : ℝ)
      exact div_pos one_pos (by exact_mod_cast Fintype.card_pos (α := Slice n 1))
    have hac : AbsCont P (uniformSlice : ProbDist (Slice n 1)) :=
      fun s h => ((hU s).ne' h).elim
    have hkl : 0 < klDivergence P uniformSlice := lt_of_le_of_ne
      (InfoTheory.Bridge.klDivergence_nonneg _ _ hac)
      (Ne.symm fun h => hne ((InfoTheory.Bridge.klDivergence_eq_zero_iff _ _ hac).mp h))
    have hpos : 0 < klNats P uniformSlice := by
      rw [klNats_eq]
      exact mul_pos (log_pos (by norm_num)) hkl
    exact (le_div_iff₀ hpos).mpr (sparse_bound_singleton hn P hp)

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi

import InfoTheory.PaperProofs.CachingSixAchievable
import InfoTheory.PaperProofs.CachingSixConverse

/-! # File grouping for centralized coded caching

A code for `N * c` files of `F` bits each yields a code for `N` files of `c * F` bits each:
cut every big file into `c` small files, keep the caches, and answer a big-file demand by
`c` small-file broadcasts, the `i`-th one asking every user for the `i`-th piece of its
file. Memory in big-file units is divided by `c`; the rate is unchanged. Hence

  `R*(N, K, M / c) ≤ R*(N * c, K, M)`,

and an exact Maddah-Ali–Niesen corner at `(N, K, t)` transfers to `(N * c, K, t)` whenever
the scheme is achievable there. The argument uses no linearity and works for every
zero-error code.

As an application, the six-user `t = 2` corners settled for six, eight and nine files
extend to every multiple of these file counts; in particular `R*(12, 6, 4) = 4/3` and
`R*(18, 6, 6) = 4/3`.
-/

namespace InfoTheory.PaperProofs.CachingFileGrouping

open InfoTheory
open InfoTheory.Problems.CodedCachingExactTradeoff
open InfoTheory.Known.Certificates.CodedCachingExactTradeoff

/-- Grouping `c` small files into one big file turns an `(N * c, K)` code at memory `M` into
an `(N, K)` code at memory `M / c` with the same rate. -/
theorem group_achievable {N K c : ℕ} (hc : 0 < c) {M R : ℝ}
    (h : IsCodedCachingAchievable (N * c) K M R) :
    IsCodedCachingAchievable N K (M / c) R := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (c : ℝ) ≠ 0 := by positivity
  refine ⟨div_nonneg h.1 (Nat.cast_nonneg c), h.2.1, fun ε hε => ?_⟩
  obtain ⟨F, C, B, hF, hC, hB, hM, hR, place, deliver, dec, hdec⟩ := h.2.2 ε hε
  -- small file `(j, i)` is the `i`-th piece of big file `j`
  let eFile : Fin N × Fin c ≃ Fin (N * c) := finProdFinEquiv
  -- bit `(i, b)` of a big file is bit `b` of its `i`-th piece
  let eBit : Fin c × Fin F ≃ Fin (c * F) := finProdFinEquiv
  let eB : (Fin c → Fin B) ≃ Fin (B ^ c) := finFunctionFinEquiv
  let small : (Fin N → Fin (c * F) → Bool) → Fin (N * c) → Fin F → Bool :=
    fun W s b => W (eFile.symm s).1 (eBit ((eFile.symm s).2, b))
  let sub : (Fin K → Fin N) → Fin c → Fin K → Fin (N * c) := fun d i k => eFile (d k, i)
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg F
  refine ⟨c * F, C, B ^ c, Nat.mul_pos hc hF, hC, pow_pos hB c, ?_, ?_,
    fun k W => place k (small W),
    fun d W => eB (fun i => deliver (sub d i) (small W)),
    fun k d z x p => dec k (sub d (eBit.symm p).1) z (eB.symm x (eBit.symm p).1) (eBit.symm p).2,
    ?_⟩
  · have hexp : (M / c + ε) * ((c * F : ℕ) : ℝ) = M * F + c * ε * F := by
      push_cast; field_simp
    rw [hexp]
    have : ε * F ≤ c * ε * F := by nlinarith [mul_nonneg hε.le hF0]
    nlinarith
  · have hlog : log2 ((B ^ c : ℕ) : ℝ) = c * log2 (B : ℝ) := by
      push_cast; exact log2_pow' c
    rw [hlog]
    have hc' : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    calc (c : ℝ) * log2 (B : ℝ) ≤ c * ((R + ε) * F) := mul_le_mul_of_nonneg_left hR hc'
      _ = (R + ε) * ((c * F : ℕ) : ℝ) := by push_cast; ring
  · intro d W k
    funext p
    simp only [Equiv.symm_apply_apply]
    rw [hdec]
    simp [small, sub]

/-- File grouping on optimal rates: `R*(N, K, M / c) ≤ R*(N * c, K, M)`. -/
theorem optimalRate_group_le {N K c : ℕ} (hc : 0 < c) {M : ℝ} (hM : 0 ≤ M) :
    codedCachingOptimalRate N K (M / c) ≤ codedCachingOptimalRate (N * c) K M :=
  le_csInf (rateSet_nonempty _ _ hM) fun _ hR =>
    csInf_le (rateSet_bddBelow _ _ _) (group_achievable hc hR)

/-- Corner transfer: if the rate `r` is optimal at `(N, K, t N / K)` and achievable at
`(N * c, K, t (N * c) / K)`, then it is optimal there too. -/
theorem corner_transfer {N K c t : ℕ} (hc : 0 < c) {r : ℝ}
    (hopt : codedCachingOptimalRate N K ((t : ℝ) * N / K) = r)
    (hach : IsCodedCachingAchievable (N * c) K ((t : ℝ) * ((N * c : ℕ) : ℝ) / K) r) :
    codedCachingOptimalRate (N * c) K ((t : ℝ) * ((N * c : ℕ) : ℝ) / K) = r := by
  apply le_antisymm (csInf_le (rateSet_bddBelow _ _ _) hach)
  have hM : 0 ≤ (t : ℝ) * ((N * c : ℕ) : ℝ) / K := by positivity
  have h := optimalRate_group_le (N := N) (K := K) hc hM
  have hc0 : (c : ℝ) ≠ 0 := by
    have : (0 : ℝ) < c := by exact_mod_cast hc
    exact this.ne'
  have heq : (t : ℝ) * ((N * c : ℕ) : ℝ) / K / c = (t : ℝ) * N / K := by
    push_cast; field_simp
  rw [heq, hopt] at h
  exact h

/-- Six users, `t = 2`, `6 c` files: `R*(6c, 6, 2c) = 4/3`. -/
theorem six_mul (c : ℕ) (hc : 0 < c) :
    codedCachingOptimalRate (6 * c) 6 (((6 * c : ℕ) : ℝ) / 3) = 4 / 3 := by
  apply le_antisymm (CachingSixAchievable.optimalRate_le _)
  apply le_csInf (rateSet_nonempty _ _ (by positivity))
  intro R hR
  have h := CachingSixConverse.converse_six (group_achievable hc hR)
  have hc0 : (c : ℝ) ≠ 0 := by
    have : (0 : ℝ) < c := by exact_mod_cast hc
    exact this.ne'
  have hm : ((6 * c : ℕ) : ℝ) / 3 / c = 2 := by push_cast; field_simp; ring
  rw [hm] at h
  linarith

/-- Six users, `t = 2`, `8 c` files: `R*(8c, 6, 8c/3) = 4/3`. -/
theorem eight_mul (c : ℕ) (hc : 0 < c) :
    codedCachingOptimalRate (8 * c) 6 (((8 * c : ℕ) : ℝ) / 3) = 4 / 3 := by
  apply le_antisymm (CachingSixAchievable.optimalRate_le _)
  apply le_csInf (rateSet_nonempty _ _ (by positivity))
  intro R hR
  have h := CachingSixConverse.converse_eight (group_achievable hc hR)
  have hc0 : (c : ℝ) ≠ 0 := by
    have : (0 : ℝ) < c := by exact_mod_cast hc
    exact this.ne'
  have hm : ((8 * c : ℕ) : ℝ) / 3 / c = 8 / 3 := by push_cast; field_simp
  rw [hm] at h
  linarith

/-- Six users, `t = 2`, `9 c` files: `R*(9c, 6, 3c) = 4/3`. -/
theorem nine_mul (c : ℕ) (hc : 0 < c) :
    codedCachingOptimalRate (9 * c) 6 (((9 * c : ℕ) : ℝ) / 3) = 4 / 3 := by
  apply le_antisymm (CachingSixAchievable.optimalRate_le _)
  apply le_csInf (rateSet_nonempty _ _ (by positivity))
  intro R hR
  have h := CachingSixConverse.converse_nine (group_achievable hc hR)
  have hc0 : (c : ℝ) ≠ 0 := by
    have : (0 : ℝ) < c := by exact_mod_cast hc
    exact this.ne'
  have hm : ((9 * c : ℕ) : ℝ) / 3 / c = 3 := by push_cast; field_simp; ring
  rw [hm] at h
  linarith

/-- The `(N, K, t) = (12, 6, 2)` instance of the frozen statement, in its own normalization. -/
theorem twelve_files :
    codedCachingOptimalRate 12 6 ((2 : ℕ) * ((12 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) =
      ((6 - 2 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ) := by
  have h := six_mul 2 (by norm_num)
  norm_num at h ⊢
  exact h

/-- The `(N, K, t) = (18, 6, 2)` instance of the frozen statement, in its own normalization. -/
theorem eighteen_files :
    codedCachingOptimalRate 18 6 ((2 : ℕ) * ((18 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) =
      ((6 - 2 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ) := by
  have h := six_mul 3 (by norm_num)
  norm_num at h ⊢
  exact h

run_cmd do
  for result in #[``group_achievable, ``optimalRate_group_le, ``corner_transfer, ``six_mul,
      ``eight_mul, ``nine_mul, ``twelve_files, ``eighteen_files] do
    let extra := (← Lean.collectAxioms result).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CachingFileGrouping

import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeBasics

/-! The two-user attainable pairs and their convex-envelope crossing. -/

open scoped BigOperators
open Module

namespace InfoTheory.PaperProofs.MimoIcConstantDof

private theorem exists_max_rank_crossLink (M N : ℕ) :
    ∃ f : (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ), finrank ℂ f.range = min M N := by
  by_cases h : M ≤ N
  · obtain ⟨f,hf⟩ := (finrank_le_iff_exists_linearMap (R := ℂ)
      (M := Fin M → ℂ) (M' := Fin N → ℂ)).mp (by simpa using h)
    exact ⟨f, by rw [LinearMap.finrank_range_of_inj hf, min_eq_left h]; simp⟩
  · have hh : N ≤ M := by omega
    obtain ⟨e,he⟩ := (finrank_le_iff_exists_linearMap (R := ℂ)
      (M := Fin N → ℂ) (M' := Fin M → ℂ)).mp (by simpa using hh)
    obtain ⟨f,hf⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
    have hsurj : Function.Surjective f := by
      intro x
      exact ⟨e x, DFunLike.congr_fun hf x⟩
    exact ⟨f, by rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, min_eq_right hh]; simp⟩

private theorem single_link_containment {M N : ℕ} (f : (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    {x y : ℕ} (hx : x ≤ M) (hy : y ≤ N) (hxy : x ≤ y+(M-N)) :
    ∃ V : Submodule ℂ (Fin M → ℂ), ∃ W : Submodule ℂ (Fin N → ℂ),
      finrank ℂ V = x ∧ finrank ℂ W = y ∧ V.map f ≤ W := by
  let r := finrank ℂ f.range
  let d := min y r
  obtain ⟨Wr, -, hWr⟩ := exists_larger_subspace (⊥ : Submodule ℂ ↥f.range)
    (q := d) (by simp [finrank_bot]) (min_le_right _ _)
  let W₀ := Wr.map f.range.subtype
  have hfin : finrank ℂ W₀ = d := (Submodule.finrank_map_subtype_eq _ _).trans hWr
  have hW₀ : W₀ ≤ f.range := Submodule.map_subtype_le _ _
  let P := W₀.comap f
  have hk : f.ker ≤ P := by
    intro z hz
    change f z ∈ W₀
    rw [LinearMap.mem_ker.mp hz]
    exact W₀.zero_mem
  have hP := (f.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_self hW₀, hfin,
    LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe hk).finrank_eq] at hP
  have hfull := f.finrank_range_add_finrank_ker
  have hr : r ≤ N := by simpa [r] using f.range.finrank_le
  have hdimension : x ≤ finrank ℂ P := by
    simp only [finrank_pi, Fintype.card_fin] at hfull
    change r + _ = M at hfull
    dsimp [d] at hP
    omega
  obtain ⟨V₀, -, hV₀⟩ := exists_larger_subspace (⊥ : Submodule ℂ P)
    (q := x) (by simp [finrank_bot]) hdimension
  obtain ⟨W, hW, hWd⟩ := exists_larger_subspace W₀ (q := y)
    (by rw [hfin]; exact min_le_left _ _) (by simpa using hy)
  refine ⟨V₀.map P.subtype, W, (Submodule.finrank_map_subtype_eq _ _).trans hV₀, hWd, ?_⟩
  exact (Submodule.map_le_iff_le_comap.mpr (Submodule.map_subtype_le _ _)).trans hW

private def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private theorem other_eq {i j : Fin 2} (h : i ≠ j) : other j = i := by
  fin_cases i <;> fin_cases j <;> simp_all [other]

/-- For two users, the cross links decouple. A receive space of dimension `y`
can accommodate a transmit subspace of dimension `x` on every cross link
exactly when `x ≤ y + (M-N)`, with natural subtraction. -/
theorem two_user_attainable_iff {M N : ℕ} (p : DimensionPair M N) :
    Attainable 2 M N p ↔ p.1.val ≤ p.2.val+(M-N) := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := exists_max_rank_crossLink M N
    let H : CrossLink 2 M N := fun _ _ => f
    obtain ⟨V,W,hV,hW,hh⟩ := h H
    have hsub : (V 0).map f ≤ W 1 := hh 0 1 (by decide)
    have hfull := f.finrank_range_add_finrank_ker
    rw [hf, finrank_pi, Fintype.card_fin] at hfull
    have hdim := (f.domRestrict (V 0)).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, hV 0] at hdim
    have hker : finrank ℂ (f.ker.comap (V 0).subtype) ≤ finrank ℂ f.ker := by
      have hle : (f.ker.comap (V 0).subtype).map (V 0).subtype ≤ f.ker :=
        Submodule.map_le_iff_le_comap.mpr le_rfl
      simpa only [Submodule.finrank_map_subtype_eq] using Submodule.finrank_mono hle
    have hrank := Submodule.finrank_mono hsub
    rw [hW 1] at hrank
    omega
  · intro h H
    have hx := Nat.le_of_lt_succ p.1.isLt
    have hy := Nat.le_of_lt_succ p.2.isLt
    choose V W hV hW hVW using fun i => single_link_containment (H (other i) i) hx hy h
    refine ⟨V, fun j => W (other j), hV, fun j => hW (other j), ?_⟩
    intro i j hij
    change (V i).map (H j i) ≤ W (other j)
    rw [other_eq hij, ← other_eq hij.symm]
    exact hVW i

private theorem two_user_upper_segment {M N : ℕ} (hM : 0 < M) {p q : DimensionPair M N}
    (hp : Attainable 2 M N p) (hq : Attainable 2 M N q)
    (h₁ : (p.1.val : ℝ) < q.1.val) {x : ℝ}
    (hx : (p.1.val : ℝ) ≤ x) (hx' : x ≤ q.1.val) :
    let t := (x-p.1.val)/(q.1.val-p.1.val)
    envelope 2 M N x ≤ (1-t)*p.2.val + t*q.2.val := by
  let t := (x-p.1.val)/(q.1.val-p.1.val)
  have hden : 0 < (q.1.val : ℝ)-p.1.val := sub_pos.mpr h₁
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hden.le
  have ht₁ : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hx' _)
  have hsum : (1-t)+t = 1 := by ring
  have he : (1-t)*(p.1.val : ℝ)+t*(q.1.val : ℝ)=x := by
    dsimp [t]
    field_simp [hden.ne']
    ring
  have hconv := (envelope_convex (K := 2) (N := N) hM).2 (abscissa_in_interval p)
    (abscissa_in_interval q) (sub_nonneg.mpr ht₁) ht₀ hsum
  change envelope 2 M N ((1-t)*(p.1.val : ℝ)+t*(q.1.val : ℝ)) ≤ _ at hconv
  rw [he] at hconv
  exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left (envelope_le_attainable hM hp)
    (sub_nonneg.mpr ht₁)) (mul_le_mul_of_nonneg_left (envelope_le_attainable hM hq) ht₀))

/-- The exact two-user envelope in Corollary 2. The breakpoint is the
positive part of `M-N`. -/
theorem two_user_envelope {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (M : ℝ)) : envelope 2 M N x = max 0 (x - ((M-N : ℕ) : ℝ)) := by
  let k : ℕ := M-N
  let p : DimensionPair M N := (⟨k, by omega⟩, 0)
  let q : DimensionPair M N := (Fin.last M, ⟨min M N, by omega⟩)
  have hp : Attainable 2 M N p := (two_user_attainable_iff p).mpr (by simp [p, k])
  have hq : Attainable 2 M N q := (two_user_attainable_iff q).mpr (by simp [q]; omega)
  have hqdim : (min M N : ℝ) = (M : ℝ)-k := by
    have hs : min M N + k = M := by dsimp [k]; omega
    have hs' : (min M N : ℝ)+k = M := by exact_mod_cast hs
    linarith only [hs']
  have hl : max 0 (x-(k : ℝ)) ≤ envelope 2 M N x := by
    obtain ⟨w, hw, hzero, hsum, hxw, hyw⟩ := envelope_minimum (K := 2) (N := N) hM hx
    rw [max_le_iff, ← hyw]
    constructor
    · exact Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (by positivity)
    · have hpoint (z : DimensionPair M N) :
          w z * (z.1.val : ℝ) ≤ w z * ((z.2.val : ℝ)+k) := by
        by_cases hz : Attainable 2 M N z
        · apply mul_le_mul_of_nonneg_left _ (hw z)
          exact_mod_cast (two_user_attainable_iff z).mp hz
        · simp [hzero z hz]
      have hsum' := Finset.sum_le_sum (s := Finset.univ) fun z _ => hpoint z
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, hxw] at hsum'
      linarith
  refine le_antisymm ?_ hl
  by_cases hxk : x ≤ k
  · rw [max_eq_left (sub_nonpos.mpr hxk)]
    by_cases hk : k = 0
    · have hzero : x = 0 := le_antisymm (by simpa [hk] using hxk) hx.1
      simpa [hzero, origin] using envelope_le_attainable hM (attainable_origin 2 M N)
    · have hh : ((origin M N).1.val : ℝ) < p.1.val := by
        change (0 : ℝ) < k
        exact_mod_cast Nat.pos_of_ne_zero hk
      have he := two_user_upper_segment hM (attainable_origin 2 M N) hp hh
        (by simpa [origin] using hx.1) (by simpa [p] using hxk)
      simpa [origin, p] using he
  · have hxl : (k : ℝ) ≤ x := (lt_of_not_ge hxk).le
    rw [max_eq_right (sub_nonneg.mpr hxl)]
    have hh : (p.1.val : ℝ) < q.1.val := by
      change (k : ℝ) < M
      exact_mod_cast (show k < M from by dsimp [k]; omega)
    have he := two_user_upper_segment hM hp hq hh (by simpa [p] using hxl)
      (by simpa [q] using hx.2)
    have hden : (M : ℝ)-k ≠ 0 := by
      have ht : (k : ℝ) < M := hh
      linarith
    have ht : ((x-k)/((M : ℝ)-k))*((M : ℝ)-k) = x-k := by field_simp
    simpa [p, q, hqdim, ht] using he

/-- The two-user hull crossing yields the exact sum-DoF expression in
Corollary 2 at the level of the geometric formula. -/
theorem two_user_envelope_sumDoF {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    2 * envelopeDoF 2 M N = min (2*(M : ℝ)) (min (2*(N : ℝ)) (max (M : ℝ) N)) := by
  let k : ℕ := M-N
  have hk : (N : ℝ)+k = max (M : ℝ) N := by
    have he : N+k = max M N := by dsimp [k]; omega
    exact_mod_cast he
  let d := min (M : ℝ) (min (N : ℝ) (max (M : ℝ) N/2))
  have hgate (x : ℝ) (hx : x ∈ Set.Icc 0 (M : ℝ)) :
      x+envelope 2 M N x ≤ N ↔ x ≤ N ∧ x ≤ max (M : ℝ) N/2 := by
    rw [two_user_envelope hM hN hx, add_max, add_zero, max_le_iff]
    constructor <;> intro h <;> refine ⟨h.1, ?_⟩ <;> linarith only [h.2, hk]
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    exact le_min (by positivity) (le_min (by positivity)
      (div_nonneg (le_max_of_le_left (by positivity)) (by norm_num)))
  have hdM : d ≤ M := min_le_left _ _
  have hdgate : d ≤ N ∧ d ≤ max (M : ℝ) N/2 :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hd : envelopeDoF 2 M N = d := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨⟨hd₀,hdM⟩, (hgate d ⟨hd₀,hdM⟩).mpr hdgate⟩, ?_⟩
    intro x ⟨hx,hy⟩
    obtain ⟨hxN,hx'⟩ := (hgate x hx).mp hy
    exact le_min hx.2 (le_min hxN hx')
  rw [hd]
  dsimp only [d]
  rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ)),
    mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ))]
  ring_nf

end InfoTheory.PaperProofs.MimoIcConstantDof

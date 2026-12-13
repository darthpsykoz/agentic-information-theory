import Mathlib

/-!
# Flat/harmonic LDPC pairs on the binary erasure channel

Erasure-channel specialization of the flat-variable / harmonic-check degree-distribution
pairs used for uncoupled LDPC ensembles. For `R > 0` and integers `M, N, K ≥ 1` put

* `w j = 1 + 2 / (R (j+1))` (weight of the monomial `z^(j+1)`, check degree `j+2`),
* `Z = ∑_{j<M} w j`, `ρ(z) = Z⁻¹ ∑_{j<M} w j z^(j+1)`,
* `λ(z) = N⁻¹ ∑_{i<N} z^(K+i)` (variable degrees `K+1, …, K+N`; no degree-two
  variable nodes when `K ≥ 2`).

Main results:

* `bec_step_lt`: if `ε Z < N` and `0 < x ≤ 1 - R/2`, then `ε λ(1 - ρ(1 - x)) < x`;
* `bec_de_tendsto_zero`: if moreover `ε ≤ 1 - R/2`, the erasure density evolution
  `x₀ = ε`, `x_{t+1} = ε λ(1 - ρ(1 - x_t))` converges to `0`.

So the BEC belief-propagation threshold of the pair is at least `min (N/Z) (1 - R/2)`,
for every `K ≥ 1`, including pairs with `λ'(0) = 0`.
-/

namespace InfoTheory.PaperProofs.UncoupledLdpcFlatBec

open Finset Filter Topology

/-- Check-side weight of the monomial `z^(j+1)`. -/
noncomputable def w (R : ℝ) (j : ℕ) : ℝ := 1 + 2 / (R * ((j : ℝ) + 1))

/-- Normalizer of the check-side distribution. -/
noncomputable def Zc (R : ℝ) (M : ℕ) : ℝ := ∑ j ∈ range M, w R j

/-- Harmonic-corrected flat check-side edge distribution `ρ`. -/
noncomputable def rhoP (R : ℝ) (M : ℕ) (z : ℝ) : ℝ :=
  (∑ j ∈ range M, w R j * z ^ (j + 1)) / Zc R M

/-- Flat variable-side edge distribution `λ`, degrees `K+1, …, K+N`. -/
noncomputable def lamP (K N : ℕ) (z : ℝ) : ℝ := (∑ i ∈ range N, z ^ (K + i)) / N

lemma w_ge_one {R : ℝ} (hR : 0 < R) (j : ℕ) : 1 ≤ w R j := by
  unfold w
  have : 0 ≤ 2 / (R * ((j : ℝ) + 1)) := by positivity
  linarith

lemma Zc_pos {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 1 ≤ M) : 0 < Zc R M := by
  unfold Zc
  have h0 : (0 : ℕ) ∈ range M := mem_range.2 (by omega)
  have hle : w R 0 ≤ ∑ j ∈ range M, w R j :=
    single_le_sum (fun j _ => le_trans zero_le_one (w_ge_one hR j)) h0
  linarith [w_ge_one hR 0]

/-- Geometric sum identity in the form used below. -/
lemma geom_mul (r : ℝ) (n : ℕ) : (1 - r) * ∑ i ∈ range n, r ^ i = 1 - r ^ n := by
  have := geom_sum_mul r n
  linarith [this, mul_comm (∑ i ∈ range n, r ^ i) (r - 1)]

/-- Check-side estimate: `x · Z ρ(1-x) ≥ 1 - (1-x)^M` once `1 - x ≥ R/2`. -/
lemma check_side {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 1 ≤ M) {r : ℝ}
    (hr0 : R / 2 ≤ r) (hr1 : r ≤ 1) :
    1 - r ^ M ≤ (1 - r) * ∑ j ∈ range M, w R j * r ^ (j + 1) := by
  have hrpos : 0 < r := by linarith
  have hx : 0 ≤ 1 - r := by linarith
  -- split the weights
  have hsplit : ∑ j ∈ range M, w R j * r ^ (j + 1)
      = r * ∑ j ∈ range M, r ^ j
        + ∑ j ∈ range M, 2 / (R * ((j : ℝ) + 1)) * r ^ (j + 1) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    unfold w; ring
  have h0 : (0 : ℕ) ∈ range M := mem_range.2 (by omega)
  have hharm : 2 / R * r ≤ ∑ j ∈ range M, 2 / (R * ((j : ℝ) + 1)) * r ^ (j + 1) := by
    have := single_le_sum (f := fun j : ℕ => 2 / (R * ((j : ℝ) + 1)) * r ^ (j + 1))
      (fun j _ => by positivity) h0
    simpa using this
  have hgeom := geom_mul r M
  have hrM : 0 ≤ r ^ M := pow_nonneg hrpos.le M
  have hrM1 : r ^ M ≤ 1 := pow_le_one₀ hrpos.le hr1
  have h2r : 1 ≤ 2 / R * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]; linarith
  rw [hsplit]
  have : (1 - r) * (r * ∑ j ∈ range M, r ^ j) = r * (1 - r ^ M) := by
    rw [← hgeom]; ring
  have hmain : (1 - r) * (1 - r ^ M) ≤ (1 - r) * (2 / R * r) := by
    apply mul_le_mul_of_nonneg_left _ hx; linarith
  have hmain2 : (1 - r) * (2 / R * r)
      ≤ (1 - r) * ∑ j ∈ range M, 2 / (R * ((j : ℝ) + 1)) * r ^ (j + 1) :=
    mul_le_mul_of_nonneg_left hharm hx
  nlinarith [this, hmain, hmain2]

/-- `ρ(r) ≥ r^M`. -/
lemma rho_ge_pow {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 1 ≤ M) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : r ^ M ≤ rhoP R M r := by
  unfold rhoP
  rw [le_div_iff₀ (Zc_pos hR hM), Zc, mul_sum]
  refine sum_le_sum (fun j hj => ?_)
  have hj' : j + 1 ≤ M := by have := mem_range.1 hj; omega
  have : r ^ M ≤ r ^ (j + 1) := pow_le_pow_of_le_one hr0 hr1 hj'
  nlinarith [w_ge_one hR j]

/-- `ρ(r) ≤ 1` on `[0,1]`. -/
lemma rho_le_one {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 1 ≤ M) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : rhoP R M r ≤ 1 := by
  unfold rhoP
  rw [div_le_one (Zc_pos hR hM), Zc]
  refine sum_le_sum (fun j _ => ?_)
  have : r ^ (j + 1) ≤ 1 := pow_le_one₀ hr0 hr1
  nlinarith [w_ge_one hR j]

/-- Variable-side estimate: `N λ(y) (1 - y) ≤ y` on `[0,1]` when `K ≥ 1`. -/
lemma var_side {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (N : ℝ) * lamP K N y * (1 - y) ≤ y := by
  unfold lamP
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mul_div_cancel₀ _ hNpos.ne']
  have hterm : ∀ i ∈ range N, y ^ (K + i) ≤ y * y ^ i := by
    intro i _
    have : y ^ (K + i) ≤ y ^ (1 + i) := pow_le_pow_of_le_one hy0 hy1 (by omega)
    calc y ^ (K + i) ≤ y ^ (1 + i) := this
      _ = y * y ^ i := by rw [pow_add, pow_one]
  have hsum : ∑ i ∈ range N, y ^ (K + i) ≤ y * ∑ i ∈ range N, y ^ i := by
    rw [mul_sum]; exact sum_le_sum hterm
  have hg := geom_mul y N
  have hyN : 0 ≤ y ^ N := pow_nonneg hy0 N
  have h1y : 0 ≤ 1 - y := by linarith
  calc (∑ i ∈ range N, y ^ (K + i)) * (1 - y)
      ≤ (y * ∑ i ∈ range N, y ^ i) * (1 - y) := mul_le_mul_of_nonneg_right hsum h1y
    _ = y * (1 - y ^ N) := by rw [← hg]; ring
    _ ≤ y := by nlinarith

lemma lam_nonneg {K N : ℕ} {y : ℝ} (hy0 : 0 ≤ y) : 0 ≤ lamP K N y := by
  unfold lamP
  apply div_nonneg _ (Nat.cast_nonneg N)
  exact sum_nonneg (fun i _ => pow_nonneg hy0 _)

/-- **One-step strict descent on the BEC.** If `ε Z < N` and `0 < x ≤ 1 - R/2`, then
`ε λ(1 - ρ(1 - x)) < x`. -/
theorem bec_step_lt {R : ℝ} (hR : 0 < R) {M N K : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hK : 1 ≤ K) {ε x : ℝ} (hε0 : 0 ≤ ε) (hε : ε * Zc R M < N) (hx0 : 0 < x)
    (hxR : x ≤ 1 - R / 2) :
    ε * lamP K N (1 - rhoP R M (1 - x)) < x := by
  set r := 1 - x with hr
  have hr0 : R / 2 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hZ := Zc_pos hR hM
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set φ := rhoP R M r with hφ
  have hφge : r ^ M ≤ φ := rho_ge_pow hR hM hrpos.le hr1.le
  have hφle : φ ≤ 1 := rho_le_one hR hM hrpos.le hr1.le
  have hrMpos : 0 < r ^ M := pow_pos hrpos M
  have hrM1 : r ^ M < 1 := pow_lt_one₀ hrpos.le hr1 (by omega)
  have hφpos : 0 < φ := lt_of_lt_of_le hrMpos hφge
  set y := 1 - φ with hy
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hyle : y ≤ 1 - r ^ M := by linarith
  -- check side: x φ ≥ (1 - r^M)/Z
  have hcheck : (1 - r ^ M) ≤ x * φ * Zc R M := by
    have := check_side hR hM hr0 hr1.le
    have hxr : x = 1 - r := by rw [hr]; ring
    rw [hφ, rhoP, hxr]
    rw [mul_assoc, div_mul_cancel₀ _ hZ.ne']
    exact this
  -- variable side: N λ(y) φ ≤ y ≤ 1 - r^M
  have hvar := var_side hK hN hy0 hy1
  have hvar' : (N : ℝ) * lamP K N y * φ ≤ 1 - r ^ M := by
    have : 1 - y = φ := by rw [hy]; ring
    rw [this] at hvar; linarith
  have hlam0 : 0 ≤ lamP K N y := lam_nonneg hy0
  have hpos : 0 < 1 - r ^ M := by linarith
  -- combine: ε λ φ · Z · N ≤ ε Z (1 - r^M) < N (1 - r^M) ≤ N x φ Z
  have key : ε * lamP K N y * φ * (Zc R M * N) < x * φ * (Zc R M * N) := by
    have e1 : ε * lamP K N y * φ * (Zc R M * N)
        = (ε * Zc R M) * ((N : ℝ) * lamP K N y * φ) := by ring
    have e2 : x * φ * (Zc R M * N) = (N : ℝ) * (x * φ * Zc R M) := by ring
    rw [e1, e2]
    calc (ε * Zc R M) * ((N : ℝ) * lamP K N y * φ)
        ≤ (ε * Zc R M) * (1 - r ^ M) :=
          mul_le_mul_of_nonneg_left hvar' (by positivity)
      _ < (N : ℝ) * (1 - r ^ M) := mul_lt_mul_of_pos_right hε hpos
      _ ≤ (N : ℝ) * (x * φ * Zc R M) := mul_le_mul_of_nonneg_left hcheck hNpos.le
  have hpos2 : 0 < φ * (Zc R M * N) := by positivity
  have : ε * lamP K N y * (φ * (Zc R M * N)) < x * (φ * (Zc R M * N)) := by
    simpa [mul_assoc] using key
  exact lt_of_mul_lt_mul_right this hpos2.le

/-- Erasure density evolution of the pair. -/
noncomputable def de (R : ℝ) (M N K : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | t + 1 => ε * lamP K N (1 - rhoP R M (1 - de R M N K ε t))

lemma rhoP_one {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 1 ≤ M) : rhoP R M 1 = 1 := by
  unfold rhoP; simp only [one_pow, mul_one]; rw [← Zc, div_self (Zc_pos hR hM).ne']

lemma lamP_zero {K N : ℕ} (hK : 1 ≤ K) : lamP K N 0 = 0 := by
  unfold lamP
  rw [sum_eq_zero (fun i _ => zero_pow (by omega)), zero_div]

lemma continuous_step (R : ℝ) (M N K : ℕ) (ε : ℝ) :
    Continuous (fun x : ℝ => ε * lamP K N (1 - rhoP R M (1 - x))) := by
  unfold lamP rhoP
  fun_prop

/-- **BEC decoding.** If `ε Z < N` and `0 ≤ ε ≤ 1 - R/2`, erasure density evolution of the
flat/harmonic pair converges to zero. -/
theorem bec_de_tendsto_zero {R : ℝ} (hR : 0 < R) {M N K : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hK : 1 ≤ K) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 - R / 2) (hε : ε * Zc R M < N) :
    Tendsto (de R M N K ε) atTop (𝓝 0) := by
  set g : ℝ → ℝ := fun x => ε * lamP K N (1 - rhoP R M (1 - x)) with hg
  have hstep : ∀ t, de R M N K ε (t + 1) = g (de R M N K ε t) := fun t => rfl
  -- invariant: 0 ≤ x_t ≤ ε, and x_{t+1} ≤ x_t
  have hbounds : ∀ t, 0 ≤ de R M N K ε t ∧ de R M N K ε t ≤ ε := by
    intro t
    induction t with
    | zero => exact ⟨hε0, le_rfl⟩
    | succ t ih =>
      obtain ⟨h0, h1⟩ := ih
      rcases h0.lt_or_eq with hpos | hzero
      · have hlt := bec_step_lt hR hM hN hK hε0 hε hpos (le_trans h1 hε1)
        have hnn : 0 ≤ g (de R M N K ε t) := by
          apply mul_nonneg hε0 (lam_nonneg _)
          have := rho_le_one hR hM (r := 1 - de R M N K ε t) (by linarith) (by linarith)
          linarith
        rw [hstep]; exact ⟨hnn, le_trans hlt.le h1⟩
      · rw [hstep, ← hzero]; simp [hg, rhoP_one hR hM, lamP_zero hK]; exact hε0
  have hmono : Antitone (de R M N K ε) := by
    apply antitone_nat_of_succ_le
    intro t
    obtain ⟨h0, h1⟩ := hbounds t
    rcases h0.lt_or_eq with hpos | hzero
    · rw [hstep]; exact (bec_step_lt hR hM hN hK hε0 hε hpos (le_trans h1 hε1)).le
    · rw [hstep, ← hzero]; simp [hg, rhoP_one hR hM, lamP_zero hK]
  have hbdd : BddBelow (Set.range (de R M N K ε)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (hbounds t).1⟩
  have hlim := tendsto_atTop_ciInf hmono hbdd
  set L := ⨅ t, de R M N K ε t with hL
  have hL0 : 0 ≤ L := le_ciInf (fun t => (hbounds t).1)
  have hLε : L ≤ ε := le_trans (ciInf_le hbdd 0) (hbounds 0).2
  -- L is a fixed point of g
  have hfix : g L = L := by
    have h1 : Tendsto (fun t => de R M N K ε (t + 1)) atTop (𝓝 L) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun t => g (de R M N K ε t)) atTop (𝓝 (g L)) :=
      ((continuous_step R M N K ε).tendsto L).comp hlim
    exact tendsto_nhds_unique (h2.congr (fun t => (hstep t).symm)) h1
  rcases hL0.lt_or_eq with hLpos | hLzero
  · exfalso
    have h := bec_step_lt hR hM hN hK hε0 hε hLpos (le_trans hLε hε1)
    have : g L < L := h
    linarith
  · rw [hLzero]; exact hlim

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.UncoupledLdpcFlatBec
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The flat BEC axiom guard found no theorems."
  logInfo m!"Flat BEC axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.UncoupledLdpcFlatBec

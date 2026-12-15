import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexRecovery

/-! Chen–Scarlett near-constant-weight statistical achievability and the
comparison of its local threshold with the manuscript's deletion objective. -/

open Finset Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- Chen–Scarlett (1.12), with actual hit fraction `C * exp (-x)`. -/
noncomputable def chenScarlettF1 (p x C ζ : ℝ) : ℝ :=
  Real.exp x * binaryKL (C * Real.exp (-x)) (Real.exp (-x)) + C * binaryKL ζ p

/-- Chen–Scarlett (1.14). When `d = 0` is feasible, the sign contribution is
zero regardless of the conditional sign probability. -/
noncomputable def chenScarlettG (p x C ζ d : ℝ) : ℝ :=
  Real.exp x * binaryKL (d * Real.exp (-x)) (Real.exp (-x)) +
    d * binaryKL (1 / 2 + C * (1 - 2 * ζ) / (2 * d)) p

/-- Chen–Scarlett (1.13). -/
noncomputable def chenScarlettF2 (p x C ζ : ℝ) : ℝ :=
  sInf (chenScarlettG p x C ζ '' Set.Icc |C * (1 - 2 * ζ)| (Real.exp x))

/-- The unscaled local variational term in Chen–Scarlett (1.11). -/
noncomputable def chenScarlettLocal (θ p x : ℝ) : ℝ :=
  sInf ((fun a : ℝ × ℝ => max (chenScarlettF1 p x a.1 a.2 / θ)
    (chenScarlettF2 p x a.1 a.2)) '' (Set.Ioo 0 (Real.exp x) ×ˢ Set.Ioo 0 1))

/-- Coefficient of `k * log (N / k)` in Chen–Scarlett (1.11), with their
symmetric-channel entropy term written as `rowInformation`. -/
noncomputable def chenScarlettMultiplier (θ p x : ℝ) : ℝ :=
  max (1 / rowInformation p x)
    (1 / ((1 - θ) * x * Real.exp (-x) * chenScarlettLocal θ p x))

/-- The source's symmetric-channel entropy denominator in manuscript notation. -/
theorem chenScarlett_information (p x : ℝ) :
    Real.binEntropy (Real.exp (-x) * p + (1 - Real.exp (-x)) * (1 - p)) -
      Real.binEntropy p = rowInformation p x := by
  have h : Real.exp (-x) * p + (1 - Real.exp (-x)) * (1 - p) =
      1 - (p + (1 - 2 * p) * Real.exp (-x)) := by ring
  rw [h]
  unfold rowInformation
  simp only [binaryEntropy_eq_binEntropy]
  unfold Real.binEntropy
  rw [sub_sub_cancel]
  ring

private theorem binaryKL_complement (z p : ℝ) :
    binaryKL (1-z) (1-p) = binaryKL z p := by
  unfold binaryKL
  rw [sub_sub_cancel, sub_sub_cancel]
  exact add_comm _ _

private theorem signed_pair_weighted_lower {p x β y z y' z' s : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hx : 0 < x) (hβ : 0 ≤ β) (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1)
    (hy' : y' ∈ Set.Icc 0 1) (hz' : z' ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1)
    (hsign : y * (2*z-1) = y' * (2*z'-1)) :
    β*x*logMoment p s (Real.exp (-x)) ≤
      (1-s)*spexA p x β y z + s*spexB p x β y' z' := by
  have h₁ := mul_le_mul_of_nonneg_left
    (spex_weighted_bound hp hx hβ hy hz (s := s)) (sub_nonneg.mpr hs.2)
  have h₂ := mul_le_mul_of_nonneg_left
    (spex_weighted_bound hp hx hβ hy' hz' (s := s)) hs.1
  have hdiff : spexB p x β y z - spexA p x β y z =
      spexB p x β y' z' - spexA p x β y' z' := by
    rw [spex_difference hp, spex_difference hp]
    linear_combination β*x*logLikelihoodStep p * hsign
  have hd := congrArg (fun d : ℝ => s*(1-s)*d) hdiff
  nlinarith only [h₁, h₂, hd]

private theorem chenScarlett_feasible {x C ζ d : ℝ}
    (hC : C ∈ Set.Ioo 0 (Real.exp x)) (hζ : ζ ∈ Set.Ioo 0 1)
    (hd : d ∈ Set.Icc |C * (1 - 2 * ζ)| (Real.exp x)) :
    let q := Real.exp (-x)
    let z' := 1 / 2 + C * (1 - 2 * ζ) / (2 * d)
    C*q ∈ Set.Icc 0 1 ∧ 1-ζ ∈ Set.Icc 0 1 ∧ d*q ∈ Set.Icc 0 1 ∧ z' ∈ Set.Icc 0 1 ∧
      C*q*(2*(1-ζ)-1) = d*q*(2*z'-1) := by
  intro q z'
  have hq : 0 < q := Real.exp_pos _
  have hqE : Real.exp x * q = 1 := by
    dsimp [q]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hd₀ := (abs_nonneg _).trans hd.1
  have hbound := abs_le.mp hd.1
  have hy : C*q ∈ Set.Icc 0 1 := ⟨mul_nonneg hC.1.le hq.le, by
    simpa only [hqE] using mul_le_mul_of_nonneg_right hC.2.le hq.le⟩
  have hy' : d*q ∈ Set.Icc 0 1 := ⟨mul_nonneg hd₀ hq.le, by
    simpa only [hqE] using mul_le_mul_of_nonneg_right hd.2 hq.le⟩
  refine ⟨hy, ⟨by linarith [hζ.2], by linarith [hζ.1]⟩, hy', ?_⟩
  rcases eq_or_lt_of_le hd₀ with h₀ | hpos
  · have hz : C * (1 - 2 * ζ) = 0 := by linarith [hbound.1, hbound.2]
    have hsign : C*q*(2*(1-ζ)-1) = 0 := by linear_combination q * hz
    refine ⟨?_, ?_⟩
    · simp only [z', ← h₀, mul_zero, div_zero, add_zero, Set.mem_Icc]
      norm_num
    · simp [← h₀, hsign]
  · have htwo : 0 < 2*d := by positivity
    have hl := (le_div_iff₀ htwo).mpr (show -(1/2)*(2*d) ≤ C*(1-2*ζ) by
      linarith only [hbound.1])
    have hu := (div_le_iff₀ htwo).mpr (show C*(1-2*ζ) ≤ (1/2)*(2*d) by
      linarith only [hbound.2])
    refine ⟨⟨by dsimp [z']; linarith, by dsimp [z']; linarith⟩, ?_⟩
    dsimp [z']
    field_simp [hpos.ne']
    ring

private theorem chenScarlett_scaledCosts (p x β C ζ d : ℝ) :
    let q := Real.exp (-x)
    let z' := 1 / 2 + C * (1 - 2 * ζ) / (2 * d)
    β*x*q * chenScarlettF1 p x C ζ = spexA p x β (C*q) (1-ζ) ∧
    β*x*q * chenScarlettG p x C ζ d = spexB p x β (d*q) z' := by
  intro q z'
  have hqE : q * Real.exp x = 1 := by
    dsimp [q]
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  constructor
  · unfold chenScarlettF1 spexA
    rw [binaryKL_complement]
    linear_combination (β*x*binaryKL (C*q) q) * hqE
  · unfold chenScarlettG spexB
    linear_combination (β*x*binaryKL (d*q) q) * hqE

/-- Strict deletion feasibility implies a uniform lower bound on the
Chen–Scarlett local coefficient, including both endpoints of every inner
feasibility interval. -/
theorem chenScarlett_local_above {θ p x β : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hp : p ∈ Set.Ioo 0 (1/2)) (hx : 0 < x) (hβ : 0 < β)
    (hF : 1 / rowDeletion θ p x < β) :
    1 / (β * x * Real.exp (-x)) < chenScarlettLocal θ p x := by
  obtain ⟨s, hs, _, hδ, _⟩ :=
    spex_local_threshold_above hθ.1 hθ.2 hp.1 hp.2 hx hF
  let q := Real.exp (-x)
  let a := β*x*q
  let b := θ+s*(1-θ)
  let m := β*x*logMoment p s q
  have hb : 0 < b := add_pos_of_pos_of_nonneg hθ.1 (mul_nonneg hs.1.le (sub_nonneg.mpr hθ.2.le))
  have ha : 0 < a := by dsimp [a, q]; positivity
  have hs₁ : 0 < 1-s := by linarith [hs.2]
  have hmb : b < m := sub_pos.mp hδ
  let L := m / (a*b)
  have hL : 1 / a < L := by
    dsimp [L]
    apply (lt_div_iff₀ (mul_pos ha hb)).mpr
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    exact hmb
  refine hL.trans_le (le_csInf ?_ ?_)
  · refine ⟨_, ⟨(Real.exp x / 2, 1/2), ?_, rfl⟩⟩
    change (Real.exp x / 2 ∈ Set.Ioo 0 (Real.exp x)) ∧ ((1/2 : ℝ) ∈ Set.Ioo 0 1)
    exact ⟨⟨by positivity, by linarith [Real.exp_pos x]⟩, by constructor <;> norm_num⟩
  · rintro _ ⟨⟨C, ζ⟩, ⟨hC, hζ⟩, rfl⟩
    apply le_max_iff.mpr
    by_cases h : L ≤ chenScarlettF1 p x C ζ / θ
    · exact Or.inl h
    right
    apply le_csInf
    · have habs : |C * (1-2*ζ)| ≤ C := by
        rw [abs_mul, abs_of_pos hC.1]
        exact mul_le_of_le_one_right hC.1.le (abs_le.mpr ⟨by linarith [hζ.2],
          by linarith [hζ.1]⟩)
      exact ⟨_, ⟨Real.exp x, ⟨habs.trans hC.2.le, le_rfl⟩, rfl⟩⟩
    · rintro _ ⟨d, hd, rfl⟩
      by_contra! hg
      have ⟨hy, hz, hy', hz', hsign⟩ := chenScarlett_feasible hC hζ hd
      have hp' : p ∈ Set.Ioo 0 1 := ⟨hp.1, by linarith [hp.2]⟩
      have hmix := signed_pair_weighted_lower hp' hx hβ.le hy hz hy' hz'
        ⟨hs.1.le, by linarith [hs.2]⟩ hsign
      have ⟨hA, hB⟩ := chenScarlett_scaledCosts p x β C ζ d
      dsimp only at hmix hA hB
      rw [← hA, ← hB] at hmix
      change m ≤ (1-s)*(a*chenScarlettF1 p x C ζ) + s*(a*chenScarlettG p x C ζ d) at hmix
      have h₁ := mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_left ((div_lt_iff₀ hθ.1).mp (lt_of_not_ge h)) ha) hs₁
      have h₂ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hg ha) hs.1
      have he : (1-s)*(a*(L*θ)) + s*(a*L) = m := by
        calc
          _ = a*b*L := by dsimp [b]; ring
          _ = m := mul_div_cancel₀ _ (mul_pos ha hb).ne'
      rw [← he] at hmix
      exact (add_lt_add h₁ h₂).not_ge hmix

/-- The two paper feasibility inequalities imply strict slack over the
published near-constant-weight test multiplier. -/
theorem chenScarlett_multiplier_lt {θ p x β : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hp : p ∈ Set.Ioo 0 (1/2)) (hx : 0 < x) (hβ : 0 < β)
    (hI : 1-θ < β*rowInformation p x) (hF : 1 / rowDeletion θ p x < β) :
    0 < chenScarlettMultiplier θ p x ∧
      chenScarlettMultiplier θ p x < β/(1-θ) := by
  have hθ' : 0 < 1-θ := sub_pos.mpr hθ.2
  have hIpos : 0 < rowInformation p x :=
    pos_of_mul_pos_right (hθ'.trans hI) hβ.le
  have hm := chenScarlett_local_above hθ hp hx hβ hF
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have hden : 0 < β*x*Real.exp (-x) := by positivity
  have hmp : 0 < chenScarlettLocal θ p x := (one_div_pos.mpr hden).trans hm
  unfold chenScarlettMultiplier
  refine ⟨(one_div_pos.mpr hIpos).trans_le (le_max_left _ _), max_lt_iff.mpr ⟨?_, ?_⟩⟩
  · apply (div_lt_iff₀ hIpos).mpr
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ hθ').mpr (by simpa only [one_mul] using hI)
  · have hden' : 0 < (1-θ)*x*Real.exp (-x)*chenScarlettLocal θ p x := by positivity
    apply (div_lt_iff₀ hden').mpr
    have ht := (div_lt_iff₀ hden).mp hm
    have he : β/(1-θ)*((1-θ)*x*Real.exp (-x)*chenScarlettLocal θ p x) =
        chenScarlettLocal θ p x*(β*x*Real.exp (-x)) := by
      field_simp [hθ'.ne']
    rw [he]
    exact ht

/-- Independent uniform placements with replacement, followed by the OR
incidence map. Repeated placements in one test give one matrix entry. -/
def chenScarlettPools {N T Δ : ℕ} (placement : Fin N → Fin Δ → Fin T) :
    Fin T → Finset (Fin N) :=
  fun j => univ.filter (fun i => ∃ slot, placement i slot = j)

/-- The decision kernel of a deterministic support estimator. -/
def groupTestingEstimateKernel {N T : ℕ} (estimate : (Fin T → Bool) → Finset (Fin N))
    (S : Finset (Fin N)) (y : Fin T → Bool) : ℝ :=
  if S = estimate y then 1 else 0

/-- The average success of a design-dependent decoder under the placement
ensemble, uniform fixed-size support and independent binary symmetric noise. -/
noncomputable def chenScarlettSuccess {N T : ℕ} (p : ℝ) (k Δ : ℕ)
    (estimate : (Fin T → Finset (Fin N)) → (Fin T → Bool) → Finset (Fin N)) : ℝ :=
  (∑ placement : Fin N → Fin Δ → Fin T,
    originalDecoderSuccess p (chenScarlettPools placement) k
      (groupTestingEstimateKernel (estimate (chenScarlettPools placement)))) /
    (Fintype.card (Fin N → Fin Δ → Fin T) : ℝ)

/-- Chen and Scarlett, *Exact Thresholds for Noisy Group Testing*,
SODA 2025, DOI 10.1137/1.9781611978322.159. The full text used is the
author-linked arXiv:2401.04884v2 (23 October 2024), Theorem 1.3 and
(1.11)–(1.15), with the channel and design from §1.1. Source sparsity
`k = Θ(N^θ)` is specialized to `⌊N^θ⌋`. For the source's implicit
integer rounding, the placement count is rounded down. -/
def CitedChenScarlettNearConstantSuccess (θ p : ℝ) : Prop :=
  ∀ (x : ℝ), 0 < x → ∀ η > 0, ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
    ∃ (T : ℕ) (_ : 0 < T)
      (estimate : (Fin T → Finset (Fin N)) → (Fin T → Bool) → Finset (Fin N)),
      let k := ⌊(N : ℝ)^θ⌋₊
      let Δ := ⌊x * T / k⌋₊
      (T : ℝ) ≤ (1+η)*chenScarlettMultiplier θ p x * ((k : ℝ)*Real.log ((N : ℝ)/k)) ∧
        1-ε ≤ chenScarlettSuccess p k Δ estimate

/-- Maximum likelihood for the full vector of outcomes of the actual BSC
test experiment, among supports of the given size. -/
def IsGroupTestingMLE {N T k : ℕ} (p : ℝ) (pools : Fin T → Finset (Fin N))
    (estimate : (Fin T → Bool) → Finset (Fin N)) : Prop :=
  ∀ y, estimate y ∈ supports k ∧ ∀ S ∈ supports k,
    (∏ j, noisyRowMass p (pools j) S (y j)) ≤
      ∏ j, noisyRowMass p (pools j) (estimate y) (y j)

theorem exists_groupTestingMLE {N T k : ℕ} (hk : k ≤ N) (p : ℝ)
    (pools : Fin T → Finset (Fin N)) : ∃ estimate, IsGroupTestingMLE (k := k) p pools estimate := by
  have hne : (supports k : Finset (Finset (Fin N))).Nonempty := by
    apply Finset.card_pos.mp
    simpa [supports] using Nat.choose_pos hk
  unfold IsGroupTestingMLE
  choose estimate hEstimate using fun y : Fin T → Bool =>
    (supports k : Finset (Finset (Fin N))).exists_max_image
      (fun S => ∏ j, noisyRowMass p (pools j) S (y j)) hne
  exact ⟨estimate, hEstimate⟩

theorem groupTestingMLE_success_ge {N T k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {pools : Fin T → Finset (Fin N)} {ml : (Fin T → Bool) → Finset (Fin N)}
    (hml : IsGroupTestingMLE (k := k) p pools ml)
    (estimate : (Fin T → Bool) → Finset (Fin N)) :
    originalDecoderSuccess p pools k (groupTestingEstimateKernel estimate) ≤
      originalDecoderSuccess p pools k (groupTestingEstimateKernel ml) := by
  unfold originalDecoderSuccess originalSuccessAt groupTestingEstimateKernel
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_comm (s := supports k), Finset.sum_comm (s := supports k)]
  apply Finset.sum_le_sum
  intro y _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', (hml y).1, ite_true]
  split_ifs with h
  · exact (hml y).2 _ h
  · exact Finset.prod_nonneg (fun j _ => by
      unfold noisyRowMass
      split <;> linarith [hp.1, hp.2])

private theorem chenScarlett_exists_ml_witness {N T k Δ : ℕ} {p ε : ℝ}
    (hT : 0 < T) (hk : k ≤ N) (hp : p ∈ Set.Icc 0 1)
    (estimate : (Fin T → Finset (Fin N)) → (Fin T → Bool) → Finset (Fin N))
    (he : 1-ε ≤ chenScarlettSuccess p k Δ estimate) :
    ∃ (placement : Fin N → Fin Δ → Fin T) (ml : (Fin T → Bool) → Finset (Fin N)),
      IsGroupTestingMLE (k := k) p (chenScarlettPools placement) ml ∧
        1-ε ≤ originalDecoderSuccess p (chenScarlettPools placement) k (groupTestingEstimateKernel ml) := by
  let A := Fin N → Fin Δ → Fin T
  let f (placement : A) :=
    originalDecoderSuccess p (chenScarlettPools placement) k
      (groupTestingEstimateKernel (estimate (chenScarlettPools placement)))
  let hne : Nonempty A := ⟨fun _ _ => ⟨0, hT⟩⟩
  obtain ⟨placement, _, hmax⟩ := (univ : Finset A).exists_max_image f univ_nonempty
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have havg : chenScarlettSuccess p k Δ estimate ≤ f placement := by
    change (∑ a : A, f a)/(Fintype.card A : ℝ) ≤ f placement
    apply (div_le_iff₀ hA).mpr
    calc
      _ ≤ ∑ _ : A, f placement := Finset.sum_le_sum (fun a ha => hmax a ha)
      _ = _ := by simp [mul_comm]
  obtain ⟨ml, hml⟩ := exists_groupTestingMLE hk p (chenScarlettPools placement)
  exact ⟨placement, ml, hml, he.trans (havg.trans (groupTestingMLE_success_ge hp hml _))⟩

private theorem floor_log_ratio_le {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) {N : ℕ} (hN : 1 ≤ N) :
    Real.log ((N : ℝ) / ⌊(N : ℝ)^θ⌋₊) ≤ (1-θ)*Real.log N + Real.log 2 := by
  let k := ⌊(N : ℝ)^θ⌋₊
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN₁
  have hk : 0 < k := Nat.floor_pos.mpr (Real.one_le_rpow hN₁ hθ.1.le)
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hfloor : (N : ℝ)^θ < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNpos θ)
    (show (N : ℝ)^θ ≤ 2*(k : ℝ) by linarith)
  rw [Real.log_rpow hNpos, Real.log_mul (by norm_num) hk₀.ne'] at hlog
  change Real.log ((N : ℝ)/k) ≤ _
  rw [Real.log_div hNpos.ne' hk₀.ne']
  linarith only [hlog]

/-- The floor-sparse experiment admits a deterministic realization of the
actual near-constant-weight design and maximum-likelihood decoding at
every fixed multiplier with strict information and deletion feasibility. -/
theorem chenScarlett_floor_ml_at_budget {θ p x β ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hp : p ∈ Set.Ioo 0 (1/2))
    (cited : CitedChenScarlettNearConstantSuccess θ p) (hx : 0 < x)
    (hβ : 0 < β) (hI : 1-θ < β*rowInformation p x)
    (hF : 1 / rowDeletion θ p x < β) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∃ (D : RecoveryDesign N ⌊(N : ℝ)^θ⌋₊) (estimate : (Fin D.tests → Bool) → Finset (Fin N))
        (placement : Fin N → Fin ⌊x * D.tests / (⌊(N : ℝ)^θ⌋₊ : ℕ)⌋₊ → Fin D.tests),
        D.pools = chenScarlettPools placement ∧
          IsGroupTestingMLE (k := ⌊(N : ℝ)^θ⌋₊) p D.pools estimate ∧
          D.decoder = groupTestingEstimateKernel estimate ∧
          (D.tests : ℝ) ≤ β*⌊(N : ℝ)^θ⌋₊*Real.log N ∧ 1-ε ≤ D.success p := by
  let c := chenScarlettMultiplier θ p x
  have ⟨hc, hcr⟩ := chenScarlett_multiplier_lt hθ hp hx hβ hI hF
  have hθ' : 0 < 1-θ := sub_pos.mpr hθ.2
  have hgap₀ : c*(1-θ) < β := (lt_div_iff₀ hθ').mp hcr
  let η := (β/(c*(1-θ)) - 1)/2
  have hden : 0 < c*(1-θ) := mul_pos hc hθ'
  have hη : 0 < η := by
    have he := (one_lt_div hden).mpr hgap₀
    dsimp [η]
    linarith
  let a := (1+η)*c
  have ha : 0 < a := mul_pos (by linarith) hc
  have hmid : (1+η)*(c*(1-θ)) = (β+c*(1-θ))/2 := by
    dsimp [η]
    calc
      _ = ((β / (c*(1-θ))) * (c*(1-θ)) + c*(1-θ))/2 := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hden.ne']
  have hgap : 0 < β-a*(1-θ) := by
    change 0 < β-(1+η)*c*(1-θ)
    rw [mul_assoc, hmid]
    linarith
  have hLog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [cited x hx η hη ε hε, eventually_ge_atTop (1 : ℕ),
    hLog.eventually_ge_atTop (a*Real.log 2/(β-a*(1-θ)))] with N hsource hN hlog
  let k := ⌊(N : ℝ)^θ⌋₊
  obtain ⟨T, hTpos, sourceEstimate, hT, hS⟩ := hsource
  change (T : ℝ) ≤ a * ((k : ℝ)*Real.log ((N : ℝ)/k)) at hT
  have hk : k ≤ N := floorSparsity_le hθ _
  obtain ⟨placement, ml, hml, hmlSuccess⟩ := chenScarlett_exists_ml_witness hTpos hk
    ⟨hp.1.le, by linarith [hp.2]⟩ sourceEstimate hS
  have hbound : (T : ℝ) ≤ β * k * Real.log N := by
    have h := floor_log_ratio_le hθ hN
    have hh := (div_le_iff₀ hgap).mp hlog
    calc
      _ ≤ a*((k : ℝ)*Real.log ((N : ℝ)/k)) := hT
      _ = (a*Real.log ((N : ℝ)/k))*k := by ring
      _ ≤ (β * Real.log N)*k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h' := mul_le_mul_of_nonneg_left h ha.le
        linarith only [h', hh]
      _ = _ := by ring
  let D : RecoveryDesign N k :=
    ⟨T, chenScarlettPools placement, groupTestingEstimateKernel ml,
      (fun S y => by unfold groupTestingEstimateKernel; split <;> norm_num),
      (fun y => by simp [groupTestingEstimateKernel, (hml y).1])⟩
  exact ⟨D, ml, placement, rfl, hml, rfl, hbound, hmlSuccess⟩

/-- The statistical conclusion in the repository's physical design model. -/
theorem chenScarlett_floor_recovery_at_budget {θ p x β ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hp : p ∈ Set.Ioo 0 (1/2))
    (cited : CitedChenScarlettNearConstantSuccess θ p) (hx : 0 < x)
    (hβ : 0 < β) (hI : 1-θ < β*rowInformation p x)
    (hF : 1 / rowDeletion θ p x < β) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ D : RecoveryDesign N ⌊(N : ℝ)^θ⌋₊,
      (D.tests : ℝ) ≤ β*⌊(N : ℝ)^θ⌋₊*Real.log N ∧ 1-ε ≤ D.success p := by
  filter_upwards [chenScarlett_floor_ml_at_budget hθ hp cited hx hβ hI hF hε] with N h
  obtain ⟨D, _, _, _, _, _, hbudget, hsuccess⟩ := h
  exact ⟨D, hbudget, hsuccess⟩

open Lean in
run_cmd do
  for decl in #[``spex_difference, ``chenScarlett_information, ``chenScarlett_local_above, ``chenScarlett_multiplier_lt,
      ``exists_groupTestingMLE, ``groupTestingMLE_success_ge, ``chenScarlett_floor_ml_at_budget,
      ``chenScarlett_floor_recovery_at_budget] do
    let forbidden := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless forbidden.isEmpty do
      throwError "{decl} depends on disallowed axioms: {forbidden}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold

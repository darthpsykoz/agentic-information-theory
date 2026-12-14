import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.MaximumLikelihood
import Mathlib.Analysis.SpecificLimits.Basic

/-! A uniform orbital converse implies the disjoint-orbit rate bound. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory
open InfoTheory.Problems.OrbitalCodesCapacity
open InfoTheory.Known.Certificates.OrbitalCodesCapacity
open Filter Set
open scoped BigOperators Topology

open Classical in
/-- A union of orbit codes, with possibly different permutation groups. -/
noncomputable def orbitCodeUnion {n m : ℕ} (v : Fin m → Fin n → Bool)
    (G : Fin m → Subgroup (Equiv.Perm (Fin n))) : Finset (Fin n → Bool) :=
  Finset.univ.biUnion fun i => orbitCode (v i) (G i)

variable {n m : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

private theorem orbitCodeUnion_card (v : Fin m → Fin n → Bool)
    (G : Fin m → Subgroup (Equiv.Perm (Fin n)))
    (hdisj : Pairwise fun i j => Disjoint (orbitCode (v i) (G i)) (orbitCode (v j) (G j))) :
    (orbitCodeUnion v G).card = ∑ i, (orbitCode (v i) (G i)).card := by
  classical
  unfold orbitCodeUnion
  exact Finset.card_biUnion (by
    intro i _ j _ hij
    exact hdisj hij)

/-- With a size cutoff on component codes, the union succeeds with probability
at most the large-component success ceiling plus the mass budget of its
small components. -/
theorem orbitCodeUnion_success_le (v : Fin m → Fin n → Bool)
    (G : Fin m → Subgroup (Equiv.Perm (Fin n)))
    (hdisj : Pairwise fun i j => Disjoint (orbitCode (v i) (G i)) (orbitCode (v j) (G j)))
    (hU : (orbitCodeUnion v G).Nonempty) {k η : ℝ} (hk : 0 ≤ k) (hη : 0 ≤ η)
    (hlarge : ∀ i, k ≤ ((orbitCode (v i) (G i)).card : ℝ) →
      1 - codeMinError p hp0 hp1 (orbitCode (v i) (G i)) ≤ η) :
    1 - codeMinError p hp0 hp1 (orbitCodeUnion v G) ≤
      ((m : ℝ) * k) / (orbitCodeUnion v G).card + η := by
  classical
  let C := fun i => orbitCode (v i) (G i)
  let U := orbitCodeUnion v G
  let W := (bsc p hp0 hp1).power n
  have hc (i : Fin m) : (C i).Nonempty := orbitCode_nonempty (v i) (G i)
  have hpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
  have hmass : (∑ i, ((C i).card : ℝ)) = U.card := by
    exact_mod_cast (orbitCodeUnion_card v G hdisj).symm
  have hu := channelSuccess_biUnion W Finset.univ C
  change (U.card : ℝ) * channelSuccess W U ≤ _ at hu
  have hval (i : Fin m) : channelSuccess W (C i) = 1 - codeMinError p hp0 hp1 (C i) :=
    channelSuccess_eq_one_sub_codeMinError p hp0 hp1 _ (hc i)
  have hvalU : channelSuccess W U = 1 - codeMinError p hp0 hp1 U :=
    channelSuccess_eq_one_sub_codeMinError p hp0 hp1 _ hU
  rw [hvalU] at hu
  simp_rw [hval] at hu
  have hterms (i : Fin m) :
      ((C i).card : ℝ) * (1 - codeMinError p hp0 hp1 (C i)) ≤
        k + η * (C i).card := by
    by_cases hi : k ≤ ((C i).card : ℝ)
    · have hp := mul_le_mul_of_nonneg_left (hlarge i hi) (Nat.cast_nonneg (n := (C i).card))
      linarith
    · have hp := mul_le_of_le_one_right (show (0 : ℝ) ≤ (C i).card from Nat.cast_nonneg _)
        (show 1 - codeMinError p hp0 hp1 (C i) ≤ 1 by
          linarith [codeMinError_nonneg p hp0 hp1 (C i)])
      have hnonneg : 0 ≤ η * ((C i).card : ℝ) := mul_nonneg hη (Nat.cast_nonneg _)
      exact hp.trans ((le_of_not_ge hi).trans (le_add_of_nonneg_right hnonneg))
  have he : (U.card : ℝ) * (1 - codeMinError p hp0 hp1 U) ≤ (m : ℝ) * k + η*U.card := by
    refine hu.trans ((Finset.sum_le_sum fun i _ => hterms i).trans_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmass]
    simp [nsmul_eq_mul]
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [mul_add, mul_div_cancel₀ _ hpos.ne']
  simpa [mul_comm] using he

/-- Uniform orbital strong-converse hypothesis in the eventual form. This is
the main theorem's operational hypothesis, with the gap fixed in advance. -/
def UniformOrbitalConverse (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : ℝ) : Prop :=
  ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (v : Fin n → Bool) (G : Subgroup (Equiv.Perm (Fin n))),
    (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p-g)) ≤ (orbitCode v G).card →
    1 - codeMinError p hp0 hp1 (orbitCode v G) ≤ η

/-- A positive uniform rate gap at even one nontrivial crossover
probability contradicts the frozen single-orbit capacity statement. -/
theorem not_statement_of_uniformOrbitalConverse {p g : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hg : 0 < g)
    (hconv : UniformOrbitalConverse p hp.le (by linarith) g) :
    ¬ InfoTheory.Problems.OrbitalCodesCapacity.Statement := by
  intro h
  obtain ⟨N,hN⟩ := hconv (1/4) (by norm_num)
  obtain ⟨n,v,G,hn,hr,he⟩ :=
    h p hp hp' (1-binaryEntropy p-g) (by linarith) (1/4) (by norm_num) N
  have hc := hN n hn v G hr
  linarith

private theorem orbitCodeUnion_rate_bound {g μ δ η : ℝ} (hη : 0 ≤ η)
    (v : Fin m → Fin n → Bool) (G : Fin m → Subgroup (Equiv.Perm (Fin n)))
    (hdisj : Pairwise fun i j => Disjoint (orbitCode (v i) (G i)) (orbitCode (v j) (G j)))
    (hnum : (m : ℝ) ≤ (2 : ℝ)^((n : ℝ)*(μ+δ)))
    (hcard : (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p-δ)) ≤ ((orbitCodeUnion v G).card : ℝ))
    (hlarge : ∀ i, (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p-g)) ≤ ((orbitCode (v i) (G i)).card : ℝ) →
      1 - codeMinError p hp0 hp1 (orbitCode (v i) (G i)) ≤ η) :
    1 - codeMinError p hp0 hp1 (orbitCodeUnion v G) ≤ (2 : ℝ)^((n : ℝ)*(μ+2*δ-g)) + η := by
  let U := orbitCodeUnion v G
  let K : ℝ := (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p-g))
  have hden : 0 < (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p-δ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hUpos : (0 : ℝ) < U.card := hden.trans_le hcard
  have hU : U.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hUpos)
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have hbound := orbitCodeUnion_success_le p hp0 hp1 v G hdisj hU hK.le hη hlarge
  have hratio : (m : ℝ) * K / U.card ≤ (2 : ℝ)^((n : ℝ)*(μ+2*δ-g)) := by
    calc
      _ ≤ ((2 : ℝ)^((n : ℝ)*(μ+δ)) * K) / U.card :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hK.le) hUpos.le
      _ ≤ ((2 : ℝ)^((n : ℝ)*(μ+δ)) * K) / ((2 : ℝ)^((n : ℝ)*(1-binaryEntropy p-δ))) :=
        div_le_div_of_nonneg_left (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hK.le)
          hden hcard
      _ = _ := by
        dsimp [K]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
  exact hbound.trans (add_le_add hratio le_rfl)

/-- The asymptotic disjoint-union conclusion, under the main theorem's
uniform orbital converse. The two eventual inequalities express the
orbit-count exponent bound and the capacity-rate lower bound. -/
theorem orbitCodeUnion_tendsto_zero {g μ : ℝ}
    (hu : UniformOrbitalConverse p hp0 hp1 g) (hμ : μ < g)
    (M : ℕ → ℕ) (v : (n : ℕ) → Fin (M n) → Fin n → Bool)
    (G : (n : ℕ) → Fin (M n) → Subgroup (Equiv.Perm (Fin n)))
    (hdisj : ∀ n, Pairwise fun i j => Disjoint (orbitCode (v n i) (G n i))
      (orbitCode (v n j) (G n j)))
    (hnum : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ (2 : ℝ)^((n : ℝ)*(μ+δ)))
    (hrate : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p-δ)) ≤
      ((orbitCodeUnion (v n) (G n)).card : ℝ)) :
    Tendsto (fun n => 1 - codeMinError p hp0 hp1 (orbitCodeUnion (v n) (G n))) atTop (𝓝 0) := by
  let δ := (g-μ)/4
  have hδ : 0 < δ := div_pos (sub_pos.mpr hμ) (by norm_num)
  let α : ℝ := (2 : ℝ)^(μ+2*δ-g)
  have hα : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα₁ : α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    (by dsimp [δ]; linarith only [hμ])
  have ht : Tendsto (fun n : ℕ => α^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα.le hα₁
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' : 0 < ε/2 := half_pos hε
  obtain ⟨N,hN⟩ := hu (ε/2) hε'
  have hpow : ∀ᶠ n : ℕ in atTop, α^n < ε/2 := ht.eventually (Iio_mem_nhds hε')
  filter_upwards [eventually_ge_atTop N, hnum δ hδ, hrate δ hδ, hpow]
    with n hn hMn hcard hAn
  let U := orbitCodeUnion (v n) (G n)
  have hbound := orbitCodeUnion_rate_bound p hp0 hp1 hε'.le (v n) (G n) (hdisj n)
    hMn hcard (fun i hi => hN n hn (v n i) (G n i) hi)
  have heq : (2 : ℝ)^((n : ℝ)*(μ+2*δ-g)) = α^n := by
    rw [mul_comm, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hsmall : α^n + ε/2 < ε := by linarith only [hAn]
  change dist (1-codeMinError p hp0 hp1 U) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (codeMinError_le_one p hp0 hp1 U))]
  rw [heq] at hbound
  exact hbound.trans_lt hsmall

end InfoTheory.PaperProofs.OrbitalCodesBscConverse

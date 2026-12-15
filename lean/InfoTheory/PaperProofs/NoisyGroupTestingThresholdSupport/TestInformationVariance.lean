import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TestInformationLaw
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.UniformSampleVariance

/-! Transposition and receiver-noise variance bounds for the test information. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

variable {n k : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]

private theorem pool_inter_invariant_swap (R S : Finset (Fin n)) {a b : Fin n}
    (ha : a ∉ R) (hb : b ∉ R) :
    R ∩ (Equiv.finsetCongr (Equiv.swap a b)) S = R ∩ S := by
  ext i
  simp only [Equiv.finsetCongr_apply, Finset.mem_inter, Finset.mem_map_equiv, Equiv.symm_swap]
  refine and_congr_right fun hi => ?_
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  have hib : i ≠ b := fun h => hb (h ▸ hi)
  rw [Equiv.swap_apply_of_ne_of_ne hia hib]

/-- Exact bounded transposition sensitivity for the actual conditional mean
of the test information. -/
theorem conditionalTestMean_swap_le (hk : k ≤ n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (pool : Test → Finset (Fin n)) (S : Finset (Fin n)) (a b : Fin n) (D : ℕ)
    (hD : ∀ i, (incidentRows pool i).card ≤ D) :
    |(∑ j, rowConditionalTestMean k p (pool j) ((Equiv.finsetCongr (Equiv.swap a b)) S)) -
      ∑ j, rowConditionalTestMean k p (pool j) S| ≤ 4*logLikelihoodStep p*D := by
  classical
  let J := incidentRows pool a ∪ incidentRows pool b
  let S' := (Equiv.finsetCongr (Equiv.swap a b)) S
  let f (j : Test) := rowConditionalTestMean k p (pool j) S' - rowConditionalTestMean k p (pool j) S
  have hsame (j : Test) (hj : j ∉ J) : f j = 0 := by
    have hna : a ∉ pool j := fun ha => hj (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))
    have hnb : b ∉ pool j := fun hb => hj (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩))
    have h := pool_inter_invariant_swap (pool j) S hna hnb
    dsimp only [S', f, rowConditionalTestMean, noisyRowMass]
    rw [h, sub_self]
  have hterm (j : Test) : |f j| ≤ 2*logLikelihoodStep p := by
    have h₀ := abs_le.mp (rowConditionalTestMean_abs_le hk hp (pool j) S)
    have h₁ := abs_le.mp (rowConditionalTestMean_abs_le hk hp (pool j) S')
    apply abs_le.mpr
    dsimp only [f]
    exact ⟨by linarith [h₀.2,h₁.1], by linarith [h₀.1,h₁.2]⟩
  have hell : 0 ≤ logLikelihoodStep p := Real.log_nonneg
    ((one_le_div hp.1).mpr (by linarith [hp.2]))
  have hJ : J.card ≤ 2*D := by
    have h := (Finset.card_union_le (incidentRows pool a) (incidentRows pool b)).trans
      (Nat.add_le_add (hD a) (hD b))
    simpa only [two_mul] using h
  rw [← Finset.sum_sub_distrib]
  change |∑ j, f j| ≤ _
  calc
    _ ≤ ∑ j, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ J, |f j| := (Finset.sum_subset (Finset.subset_univ J)
      (fun j _ hj => by rw [hsame j hj, abs_zero])).symm
    _ ≤ ∑ _j ∈ J, 2*logLikelihoodStep p := Finset.sum_le_sum (fun j _ => hterm j)
    _ = J.card*(2*logLikelihoodStep p) := by simp [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (2*(D : ℝ))*(2*logLikelihoodStep p) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hJ) (by positivity)
    _ = _ := by ring

private theorem supportTestLaw_variance (hk : k ≤ n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (pool : Test → Finset (Fin n)) (f : Finset (Fin n) × (Test → Bool) → ℝ) :
    let P := completionSample (Finset.univ : Finset (Fin n)) k
    let Q (S : Finset (Fin n)) := Measure.infinitePi
      (conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S)
    let m (S : Finset (Fin n)) := ∫ y, f (S,y) ∂Q S
    variance f (supportTestLaw k p hp pool) =
      (∫ S, variance (fun y => f (S,y)) (Q S) ∂P) + variance m P := by
  intro P Q m
  letI : IsProbabilityMeasure P := completionSample_probability Finset.univ (m := k) (by simpa using hk)
  letI := supportTestLaw_probability hk hp pool
  let s (S : Finset (Fin n)) := ∫ y, (f (S,y))^2 ∂Q S
  have hQ (S : Finset (Fin n)) : variance (fun y => f (S,y)) (Q S) = s S-(m S)^2 := by
    letI : IsProbabilityMeasure (Q S) := by dsimp [Q]; infer_instance
    exact variance_eq_sub (completion_memLp_two _)
  rw [variance_eq_sub (completion_memLp_two f), variance_eq_sub (completion_memLp_two m),
    supportTestLaw_integral hk hp, supportTestLaw_integral hk hp]
  change (∫ S, s S ∂P)-(∫ S, m S ∂P)^2 =
    (∫ S, variance (fun y => f (S,y)) (Q S) ∂P) +
      ((∫ S, (m S)^2 ∂P)-(∫ S, m S ∂P)^2)
  simp_rw [hQ]
  rw [integral_sub Integrable.of_finite Integrable.of_finite]
  ring

/-- The global information-spectrum variance bound on the paper's actual
joint support and receiver distribution. Conditional row variance yields the
sharper noise term (Tlambda^2), with the printed transposition term. -/
theorem testInformation_variance_le (hk : k ≤ n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (pool : Test → Finset (Fin n)) (D : ℕ) (hD : ∀ i, (incidentRows pool i).card ≤ D) :
    variance (fun z => testInformation k p pool z.1 z.2) (supportTestLaw k p hp pool) ≤
      16*(logLikelihoodStep p)^2*k*(D : ℝ)^2+(Fintype.card Test : ℝ)*(logLikelihoodStep p)^2 := by
  let P := completionSample (Finset.univ : Finset (Fin n)) k
  letI : IsProbabilityMeasure P := completionSample_probability Finset.univ (m := k) (by simpa using hk)
  let Q (S : Finset (Fin n)) := Measure.infinitePi
    (conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S)
  let m (S : Finset (Fin n)) := ∑ j, rowConditionalTestMean k p (pool j) S
  let ell := logLikelihoodStep p
  have hell : 0 ≤ ell := Real.log_nonneg ((one_le_div hp.1).mpr (by linarith [hp.2]))
  have hm :
      (fun S => ∫ y, testInformation k p pool S y ∂Q S) = m :=
    funext (testInformation_conditional_mean hp pool)
  have hv := supportTestLaw_variance hk hp pool (fun z => testInformation k p pool z.1 z.2)
  change variance (fun z => testInformation k p pool z.1 z.2) (supportTestLaw k p hp pool) =
    (∫ S, variance (testInformation k p pool S) (Q S) ∂P) +
      variance (fun S => ∫ y, testInformation k p pool S y ∂Q S) P at hv
  rw [hm] at hv
  rw [hv]
  have hmeans : variance m P ≤ (k : ℝ)*(4*ell*D)^2 :=
    completionSample_variance_le_swaps Finset.univ (by simpa using hk) m (by positivity)
      (fun S _ _ a _ b _ => conditionalTestMean_swap_le hk hp pool S a b D hD)
  have hc : (∫ S, variance (testInformation k p pool S) (Q S) ∂P) ≤ (Fintype.card Test : ℝ)*ell^2 := by
    calc
      _ ≤ ∫ _S, (Fintype.card Test : ℝ)*ell^2 ∂P := integral_mono Integrable.of_finite Integrable.of_finite
        (fun S => testInformation_conditional_variance_le hk hp pool S)
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  calc
    _ ≤ (Fintype.card Test : ℝ)*ell^2+(k : ℝ)*(4*ell*D)^2 := add_le_add hc hmeans
    _ = _ := by dsimp only [ell]; ring

open Lean in
run_cmd do
  for decl in #[``conditionalTestMean_swap_le, ``testInformation_variance_le] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold

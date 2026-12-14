import InfoTheory.Bridge.BroadcastCoding
import InfoTheory.Bridge.MrsGerber
import InfoTheory.Known.Channels
import InfoTheory.Bridge.ContinuityAndShearer

/-! The directional total-variation more-capable defect and its BEC/BSC bound. -/

open InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

/-- The first receiver is more capable than the second for all input laws. -/
def MoreCapable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W₁ : DMC X Y₁) (W₂ : DMC X Y₂) : Prop :=
  ∀ P : ProbDist X, W₂.mutualInfo P ≤ W₁.mutualInfo P

private def channelRow {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (x : X) : ProbDist Y :=
  ⟨W.trans x, W.nonneg x, W.sum_one x⟩

/-- The maximum, over the finite input alphabet, of the TV distance
between the two channels' output laws given the input. -/
noncomputable def channelTVDistance {X Y : Type*} [Fintype X] [Fintype Y]
    (W V : DMC X Y) : ℝ :=
  sSup (Set.range fun x => tvDistance (channelRow W x) (channelRow V x))

private theorem channelTVDistance_nonneg {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (W V : DMC X Y) : 0 ≤ channelTVDistance W V := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (tvDistance_nonneg (channelRow W x) (channelRow V x)).trans
    (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self x))

private theorem channelTVDistance_eq_of_rows {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    {W V : DMC X Y} {a : ℝ} (h : ∀ x, tvDistance (channelRow W x) (channelRow V x) = a) :
    channelTVDistance W V = a := by
  unfold channelTVDistance
  simp_rw [h, Set.range_const, csSup_singleton]

private theorem channelTVDistance_self {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (W : DMC X Y) : channelTVDistance W W = 0 :=
  channelTVDistance_eq_of_rows fun _ => tvDistance_self _

/-- The manuscript's clipped Fano modulus, in bits. -/
noncomputable def fanoModulus (b : ℕ) (δ : ℝ) : ℝ :=
  if b ≤ 1 then 0 else
    let t := min δ (1 - 1 / (b : ℝ))
    binaryEntropy t + t * log2 ((b : ℝ) - 1)

private theorem binaryEntropy_at_zero : binaryEntropy 0 = 0 := by
  norm_num [binaryEntropy, negPLogP, log2]

private theorem fanoModulus_at_zero (b : ℕ) : fanoModulus b 0 = 0 := by
  by_cases hb : b ≤ 1
  · simp [fanoModulus, hb]
  · have hb' : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    have ht : 0 ≤ 1 - 1 / (b : ℝ) :=
      sub_nonneg.mpr ((div_le_one (by linarith : 0 < (b : ℝ))).mpr (by linarith))
    rw [fanoModulus, ite_eq_right hb]
    dsimp only
    rw [min_eq_left ht, binaryEntropy_at_zero, zero_mul, zero_add]

private theorem fanoModulus_nonneg (b : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ fanoModulus b δ := by
  by_cases hb : b ≤ 1
  · simp [fanoModulus, hb]
  · have hb' : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    have hn : 0 < (b : ℝ) := by linarith
    let t := min δ (1 - 1 / (b : ℝ))
    have ht₀ : 0 ≤ t := le_min hδ (sub_nonneg.mpr ((div_le_one hn).mpr (by linarith)))
    have ht₁ : t ≤ 1 := (min_le_right _ _).trans (sub_le_self _ (div_nonneg zero_le_one hn.le))
    have hl : 0 ≤ log2 ((b : ℝ) - 1) :=
      div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
    rw [fanoModulus, ite_eq_right hb]
    exact add_nonneg (binaryEntropy_nonneg ht₀ ht₁) (mul_nonneg ht₀ hl)

private theorem fanoModulus_two {δ : ℝ} (hδ : δ ≤ 1 / 2) : fanoModulus 2 δ = binaryEntropy δ := by
  norm_num [fanoModulus, log2, min_eq_left hδ]

private noncomputable def moreCapableCosts {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W₁ : DMC X Y₁) (W₂ : DMC X Y₂) : Set ℝ :=
  {d | ∃ (V₁ : DMC X Y₁) (V₂ : DMC X Y₂), MoreCapable V₁ V₂ ∧
    d = fanoModulus (Fintype.card Y₁) (channelTVDistance W₁ V₁) +
      fanoModulus (Fintype.card Y₂) (channelTVDistance W₂ V₂)}

/-- Equation (mc-defect), with each approximating DMC on the original input
and corresponding receiver output alphabet. -/
noncomputable def moreCapableDefect {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W₁ : DMC X Y₁) (W₂ : DMC X Y₂) : ℝ := sInf (moreCapableCosts W₁ W₂)

/-- Each pair's cost in the directional more-capable defect is nonnegative. -/
theorem moreCapable_pair_cost_nonneg {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W₁ V₁ : DMC X Y₁) (W₂ V₂ : DMC X Y₂) :
    0 ≤ fanoModulus (Fintype.card Y₁) (channelTVDistance W₁ V₁) +
      fanoModulus (Fintype.card Y₂) (channelTVDistance W₂ V₂) :=
  add_nonneg (fanoModulus_nonneg _ (channelTVDistance_nonneg W₁ V₁))
    (fanoModulus_nonneg _ (channelTVDistance_nonneg W₂ V₂))

private theorem moreCapableCosts_nonneg {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    {W₁ : DMC X Y₁} {W₂ : DMC X Y₂} {d : ℝ} (hd : d ∈ moreCapableCosts W₁ W₂) : 0 ≤ d := by
  obtain ⟨V₁, V₂, _, rfl⟩ := hd
  exact moreCapable_pair_cost_nonneg W₁ V₁ W₂ V₂

private theorem moreCapableDefect_le {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X] (W₁ V₁ : DMC X Y₁) (W₂ V₂ : DMC X Y₂) (h : MoreCapable V₁ V₂) :
    moreCapableDefect W₁ W₂ ≤ fanoModulus (Fintype.card Y₁) (channelTVDistance W₁ V₁) +
      fanoModulus (Fintype.card Y₂) (channelTVDistance W₂ V₂) :=
  csInf_le ⟨0, fun _ hd => moreCapableCosts_nonneg hd⟩ ⟨V₁, V₂, h, rfl⟩

/-- A more-capable pair has zero directional total-variation defect. -/
theorem moreCapableDefect_eq_zero {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    {W₁ : DMC X Y₁} {W₂ : DMC X Y₂} (h : MoreCapable W₁ W₂) :
    moreCapableDefect W₁ W₂ = 0 := by
  have hzero : (0 : ℝ) ∈ moreCapableCosts W₁ W₂ := by
    refine ⟨W₁, W₂, h, ?_⟩
    simp [channelTVDistance_self, fanoModulus_at_zero]
  exact le_antisymm (csInf_le ⟨0, fun _ hd => moreCapableCosts_nonneg hd⟩ hzero)
    (le_csInf ⟨0, hzero⟩ fun _ hd => moreCapableCosts_nonneg hd)

private theorem entropy_bool_eq (P : ProbDist Bool) :
    shannonEntropy P = binaryEntropy (P.pmf true) := by
  have hs := P.sum_one
  rw [Fintype.sum_bool] at hs
  unfold shannonEntropy binaryEntropy
  rw [Fintype.sum_bool, show 1 - P.pmf true = P.pmf false by linarith]

private theorem bsc_entropy_output {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P : ProbDist Bool) :
    shannonEntropy ((bsc p hp hp').joint P).snd = binaryEntropy (binaryConv (P.pmf true) p) := by
  have hs := P.sum_one
  rw [Fintype.sum_bool] at hs
  rw [entropy_bool_eq, joint_snd_pmf, Fintype.sum_bool]
  simp [bsc, binaryConv, show P.pmf false = 1 - P.pmf true by linarith]

private theorem gerber_chord {p π : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hπ : 0 ≤ π) (hπ' : π ≤ 1) :
    binaryEntropy (binaryConv π p) - binaryEntropy p ≤ (1 - binaryEntropy p) * binaryEntropy π := by
  have h₀ : mglFun p 0 = binaryEntropy p := by
    rw [← binaryEntropy_at_zero, mglFun_binaryEntropy p le_rfl zero_le_one,
      binaryConv_comm, binaryConv_zero_right]
  have h₁ : mglFun p 1 = 1 := by
    rw [← binaryEntropy_half, mglFun_binaryEntropy p (by norm_num) (by norm_num),
      binaryConv_comm, binaryConv_half_right]
  have h := (convexOn_mglFun hp hp').2
    (show (0 : ℝ) ∈ Set.Icc 0 1 by simp) (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)
    (sub_nonneg.mpr (binaryEntropy_le_one hπ hπ')) (binaryEntropy_nonneg hπ hπ')
    (sub_add_cancel 1 (binaryEntropy π))
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add,
    h₀, h₁, mglFun_binaryEntropy p hπ hπ'] at h
  linarith

/-- The BEC is more capable than the BSC precisely on the capacity-ordered
side of Proposition 3's threshold. -/
theorem bec_moreCapable_bsc_iff {e p : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    MoreCapable (bec e he he') (bsc p hp (by linarith)) ↔ e ≤ binaryEntropy p := by
  constructor
  · intro h
    have hu := h ProbDist.uniform
    rw [bec_mutualInfo, bsc_mutualInfo, bsc_entropy_output, entropy_bool_eq] at hu
    have hunif : (ProbDist.uniform : ProbDist Bool).pmf true = 1 / 2 := by
      norm_num [ProbDist.uniform]
    rw [hunif, binaryConv_comm, binaryConv_half_right, binaryEntropy_half, mul_one] at hu
    linarith
  · intro h P
    rw [bec_mutualInfo, bsc_mutualInfo, bsc_entropy_output, entropy_bool_eq]
    exact (gerber_chord hp hp' (P.nonneg _) (pmf_le_one P _)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left h _) (binaryEntropy_nonneg (P.nonneg _) (pmf_le_one P _)))

private theorem bec_channelTVDistance {e e' : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (he₀ : 0 ≤ e') (he₁ : e' ≤ 1) :
    channelTVDistance (bec e he he') (bec e' he₀ he₁) = |e - e'| := by
  apply channelTVDistance_eq_of_rows
  intro x
  have habs : |-e + e'| = |e - e'| := by
    rw [show -e + e' = -(e - e') by ring, abs_neg]
  cases x <;> simp [tvDistance, channelRow, bec, Fintype.sum_option] <;>
    ring_nf <;> rw [habs] <;> ring

private theorem bsc_channelTVDistance {p p' : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hp' : 0 ≤ p') (hp'₁ : p' ≤ 1) :
    channelTVDistance (bsc p hp hp₁) (bsc p' hp' hp'₁) = |p - p'| := by
  apply channelTVDistance_eq_of_rows
  intro x
  have ha : |-p + p'| = |p - p'| := by
    rw [show -p + p' = -(p - p') by ring, abs_neg]
  have hb : |-p' + p| = |p - p'| := by
    rw [show -p' + p = p - p' by ring]
  cases x <;> simp [tvDistance, channelRow, bsc] <;> ring_nf <;>
    simp only [ha, hb, abs_sub_comm p' p] <;> ring

/-- Proposition 3 for the BEC/BSC marginal pair. This includes the exact
zero-defect region and the two comparison channels in the positive-gap region. -/
theorem bec_bsc_moreCapableDefect_pair {e p : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    let W₁ := bec e he he'
    let W₂ := bsc p hp (by linarith)
    (e ≤ binaryEntropy p → MoreCapable W₁ W₂ ∧ moreCapableDefect W₁ W₂ = 0) ∧
    (binaryEntropy p < e → ∃ p' : ℝ, p < p' ∧ p' ≤ 1 / 2 ∧ binaryEntropy p' = e ∧
      (∀ q : ℝ, p < q → q ≤ 1 / 2 → binaryEntropy q = e → q = p') ∧
      moreCapableDefect W₁ W₂ ≤ min (fanoModulus 3 (e - binaryEntropy p)) (binaryEntropy (p' - p))) := by
  dsimp only
  constructor
  · intro h
    have hmc := (bec_moreCapable_bsc_iff he he' hp hp').mpr h
    exact ⟨hmc, moreCapableDefect_eq_zero hmc⟩
  · intro h
    let p' := invBinaryEntropy e
    obtain ⟨hp'₀, hp'₁⟩ := invBinaryEntropy_mem_Icc he he'
    have hpe : binaryEntropy p' = e := binaryEntropy_invBinaryEntropy he he'
    have hpp' : p < p' := by
      by_contra! hle
      have hmono := binaryEntropy_strictMonoOn.monotoneOn
        (show p' ∈ Set.Icc 0 (1 / 2) from ⟨hp'₀, hp'₁⟩)
        (show p ∈ Set.Icc 0 (1 / 2) from ⟨hp, hp'⟩) hle
      linarith
    refine ⟨p', hpp', hp'₁, hpe, ?_, ?_⟩
    · intro q hpq hq hqe
      exact binaryEntropy_strictMonoOn.injOn ⟨(hp.trans_lt hpq).le, hq⟩
        ⟨hp'₀, hp'₁⟩ (hqe.trans hpe.symm)
    · have hp₁ : p ≤ 1 := by linarith
      have hp'₂ : p' ≤ 1 := by linarith
      have hq₀ := binaryEntropy_nonneg hp hp₁
      have hq₁ := binaryEntropy_le_one hp hp₁
      apply le_min
      · have hb := moreCapableDefect_le (bec e he he') (bec (binaryEntropy p) hq₀ hq₁)
          (bsc p hp hp₁) (bsc p hp hp₁)
          ((bec_moreCapable_bsc_iff hq₀ hq₁ hp hp').mpr le_rfl)
        rwa [bec_channelTVDistance, abs_of_nonneg (sub_nonneg.mpr h.le),
          channelTVDistance_self, fanoModulus_at_zero, add_zero, Fintype.card_option,
          Fintype.card_bool] at hb
      · have hb := moreCapableDefect_le (bec e he he') (bec e he he')
          (bsc p hp hp₁) (bsc p' hp'₀ hp'₂)
          ((bec_moreCapable_bsc_iff he he' hp'₀ hp'₁).mpr hpe.ge)
        rwa [channelTVDistance_self, fanoModulus_at_zero, zero_add, bsc_channelTVDistance,
          abs_of_nonpos (sub_nonpos.mpr hpp'.le), neg_sub, Fintype.card_bool,
          fanoModulus_two (by linarith : p' - p ≤ 1 / 2)] at hb

/-- Proposition 3 for any broadcast coupling with the prescribed marginals. -/
theorem bec_bsc_moreCapableDefect (W : BroadcastChannel Bool (Option Bool) Bool)
    {e p : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (h₁ : bcMarginal1 W = bec e he he') (h₂ : bcMarginal2 W = bsc p hp (by linarith)) :
    let W₁ := bcMarginal1 W
    let W₂ := bcMarginal2 W
    (e ≤ binaryEntropy p → MoreCapable W₁ W₂ ∧ moreCapableDefect W₁ W₂ = 0) ∧
    (binaryEntropy p < e → ∃ p' : ℝ, p < p' ∧ p' ≤ 1 / 2 ∧ binaryEntropy p' = e ∧
      (∀ q : ℝ, p < q → q ≤ 1 / 2 → binaryEntropy q = e → q = p') ∧
      moreCapableDefect W₁ W₂ ≤ min (fanoModulus 3 (e - binaryEntropy p)) (binaryEntropy (p' - p))) := by
  dsimp only
  rw [h₁, h₂]
  exact bec_bsc_moreCapableDefect_pair he he' hp hp'

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

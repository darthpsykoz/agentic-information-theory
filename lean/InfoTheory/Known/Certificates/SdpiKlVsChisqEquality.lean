import InfoTheory.Problems.SdpiKlVsChisqEquality
import InfoTheory.Bridge.Mathlib
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certificate for `InfoTheory.Problems.SdpiKlVsChisqEquality`

The frozen statement asks whether two-sided equality of the input-dependent KL and `χ²` SDPI
constants (`sdpiKLAt QX W = sdpiChiSqAt QX W` and the same for the reverse channel) forces the
hypercontractivity ribbon (Nair's KL form, `inNairRibbon`) to be the Bonami–Beckner region
`(p - 1)/(q - 1) ≥ sdpiChiSqAt QX W`.

Certified here, about the exact objects of `Statement` (no junk values):
* `absCont_out` — `P ≪ Q` implies `PW ≪ QW`, so no `log 0` junk in the KL numerator;
* `sdpiKLAt_nonneg`, `sdpiKLAt_le_one` — `0 ≤ s_KL(Q, W) ≤ 1` (KL data processing), so the
  `sSup` is over a bounded set;
* `chiSq_channel_le`, `sdpiChiSqAt_nonneg`, `sdpiChiSqAt_le_one` — `χ²` data processing
  (Cauchy–Schwarz) and `0 ≤ s_{χ²}(Q, W) ≤ 1` for full-support `Q`;
* **regressions** (known exact values):
  - `sdpiChiSqAt_bsc_uniform` — `BSC(p)` with uniform input: `s_{χ²} = (1 - 2p)²`
    (`ρ_m = |1 - 2p|`);
  - `sdpiKLAt_identity`, `sdpiChiSqAt_identity` — noiseless channel on `Fin k`, `k ≥ 2`,
    uniform input: both constants equal `1`;
  - `sdpiKLAt_const`, `sdpiChiSqAt_const` — a channel with identical rows: both equal `0`;
  - `nair_diag` — every `(p, p)`, `p ≥ 1`, is in every ribbon;
  - `identity_nairRibbon_iff` — for the noiseless uniform source, the ribbon is exactly the
    Bonami–Beckner region with `ρ² = 1`, i.e. `p = q`;
  - `identity_hypotheses`, `statement_instance_identity` — the noiseless source satisfies
    every hypothesis of `Statement` (two-sided equality `1 = 1`) and its conclusion.

* **the 3-letter reversible source** `exQ = (1/4, 1/4, 1/2)`, `exW` (eigenvalues `1, 3/10, 1/5`)
  of the 2026-11-27 counterexample attempt: `ex_reversible`, `sdpiChiSqAt_ex` (`s_{χ²} = 9/100`),
  `sdpiKLAt_ex_ge` (`s_KL ≥ 9/100`, via `P_z → Q`), `ex_not_ribbon` (the ribbon fails at
  `(p, q) = (127/100, 4)`, where `(p - 1)/(q - 1) = 9/100`), and the reduction
  `not_statement_of_sdpiKLAt_ex_le : sdpiKLAt exQ exW ≤ 9/100 → ¬ Statement`;
* **the global inequality** `kl_ex_global : D(P exW ‖ exQ) ≤ (9/100) D(P ‖ exQ)` for every `P`
  (grouping identity `group_id`, the even power series `gSym_hasSum` of the binary divergence
  with tail bound `gSym_le_partial`, the two-variable inequality `core_ineq`, and the polynomial
  certificate `Gpoly_pos`/`Gpoly_neg`), hence `sdpiKLAt_ex : s_KL(exQ, exW) = 9/100`;
* **`statement_false : ¬ Statement`.** The catalog statement (a catalog formulation, not a
  published conjecture; see the problem file's provenance note) is refuted by `(exQ, exW)`.

* **`sdpiKLAt_bsc_uniform` — `s_KL(Unif, BSC(p)) = (1 - 2p)²` for all `p ∈ [0, 1]`**
  (Ahlswede–Gács), via the termwise series comparison `gSym_mul_le`
  (`g(a t) ≤ a² g(t)` for `|a|, |t| ≤ 1`, endpoints by continuity of `gSym`)
  and tilted inputs `boolTilt` for sharpness; hence
  `sdpiKLAt_eq_chiSq_bsc_uniform : s_KL = s_χ²` at uniform input.

* **`sdpiChiSqAt_le_sdpiKLAt` — the general inequality `s_{χ²}(Q, W) ≤ s_KL(Q, W)`**
  for every finite `Q`, `W` (no full-support hypothesis), via the tilt
  `P_t = Q + t(P − Q)` and the sharp local expansion
  `D(P_t ‖ Q) = t²/(2 log 2) · χ²(P ‖ Q) + O(t³)`.

Not certified: the channel-level equality `η_KL = η_{χ²}` and the DSBS ribbon for
`0 < p < 1/2`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.SdpiKlVsChisqEquality

open InfoTheory InfoTheory.Problems.SdpiKlVsChisqEquality

/-! ### Helpers -/

theorem kl_congr {α : Type*} [Fintype α] {P P' Q Q' : ProbDist α}
    (hP : ∀ a, P.pmf a = P'.pmf a) (hQ : ∀ a, Q.pmf a = Q'.pmf a) :
    klDivergence P Q = klDivergence P' Q' := by
  unfold klDivergence; simp only [hP, hQ]

theorem chiSq_congr {α : Type*} [Fintype α] {P P' Q Q' : ProbDist α}
    (hP : ∀ a, P.pmf a = P'.pmf a) (hQ : ∀ a, Q.pmf a = Q'.pmf a) :
    chiSqDivergence P Q = chiSqDivergence P' Q' := by
  unfold chiSqDivergence; simp only [hP, hQ]

theorem kl_of_indicator {α : Type*} [Fintype α] [DecidableEq α] (P Q : ProbDist α) (a₀ : α)
    (hP : ∀ a, P.pmf a = if a = a₀ then 1 else 0) :
    klDivergence P Q = log2 (1 / Q.pmf a₀) := by
  unfold klDivergence
  rw [Finset.sum_eq_single a₀]
  · simp [hP]
  · intro b _ hb; simp [hP, hb]
  · simp

/-- Point mass at `a`. -/
noncomputable def pointMass {α : Type*} [Fintype α] [DecidableEq α] (a : α) : ProbDist α where
  pmf := fun b => if b = a then 1 else 0
  nonneg := fun b => by split_ifs <;> norm_num
  sum_one := by simp

theorem log2_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < log2 x :=
  div_pos (Real.log_pos hx) (Real.log_pos one_lt_two)

theorem out_pmf {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (P : ProbDist α) (y : β) :
    (W.joint P).snd.pmf y = ∑ x : α, P.pmf x * W.trans x y := rfl

/-! ### No junk: absolute continuity and boundedness -/

theorem absCont_out {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (P Q : ProbDist α)
    (h : AbsCont P Q) : AbsCont (W.joint P).snd (W.joint Q).snd := by
  intro y hy
  rw [out_pmf] at hy ⊢
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => mul_nonneg (Q.nonneg x) (W.nonneg x y))).1 hy
  refine Finset.sum_eq_zero (fun x hx => ?_)
  rcases mul_eq_zero.1 (hz x hx) with h0 | h0
  · rw [h x h0, zero_mul]
  · rw [h0, mul_zero]

theorem sdpiKLAt_nonneg {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist α) (W : DMC α β) :
    0 ≤ sdpiKLAt Q W := by
  apply Real.sSup_nonneg
  rintro r ⟨P, hPQ, hpos, rfl⟩
  exact div_nonneg (InfoTheory.Bridge.klDivergence_nonneg _ _ (absCont_out W P Q hPQ))
    hpos.le

theorem sdpiKLAt_le_one {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist α) (W : DMC α β) :
    sdpiKLAt Q W ≤ 1 := by
  apply Real.sSup_le _ zero_le_one
  rintro r ⟨P, hPQ, hpos, rfl⟩
  rw [div_le_one hpos]
  exact InfoTheory.Bridge.klDivergence_channel_le W P Q hPQ

/-- `χ²` data processing for a full-support reference input (Cauchy–Schwarz). -/
theorem chiSq_channel_le {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β)
    (P Q : ProbDist α) (hQ : ∀ x, 0 < Q.pmf x) :
    chiSqDivergence (W.joint P).snd (W.joint Q).snd ≤ chiSqDivergence P Q := by
  unfold chiSqDivergence
  have hrhs : (∑ x : α, if Q.pmf x ≤ 0 then 0 else (P.pmf x - Q.pmf x) ^ 2 / Q.pmf x) =
      ∑ y : β, ∑ x : α, (P.pmf x - Q.pmf x) ^ 2 / Q.pmf x * W.trans x y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [if_neg (not_le.2 (hQ x)), ← Finset.mul_sum, W.sum_one, mul_one]
  rw [hrhs]
  refine Finset.sum_le_sum (fun y _ => ?_)
  have hR : 0 ≤ ∑ x : α, (P.pmf x - Q.pmf x) ^ 2 / Q.pmf x * W.trans x y :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (div_nonneg (sq_nonneg _) (hQ x).le) (W.nonneg x y))
  split_ifs with hy
  · exact hR
  · have hpos : 0 < (W.joint Q).snd.pmf y := lt_of_not_ge hy
    rw [div_le_iff₀ hpos]
    have hdiff : (W.joint P).snd.pmf y - (W.joint Q).snd.pmf y =
        ∑ x : α, (P.pmf x - Q.pmf x) * W.trans x y := by
      rw [out_pmf, out_pmf, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    rw [hdiff, out_pmf]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun x _ => mul_nonneg (div_nonneg (sq_nonneg _) (hQ x).le) (W.nonneg x y))
      (fun x _ => mul_nonneg (Q.nonneg x) (W.nonneg x y)) (fun x _ => ?_)
    have hq := (hQ x).ne'
    apply le_of_eq
    field_simp

theorem sdpiChiSqAt_nonneg {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist α)
    (W : DMC α β) : 0 ≤ sdpiChiSqAt Q W := by
  apply Real.sSup_nonneg
  rintro r ⟨P, _, hpos, rfl⟩
  refine div_nonneg (Finset.sum_nonneg (fun y _ => ?_)) hpos.le
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (lt_of_not_ge h).le

theorem sdpiChiSqAt_le_one {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist α)
    (W : DMC α β) (hQ : ∀ x, 0 < Q.pmf x) : sdpiChiSqAt Q W ≤ 1 := by
  apply Real.sSup_le _ zero_le_one
  rintro r ⟨P, _, hpos, rfl⟩
  rw [div_le_one hpos]
  exact chiSq_channel_le W P Q hQ

/-! ### Regression: `BSC(p)` with uniform input, `s_{χ²} = (1 - 2p)²` -/

theorem sdpiChiSqAt_bsc_uniform (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    sdpiChiSqAt (ProbDist.uniform : ProbDist Bool) (bsc p h0 h1) = (1 - 2 * p) ^ 2 := by
  have hratio : ∀ P : ProbDist Bool,
      chiSqDivergence ((bsc p h0 h1).joint P).snd ((bsc p h0 h1).joint ProbDist.uniform).snd =
        (1 - 2 * p) ^ 2 * chiSqDivergence P ProbDist.uniform := by
    intro P
    have hs := P.sum_one
    simp only [Fintype.sum_bool] at hs
    have hf : P.pmf false = 1 - P.pmf true := by linarith
    have hu : ∀ x, (ProbDist.uniform : ProbDist Bool).pmf x = 1 / 2 := by
      intro x; simp [ProbDist.uniform]
    have hU : ∀ y, ((bsc p h0 h1).joint ProbDist.uniform).snd.pmf y = 1 / 2 := by
      intro y; rw [out_pmf, Fintype.sum_bool, hu, hu]
      cases y <;> simp only [bsc] <;> norm_num <;> ring
    have hT : ((bsc p h0 h1).joint P).snd.pmf true =
        P.pmf true * (1 - p) + P.pmf false * p := by
      rw [out_pmf, Fintype.sum_bool]; simp only [bsc]; norm_num
    have hF : ((bsc p h0 h1).joint P).snd.pmf false =
        P.pmf false * (1 - p) + P.pmf true * p := by
      rw [out_pmf, Fintype.sum_bool]; simp only [bsc]; norm_num; ring
    simp only [chiSqDivergence, Fintype.sum_bool, hU, hT, hF, hu,
      if_neg (show ¬ ((1 : ℝ) / 2 ≤ 0) by norm_num)]
    rw [hf]
    ring
  have hset : { r : ℝ | ∃ (P : ProbDist Bool),
      AbsCont P ProbDist.uniform ∧ chiSqDivergence P ProbDist.uniform > 0 ∧
      r = chiSqDivergence ((bsc p h0 h1).joint P).snd
        ((bsc p h0 h1).joint ProbDist.uniform).snd / chiSqDivergence P ProbDist.uniform } =
      {(1 - 2 * p) ^ 2} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, _, hpos, rfl⟩
      rw [hratio, mul_div_assoc, div_self hpos.ne', mul_one]
    · rintro rfl
      refine ⟨pointMass true, InfoTheory.Bridge.absCont_uniform _, ?_, ?_⟩
      · simp [chiSqDivergence, pointMass, ProbDist.uniform]; norm_num
      · have hpos : chiSqDivergence (pointMass true) ProbDist.uniform ≠ 0 := by
          simp [chiSqDivergence, pointMass, ProbDist.uniform]; norm_num
        rw [hratio, mul_div_assoc, div_self hpos, mul_one]
  unfold sdpiChiSqAt
  rw [hset, csSup_singleton]

/-! ### Regression: the noiseless channel (`ρ_m = 1`) -/

/-- The noiseless channel on `α`. -/
def idDMC (α : Type*) [Fintype α] [DecidableEq α] : DMC α α where
  trans := fun x y => if x = y then 1 else 0
  nonneg := fun x y => by split_ifs <;> norm_num
  sum_one := fun x => by simp

theorem idDMC_out {α : Type*} [Fintype α] [DecidableEq α] (P : ProbDist α) (y : α) :
    ((idDMC α).joint P).snd.pmf y = P.pmf y := by
  rw [out_pmf]; simp [idDMC]

theorem uniform_pos (k : ℕ) [Nonempty (Fin k)] (x : Fin k) :
    0 < (ProbDist.uniform : ProbDist (Fin k)).pmf x := by
  simp only [ProbDist.uniform]
  have : 0 < Fintype.card (Fin k) := Fintype.card_pos
  positivity

theorem kl_pointMass_uniform_pos (k : ℕ) (hk : 2 ≤ k) [Nonempty (Fin k)] :
    0 < klDivergence (pointMass (⟨0, by omega⟩ : Fin k)) ProbDist.uniform := by
  rw [kl_of_indicator _ _ ⟨0, by omega⟩ (fun _ => rfl)]
  simp only [ProbDist.uniform, Fintype.card_fin, one_div, inv_inv]
  exact log2_pos_of_one_lt (by exact_mod_cast (show 1 < k by omega))

theorem chiSq_pointMass_uniform_pos (k : ℕ) (hk : 2 ≤ k) [Nonempty (Fin k)] :
    0 < chiSqDivergence (pointMass (⟨0, by omega⟩ : Fin k)) ProbDist.uniform := by
  unfold chiSqDivergence
  have hterm : ∀ x : Fin k, 0 ≤ (if (ProbDist.uniform : ProbDist (Fin k)).pmf x ≤ 0 then 0
      else ((pointMass (⟨0, by omega⟩ : Fin k)).pmf x -
        (ProbDist.uniform : ProbDist (Fin k)).pmf x) ^ 2 /
        (ProbDist.uniform : ProbDist (Fin k)).pmf x) := by
    intro x; split_ifs with h
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (lt_of_not_ge h).le
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun x _ => hterm x)
    (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  rw [if_neg (not_le.2 (uniform_pos k _))]
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  apply div_pos _ (uniform_pos k _)
  have h1 : (pointMass (⟨0, by omega⟩ : Fin k)).pmf ⟨0, by omega⟩ = 1 := by simp [pointMass]
  rw [h1]
  simp only [ProbDist.uniform, Fintype.card_fin]
  have : (1 : ℝ) / k < 1 := by rw [div_lt_one (by linarith)]; exact hk1
  exact pow_pos (by linarith) 2

theorem sdpiKLAt_identity (k : ℕ) (hk : 2 ≤ k) [Nonempty (Fin k)] :
    sdpiKLAt (ProbDist.uniform : ProbDist (Fin k)) (idDMC (Fin k)) = 1 := by
  apply le_antisymm (sdpiKLAt_le_one _ _)
  apply le_csSup ⟨1, ?_⟩
  · refine ⟨pointMass ⟨0, by omega⟩, InfoTheory.Bridge.absCont_uniform _,
      kl_pointMass_uniform_pos k hk, ?_⟩
    rw [kl_congr (idDMC_out _) (idDMC_out _), div_self (kl_pointMass_uniform_pos k hk).ne']
  · rintro r ⟨P, hPQ, hpos, rfl⟩
    rw [div_le_one hpos]
    exact InfoTheory.Bridge.klDivergence_channel_le _ P _ hPQ

theorem sdpiChiSqAt_identity (k : ℕ) (hk : 2 ≤ k) [Nonempty (Fin k)] :
    sdpiChiSqAt (ProbDist.uniform : ProbDist (Fin k)) (idDMC (Fin k)) = 1 := by
  apply le_antisymm (sdpiChiSqAt_le_one _ _ (uniform_pos k))
  apply le_csSup ⟨1, ?_⟩
  · refine ⟨pointMass ⟨0, by omega⟩, InfoTheory.Bridge.absCont_uniform _,
      chiSq_pointMass_uniform_pos k hk, ?_⟩
    rw [chiSq_congr (idDMC_out _) (idDMC_out _),
      div_self (chiSq_pointMass_uniform_pos k hk).ne']
  · rintro r ⟨P, _, hpos, rfl⟩
    rw [div_le_one hpos]
    exact chiSq_channel_le _ P _ (uniform_pos k)

/-! ### Regression: a channel with identical rows (`ρ_m = 0`) -/

/-- The channel whose every row is `R` (output independent of input). -/
def constDMC {α β : Type*} [Fintype α] [Fintype β] (R : ProbDist β) : DMC α β where
  trans := fun _ y => R.pmf y
  nonneg := fun _ y => R.nonneg y
  sum_one := fun _ => R.sum_one

theorem constDMC_out {α β : Type*} [Fintype α] [Fintype β] (R : ProbDist β) (P : ProbDist α)
    (y : β) : ((constDMC R : DMC α β).joint P).snd.pmf y = R.pmf y := by
  rw [out_pmf]; simp only [constDMC]; rw [← Finset.sum_mul, P.sum_one, one_mul]

theorem sdpiKLAt_const {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist α)
    (R : ProbDist β) : sdpiKLAt Q (constDMC R : DMC α β) = 0 := by
  apply le_antisymm _ (sdpiKLAt_nonneg _ _)
  apply Real.sSup_nonpos
  rintro r ⟨P, _, _, rfl⟩
  rw [kl_congr (constDMC_out R P) (constDMC_out R Q)]
  unfold klDivergence
  rw [Finset.sum_eq_zero (fun y _ => ?_), zero_div]
  split_ifs with h
  · rfl
  · rw [div_self (ne_of_gt (lt_of_not_ge h)), log2, Real.log_one, zero_div, mul_zero]

theorem sdpiChiSqAt_const {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist α)
    (R : ProbDist β) : sdpiChiSqAt Q (constDMC R : DMC α β) = 0 := by
  apply le_antisymm _ (sdpiChiSqAt_nonneg _ _)
  apply Real.sSup_nonpos
  rintro r ⟨P, _, _, rfl⟩
  rw [chiSq_congr (constDMC_out R P) (constDMC_out R Q)]
  unfold chiSqDivergence
  simp

/-! ### The Nair ribbon -/

theorem fst_pmf_eq_map {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist (α × β)) (a : α) :
    Q.fst.pmf a = (Q.map Prod.fst).pmf a := by
  classical
  simp only [ProbDist.fst, ProbDist.map, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem snd_pmf_eq_map {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist (α × β)) (b : β) :
    Q.snd.pmf b = (Q.map Prod.snd).pmf b := by
  classical
  simp only [ProbDist.snd, ProbDist.map, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [hc]
  · simp

theorem nair_diag {X Y : Type*} [Fintype X] [Fintype Y] (P : ProbDist (X × Y)) {p : ℝ}
    (hp : 1 ≤ p) : inNairRibbon P p p := by
  refine ⟨hp, le_rfl, fun Q hQ => ?_⟩
  have h1 : klDivergence Q.fst P.fst ≤ klDivergence Q P := by
    rw [kl_congr (fst_pmf_eq_map Q) (fst_pmf_eq_map P)]
    exact InfoTheory.Bridge.klDivergence_map_le Prod.fst Q P hQ
  have h2 : klDivergence Q.snd P.snd ≤ klDivergence Q P := by
    rw [kl_congr (snd_pmf_eq_map Q) (snd_pmf_eq_map P)]
    exact InfoTheory.Bridge.klDivergence_map_le Prod.snd Q P hQ
  have hp0 : 0 ≤ 1 / p := by positivity
  have hp1 : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hp
  have e1 := mul_le_mul_of_nonneg_left h1 hp0
  have e2 := mul_le_mul_of_nonneg_left h2 hp1
  nlinarith

theorem identity_joint_pmf (k : ℕ) [Nonempty (Fin k)] (x y : Fin k) :
    ((idDMC (Fin k)).joint ProbDist.uniform).pmf (x, y) = if x = y then 1 / (k : ℝ) else 0 := by
  simp only [DMC.joint, idDMC, ProbDist.uniform, Fintype.card_fin]
  split_ifs <;> simp

theorem identity_nairRibbon_iff (k : ℕ) (hk : 2 ≤ k) [Nonempty (Fin k)] (p q : ℝ) :
    inNairRibbon ((idDMC (Fin k)).joint ProbDist.uniform) p q ↔ 1 ≤ p ∧ p = q := by
  constructor
  · rintro ⟨hp, hpq, h⟩
    refine ⟨hp, ?_⟩
    by_contra hne
    have hlt : p < q := lt_of_le_of_ne hpq hne
    set a : Fin k := ⟨0, by omega⟩
    let Q : ProbDist (Fin k × Fin k) := pointMass (a, a)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hQ : AbsCont Q ((idDMC (Fin k)).joint ProbDist.uniform) := by
      intro xy hxy
      show (if xy = (a, a) then (1 : ℝ) else 0) = 0
      split_ifs with hx
      · subst hx; rw [identity_joint_pmf] at hxy; simp at hxy; omega
      · rfl
    have hQ1 : ∀ x, Q.fst.pmf x = if x = a then 1 else 0 := by
      intro x
      simp only [ProbDist.fst, Q, pointMass, Prod.mk.injEq]
      by_cases hx : x = a
      · simp [hx]
      · simp [hx]
    have hQ2 : ∀ y, Q.snd.pmf y = if y = a then 1 else 0 := by
      intro y
      simp only [ProbDist.snd, Q, pointMass, Prod.mk.injEq]
      by_cases hy : y = a
      · simp [hy]
      · simp [hy]
    have hfst : ((idDMC (Fin k)).joint ProbDist.uniform).fst.pmf a = 1 / (k : ℝ) := by
      simp only [ProbDist.fst, identity_joint_pmf]; rw [Finset.sum_ite_eq]; simp
    have hsnd : ((idDMC (Fin k)).joint ProbDist.uniform).snd.pmf a = 1 / (k : ℝ) := by
      simp only [ProbDist.snd, identity_joint_pmf]; rw [Finset.sum_ite_eq']; simp
    have k1 : klDivergence Q.fst ((idDMC (Fin k)).joint ProbDist.uniform).fst = log2 k := by
      rw [kl_of_indicator _ _ a hQ1, hfst]; simp
    have k2 : klDivergence Q.snd ((idDMC (Fin k)).joint ProbDist.uniform).snd = log2 k := by
      rw [kl_of_indicator _ _ a hQ2, hsnd]; simp
    have k3 : klDivergence Q ((idDMC (Fin k)).joint ProbDist.uniform) = log2 k := by
      rw [kl_of_indicator _ _ (a, a) (fun _ => rfl), identity_joint_pmf]; simp
    have hL : 0 < log2 (k : ℝ) :=
      log2_pos_of_one_lt (by exact_mod_cast (show 1 < k by omega))
    have key := h Q hQ
    rw [k1, k2, k3] at key
    have hp0 : 0 < p := by linarith
    have : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp0 hlt
    nlinarith
  · rintro ⟨hp, rfl⟩
    exact nair_diag _ hp

/-- The noiseless uniform source satisfies every hypothesis of `Statement` with `W = Wrev = id`,
    including two-sided KL/`χ²` equality (`1 = 1`). -/
theorem identity_hypotheses (k : ℕ) (hk : 2 ≤ k) [Nonempty (Fin k)] :
    (∀ x : Fin k, 0 < (ProbDist.uniform : ProbDist (Fin k)).pmf x) ∧
    (∀ x y : Fin k, (ProbDist.uniform : ProbDist (Fin k)).pmf x * (idDMC (Fin k)).trans x y =
      (ProbDist.uniform : ProbDist (Fin k)).pmf y * (idDMC (Fin k)).trans y x) ∧
    sdpiKLAt (ProbDist.uniform : ProbDist (Fin k)) (idDMC (Fin k)) =
      sdpiChiSqAt (ProbDist.uniform : ProbDist (Fin k)) (idDMC (Fin k)) := by
  refine ⟨uniform_pos k, fun x y => ?_, by rw [sdpiKLAt_identity k hk, sdpiChiSqAt_identity k hk]⟩
  simp only [idDMC, ProbDist.uniform]
  by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- The conclusion of `Statement` holds for the noiseless uniform source. -/
theorem statement_instance_identity (k : ℕ) (hk : 2 ≤ k) [Nonempty (Fin k)] (p q : ℝ)
    (hp : 1 < p) (hpq : p ≤ q)
    (h : sdpiChiSqAt (ProbDist.uniform : ProbDist (Fin k)) (idDMC (Fin k)) ≤ (p - 1) / (q - 1)) :
    inNairRibbon ((idDMC (Fin k)).joint ProbDist.uniform) p q := by
  rw [sdpiChiSqAt_identity k hk] at h
  refine (identity_nairRibbon_iff k hk p q).2 ⟨hp.le, ?_⟩
  by_contra hne
  have hlt : p < q := lt_of_le_of_ne hpq hne
  rw [le_div_iff₀ (by linarith)] at h
  linarith

/-! ### A reversible 3-letter source with `s_KL ≥ s_{χ²} = 9/100` and a ribbon violation

Objects of `attempts/sdpi-kl-vs-chisq-equality/2026-11-27-antigravity-counterexample.md`. -/

noncomputable def exQ : ProbDist (Fin 3) where
  pmf := ![1/4, 1/4, 1/2]
  nonneg := by intro a; fin_cases a <;> norm_num
  sum_one := by simp [Fin.sum_univ_three]; norm_num

noncomputable def exW : DMC (Fin 3) (Fin 3) where
  trans := ![![9/20, 3/20, 2/5], ![3/20, 9/20, 2/5], ![1/5, 1/5, 3/5]]
  nonneg := by intro x y; fin_cases x <;> fin_cases y <;> norm_num
  sum_one := by intro x; fin_cases x <;> simp [Fin.sum_univ_three] <;> norm_num

theorem exQ_pos : ∀ x, 0 < exQ.pmf x := by
  intro x; fin_cases x <;> simp [exQ]

theorem ex_reversible : ∀ x y : Fin 3, exQ.pmf x * exW.trans x y = exQ.pmf y * exW.trans y x := by
  intro x y; fin_cases x <;> fin_cases y <;> simp [exQ, exW] <;> norm_num

theorem ex_out (P : ProbDist (Fin 3)) :
    (exW.joint P).snd.pmf 0 = P.pmf 0 * (9/20) + P.pmf 1 * (3/20) + P.pmf 2 * (1/5) ∧
    (exW.joint P).snd.pmf 1 = P.pmf 0 * (3/20) + P.pmf 1 * (9/20) + P.pmf 2 * (1/5) ∧
    (exW.joint P).snd.pmf 2 = P.pmf 0 * (2/5) + P.pmf 1 * (2/5) + P.pmf 2 * (3/5) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [out_pmf, Fin.sum_univ_three] <;> simp [exW]

theorem ex_outQ : ∀ y, (exW.joint exQ).snd.pmf y = exQ.pmf y := by
  obtain ⟨h0, h1, h2⟩ := ex_out exQ
  intro y; fin_cases y
  · rw [show ((⟨0, by decide⟩ : Fin 3)) = 0 from rfl, h0]; simp [exQ]; norm_num
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, h1]; simp [exQ]; norm_num
  · rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, h2]; simp [exQ]; norm_num

theorem chiSq_exQ (P : ProbDist (Fin 3)) : chiSqDivergence P exQ =
    (P.pmf 0 - 1/4)^2 / (1/4) + (P.pmf 1 - 1/4)^2 / (1/4) + (P.pmf 2 - 1/2)^2 / (1/2) := by
  simp [chiSqDivergence, Fin.sum_univ_three, exQ]; norm_num

theorem chiSq_ex_out (P : ProbDist (Fin 3)) :
    chiSqDivergence (exW.joint P).snd (exW.joint exQ).snd ≤
      9/100 * chiSqDivergence P exQ := by
  rw [chiSq_congr (fun _ => rfl) ex_outQ, chiSq_exQ, chiSq_exQ]
  obtain ⟨h0, h1, h2⟩ := ex_out P
  rw [h0, h1, h2]
  have hs := P.sum_one
  rw [Fin.sum_univ_three] at hs
  have hc : P.pmf 2 = 1 - P.pmf 0 - P.pmf 1 := by linarith
  rw [hc]
  nlinarith [sq_nonneg (P.pmf 0 + P.pmf 1 - 1/2)]

noncomputable def exP : ProbDist (Fin 3) where
  pmf := ![1/2, 0, 1/2]
  nonneg := by intro a; fin_cases a <;> norm_num
  sum_one := by simp [Fin.sum_univ_three]; norm_num

theorem sdpiChiSqAt_ex : sdpiChiSqAt exQ exW = 9/100 := by
  have hpos : 0 < chiSqDivergence exP exQ := by
    rw [chiSq_exQ]; simp [exP]; norm_num
  apply le_antisymm
  · apply Real.sSup_le _ (by norm_num)
    rintro r ⟨P, _, hP, rfl⟩
    rw [div_le_iff₀ hP]; exact chiSq_ex_out P
  · apply le_csSup ⟨1, ?_⟩
    · refine ⟨exP, fun a h => absurd h (exQ_pos a).ne', hpos, ?_⟩
      rw [eq_div_iff hpos.ne', chiSq_congr (fun _ => rfl) ex_outQ, chiSq_exQ, chiSq_exQ]
      obtain ⟨h0, h1, h2⟩ := ex_out exP
      rw [h0, h1, h2]; simp [exP]; norm_num
    · rintro r ⟨P, _, hP, rfl⟩
      rw [div_le_one hP]; exact chiSq_channel_le _ P _ exQ_pos


noncomputable def exRm : Fin 3 → Fin 3 → ℝ :=
  ![![2/200, 4/200, 3/200], ![6/200, 111/200, 27/200], ![4/200, 24/200, 19/200]]

noncomputable def exR : ProbDist (Fin 3 × Fin 3) where
  pmf := fun ij => exRm ij.1 ij.2
  nonneg := by intro ij; rcases ij with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [exRm] <;> norm_num
  sum_one := by simp [Fintype.sum_prod_type, Fin.sum_univ_three, exRm]; norm_num

theorem exKL_fst : klDivergence exR.fst (exW.joint exQ).fst =
    9/200 * log2 (9/50) + 144/200 * log2 (72/25) + 47/200 * log2 (47/100) := by
  simp [klDivergence, ProbDist.fst, Fin.sum_univ_three, exR, exRm, DMC.joint, exQ, exW]
  norm_num

theorem exKL_snd : klDivergence exR.snd (exW.joint exQ).snd =
    3/50 * log2 (6/25) + 139/200 * log2 (139/50) + 49/200 * log2 (49/100) := by
  simp [klDivergence, ProbDist.snd, Fin.sum_univ_three, exR, exRm, DMC.joint, exQ, exW]
  norm_num

theorem exKL_joint : klDivergence exR (exW.joint exQ) =
    1 / 100 * log2 (4 / 45) + 1 / 50 * log2 (8 / 15) + 3 / 200 * log2 (3 / 20) +
        (3 / 100 * log2 (4 / 5) + 111 / 200 * log2 (74 / 15) + 27 / 200 * log2 (27 / 20)) +
      (1 / 50 * log2 (1 / 5) + 3 / 25 * log2 (6 / 5) + 19 / 200 * log2 (19 / 60)) := by
  simp [klDivergence, Fintype.sum_prod_type, Fin.sum_univ_three, exR, exRm, DMC.joint, exQ, exW]
  norm_num

theorem log_series_mem (y : ℝ) (n : ℕ) (hy : |1 - y| < 1) :
    -(∑ i ∈ Finset.range n, (1 - y) ^ (i + 1) / (i + 1)) - |1 - y| ^ (n + 1) / (1 - |1 - y|) ≤
      Real.log y ∧
    Real.log y ≤
      -(∑ i ∈ Finset.range n, (1 - y) ^ (i + 1) / (i + 1)) + |1 - y| ^ (n + 1) / (1 - |1 - y|) := by
  have h := Real.abs_log_sub_add_sum_range_le hy n
  rw [sub_sub_cancel] at h
  constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]

theorem exLog2_bd0 : (-2.4739315 : ℝ) ≤ log2 (9/50 : ℝ) ∧ log2 (9/50 : ℝ) ≤ -2.4739308 := by
    have hx : Real.log (9/50 : ℝ) = -2 * Real.log 2 + Real.log (18/25 : ℝ) := by
      rw [show (9/50 : ℝ) = (18/25 : ℝ) / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (-0.328504069 : ℝ) ≤ Real.log (18/25 : ℝ) ∧ Real.log (18/25 : ℝ) ≤ -0.328504064 := by
      obtain ⟨h1, h2⟩ := log_series_mem (18/25 : ℝ) 18 (by norm_num [abs_of_pos])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_pos]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_pos]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd1 : (1.5260685 : ℝ) ≤ log2 (72/25 : ℝ) ∧ log2 (72/25 : ℝ) ≤ 1.5260692 := by
    have hx : Real.log (72/25 : ℝ) = 2 * Real.log 2 + Real.log (18/25 : ℝ) := by
      rw [show (72/25 : ℝ) = 2 ^ 2 * (18/25 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (-0.328504069 : ℝ) ≤ Real.log (18/25 : ℝ) ∧ Real.log (18/25 : ℝ) ≤ -0.328504064 := by
      obtain ⟨h1, h2⟩ := log_series_mem (18/25 : ℝ) 18 (by norm_num [abs_of_pos])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_pos]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_pos]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd2 : (-1.0892677 : ℝ) ≤ log2 (47/100 : ℝ) ∧ log2 (47/100 : ℝ) ≤ -1.089267 := by
    have hx : Real.log (47/100 : ℝ) = -1 * Real.log 2 + Real.log (47/50 : ℝ) := by
      rw [show (47/100 : ℝ) = (47/50 : ℝ) / 2 ^ 1 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (-0.061875406 : ℝ) ≤ Real.log (47/50 : ℝ) ∧ Real.log (47/50 : ℝ) ≤ -0.061875401 := by
      obtain ⟨h1, h2⟩ := log_series_mem (47/50 : ℝ) 8 (by norm_num [abs_of_pos])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_pos]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_pos]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd3 : (-2.058894 : ℝ) ≤ log2 (6/25 : ℝ) ∧ log2 (6/25 : ℝ) ≤ -2.0588933 := by
    have hx : Real.log (6/25 : ℝ) = -2 * Real.log 2 + Real.log (24/25 : ℝ) := by
      rw [show (6/25 : ℝ) = (24/25 : ℝ) / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (-0.040821997 : ℝ) ≤ Real.log (24/25 : ℝ) ∧ Real.log (24/25 : ℝ) ≤ -0.040821992 := by
      obtain ⟨h1, h2⟩ := log_series_mem (24/25 : ℝ) 7 (by norm_num [abs_of_pos])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_pos]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_pos]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd4 : (1.4750845 : ℝ) ≤ log2 (139/50 : ℝ) ∧ log2 (139/50 : ℝ) ≤ 1.4750852 := by
    have hx : Real.log (139/50 : ℝ) = 1 * Real.log 2 + Real.log (139/100 : ℝ) := by
      rw [show (139/50 : ℝ) = 2 ^ 1 * (139/100 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (0.329303745 : ℝ) ≤ Real.log (139/100 : ℝ) ∧ Real.log (139/100 : ℝ) ≤ 0.32930375 := by
      obtain ⟨h1, h2⟩ := log_series_mem (139/100 : ℝ) 24 (by norm_num [abs_of_neg])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_neg]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_neg]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd5 : (-1.0291467 : ℝ) ≤ log2 (49/100 : ℝ) ∧ log2 (49/100 : ℝ) ≤ -1.029146 := by
    have hx : Real.log (49/100 : ℝ) = -1 * Real.log 2 + Real.log (49/50 : ℝ) := by
      rw [show (49/100 : ℝ) = (49/50 : ℝ) / 2 ^ 1 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (-0.02020271 : ℝ) ≤ Real.log (49/50 : ℝ) ∧ Real.log (49/50 : ℝ) ≤ -0.020202705 := by
      obtain ⟨h1, h2⟩ := log_series_mem (49/50 : ℝ) 5 (by norm_num [abs_of_pos])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_pos]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_pos]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd6 : (-3.4918534 : ℝ) ≤ log2 (4/45 : ℝ) ∧ log2 (4/45 : ℝ) ≤ -3.4918527 := by
    have hx : Real.log (4/45 : ℝ) = -3 * Real.log 2 + Real.log (32/45 : ℝ) := by
      rw [show (4/45 : ℝ) = (32/45 : ℝ) / 2 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (-0.340926589 : ℝ) ≤ Real.log (32/45 : ℝ) ∧ Real.log (32/45 : ℝ) ≤ -0.340926584 := by
      obtain ⟨h1, h2⟩ := log_series_mem (32/45 : ℝ) 18 (by norm_num [abs_of_pos])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_pos]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_pos]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd7 : (-0.9068909 : ℝ) ≤ log2 (8/15 : ℝ) ∧ log2 (8/15 : ℝ) ≤ -0.9068902 := by
    have hx : Real.log (8/15 : ℝ) = -1 * Real.log 2 + Real.log (16/15 : ℝ) := by
      rw [show (8/15 : ℝ) = (16/15 : ℝ) / 2 ^ 1 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (0.064538519 : ℝ) ≤ Real.log (16/15 : ℝ) ∧ Real.log (16/15 : ℝ) ≤ 0.064538524 := by
      obtain ⟨h1, h2⟩ := log_series_mem (16/15 : ℝ) 8 (by norm_num [abs_of_neg])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_neg]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_neg]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd8 : (-2.7369659 : ℝ) ≤ log2 (3/20 : ℝ) ∧ log2 (3/20 : ℝ) ≤ -2.7369652 := by
    have hx : Real.log (3/20 : ℝ) = -3 * Real.log 2 + Real.log (6/5 : ℝ) := by
      rw [show (3/20 : ℝ) = (6/5 : ℝ) / 2 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (0.182321554 : ℝ) ≤ Real.log (6/5 : ℝ) ∧ Real.log (6/5 : ℝ) ≤ 0.182321559 := by
      obtain ⟨h1, h2⟩ := log_series_mem (6/5 : ℝ) 14 (by norm_num [abs_of_neg])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_neg]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_neg]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd9 : (-0.3219284 : ℝ) ≤ log2 (4/5 : ℝ) ∧ log2 (4/5 : ℝ) ≤ -0.3219277 := by
    have hx : Real.log (4/5 : ℝ) = 0 * Real.log 2 + Real.log (4/5 : ℝ) := by
      rw [show (4/5 : ℝ) = 2 ^ 0 * (4/5 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (-0.223143554 : ℝ) ≤ Real.log (4/5 : ℝ) ∧ Real.log (4/5 : ℝ) ≤ -0.223143549 := by
      obtain ⟨h1, h2⟩ := log_series_mem (4/5 : ℝ) 14 (by norm_num [abs_of_pos])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_pos]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_pos]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd10 : (2.3025624 : ℝ) ≤ log2 (74/15 : ℝ) ∧ log2 (74/15 : ℝ) ≤ 2.3025631 := by
    have hx : Real.log (74/15 : ℝ) = 2 * Real.log 2 + Real.log (37/30 : ℝ) := by
      rw [show (74/15 : ℝ) = 2 ^ 2 * (37/30 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (0.209720528 : ℝ) ≤ Real.log (37/30 : ℝ) ∧ Real.log (37/30 : ℝ) ≤ 0.209720533 := by
      obtain ⟨h1, h2⟩ := log_series_mem (37/30 : ℝ) 16 (by norm_num [abs_of_neg])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_neg]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_neg]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd11 : (0.4329591 : ℝ) ≤ log2 (27/20 : ℝ) ∧ log2 (27/20 : ℝ) ≤ 0.4329598 := by
    have hx : Real.log (27/20 : ℝ) = 0 * Real.log 2 + Real.log (27/20 : ℝ) := by
      rw [show (27/20 : ℝ) = 2 ^ 0 * (27/20 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (0.30010459 : ℝ) ≤ Real.log (27/20 : ℝ) ∧ Real.log (27/20 : ℝ) ≤ 0.300104595 := by
      obtain ⟨h1, h2⟩ := log_series_mem (27/20 : ℝ) 22 (by norm_num [abs_of_neg])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_neg]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_neg]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd12 : (-2.3219284 : ℝ) ≤ log2 (1/5 : ℝ) ∧ log2 (1/5 : ℝ) ≤ -2.3219277 := by
    have hx : Real.log (1/5 : ℝ) = -2 * Real.log 2 + Real.log (4/5 : ℝ) := by
      rw [show (1/5 : ℝ) = (4/5 : ℝ) / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (-0.223143554 : ℝ) ≤ Real.log (4/5 : ℝ) ∧ Real.log (4/5 : ℝ) ≤ -0.223143549 := by
      obtain ⟨h1, h2⟩ := log_series_mem (4/5 : ℝ) 14 (by norm_num [abs_of_pos])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_pos]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_pos]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd13 : (0.2630341 : ℝ) ≤ log2 (6/5 : ℝ) ∧ log2 (6/5 : ℝ) ≤ 0.2630348 := by
    have hx : Real.log (6/5 : ℝ) = 0 * Real.log 2 + Real.log (6/5 : ℝ) := by
      rw [show (6/5 : ℝ) = 2 ^ 0 * (6/5 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (0.182321554 : ℝ) ≤ Real.log (6/5 : ℝ) ∧ Real.log (6/5 : ℝ) ≤ 0.182321559 := by
      obtain ⟨h1, h2⟩ := log_series_mem (6/5 : ℝ) 14 (by norm_num [abs_of_neg])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_neg]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_neg]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem exLog2_bd14 : (-1.6589634 : ℝ) ≤ log2 (19/60 : ℝ) ∧ log2 (19/60 : ℝ) ≤ -1.6589627 := by
    have hx : Real.log (19/60 : ℝ) = -2 * Real.log 2 + Real.log (19/15 : ℝ) := by
      rw [show (19/60 : ℝ) = (19/15 : ℝ) / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hy : (0.236388776 : ℝ) ≤ Real.log (19/15 : ℝ) ∧ Real.log (19/15 : ℝ) ≤ 0.236388781 := by
      obtain ⟨h1, h2⟩ := log_series_mem (19/15 : ℝ) 17 (by norm_num [abs_of_neg])
      constructor
      · refine le_trans ?_ h1; norm_num [Finset.sum_range_succ, abs_of_neg]
      · refine le_trans h2 ?_; norm_num [Finset.sum_range_succ, abs_of_neg]
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have hl2 : (0 : ℝ) < Real.log 2 := by linarith
    unfold log2
    constructor
    · rw [le_div_iff₀ hl2]; linarith [hy.1, hy.2]
    · rw [div_le_iff₀ hl2]; linarith [hy.1, hy.2]

theorem ex_joint_pos : ∀ ij, 0 < (exW.joint exQ).pmf ij := by
  rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [DMC.joint, exQ, exW]

theorem ex_not_ribbon : ¬ inNairRibbon (exW.joint exQ) (127/100) 4 := by
  rintro ⟨-, -, h⟩
  have key := h exR (fun ij hij => absurd hij (ex_joint_pos ij).ne')
  rw [exKL_fst, exKL_snd, exKL_joint] at key
  linarith [exLog2_bd0.1, exLog2_bd1.1, exLog2_bd2.1, exLog2_bd3.1, exLog2_bd4.1, exLog2_bd5.1,
    exLog2_bd6.2, exLog2_bd7.2, exLog2_bd8.2, exLog2_bd9.2, exLog2_bd10.2, exLog2_bd11.2, exLog2_bd12.2,
    exLog2_bd13.2, exLog2_bd14.2]

noncomputable def gSym (w : ℝ) : ℝ := (1 + w) * Real.log (1 + w) + (1 - w) * Real.log (1 - w)

theorem log_one_sub_near_sq (x : ℝ) (hx : |x| < 1) :
    |Real.log (1 - x) + x + x ^ 2 / 2| ≤ |x| ^ 3 / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  convert h using 2; ring

theorem gSym_near (w : ℝ) (h0 : 0 < w) (h1 : w < 1) :
    |gSym w - w ^ 2| ≤ 2 * (w ^ 3 / (1 - w)) := by
  have e1 := log_one_sub_near_sq (-w) (by rw [abs_neg, abs_of_pos h0]; exact h1)
  have e2 := log_one_sub_near_sq w (by rw [abs_of_pos h0]; exact h1)
  rw [abs_neg, abs_of_pos h0, sub_neg_eq_add] at e1
  rw [abs_of_pos h0] at e2
  set E := w ^ 3 / (1 - w)
  have hE : 0 ≤ E := div_nonneg (by positivity) (by linarith)
  have hg : gSym w - w ^ 2 = (1 + w) * (Real.log (1 + w) - w + w ^ 2 / 2) +
      (1 - w) * (Real.log (1 - w) + w + w ^ 2 / 2) := by unfold gSym; ring
  rw [hg]
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have hA : (1 + w) * (Real.log (1 + w) - w + w ^ 2 / 2) ≤ (1 + w) * E :=
    mul_le_mul_of_nonneg_left (by have := a1.2; ring_nf at this ⊢; linarith) (by linarith)
  have hA' : -((1 + w) * E) ≤ (1 + w) * (Real.log (1 + w) - w + w ^ 2 / 2) := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by have := a1.1; ring_nf at this ⊢; linarith) (by linarith)
  have hB : (1 - w) * (Real.log (1 - w) + w + w ^ 2 / 2) ≤ (1 - w) * E :=
    mul_le_mul_of_nonneg_left a2.2 (by linarith)
  have hB' : -((1 - w) * E) ≤ (1 - w) * (Real.log (1 - w) + w + w ^ 2 / 2) := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left a2.1 (by linarith)
  rw [abs_le]; constructor <;> nlinarith


/-- The tilted inputs `P_z = ((1+z)/4, (1-z)/4, 1/2)`, `|z| ≤ 1`. -/
noncomputable def Pz (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : ProbDist (Fin 3) where
  pmf := ![(1 + z) / 4, (1 - z) / 4, 1 / 2]
  nonneg := by intro a; fin_cases a <;> simp <;> linarith
  sum_one := by simp [Fin.sum_univ_three]; ring

theorem kl_Pz (z : ℝ) (h0 : 0 < z) (h1 : z < 1) :
    klDivergence (Pz z h0.le h1.le) exQ = gSym z / (4 * Real.log 2) := by
  have ha : ¬ ((1 + z) / 4 ≤ 0) := by intro h; linarith
  have hb : ¬ ((1 - z) / 4 ≤ 0) := by intro h; linarith
  have p0 : (Pz z h0.le h1.le).pmf 0 = (1 + z) / 4 := rfl
  have p1 : (Pz z h0.le h1.le).pmf 1 = (1 - z) / 4 := rfl
  have p2 : (Pz z h0.le h1.le).pmf 2 = 1 / 2 := rfl
  have q0 : exQ.pmf 0 = 1 / 4 := rfl
  have q1 : exQ.pmf 1 = 1 / 4 := rfl
  have q2 : exQ.pmf 2 = 1 / 2 := rfl
  unfold klDivergence
  rw [Fin.sum_univ_three, p0, p1, p2, q0, q1, q2, if_neg ha, if_neg hb,
    if_neg (by norm_num : ¬ ((1 / 2 : ℝ) ≤ 0)), show (1 + z) / 4 / (1 / 4) = 1 + z by ring,
    show (1 - z) / 4 / (1 / 4) = 1 - z by ring, show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num]
  unfold log2 gSym
  rw [Real.log_one]
  ring

theorem out_Pz (z : ℝ) (h0 : 0 < z) (h1 : z < 1) :
    ∀ y, (exW.joint (Pz z h0.le h1.le)).snd.pmf y =
      (Pz (3 / 10 * z) (by positivity) (by linarith)).pmf y := by
  obtain ⟨e0, e1, e2⟩ := ex_out (Pz z h0.le h1.le)
  intro y; fin_cases y
  · rw [show ((⟨0, by decide⟩ : Fin 3)) = 0 from rfl, e0]; simp [Pz]; ring
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, e1]; simp [Pz]; ring
  · rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, e2]; simp [Pz]; ring

theorem ratio_Pz (z : ℝ) (h0 : 0 < z) (h1 : z ≤ 1 / 10) :
    9 / 100 - 3 / 10 * z ≤
      klDivergence (exW.joint (Pz z h0.le (by linarith))).snd (exW.joint exQ).snd /
        klDivergence (Pz z h0.le (by linarith)) exQ := by
  have hz1 : z < 1 := by linarith
  rw [kl_congr (out_Pz z h0 hz1) ex_outQ, kl_Pz z h0 hz1,
    kl_Pz (3 / 10 * z) (by positivity) (by linarith)]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have gA := abs_le.1 (gSym_near z h0 hz1)
  have gB := abs_le.1 (gSym_near (3 / 10 * z) (by positivity) (by linarith))
  have hE1 : z ^ 3 / (1 - z) ≤ 10 / 9 * z ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos h0 3]
  have hE2 : (3 / 10 * z) ^ 3 / (1 - 3 / 10 * z) ≤ 10 / 9 * (3 / 10 * z) ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos h0 3]
  have gpos : 0 < gSym z := by nlinarith [pow_pos h0 3]
  rw [div_div_div_cancel_right₀ (by positivity), le_div_iff₀ gpos]
  nlinarith [pow_pos h0 3, pow_pos h0 4, mul_pos h0 h0]

theorem sdpiKLAt_ex_ge : 9 / 100 ≤ sdpiKLAt exQ exW := by
  have hbdd : BddAbove { r : ℝ | ∃ (P : ProbDist (Fin 3)),
      AbsCont P exQ ∧ klDivergence P exQ > 0 ∧
      r = klDivergence (exW.joint P).snd (exW.joint exQ).snd / klDivergence P exQ } := by
    refine ⟨1, ?_⟩
    rintro r ⟨P, hPQ, hpos, rfl⟩
    rw [div_le_one hpos]
    exact InfoTheory.Bridge.klDivergence_channel_le _ P _ hPQ
  by_contra hlt
  rw [not_le] at hlt
  set c := sdpiKLAt exQ exW
  set z := min (1 / 10) (9 / 100 - c) with hz
  have hz0 : 0 < z := lt_min (by norm_num) (by linarith)
  have hz1 : z ≤ 1 / 10 := min_le_left _ _
  have hz2 : z ≤ 9 / 100 - c := min_le_right _ _
  have hz1' : z ≤ 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hklpos : 0 < klDivergence (Pz z hz0.le hz1') exQ := by
    rw [kl_Pz z hz0 (by linarith)]
    have := abs_le.1 (gSym_near z hz0 (by linarith))
    have hE : z ^ 3 / (1 - z) ≤ 10 / 9 * z ^ 3 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hz0 3]
    apply div_pos _ (by positivity)
    nlinarith [pow_pos hz0 3]
  have hmem := le_csSup hbdd ⟨Pz z hz0.le hz1', fun a h => absurd h (exQ_pos a).ne', hklpos, rfl⟩
  have hr := ratio_Pz z hz0 hz1
  change _ ≤ c at hmem
  linarith


/-- The KL constant is bounded by `9/100` as soon as the single global inequality
    `D(PW ‖ Q) ≤ (9/100) D(P ‖ Q)` holds for every input `P` (claim 2 of the 2026-11-27
    counterexample attempt; proved below as `kl_ex_global`). -/
theorem sdpiKLAt_ex_le_of (h : ∀ P : ProbDist (Fin 3),
    klDivergence (exW.joint P).snd (exW.joint exQ).snd ≤ 9 / 100 * klDivergence P exQ) :
    sdpiKLAt exQ exW ≤ 9 / 100 := by
  apply Real.sSup_le _ (by norm_num)
  rintro r ⟨P, _, hP, rfl⟩
  rw [div_le_iff₀ hP]; exact h P

/-- **Reduction.** The frozen `Statement` is refuted by the reversible 3-letter source
    `(exQ, exW)` at `(p, q) = (127/100, 4)` *provided* `s_KL(exQ, exW) ≤ 9/100`. Everything else
    (`s_{χ²} = 9/100`, `s_KL ≥ 9/100`, reversibility, the ribbon violation) is proved above;
    the hypothesis is `sdpiKLAt_ex_le` below. -/
theorem not_statement_of_sdpiKLAt_ex_le (h : sdpiKLAt exQ exW ≤ 9 / 100) : ¬ Statement := by
  intro hS
  have heq : sdpiKLAt exQ exW = sdpiChiSqAt exQ exW := by
    rw [sdpiChiSqAt_ex]; exact le_antisymm h sdpiKLAt_ex_ge
  exact ex_not_ribbon (hS 3 3 exQ exQ exW exW (by norm_num) (by norm_num) exQ_pos exQ_pos
    ex_reversible heq heq (127 / 100) 4 (by norm_num) (by norm_num)
    (by rw [sdpiChiSqAt_ex]; norm_num))

/-! ### The global inequality `D(P exW ‖ exQ) ≤ (9/100) D(P ‖ exQ)`

Grouping `{0, 1} | {2}` writes `D(P ‖ exQ) = (g(x) + s·g(y)) / (2 ln 2)` with `s = P₀ + P₁`,
`x = 2s - 1`, `y = (P₀ - P₁)/s`, `g = gSym`, and `exW` maps `(x, y)` to
`(x/5, 3(1+x)y/(2(5+x)))`. The even power series `g(z) = ∑ z^(2k+2)/((2k+1)(k+1))` gives a
lower bound on `g(x), g(y)` and an upper bound on the two output terms; the remainder is the
polynomial inequality `Gpoly ≥ 0` on `[-1, 1] × [0, 1]` (with `t = y²`), certified by an
explicit nonnegative combination of products of `X, 1 - X, t, 1 - t` and squares. -/

theorem gSym_hasSum {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ => z ^ (2 * k + 2) / ((2 * k + 1) * (k + 1))) (gSym z) := by
  have h1 := Real.hasSum_log_sub_log_of_abs_lt_one hz
  have hz2 : |z ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hz (by norm_num)
  have h2 := Real.hasSum_pow_div_log_of_abs_lt_one hz2
  have hlog : Real.log (1 + z) + Real.log (1 - z) = Real.log (1 - z ^ 2) := by
    have := abs_lt.1 hz
    rw [← Real.log_mul (by linarith) (by linarith)]; ring_nf
  have h3 := (h1.mul_left z).sub h2
  have hval : z * (Real.log (1 + z) - Real.log (1 - z)) - -Real.log (1 - z ^ 2) = gSym z := by
    unfold gSym; rw [← hlog]; ring
  rw [hval] at h3
  convert h3 using 1
  funext k
  have hk : (0:ℝ) < 2 * k + 1 := by positivity
  have hk' : (0:ℝ) < k + 1 := by positivity
  field_simp
  ring

theorem gSym_term_nonneg (z : ℝ) (k : ℕ) : 0 ≤ z ^ (2 * k + 2) / ((2 * k + 1) * (k + 1)) := by
  rw [show z ^ (2 * k + 2) = (z ^ (k + 1)) ^ 2 by ring]; positivity

/-- Tail bound: `g(z) ≤ ∑_{k<n} a_k z^(2k+2) + a_n z^(2n+2)/(1 - z²)`. -/
theorem gSym_le_partial {z : ℝ} (hz : |z| < 1) (n : ℕ) :
    gSym z ≤ ∑ k ∈ Finset.range n, z ^ (2 * k + 2) / ((2 * k + 1) * (k + 1)) +
      z ^ (2 * n + 2) / ((2 * n + 1) * (n + 1)) / (1 - z ^ 2) := by
  have hs := gSym_hasSum hz
  have htail := (hasSum_nat_add_iff' n).2 hs
  have hz2 : z ^ 2 < 1 := by
    rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hz (by norm_num)
  have hz20 : 0 ≤ z ^ 2 := sq_nonneg z
  have hgeo := (hasSum_geometric_of_lt_one hz20 hz2).mul_left
    (z ^ (2 * n + 2) / ((2 * n + 1) * (n + 1)))
  have hle := hasSum_le (fun k => ?_) htail hgeo
  · rw [div_eq_mul_inv _ (1 - z ^ 2)]; linarith
  · push_cast
    have e : z ^ (2 * (k + n) + 2) = z ^ (2 * n + 2) * (z ^ 2) ^ k := by ring
    rw [e, mul_comm (z ^ (2 * n + 2) / _), ← mul_div_assoc, mul_comm ((z ^ 2) ^ k)]
    apply div_le_div_of_nonneg_left
    · rw [show z ^ (2 * n + 2) = (z ^ (n + 1)) ^ 2 by ring]; positivity
    · positivity
    · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith

/-- Lower bound `g(z) ≥ z² + z⁴/6 + z⁶/15 + z⁸/28` on the closed interval `|z| ≤ 1`. -/
theorem gSym_ge4 {z : ℝ} (hz : |z| ≤ 1) :
    z ^ 2 + z ^ 4 / 6 + z ^ 6 / 15 + z ^ 8 / 28 ≤ gSym z := by
  rcases lt_or_eq_of_le hz with h | h
  · have := sum_le_hasSum (Finset.range 4) (fun k _ => gSym_term_nonneg z k) (gSym_hasSum h)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    norm_num at this
    linarith
  · have l2 := Real.log_two_gt_d9
    rcases (abs_eq zero_le_one).1 h with rfl | rfl
    · unfold gSym; norm_num; linarith
    · unfold gSym; norm_num; linarith

theorem box_mono (X t : ℝ) (hX : 0 ≤ X) (hX1 : X ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) (B : ℝ)
    (hB : 0 ≤ B) (a b c d : ℕ) : 0 ≤ B * X ^ a * (1 - X) ^ b * t ^ c * (1 - t) ^ d := by
  have h1 : 0 ≤ 1 - X := by linarith
  have h2 : 0 ≤ 1 - t := by linarith
  positivity

/-- The polynomial `(5 + x)³ · E / 2` to which the global inequality reduces. -/
noncomputable def Gpoly (x t : ℝ) : ℝ :=
  -t^5*x^4/230400 - t^5*x^3/14400 - t^5*x^2/2560 - t^5*x/1152 - 5*t^5/9216 + 561*t^4*x^4/716800 +
    561*t^4*x^3/44800 + 5049*t^4*x^2/71680 + 561*t^4*x/3584 + 2805*t^4/28672 + 43*t^3*x^4/32000 +
    43*t^3*x^3/2000 + 387*t^3*x^2/3200 + 43*t^3*x/160 + 43*t^3/256 - 123*t^2*x^4/3200 -
    87*t^2*x^3/800 + 27*t^2*x^2/320 + 93*t^2*x/160 + 273*t^2/640 - 9*t*x^4/100 - 99*t*x^3/100 -
    63*t*x^2/20 - 9*t*x/4 - x^7/7200 - x^6/480 + 7*x^5/480 + 103*x^4/288 + 15*x^3/8 + 25*x^2/8

/-- `Gpoly ≥ 0` for `x ∈ [0, 1]`: an exact nonnegative combination (found by LP, checked by
    `ring`) of `X², t², X·t, (X - κt)²` times products of `X, 1 - X, t, 1 - t`. -/
theorem Gpoly_pos (X t : ℝ) (hX : 0 ≤ X) (hX1 : X ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Gpoly X t := by
  unfold Gpoly
  linear_combination
    (175065147828425868393967/1276798339838070000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 0 0 1 3 +
    (2114390662260885342109/1094398577004060000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 0 0 1 4 +
    (13613304776273114681519/1094398577004060000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 0 1 1 4 +
    (5681818328612951169793837/191519750975710500000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 1 0 4 0 +
    (2450508698387980290767/1094398577004060000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 1 0 5 0 +
    (3499329967529317040123/136191822916060800000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 2 0 1 3 +
    (3605919828935441633873/408575468748182400000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 2 0 2 3 +
    (3604146497907888758873/408575468748182400000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 2 0 5 0 +
    (43744555562108795942188451/598499221799095312500000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 0 2 0 +
    (2490565490284892768035784159/17099977765688437500000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 0 3 0 +
    (35439935375408683092401/1139998517712562500000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 2 3 0 +
    (28871865043500773153/2849996294281406250000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 3 0 3 +
    (5854632159830200177169779/63839916991903500000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 3 2 0 +
    (4923740194280765799871823/18239976283401000000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 1/5 * t) ^ 2) (sq_nonneg _) 0 0 0 2 +
    (14581/6750000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 7/25 * t) ^ 2) (sq_nonneg _) 3 0 0 1 +
    (4034370399476251611390677/1823997628340100000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 9/25 * t) ^ 2) (sq_nonneg _) 0 0 0 1 +
    (141848781298001610132283/284999629428140625000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 2/5 * t) ^ 2) (sq_nonneg _) 0 0 0 1 +
    (17/21600 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 2/5 * t) ^ 2) (sq_nonneg _) 4 1 0 0 +
    (4237683341469525816281/5699992588562812500000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 11/25 * t) ^ 2) (sq_nonneg _) 1 0 0 1 +
    (49599029010325796058479/408575468748182400000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 11/25 * t) ^ 2) (sq_nonneg _) 2 0 0 1 +
    (1/10800 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 11/25 * t) ^ 2) (sq_nonneg _) 4 1 0 0 +
    (1/1350 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 12/25 * t) ^ 2) (sq_nonneg _) 1 4 0 0 +
    (530831938702548007551059/3647995256680200000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 13/25 * t) ^ 2) (sq_nonneg _) 0 0 0 0 +
    (126596477066818242280999813/127679833983807000000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 14/25 * t) ^ 2) (sq_nonneg _) 0 0 1 0 +
    (16012558757491993460476561/18239976283401000000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 14/25 * t) ^ 2) (sq_nonneg _) 0 0 1 1 +
    (370554326064600028891553987/766079003902842000000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 14/25 * t) ^ 2) (sq_nonneg _) 0 0 2 1 +
    (44954146239784375153/911998814170050000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 14/25 * t) ^ 2) (sq_nonneg _) 0 2 2 1 +
    (6445580545353478871219/5699992588562812500000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 14/25 * t) ^ 2) (sq_nonneg _) 1 0 0 0 +
    (2111131134412551611178283/15321580078056840000000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 14/25 * t) ^ 2) (sq_nonneg _) 1 0 1 1 +
    (10859337960167466660169/45397274305353600000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 14/25 * t) ^ 2) (sq_nonneg _) 2 0 0 0 +
    (1369642817350810389397/68095911458030400000000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 14/25 * t) ^ 2) (sq_nonneg _) 2 0 1 1 +
    (107713/13500000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 14/25 * t) ^ 2) (sq_nonneg _) 3 0 0 0 +
    (181/6750000 : ℝ) *
      box_mono X t hX hX1 ht ht1 ((X - 14/25 * t) ^ 2) (sq_nonneg _) 3 0 1 1

/-- `Gpoly ≥ 0` for `x ∈ [-1, 0]` (`x = -X`), certified the same way. -/
theorem Gpoly_neg (X t : ℝ) (hX : 0 ≤ X) (hX1 : X ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Gpoly (-X) t := by
  unfold Gpoly
  linear_combination
    (2135247586111/1465390080000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 0 0 0 1 +
    (26644199/208152000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 0 0 0 2 +
    (985581885763/1099042560000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 0 1 0 0 +
    (468047255191/1465390080000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 0 1 0 1 +
    (25778233/120960000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 0 2 0 0 +
    (330181/3584000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 0 2 0 1 +
    (133/7200 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 0 3 0 0 +
    (14262587/2483712000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 1 0 0 4 +
    (124789/506880000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 1 0 0 5 +
    (7621/17920000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 1 1 0 5 +
    (7/10800 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 1 4 0 0 +
    (18899/1612800 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 2 1 2 0 +
    (571531/29307801600 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 2 3 2 3 +
    (1432231/488463360000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 2 3 5 0 +
    (571531/9769267200 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 4 0 2 3 +
    (1432231/162821120000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 4 0 5 0 +
    (11/21600 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X ^ 2) (sq_nonneg X) 4 1 0 0 +
    (579890057/293078016000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 0 2 0 +
    (623618635411/1465390080000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 1 0 0 +
    (33421/56320000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 1 0 3 +
    (19681210349/488463360000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 1 1 0 +
    (171626187/2907520000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 1 2 0 +
    (12088483/92512000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 2 1 0 +
    (1992277559/97692672000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 2 2 0 +
    (66750407/4967424000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 3 2 0 +
    (24932099/146539008000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 4 0 3 +
    (615235273/1465390080000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 4 3 0 +
    (571531/2442316800 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 5 0 3 +
    (1432231/40705280000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 0 5 3 0 +
    (18899/1612800 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 1 4 0 0 +
    (571531/29307801600 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 1 6 0 3 +
    (1432231/488463360000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (t ^ 2) (sq_nonneg t) 1 6 3 0 +
    (582171524509/366347520000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X * t) (mul_nonneg hX ht) 0 0 0 0 +
    (10255038173/73269504000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X * t) (mul_nonneg hX ht) 0 0 0 1 +
    (41574901/5233536000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X * t) (mul_nonneg hX ht) 0 0 0 3 +
    (104989/354816000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X * t) (mul_nonneg hX ht) 0 0 0 4 +
    (375633120827/732695040000 : ℝ) *
      box_mono X t hX hX1 ht ht1 (X * t) (mul_nonneg hX ht) 0 2 0 0

theorem Gpoly_nonneg (x t : ℝ) (hx : |x| ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Gpoly x t := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  rcases le_total 0 x with h | h
  · exact Gpoly_pos x t h hx2 ht ht1
  · have := Gpoly_neg (-x) t (by linarith) (by linarith) ht ht1
    rwa [neg_neg] at this

/-- The polynomial inequality in the original variables (`t = y²`). -/
theorem poly_step (x t : ℝ) (hx : |x| ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ 9 / 100 * (x ^ 2 + (1 + x) / 2 * (t + t ^ 2 / 6 + t ^ 3 / 15 + t ^ 4 / 28)) -
      (x ^ 2 / 25 + x ^ 4 / 3600) - 9 / 40 * (1 + x) ^ 2 * t / (5 + x) -
      9 / 40 * (1 + x) ^ 2 * t / (5 + x) * (9 / 4 * (1 + x) ^ 2 * t / (5 + x) ^ 2) / 6 -
      3 / 20 * ((1 + x) / 2) * t * (t ^ 2 / 240 + t ^ 3 / 1792 + t ^ 4 / 8640) := by
  have h5 : 0 < 5 + x := by linarith [(abs_le.1 hx).1]
  have hE : 9 / 100 * (x ^ 2 + (1 + x) / 2 * (t + t ^ 2 / 6 + t ^ 3 / 15 + t ^ 4 / 28)) -
      (x ^ 2 / 25 + x ^ 4 / 3600) - 9 / 40 * (1 + x) ^ 2 * t / (5 + x) -
      9 / 40 * (1 + x) ^ 2 * t / (5 + x) * (9 / 4 * (1 + x) ^ 2 * t / (5 + x) ^ 2) / 6 -
      3 / 20 * ((1 + x) / 2) * t * (t ^ 2 / 240 + t ^ 3 / 1792 + t ^ 4 / 8640) =
      2 * Gpoly x t / (5 + x) ^ 3 := by
    unfold Gpoly; field_simp; ring
  rw [hE]
  have := Gpoly_nonneg x t hx ht0 ht1
  positivity

/-- Upper bound on the input-side binary term `g(x/5)`. -/
theorem gSym_x5_le (x : ℝ) (hx : |x| ≤ 1) : gSym (x / 5) ≤ x ^ 2 / 25 + x ^ 4 / 3600 := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have hx5 : |x / 5| < 1 := by rw [abs_div]; norm_num; linarith
  have := gSym_le_partial hx5 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  norm_num at this
  have hd : 0 < 1 - (x / 5) ^ 2 := by nlinarith
  have hq : (x / 5) ^ 4 / 6 / (1 - (x / 5) ^ 2) ≤ x ^ 4 / 3600 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    rw [div_le_iff₀ hd]; nlinarith [mul_le_mul_of_nonneg_left hx2 (pow_two_nonneg (x ^ 2))]
  nlinarith

/-- Upper bound on the output-side conditional term `s'·g(u)`, `u = 3(1+x)y/(2(5+x))`. -/
theorem gSym_out_le (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (5 + x) / 10 * gSym (3 * (1 + x) * y / (2 * (5 + x))) ≤
      9 / 40 * (1 + x) ^ 2 * y ^ 2 / (5 + x) +
      9 / 40 * (1 + x) ^ 2 * y ^ 2 / (5 + x) * (9 / 4 * (1 + x) ^ 2 * y ^ 2 / (5 + x) ^ 2) / 6 +
      3 / 20 * ((1 + x) / 2) * y ^ 2 *
        ((y ^ 2) ^ 2 / 240 + (y ^ 2) ^ 3 / 1792 + (y ^ 2) ^ 4 / 8640) := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have h5 : 0 < 5 + x := by linarith
  have hs0 : 0 ≤ 1 + x := by linarith
  generalize hu' : 3 * (1 + x) * y / (2 * (5 + x)) = u
  generalize ht' : y ^ 2 = t
  have ht0 : 0 ≤ t := ht' ▸ sq_nonneg y
  have ht1 : t ≤ 1 := by
    rw [← ht', ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hy
  obtain ⟨U, hUdef⟩ : ∃ U, U = u ^ 2 := ⟨_, rfl⟩
  have hU : U = 9 / 4 * (1 + x) ^ 2 * t / (5 + x) ^ 2 := by
    rw [hUdef, ← hu', ← ht']; field_simp; ring
  have hU0 : 0 ≤ U := hUdef ▸ sq_nonneg u
  have h3 : (3 * (1 + x)) ^ 2 ≤ (5 + x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hUle : U ≤ t / 4 := by
    rw [hU, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right h3 ht0]
  have hUlt : |u| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, ← hUdef]; linarith
  have hV : (5 + x) / 10 * U = 9 / 40 * (1 + x) ^ 2 * t / (5 + x) := by
    rw [hU]; field_simp; ring
  rw [← hU, ← hV]
  obtain ⟨V, hVdef⟩ : ∃ V, V = (5 + x) / 10 * U := ⟨_, rfl⟩
  rw [← hVdef]
  have hV0 : 0 ≤ V := by rw [hVdef]; positivity
  have hVle : V ≤ 3 / 20 * ((1 + x) / 2) * t := by
    rw [hVdef, hV, div_le_iff₀ h5]
    have : 0 ≤ (1 + x) * t := mul_nonneg hs0 ht0
    nlinarith
  have gu : gSym u ≤ U + U ^ 2 / 6 + U ^ 3 / 15 + U ^ 4 / 28 + U ^ 5 / 45 / (1 - U) := by
    have := gSym_le_partial hUlt 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    norm_num at this
    rw [hUdef]; ring_nf; ring_nf at this; linarith
  have gu' : U ^ 5 / 45 / (1 - U) ≤ 4 / 135 * U ^ 5 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hU0 5]
  have hW : U ^ 2 / 15 + U ^ 3 / 28 + 4 / 135 * U ^ 4 ≤
      t ^ 2 / 240 + t ^ 3 / 1792 + t ^ 4 / 8640 := by
    have a2 : U ^ 2 ≤ (t / 4) ^ 2 := pow_le_pow_left₀ hU0 hUle 2
    have a3 : U ^ 3 ≤ (t / 4) ^ 3 := pow_le_pow_left₀ hU0 hUle 3
    have a4 : U ^ 4 ≤ (t / 4) ^ 4 := pow_le_pow_left₀ hU0 hUle 4
    have b2 : (t / 4) ^ 2 = t ^ 2 / 16 := by ring
    have b3 : (t / 4) ^ 3 = t ^ 3 / 64 := by ring
    have b4 : (t / 4) ^ 4 = t ^ 4 / 256 := by ring
    linarith
  have hW0 : 0 ≤ U ^ 2 / 15 + U ^ 3 / 28 + 4 / 135 * U ^ 4 := by positivity
  have e1 : (5 + x) / 10 * gSym u ≤ (5 + x) / 10 * (U + U ^ 2 / 6 + U ^ 3 / 15 + U ^ 4 / 28 +
      4 / 135 * U ^ 5) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e2 : (5 + x) / 10 * (U + U ^ 2 / 6 + U ^ 3 / 15 + U ^ 4 / 28 + 4 / 135 * U ^ 5) =
      V + V * U / 6 + V * (U ^ 2 / 15 + U ^ 3 / 28 + 4 / 135 * U ^ 4) := by
    rw [hVdef]; ring
  have e3 : V * (U ^ 2 / 15 + U ^ 3 / 28 + 4 / 135 * U ^ 4) ≤
      3 / 20 * ((1 + x) / 2) * t * (t ^ 2 / 240 + t ^ 3 / 1792 + t ^ 4 / 8640) :=
    mul_le_mul hVle hW hW0 (by positivity)
  linarith

/-- The two-variable analytic inequality behind `s_KL(exQ, exW) ≤ 9/100`. -/
theorem core_ineq (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    gSym (x / 5) + (5 + x) / 10 * gSym (3 * (1 + x) * y / (2 * (5 + x))) ≤
      9 / 100 * (gSym x + (1 + x) / 2 * gSym y) := by
  have hs0 : 0 ≤ (1 + x) / 2 := div_nonneg (by linarith [(abs_le.1 hx).1]) (by norm_num)
  have ht0 : 0 ≤ y ^ 2 := sq_nonneg y
  have ht1 : y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hy
  have gx : x ^ 2 ≤ gSym x := by
    have := gSym_ge4 hx
    nlinarith [pow_two_nonneg (x ^ 2), pow_two_nonneg (x ^ 3), pow_two_nonneg (x ^ 4)]
  have gy : y ^ 2 + (y ^ 2) ^ 2 / 6 + (y ^ 2) ^ 3 / 15 + (y ^ 2) ^ 4 / 28 ≤ gSym y := by
    have := gSym_ge4 hy
    ring_nf; ring_nf at this; linarith
  have gin := mul_le_mul_of_nonneg_left gy hs0
  have h1 := gSym_x5_le x hx
  have h2 := gSym_out_le x y hx hy
  have h3 := poly_step x (y ^ 2) hx ht0 ht1
  linarith

/-! #### KL divergence to `exQ` via the grouping `{0, 1} | {2}` -/

theorem kl_term_nat (p q : ℝ) (hp : 0 ≤ p) :
    (if p ≤ 0 then 0 else p * log2 (p / q)) = p * Real.log (p / q) / Real.log 2 := by
  split_ifs with h
  · have : p = 0 := le_antisymm h hp
    subst this; simp
  · unfold log2; ring

theorem mul_log_mul' (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
    u * Real.log (v * u) = u * Real.log v + u * Real.log u := by
  rcases hu.eq_or_lt with rfl | h
  · simp
  · rw [Real.log_mul hv.ne' h.ne']; ring

theorem kl_exQ_nat (P : ProbDist (Fin 3)) :
    klDivergence P exQ * Real.log 2 = P.pmf 0 * Real.log (P.pmf 0 / (1 / 4)) +
      P.pmf 1 * Real.log (P.pmf 1 / (1 / 4)) + P.pmf 2 * Real.log (P.pmf 2 / (1 / 2)) := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold klDivergence
  rw [Fin.sum_univ_three, kl_term_nat _ _ (P.nonneg 0), kl_term_nat _ _ (P.nonneg 1),
    kl_term_nat _ _ (P.nonneg 2)]
  have q0 : exQ.pmf 0 = 1 / 4 := rfl
  have q1 : exQ.pmf 1 = 1 / 4 := rfl
  have q2 : exQ.pmf 2 = 1 / 2 := rfl
  rw [q0, q1, q2]
  field_simp

/-- Grouping identity (in nats): with `s = a + b`, `D((a, b, c) ‖ (1/4, 1/4, 1/2))` equals
    `(g(2s - 1) + s·g((a - b)/s)) / 2`. -/
theorem group_id (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    a * Real.log (a / (1 / 4)) + b * Real.log (b / (1 / 4)) + c * Real.log (c / (1 / 2)) =
      (gSym (2 * (a + b) - 1) + (a + b) * gSym ((a - b) / (a + b))) / 2 := by
  rcases (add_nonneg ha hb).eq_or_lt with hs | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc1 : c = 1 := by linarith
    subst ha0 hb0 hc1
    unfold gSym; norm_num
  · obtain ⟨s, hsdef⟩ : ∃ s, s = a + b := ⟨_, rfl⟩
    rw [← hsdef]
    rw [← hsdef] at hs
    obtain ⟨y, hydef⟩ : ∃ y, y = (a - b) / s := ⟨_, rfl⟩
    rw [← hydef]
    have ha' : a = s * (1 + y) / 2 := by rw [hydef]; field_simp; linarith
    have hb' : b = s * (1 - y) / 2 := by rw [hydef]; field_simp; linarith
    have hc' : c = 1 - s := by linarith
    have h1y : 0 ≤ 1 + y := by
      have : 1 + y = 2 * a / s := by rw [ha']; field_simp
      rw [this]; positivity
    have h1y' : 0 ≤ 1 - y := by
      have : 1 - y = 2 * b / s := by rw [hb']; field_simp
      rw [this]; positivity
    have hc0 : 0 ≤ 1 - s := by linarith
    have e1 : a * Real.log (a / (1 / 4)) =
        s / 2 * ((1 + y) * Real.log (2 * s)) + s / 2 * ((1 + y) * Real.log (1 + y)) := by
      rw [ha', show s * (1 + y) / 2 / (1 / 4) = (2 * s) * (1 + y) by ring]
      have := mul_log_mul' (1 + y) (2 * s) h1y (by positivity)
      calc _ = s / 2 * ((1 + y) * Real.log (2 * s * (1 + y))) := by ring
        _ = _ := by rw [this]; ring
    have e2 : b * Real.log (b / (1 / 4)) =
        s / 2 * ((1 - y) * Real.log (2 * s)) + s / 2 * ((1 - y) * Real.log (1 - y)) := by
      rw [hb', show s * (1 - y) / 2 / (1 / 4) = (2 * s) * (1 - y) by ring]
      have := mul_log_mul' (1 - y) (2 * s) h1y' (by positivity)
      calc _ = s / 2 * ((1 - y) * Real.log (2 * s * (1 - y))) := by ring
        _ = _ := by rw [this]; ring
    have e3 : c * Real.log (c / (1 / 2)) = (1 - s) * Real.log (2 * (1 - s)) := by
      rw [hc', show (1 - s) / (1 / 2) = 2 * (1 - s) by ring]
    rw [e1, e2, e3]
    unfold gSym
    rw [show 1 + (2 * s - 1) = 2 * s by ring, show 1 - (2 * s - 1) = 2 * (1 - s) by ring]
    ring

/-- **The global inequality** `D(P exW ‖ exQ W) ≤ (9/100) D(P ‖ exQ)` for every input `P`. -/
theorem kl_ex_global (P : ProbDist (Fin 3)) :
    klDivergence (exW.joint P).snd (exW.joint exQ).snd ≤ 9 / 100 * klDivergence P exQ := by
  rw [kl_congr (fun _ => rfl) ex_outQ]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  suffices hs : klDivergence (exW.joint P).snd exQ * Real.log 2 ≤
      9 / 100 * (klDivergence P exQ * Real.log 2) by
    rw [← mul_assoc] at hs; exact le_of_mul_le_mul_right hs hl2
  rw [kl_exQ_nat, kl_exQ_nat]
  obtain ⟨e0, e1, e2⟩ := ex_out P
  rw [e0, e1, e2]
  have ha := P.nonneg 0
  have hb := P.nonneg 1
  have hc := P.nonneg 2
  have hsum := P.sum_one
  rw [Fin.sum_univ_three] at hsum
  generalize P.pmf 0 = a at *
  generalize P.pmf 1 = b at *
  generalize P.pmf 2 = c at *
  rw [group_id a b c ha hb hc hsum, group_id _ _ _ (by positivity) (by positivity)
    (by positivity) (by linarith)]
  -- coordinates
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * (a + b) - 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (a - b) / (a + b) := ⟨_, rfl⟩
  have hsy : a - b = (a + b) * y := by
    rcases (add_nonneg ha hb).eq_or_lt with hs | hs
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      subst ha0 hb0; simp
    · rw [hy]; field_simp
  have hxabs : |x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hyabs : |y| ≤ 1 := by
    rw [hy, abs_div]
    rcases (add_nonneg ha hb).eq_or_lt with hs | hs
    · rw [← hs]; simp
    · rw [abs_of_pos hs, div_le_one hs]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hc' : c = 1 - a - b := by linarith
  have hS : a * (9 / 20) + b * (3 / 20) + c * (1 / 5) +
      (a * (3 / 20) + b * (9 / 20) + c * (1 / 5)) = (5 + x) / 10 := by rw [hx, hc']; ring
  have hX' : 2 * (a * (9 / 20) + b * (3 / 20) + c * (1 / 5) +
      (a * (3 / 20) + b * (9 / 20) + c * (1 / 5))) - 1 = x / 5 := by rw [hS]; ring
  have hY' : (a * (9 / 20) + b * (3 / 20) + c * (1 / 5) -
      (a * (3 / 20) + b * (9 / 20) + c * (1 / 5))) /
      (a * (9 / 20) + b * (3 / 20) + c * (1 / 5) + (a * (3 / 20) + b * (9 / 20) + c * (1 / 5))) =
      3 * (1 + x) * y / (2 * (5 + x)) := by
    have h5 : 0 < 5 + x := by linarith [(abs_le.1 hxabs).1]
    rw [hS, show a * (9 / 20) + b * (3 / 20) + c * (1 / 5) -
      (a * (3 / 20) + b * (9 / 20) + c * (1 / 5)) = 3 / 10 * (a - b) by ring, hsy]
    have hab : a + b = (1 + x) / 2 := by rw [hx]; ring
    rw [hab]; field_simp
  have hX : 2 * (a + b) - 1 = x := hx.symm
  have hab : a + b = (1 + x) / 2 := by rw [hx]; ring
  rw [hX', hY', hS, hX, ← hy, hab]
  have := core_ineq x y hxabs hyabs
  linarith

/-- `s_KL(exQ, exW) ≤ 9/100`, closing the reduction `sdpiKLAt_ex_le_of`. -/
theorem sdpiKLAt_ex_le : sdpiKLAt exQ exW ≤ 9 / 100 := sdpiKLAt_ex_le_of kl_ex_global

/-- `s_KL(exQ, exW) = s_{χ²}(exQ, exW) = 9/100`. -/
theorem sdpiKLAt_ex : sdpiKLAt exQ exW = 9 / 100 := le_antisymm sdpiKLAt_ex_le sdpiKLAt_ex_ge

/-- **The frozen statement is false** (catalog formulation; see the problem file's provenance
    note): the reversible source `(exQ, exW)` has two-sided equality `s_KL = s_{χ²} = 9/100`, but
    its hypercontractivity ribbon misses `(p, q) = (127/100, 4)`. -/
theorem statement_false : ¬ Statement := not_statement_of_sdpiKLAt_ex_le sdpiKLAt_ex_le

/-! ### Regression: `BSC(p)` with uniform input, `s_KL = (1 - 2p)²` -/

theorem gSym_even (w : ℝ) : gSym (-w) = gSym w := by unfold gSym; ring

theorem gSym_continuous : Continuous gSym := by
  unfold gSym
  exact (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

theorem gSym_mul_le_of_lt {a t : ℝ} (ha : |a| ≤ 1) (ht : |t| < 1) :
    gSym (a * t) ≤ a ^ 2 * gSym t := by
  have hat : |a * t| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg t) ha) ht
  have h2 := gSym_hasSum hat
  have h3 := (gSym_hasSum ht).mul_left (a ^ 2)
  refine hasSum_le (fun k => ?_) h2 h3
  have hterm := gSym_term_nonneg t k
  have ha2 : a ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]; exact ha
  have hak : (a ^ 2) ^ k ≤ 1 := pow_le_one₀ (sq_nonneg a) ha2
  have e : (a * t) ^ (2 * k + 2) / ((2 * k + 1) * (k + 1)) =
      (a ^ 2) ^ k * (a ^ 2 * (t ^ (2 * k + 2) / ((2 * k + 1) * (k + 1)))) := by
    rw [mul_pow, show a ^ (2 * k + 2) = (a ^ 2) ^ k * a ^ 2 by
      rw [pow_add, pow_mul]]
    ring
  rw [e]
  exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg a) hterm) hak

theorem gSym_mul_le {a t : ℝ} (ha : |a| ≤ 1) (ht : |t| ≤ 1) :
    gSym (a * t) ≤ a ^ 2 * gSym t := by
  rcases lt_or_eq_of_le ht with h | h
  · exact gSym_mul_le_of_lt ha h
  · -- |t| = 1: extend from the interior by continuity
    have hcont1 : Continuous fun s : ℝ => gSym (a * s) :=
      gSym_continuous.comp (continuous_const.mul continuous_id)
    have hcont2 : Continuous fun s : ℝ => a ^ 2 * gSym s :=
      continuous_const.mul gSym_continuous
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 h with rfl | rfl
    · refine le_of_tendsto_of_tendsto (hcont1.continuousWithinAt (s := Set.Iio 1))
        (hcont2.continuousWithinAt (s := Set.Iio 1)) ?_
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (show (-1:ℝ) < 1 by norm_num))]
        with s hs1 hs2
      exact gSym_mul_le_of_lt ha (abs_lt.2 ⟨hs2, hs1⟩)
    · refine le_of_tendsto_of_tendsto (hcont1.continuousWithinAt (s := Set.Ioi (-1)))
        (hcont2.continuousWithinAt (s := Set.Ioi (-1))) ?_
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (show (-1:ℝ) < 1 by norm_num))]
        with s hs1 hs2
      exact gSym_mul_le_of_lt ha (abs_lt.2 ⟨hs1, hs2⟩)

theorem kl_bool_uniform (P : ProbDist Bool) :
    klDivergence P ProbDist.uniform =
      gSym (P.pmf true - P.pmf false) / (2 * Real.log 2) := by
  have hs := P.sum_one
  simp only [Fintype.sum_bool] at hs
  have hu : ∀ x, (ProbDist.uniform : ProbDist Bool).pmf x = 1 / 2 := by
    intro x; simp [ProbDist.uniform]
  set t := P.pmf true - P.pmf false with htdef
  have ht : P.pmf true = (1 + t) / 2 := by rw [htdef]; linarith
  have hf : P.pmf false = (1 - t) / 2 := by rw [htdef]; linarith
  unfold klDivergence
  rw [Fintype.sum_bool, hu, hu]
  by_cases h1 : P.pmf true ≤ 0
  · have hpt : P.pmf true = 0 := le_antisymm h1 (P.nonneg true)
    have hpf : P.pmf false = 1 := by linarith
    have ht1 : t = -1 := by rw [htdef, hpt, hpf]; norm_num
    rw [ite_eq_left h1, ite_eq_right (by rw [hpf]; norm_num), hpf, ht1]
    unfold gSym log2
    norm_num
  · by_cases h2 : P.pmf false ≤ 0
    · have hpf : P.pmf false = 0 := le_antisymm h2 (P.nonneg false)
      have hpt : P.pmf true = 1 := by linarith
      have ht1 : t = 1 := by rw [htdef, hpt, hpf]; norm_num
      rw [ite_eq_right h1, ite_eq_left h2, hpt, ht1]
      unfold gSym log2
      norm_num
    · rw [ite_eq_right h1, ite_eq_right h2]
      have e1 : P.pmf true / (1 / 2) = 1 + t := by rw [ht]; ring
      have e2 : P.pmf false / (1 / 2) = 1 - t := by rw [hf]; ring
      rw [e1, e2, ht, hf]
      unfold gSym log2
      ring

theorem bsc_out_uniform (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (y : Bool) :
    ((bsc p h0 h1).joint ProbDist.uniform).snd.pmf y = ProbDist.uniform.pmf y := by
  have hu : ∀ x, (ProbDist.uniform : ProbDist Bool).pmf x = 1 / 2 := by
    intro x; simp [ProbDist.uniform]
  rw [out_pmf, Fintype.sum_bool, hu, hu, hu]
  cases y <;> simp only [bsc] <;> norm_num <;> ring

theorem bsc_out_bias (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (P : ProbDist Bool) :
    ((bsc p h0 h1).joint P).snd.pmf true - ((bsc p h0 h1).joint P).snd.pmf false =
      (1 - 2 * p) * (P.pmf true - P.pmf false) := by
  have hT : ((bsc p h0 h1).joint P).snd.pmf true =
      P.pmf true * (1 - p) + P.pmf false * p := by
    rw [out_pmf, Fintype.sum_bool]; simp only [bsc]; norm_num
  have hF : ((bsc p h0 h1).joint P).snd.pmf false =
      P.pmf false * (1 - p) + P.pmf true * p := by
    rw [out_pmf, Fintype.sum_bool]; simp only [bsc]; norm_num; ring
  rw [hT, hF]; ring

/-- Global KL contraction for BSC(p) at uniform input. -/
theorem kl_bsc_uniform_le (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (P : ProbDist Bool) :
    klDivergence ((bsc p h0 h1).joint P).snd ((bsc p h0 h1).joint ProbDist.uniform).snd ≤
      (1 - 2 * p) ^ 2 * klDivergence P ProbDist.uniform := by
  rw [kl_congr (fun _ => rfl) (bsc_out_uniform p h0 h1), kl_bool_uniform, kl_bool_uniform,
    bsc_out_bias]
  have hs := P.sum_one
  simp only [Fintype.sum_bool] at hs
  have ht : |P.pmf true - P.pmf false| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [P.nonneg true, P.nonneg false]
  have ha : |(1 : ℝ) - 2 * p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h := gSym_mul_le ha ht
  have hl2 : (0:ℝ) < 2 * Real.log 2 := by positivity
  rw [div_le_iff₀ hl2]
  calc gSym ((1 - 2 * p) * (P.pmf true - P.pmf false))
      ≤ (1 - 2 * p) ^ 2 * gSym (P.pmf true - P.pmf false) := h
    _ = (1 - 2 * p) ^ 2 * (gSym (P.pmf true - P.pmf false) / (2 * Real.log 2)) *
          (2 * Real.log 2) := by field_simp

/-- Tilted Bool input with bias `z`: `P(true) = (1+z)/2`, `P(false) = (1-z)/2`. -/
noncomputable def boolTilt (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : ProbDist Bool :=
  ProbDist.bernoulli ((1 + z) / 2) (by linarith) (by linarith)

theorem boolTilt_bias (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    (boolTilt z h0 h1).pmf true - (boolTilt z h0 h1).pmf false = z := by
  simp [boolTilt, ProbDist.bernoulli]; ring

theorem gSym_pos_of_mem {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1 / 10) : 0 < gSym z := by
  have gA := abs_le.1 (gSym_near z h0 (by linarith))
  have hE : z ^ 3 / (1 - z) ≤ 10 / 9 * z ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos h0 3]
  nlinarith [pow_pos h0 3]

theorem kl_boolTilt (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    klDivergence (boolTilt z h0 h1) ProbDist.uniform = gSym z / (2 * Real.log 2) := by
  rw [kl_bool_uniform, boolTilt_bias]

theorem ratio_boolTilt_ge (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 10) :
    (1 - 2 * p) ^ 2 - 5 * z ≤
      klDivergence ((bsc p h0 h1).joint (boolTilt z hz0.le (by linarith))).snd
          ((bsc p h0 h1).joint ProbDist.uniform).snd /
        klDivergence (boolTilt z hz0.le (by linarith)) ProbDist.uniform := by
  set a := 1 - 2 * p with ha_def
  have ha : |a| ≤ 1 := by rw [ha_def, abs_le]; constructor <;> linarith
  rw [kl_congr (fun _ => rfl) (bsc_out_uniform p h0 h1), kl_bool_uniform, kl_boolTilt,
    bsc_out_bias, boolTilt_bias]
  have hgpos : 0 < gSym z := gSym_pos_of_mem hz0 hz1
  have hl2 : (0:ℝ) < 2 * Real.log 2 := by positivity
  rw [div_div_div_cancel_right₀ hl2.ne', le_div_iff₀ hgpos]
  -- bounds from gSym_near at z and |a| * z
  have gA := abs_le.1 (gSym_near z hz0 (by linarith))
  have hE1 : z ^ 3 / (1 - z) ≤ 10 / 9 * z ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hz0 3]
  have hgz_up : gSym z ≤ z ^ 2 + 20 / 9 * z ^ 3 := by linarith
  rw [← ha_def]
  rcases eq_or_ne a 0 with ha0eq | ha0
  · rw [ha0eq]
    have hg0 : gSym (0 : ℝ) = 0 := by unfold gSym; norm_num
    rw [zero_mul, hg0]
    nlinarith [hgpos, hz0]
  · have haw : 0 < |a| * z := mul_pos (abs_pos.2 ha0) hz0
    have haw1 : |a| * z < 1 := by
      calc |a| * z ≤ 1 * (1 / 10) := by
            apply mul_le_mul ha hz1 (by linarith) (by norm_num)
        _ < 1 := by norm_num
    have gB := abs_le.1 (gSym_near (|a| * z) haw haw1)
    have hE2 : (|a| * z) ^ 3 / (1 - |a| * z) ≤ 10 / 9 * z ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (|a| * z) ^ 3 ≤ z ^ 3 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ (abs_nonneg a) ha)
      have haw10 : |a| * z ≤ 1 / 10 :=
        le_trans (mul_le_of_le_one_left hz0.le ha) hz1
      nlinarith [h1, pow_pos hz0 3,
        mul_le_mul_of_nonneg_left haw10 (pow_nonneg hz0.le 3)]
    have hga : gSym (a * z) = gSym (|a| * z) := by
      rcases le_total 0 a with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, show a * z = -((-a) * z) by ring, gSym_even]
    rw [hga]
    have ha2 : a ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one]; exact ha
    have hg_low : 7 / 9 * z ^ 2 ≤ gSym z := by
      have := gA.1
      nlinarith [pow_pos hz0 3, hE1]
    have hup := mul_le_mul_of_nonneg_left hgz_up (sq_nonneg a)
    have hdown := mul_le_mul_of_nonneg_left hg_low (show (0:ℝ) ≤ 5 * z by linarith)
    have hgb : a ^ 2 * z ^ 2 - 20 / 9 * z ^ 3 ≤ gSym (|a| * z) := by
      have e : (|a| * z) ^ 2 = a ^ 2 * z ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith [gB.1, hE2, e]
    nlinarith [pow_pos hz0 3, ha2, hup, hdown, hgb]

/-- **`s_KL(Unif, BSC(p)) = (1 - 2p)²` for all `p ∈ [0, 1]`** (Ahlswede–Gács).
    Closes the gap named in this certificate's header; with
    `sdpiChiSqAt_bsc_uniform`, the uniform-input BSC is an equality case
    `s_KL = s_χ²`. -/
theorem sdpiKLAt_bsc_uniform (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    sdpiKLAt (ProbDist.uniform : ProbDist Bool) (bsc p h0 h1) = (1 - 2 * p) ^ 2 := by
  have hmem : ∀ (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1 / 10),
      klDivergence ((bsc p h0 h1).joint (boolTilt z hz0.le (by linarith))).snd
          ((bsc p h0 h1).joint ProbDist.uniform).snd /
        klDivergence (boolTilt z hz0.le (by linarith)) ProbDist.uniform ∈
      { r : ℝ | ∃ (P : ProbDist Bool),
        AbsCont P ProbDist.uniform ∧ klDivergence P ProbDist.uniform > 0 ∧
        r = klDivergence ((bsc p h0 h1).joint P).snd
          ((bsc p h0 h1).joint ProbDist.uniform).snd / klDivergence P ProbDist.uniform } := by
    intro z hz0 hz1
    refine ⟨boolTilt z hz0.le (by linarith), ?_, ?_, rfl⟩
    · intro x hx; simp [ProbDist.uniform] at hx
    · rw [kl_boolTilt]
      exact div_pos (gSym_pos_of_mem hz0 hz1) (by positivity)
  have hbdd : BddAbove { r : ℝ | ∃ (P : ProbDist Bool),
      AbsCont P ProbDist.uniform ∧ klDivergence P ProbDist.uniform > 0 ∧
      r = klDivergence ((bsc p h0 h1).joint P).snd
        ((bsc p h0 h1).joint ProbDist.uniform).snd / klDivergence P ProbDist.uniform } := by
    refine ⟨(1 - 2 * p) ^ 2, ?_⟩
    rintro r ⟨P, _, hP, rfl⟩
    rw [div_le_iff₀ hP]
    exact kl_bsc_uniform_le p h0 h1 P
  apply le_antisymm
  · apply Real.sSup_le _ (by positivity)
    rintro r ⟨P, _, hP, rfl⟩
    rw [div_le_iff₀ hP]
    exact kl_bsc_uniform_le p h0 h1 P
  · apply le_of_forall_pos_le_add
    intro ε hε
    set z := min (1 / 10) (ε / 5) with hz
    have hz0 : 0 < z := lt_min (by norm_num) (by linarith)
    have hz1 : z ≤ 1 / 10 := min_le_left _ _
    have hz2 : z ≤ ε / 5 := min_le_right _ _
    have hle := le_csSup hbdd (hmem z hz0 hz1)
    have hge := ratio_boolTilt_ge p h0 h1 hz0 hz1
    unfold sdpiKLAt
    linarith


/-- The uniform-input BSC is an equality case: `s_KL = s_χ² = (1 - 2p)²`. -/
theorem sdpiKLAt_eq_chiSq_bsc_uniform (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    sdpiKLAt (ProbDist.uniform : ProbDist Bool) (bsc p h0 h1) =
      sdpiChiSqAt (ProbDist.uniform : ProbDist Bool) (bsc p h0 h1) := by
  rw [sdpiKLAt_bsc_uniform, sdpiChiSqAt_bsc_uniform]

/-! ### The general inequality `s_{χ²}(Q, W) ≤ s_KL(Q, W)`

Local expansion along the tilt `P_t = Q + t(P - Q)`: as `t → 0`,
`D(P_t ‖ Q) = t²/(2 log 2) · χ²(P ‖ Q) + O(t³)`, and similarly at the output,
so every `χ²` ratio is a limit of KL ratios, hence `≤ s_KL(Q, W)`. No
full-support hypothesis on `Q` is needed: absolute continuity `P ≪ Q` (part of
the ratio set) forces the perturbation to vanish where `Q` does. The inequality
itself is classical (Ahlswede–Gács era local expansion); what is certified here
is the gap named in the header above. -/

/-- Taylor bound for `φ(s) = (1+s) log (1+s)` at `0`, from `log_one_sub_near_sq`. -/
theorem phi_near {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |(1 + s) * Real.log (1 + s) - s - s ^ 2 / 2| ≤ 4 * |s| ^ 3 := by
  have hs1 : |s| < 1 := lt_of_le_of_lt hs (by norm_num)
  have h := log_one_sub_near_sq (-s) (by rwa [abs_neg])
  rw [abs_neg] at h
  have hden : (0 : ℝ) < 1 - |s| := by linarith [abs_nonneg s]
  have h3 : (0 : ℝ) ≤ |s| ^ 3 := by positivity
  have hbound : |s| ^ 3 / (1 - |s|) ≤ 2 * |s| ^ 3 := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - 2 * |s| by linarith) h3]
  have hlog : |Real.log (1 + s) - s + s ^ 2 / 2| ≤ 2 * |s| ^ 3 := by
    have heq : Real.log (1 - -s) + -s + (-s) ^ 2 / 2
        = Real.log (1 + s) - s + s ^ 2 / 2 := by ring
    rw [heq] at h
    exact le_trans h hbound
  have heq : (1 + s) * Real.log (1 + s) - s - s ^ 2 / 2
      = (1 + s) * (Real.log (1 + s) - s + s ^ 2 / 2) - s ^ 3 / 2 := by ring
  have hs' := abs_le.1 hs
  have h1s : |1 + s| ≤ 3 / 2 := by
    rw [abs_le]; constructor <;> linarith
  rw [heq]
  calc |(1 + s) * (Real.log (1 + s) - s + s ^ 2 / 2) - s ^ 3 / 2|
      ≤ |(1 + s) * (Real.log (1 + s) - s + s ^ 2 / 2)| + |s ^ 3 / 2| :=
        abs_sub _ _
    _ ≤ (3 / 2) * (2 * |s| ^ 3) + |s| ^ 3 / 2 := by
        have hA : |(1 + s) * (Real.log (1 + s) - s + s ^ 2 / 2)|
            ≤ (3 / 2) * (2 * |s| ^ 3) := by
          rw [abs_mul]
          exact mul_le_mul h1s hlog (abs_nonneg _) (by norm_num)
        have hB : |s ^ 3 / 2| = |s| ^ 3 / 2 := by
          rw [abs_div, abs_pow]; norm_num
        linarith
    _ ≤ 4 * |s| ^ 3 := by linarith

/-- The tilt `R + t(S - R) = (1 - t)R + tS` as a probability distribution. -/
noncomputable def tilt {γ : Type*} [Fintype γ] (R S : ProbDist γ) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : ProbDist γ where
  pmf := fun a => R.pmf a + t * (S.pmf a - R.pmf a)
  nonneg := fun a => by
    have heq : R.pmf a + t * (S.pmf a - R.pmf a)
        = (1 - t) * R.pmf a + t * S.pmf a := by ring
    rw [heq]
    exact add_nonneg (mul_nonneg (by linarith) (R.nonneg a))
      (mul_nonneg h0 (S.nonneg a))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      R.sum_one, S.sum_one]
    ring

theorem tilt_pmf {γ : Type*} [Fintype γ] (R S : ProbDist γ) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (a : γ) :
    (tilt R S t h0 h1).pmf a = R.pmf a + t * (S.pmf a - R.pmf a) := rfl

/-- Cubic error weights `∑ |S - R|³/R²` (terms with `R a ≤ 0` vanish). -/
noncomputable def cubicSum {γ : Type*} [Fintype γ] (R S : ProbDist γ) : ℝ :=
  ∑ a, if R.pmf a ≤ 0 then 0 else |S.pmf a - R.pmf a| ^ 3 / (R.pmf a) ^ 2

theorem cubicSum_nonneg {γ : Type*} [Fintype γ] (R S : ProbDist γ) :
    0 ≤ cubicSum R S := by
  unfold cubicSum
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact le_rfl
  · exact div_nonneg (by positivity) (by positivity)

/-- Relative perturbation weights `∑ |(S - R)/R|` (terms with `R a ≤ 0` vanish). -/
noncomputable def ratioSum {γ : Type*} [Fintype γ] (R S : ProbDist γ) : ℝ :=
  ∑ a, if R.pmf a ≤ 0 then 0 else |(S.pmf a - R.pmf a) / R.pmf a|

theorem ratioSum_nonneg {γ : Type*} [Fintype γ] (R S : ProbDist γ) :
    0 ≤ ratioSum R S := by
  unfold ratioSum
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

/-- Per-letter Taylor error of `D(tilt R S t ‖ R)` against its quadratic term,
    before the (cancelling) linear term is separated out. -/
noncomputable def tiltErr {γ : Type*} [Fintype γ] (R S : ProbDist γ) (t : ℝ)
    (a : γ) : ℝ :=
  if R.pmf a ≤ 0 then 0 else
    R.pmf a * ((1 + t * (S.pmf a - R.pmf a) / R.pmf a)
        * Real.log (1 + t * (S.pmf a - R.pmf a) / R.pmf a)
      - t * (S.pmf a - R.pmf a) / R.pmf a
      - (t * (S.pmf a - R.pmf a) / R.pmf a) ^ 2 / 2) / Real.log 2

/-- **Local expansion of KL along a tilt.** For `S ≪ R` and `t` small enough
    that every relative perturbation is `≤ 1/2` in absolute value,
    `D(R + t(S-R) ‖ R) = t²/(2 log 2) · χ²(S ‖ R) + O(t³)`. -/
theorem kl_tilt_approx {γ : Type*} [Fintype γ] (R S : ProbDist γ)
    (hSR : AbsCont S R) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hsmall : ∀ a, R.pmf a ≠ 0 → |t * (S.pmf a - R.pmf a) / R.pmf a| ≤ 1 / 2) :
    |klDivergence (tilt R S t ht0.le ht1) R
        - t ^ 2 / (2 * Real.log 2) * chiSqDivergence S R|
      ≤ 4 * t ^ 3 / Real.log 2 * cubicSum R S := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum_d : ∑ a, (S.pmf a - R.pmf a) = 0 := by
    rw [Finset.sum_sub_distrib, S.sum_one, R.sum_one, sub_self]
  have hlin : ∑ a, t * (S.pmf a - R.pmf a) / Real.log 2 = 0 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, hsum_d, mul_zero, zero_div]
  have hterm : ∀ a : γ,
      (if (tilt R S t ht0.le ht1).pmf a ≤ 0 then 0
        else (tilt R S t ht0.le ht1).pmf a
          * log2 ((tilt R S t ht0.le ht1).pmf a / R.pmf a))
      - t ^ 2 / (2 * Real.log 2)
        * (if R.pmf a ≤ 0 then 0 else (S.pmf a - R.pmf a) ^ 2 / R.pmf a)
      = tiltErr R S t a + t * (S.pmf a - R.pmf a) / Real.log 2 := by
    intro a
    by_cases hr : R.pmf a ≤ 0
    · have hR0 : R.pmf a = 0 := le_antisymm hr (R.nonneg a)
      have hS0 : S.pmf a = 0 := hSR a hR0
      rw [tilt_pmf, hR0, hS0]
      simp [tiltErr, hr]
    · have hrpos : 0 < R.pmf a := lt_of_not_ge hr
      have hs := hsmall a hrpos.ne'
      have hs' := abs_le.1 hs
      have htiltpos : 0 < (tilt R S t ht0.le ht1).pmf a := by
        rw [tilt_pmf]
        have heq : R.pmf a + t * (S.pmf a - R.pmf a)
            = R.pmf a * (1 + t * (S.pmf a - R.pmf a) / R.pmf a) := by
          field_simp
        rw [heq]
        exact mul_pos hrpos (by linarith)
      have hdiv : (tilt R S t ht0.le ht1).pmf a / R.pmf a
          = 1 + t * (S.pmf a - R.pmf a) / R.pmf a := by
        rw [tilt_pmf]
        field_simp
      rw [ite_eq_right (not_le.mpr htiltpos), ite_eq_right hr, hdiv, tilt_pmf]
      unfold tiltErr log2
      rw [ite_eq_right hr]
      field_simp
      ring
  have hkey : klDivergence (tilt R S t ht0.le ht1) R
        - t ^ 2 / (2 * Real.log 2) * chiSqDivergence S R
      = ∑ a, tiltErr R S t a := by
    calc klDivergence (tilt R S t ht0.le ht1) R
          - t ^ 2 / (2 * Real.log 2) * chiSqDivergence S R
        = ∑ a, ((if (tilt R S t ht0.le ht1).pmf a ≤ 0 then 0
            else (tilt R S t ht0.le ht1).pmf a
              * log2 ((tilt R S t ht0.le ht1).pmf a / R.pmf a))
          - t ^ 2 / (2 * Real.log 2)
            * (if R.pmf a ≤ 0 then 0 else (S.pmf a - R.pmf a) ^ 2 / R.pmf a)) := by
          unfold klDivergence chiSqDivergence
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = ∑ a, (tiltErr R S t a + t * (S.pmf a - R.pmf a) / Real.log 2) :=
          Finset.sum_congr rfl (fun a _ => hterm a)
      _ = ∑ a, tiltErr R S t a := by
          rw [Finset.sum_add_distrib, hlin, add_zero]
  have herr : ∀ a : γ, |tiltErr R S t a|
      ≤ (4 * t ^ 3 / Real.log 2)
        * (if R.pmf a ≤ 0 then 0 else |S.pmf a - R.pmf a| ^ 3 / (R.pmf a) ^ 2) := by
    intro a
    by_cases hr : R.pmf a ≤ 0
    · simp [tiltErr, hr]
    · have hrpos : 0 < R.pmf a := lt_of_not_ge hr
      have hs := hsmall a hrpos.ne'
      have hX := phi_near hs
      have hs3 : |t * (S.pmf a - R.pmf a) / R.pmf a| ^ 3
          = t ^ 3 * |S.pmf a - R.pmf a| ^ 3 / (R.pmf a) ^ 3 := by
        rw [abs_div, abs_mul, abs_of_pos ht0, abs_of_pos hrpos, div_pow, mul_pow]
      rw [hs3] at hX
      rw [tiltErr, ite_eq_right hr, ite_eq_right hr, abs_div, abs_mul, abs_of_pos hrpos,
        abs_of_pos hL]
      calc R.pmf a * |(1 + t * (S.pmf a - R.pmf a) / R.pmf a)
              * Real.log (1 + t * (S.pmf a - R.pmf a) / R.pmf a)
            - t * (S.pmf a - R.pmf a) / R.pmf a
            - (t * (S.pmf a - R.pmf a) / R.pmf a) ^ 2 / 2| / Real.log 2
          ≤ R.pmf a * (4 * (t ^ 3 * |S.pmf a - R.pmf a| ^ 3 / (R.pmf a) ^ 3))
              / Real.log 2 :=
            (div_le_div_iff_of_pos_right hL).mpr (mul_le_mul_of_nonneg_left hX hrpos.le)
        _ = (4 * t ^ 3 / Real.log 2)
              * (|S.pmf a - R.pmf a| ^ 3 / (R.pmf a) ^ 2) := by
            field_simp
  rw [hkey]
  calc |∑ a, tiltErr R S t a| ≤ ∑ a, |tiltErr R S t a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, (4 * t ^ 3 / Real.log 2)
          * (if R.pmf a ≤ 0 then 0
            else |S.pmf a - R.pmf a| ^ 3 / (R.pmf a) ^ 2) :=
        Finset.sum_le_sum (fun a _ => herr a)
    _ = 4 * t ^ 3 / Real.log 2 * cubicSum R S := by
        rw [cubicSum, Finset.mul_sum]

/-- If `δ ≤ 1/(2(M+1))` and `ratioSum R S ≤ M`, every relative perturbation
    of the tilt `R + δ(S - R)` is `≤ 1/2` in absolute value. -/
theorem tilt_small_of_ratioSum_le {γ : Type*} [Fintype γ] (R S : ProbDist γ)
    {M δ : ℝ} (hδpos : 0 < δ) (htM : δ ≤ 1 / (2 * (M + 1))) (hM : 0 ≤ M)
    (hRM : ratioSum R S ≤ M) :
    ∀ a, R.pmf a ≠ 0 → |δ * (S.pmf a - R.pmf a) / R.pmf a| ≤ 1 / 2 := by
  intro a ha
  have hrpos : 0 < R.pmf a := lt_of_le_of_ne (R.nonneg a) (Ne.symm ha)
  have hterm : |(S.pmf a - R.pmf a) / R.pmf a| ≤ ratioSum R S := by
    have h := Finset.single_le_sum
      (s := Finset.univ)
      (f := fun a => if R.pmf a ≤ 0 then 0
        else |(S.pmf a - R.pmf a) / R.pmf a|)
      (fun i _ => by split_ifs; exact le_rfl; exact abs_nonneg _)
      (Finset.mem_univ a)
    rw [ite_eq_right (not_le.mpr hrpos)] at h
    exact h
  have hle : |(S.pmf a - R.pmf a) / R.pmf a| ≤ M := le_trans hterm hRM
  have heq : |δ * (S.pmf a - R.pmf a) / R.pmf a|
      = δ * |(S.pmf a - R.pmf a) / R.pmf a| := by
    rw [mul_div_assoc, abs_mul, abs_of_pos hδpos]
  rw [heq]
  calc δ * |(S.pmf a - R.pmf a) / R.pmf a|
      ≤ (1 / (2 * (M + 1))) * M :=
        mul_le_mul htM hle (abs_nonneg _)
          (div_nonneg zero_le_one (by linarith))
    _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul,
          div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (M + 1))]
        linarith

theorem chiSq_nonneg {γ : Type*} [Fintype γ] (P Q : ProbDist γ) :
    0 ≤ chiSqDivergence P Q := by
  unfold chiSqDivergence
  apply Finset.sum_nonneg
  intro a _
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (le_of_not_ge h)

/-- Every `χ²` ratio (with `P ≪ Q`, `χ²(P ‖ Q) > 0`) is `≤ s_KL(Q, W)`:
    it is the `t → 0` limit of the KL ratios of the tilts `Q + t(P - Q)`. -/
theorem chiSq_ratio_le_sdpiKLAt {α β : Type*} [Fintype α] [Fintype β]
    (Q : ProbDist α) (W : DMC α β) (P : ProbDist α) (hPQ : AbsCont P Q)
    (hchi : 0 < chiSqDivergence P Q) :
    chiSqDivergence (W.joint P).snd (W.joint Q).snd / chiSqDivergence P Q
      ≤ sdpiKLAt Q W := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  apply le_of_forall_pos_le_add
  intro ε hε
  set X := chiSqDivergence P Q with hXdef
  set Y := chiSqDivergence (W.joint P).snd (W.joint Q).snd with hYdef
  have hYnn : 0 ≤ Y := chiSq_nonneg _ _
  set Bin := cubicSum Q P with hBindef
  set Bout := cubicSum (W.joint Q).snd (W.joint P).snd with hBoutdef
  set M := ratioSum Q P + ratioSum (W.joint Q).snd (W.joint P).snd with hMdef
  have hBin : 0 ≤ Bin := cubicSum_nonneg _ _
  have hBout : 0 ≤ Bout := cubicSum_nonneg _ _
  have hM : 0 ≤ M := add_nonneg (ratioSum_nonneg _ _) (ratioSum_nonneg _ _)
  set δ := min 1 (min (1 / (2 * (M + 1)))
    (min (2 * X / (32 * (Bin + 1)))
      (min (ε * X / (32 * (Bout + 1)))
        ((ε * X ^ 2 / (Y + 1)) / (32 * (Bin + 1)))))) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    refine lt_min one_pos (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))
    · exact div_pos one_pos (by linarith)
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (mul_pos hε hchi) (by linarith)
    · exact div_pos (div_pos (mul_pos hε (pow_pos hchi 2)) (by linarith))
        (by linarith)
  have ht1 : δ ≤ 1 := by rw [hδdef]; exact min_le_left _ _
  have htM : δ ≤ 1 / (2 * (M + 1)) := by
    rw [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have htBin : δ ≤ 2 * X / (32 * (Bin + 1)) := by
    rw [hδdef]
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have htBout : δ ≤ ε * X / (32 * (Bout + 1)) := by
    rw [hδdef]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have htBinε : δ ≤ (ε * X ^ 2 / (Y + 1)) / (32 * (Bin + 1)) := by
    rw [hδdef]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hMin : ratioSum Q P ≤ M := by
    rw [hMdef]; exact le_add_of_nonneg_right (ratioSum_nonneg _ _)
  have hMout : ratioSum (W.joint Q).snd (W.joint P).snd ≤ M := by
    rw [hMdef]; exact le_add_of_nonneg_left (ratioSum_nonneg _ _)
  -- local expansions at input and output
  have hexp_in := kl_tilt_approx Q P hPQ hδpos ht1 (tilt_small_of_ratioSum_le Q P hδpos htM hM hMin)
  rw [← hXdef, ← hBindef] at hexp_in
  have hexp_out := kl_tilt_approx (W.joint Q).snd (W.joint P).snd
    (absCont_out W P Q hPQ) hδpos ht1 (tilt_small_of_ratioSum_le _ _ hδpos htM hM hMout)
  rw [← hYdef, ← hBoutdef] at hexp_out
  -- the output of the tilt is the tilt of the outputs
  have hout_eq : klDivergence (W.joint (tilt Q P δ hδpos.le ht1)).snd
        (W.joint Q).snd
      = klDivergence (tilt (W.joint Q).snd (W.joint P).snd δ hδpos.le ht1)
          (W.joint Q).snd := by
    apply kl_congr _ (fun y => rfl)
    intro y
    rw [out_pmf, tilt_pmf, out_pmf, out_pmf]
    have hterm : ∀ x : α, (tilt Q P δ hδpos.le ht1).pmf x * W.trans x y
        = Q.pmf x * W.trans x y
          + δ * (P.pmf x * W.trans x y - Q.pmf x * W.trans x y) :=
      fun x => by rw [tilt_pmf]; ring
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
  -- error coefficients
  have hc0 : (0 : ℝ) < δ ^ 2 / (2 * Real.log 2) :=
    div_pos (pow_pos hδpos 2) (by linarith)
  have hcoef_bound : ∀ (B K : ℝ), 0 ≤ B → 0 ≤ K →
      δ ≤ K / (32 * (B + 1)) → 8 * δ * B ≤ K / 4 := by
    intro B K hB hK hδB
    have h1 : δ * B ≤ (K / (32 * (B + 1))) * B :=
      mul_le_mul_of_nonneg_right hδB hB
    have h2 : (K / (32 * (B + 1))) * B ≤ K / 32 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < 32 * (B + 1))]
      have h3 : K * B ≤ K * (B + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
      linarith
    linarith
  have herr_bound : ∀ (B c : ℝ), 8 * δ * B ≤ c →
      4 * δ ^ 3 / Real.log 2 * B ≤ δ ^ 2 / (2 * Real.log 2) * c := by
    intro B c hc
    have heq : 4 * δ ^ 3 / Real.log 2 * B
        = δ ^ 2 / (2 * Real.log 2) * (8 * δ * B) := by
      field_simp
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hc hc0.le
  have hBin_half : 8 * δ * Bin ≤ X / 2 := by
    have h := hcoef_bound Bin (2 * X) hBin (by linarith) htBin
    linarith
  have hBin_eps : 8 * δ * Bin ≤ (ε * X ^ 2 / (Y + 1)) / 4 :=
    hcoef_bound Bin (ε * X ^ 2 / (Y + 1)) hBin
      (div_nonneg (mul_nonneg hε.le (pow_nonneg hchi.le 2)) (by linarith))
      htBinε
  have hBout_eps : 8 * δ * Bout ≤ ε * X / 4 :=
    hcoef_bound Bout (ε * X) hBout (mul_nonneg hε.le hchi.le) htBout
  -- two-sided bounds on the tilted KL divergences
  have hDin_lo : δ ^ 2 / (2 * Real.log 2) * X - 4 * δ ^ 3 / Real.log 2 * Bin
      ≤ klDivergence (tilt Q P δ hδpos.le ht1) Q := by
    have h := (abs_le.1 hexp_in).1
    linarith
  have hDin_hi : klDivergence (tilt Q P δ hδpos.le ht1) Q
      ≤ δ ^ 2 / (2 * Real.log 2) * X + 4 * δ ^ 3 / Real.log 2 * Bin := by
    have h := (abs_le.1 hexp_in).2
    linarith
  have hDout_lo : δ ^ 2 / (2 * Real.log 2) * Y - 4 * δ ^ 3 / Real.log 2 * Bout
      ≤ klDivergence (W.joint (tilt Q P δ hδpos.le ht1)).snd
          (W.joint Q).snd := by
    rw [hout_eq]
    have h := (abs_le.1 hexp_out).1
    linarith
  have hDin_pos : 0 < klDivergence (tilt Q P δ hδpos.le ht1) Q := by
    have herr := herr_bound Bin (X / 2) hBin_half
    have h1 : δ ^ 2 / (2 * Real.log 2) * (X / 2)
        ≤ klDivergence (tilt Q P δ hδpos.le ht1) Q := by linarith
    exact lt_of_lt_of_le (mul_pos hc0 (by linarith)) h1
  have htilt_abs : AbsCont (tilt Q P δ hδpos.le ht1) Q := by
    intro a ha
    rw [tilt_pmf, ha, hPQ a ha]
    simp
  have hDout_nn : 0 ≤ klDivergence (W.joint (tilt Q P δ hδpos.le ht1)).snd
      (W.joint Q).snd :=
    InfoTheory.Bridge.klDivergence_nonneg _ _ (absCont_out W _ Q htilt_abs)
  -- the tilted KL ratio is in the KL ratio set, hence ≤ s_KL
  have hbdd : BddAbove {r : ℝ | ∃ (P' : ProbDist α), AbsCont P' Q ∧
      klDivergence P' Q > 0 ∧
      r = klDivergence (W.joint P').snd (W.joint Q).snd
        / klDivergence P' Q} := by
    refine ⟨1, ?_⟩
    rintro r ⟨P', hP'Q, hpos, rfl⟩
    rw [div_le_one hpos]
    exact InfoTheory.Bridge.klDivergence_channel_le W P' Q hP'Q
  have hmem : klDivergence (W.joint (tilt Q P δ hδpos.le ht1)).snd
        (W.joint Q).snd / klDivergence (tilt Q P δ hδpos.le ht1) Q
      ≤ sdpiKLAt Q W :=
    le_csSup hbdd ⟨tilt Q P δ hδpos.le ht1, htilt_abs, hDin_pos, rfl⟩
  -- and it is within ε of the χ² ratio
  have hb_nn : (0 : ℝ) ≤ (ε * X ^ 2 / (Y + 1)) / 4 :=
    div_nonneg (div_nonneg (mul_nonneg hε.le (pow_nonneg hchi.le 2))
      (by linarith)) (by norm_num)
  have hXb : (0 : ℝ) < X + (ε * X ^ 2 / (Y + 1)) / 4 := by linarith
  have hYb : Y * ((ε * X ^ 2 / (Y + 1)) / 4) / X ≤ ε * X / 4 := by
    rw [div_le_iff₀ hchi]
    have heq : Y * ((ε * X ^ 2 / (Y + 1)) / 4)
        = (ε * X / 4 * X) * (Y / (Y + 1)) := by
      field_simp
    rw [heq]
    have hfrac1 : Y / (Y + 1) ≤ 1 := by
      rw [div_le_one (by linarith : (0 : ℝ) < Y + 1)]; linarith
    have hnn : (0 : ℝ) ≤ ε * X / 4 * X :=
      mul_nonneg (div_nonneg (mul_nonneg hε.le hchi.le) (by norm_num)) hchi.le
    calc (ε * X / 4 * X) * (Y / (Y + 1)) ≤ (ε * X / 4 * X) * 1 :=
          mul_le_mul_of_nonneg_left hfrac1 hnn
      _ = ε * X / 4 * X := mul_one _
  have hfrac : Y / X - ε
      ≤ (Y - ε * X / 4) / (X + (ε * X ^ 2 / (Y + 1)) / 4) := by
    rw [le_div_iff₀ hXb]
    have hexp : (Y / X - ε) * (X + (ε * X ^ 2 / (Y + 1)) / 4)
        = Y + Y * ((ε * X ^ 2 / (Y + 1)) / 4) / X - ε * X
          - ε * ((ε * X ^ 2 / (Y + 1)) / 4) := by
      field_simp
      ring
    rw [hexp]
    have hεb : (0 : ℝ) ≤ ε * ((ε * X ^ 2 / (Y + 1)) / 4) :=
      mul_nonneg hε.le hb_nn
    have hεX : (0 : ℝ) < ε * X := mul_pos hε hchi
    linarith
  have hDin_le : klDivergence (tilt Q P δ hδpos.le ht1) Q
      ≤ δ ^ 2 / (2 * Real.log 2) * (X + (ε * X ^ 2 / (Y + 1)) / 4) := by
    have herr := herr_bound Bin ((ε * X ^ 2 / (Y + 1)) / 4) hBin_eps
    linarith
  have hDout_ge : δ ^ 2 / (2 * Real.log 2) * (Y - ε * X / 4)
      ≤ klDivergence (W.joint (tilt Q P δ hδpos.le ht1)).snd
          (W.joint Q).snd := by
    have herr := herr_bound Bout (ε * X / 4) hBout_eps
    linarith
  have hratio : Y / X - ε
      ≤ klDivergence (W.joint (tilt Q P δ hδpos.le ht1)).snd (W.joint Q).snd
        / klDivergence (tilt Q P δ hδpos.le ht1) Q := by
    rw [le_div_iff₀ hDin_pos]
    by_cases hYa : 0 ≤ Y - ε * X / 4
    · calc (Y / X - ε) * klDivergence (tilt Q P δ hδpos.le ht1) Q
          ≤ ((Y - ε * X / 4) / (X + (ε * X ^ 2 / (Y + 1)) / 4))
              * klDivergence (tilt Q P δ hδpos.le ht1) Q :=
            mul_le_mul_of_nonneg_right hfrac hDin_pos.le
        _ ≤ ((Y - ε * X / 4) / (X + (ε * X ^ 2 / (Y + 1)) / 4))
              * (δ ^ 2 / (2 * Real.log 2) * (X + (ε * X ^ 2 / (Y + 1)) / 4)) :=
            mul_le_mul_of_nonneg_left hDin_le (div_nonneg hYa hXb.le)
        _ = δ ^ 2 / (2 * Real.log 2) * (Y - ε * X / 4) := by
            field_simp
        _ ≤ klDivergence (W.joint (tilt Q P δ hδpos.le ht1)).snd
              (W.joint Q).snd := hDout_ge
    · have hneg : (Y - ε * X / 4) / (X + (ε * X ^ 2 / (Y + 1)) / 4) < 0 :=
        div_neg_of_neg_of_pos (lt_of_not_ge hYa) hXb
      calc (Y / X - ε) * klDivergence (tilt Q P δ hδpos.le ht1) Q
          ≤ ((Y - ε * X / 4) / (X + (ε * X ^ 2 / (Y + 1)) / 4))
              * klDivergence (tilt Q P δ hδpos.le ht1) Q :=
            mul_le_mul_of_nonneg_right hfrac hDin_pos.le
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hDin_pos.le
        _ ≤ klDivergence (W.joint (tilt Q P δ hδpos.le ht1)).snd
              (W.joint Q).snd := hDout_nn
  have hfinal : Y / X ≤ sdpiKLAt Q W + ε := by linarith
  exact hfinal

/-- **The general inequality `s_{χ²}(Q, W) ≤ s_KL(Q, W)`**, for arbitrary
    finite alphabets and arbitrary reference input `Q` (no full-support
    hypothesis). Classical local-expansion argument; see `kl_tilt_approx`. -/
theorem sdpiChiSqAt_le_sdpiKLAt {α β : Type*} [Fintype α] [Fintype β]
    (Q : ProbDist α) (W : DMC α β) :
    sdpiChiSqAt Q W ≤ sdpiKLAt Q W := by
  apply Real.sSup_le _ (sdpiKLAt_nonneg Q W)
  rintro r ⟨P, hPQ, hchi, rfl⟩
  exact chiSq_ratio_le_sdpiKLAt Q W P hPQ hchi

end InfoTheory.Known.Certificates.SdpiKlVsChisqEquality

import InfoTheory.Known.Channels
import InfoTheory.Known.ZeroError
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Equitable
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.StrongConverse

/-! Ordinary capacity and ordinary zero-error coding over regular graph-noise channels. -/

open scoped BigOperators Classical Topology
open InfoTheory.Problems.ZeroUndetectedErrorCapacity

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Uniform inputs attain the ordinary Shannon capacity of a regular graph-noise
channel. The row entropy is the entropy of one mass and (d) equal masses. -/
theorem graphNoise_capacity (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    (graphNoise G d hreg hd ε hε hε₁).capacity =
      log2 (Fintype.card V : ℝ) - binaryEntropy ε - ε * log2 (d : ℝ) := by
  classical
  let W := graphNoise G d hreg hd ε hε hε₁
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hε' : 0 < 1-ε := sub_pos.mpr hε₁
  have hrow (x : V) : ∑ y, negPLogP (W.trans x y) =
      binaryEntropy ε + ε * log2 (d : ℝ) := by
    have he (y : V) : negPLogP (W.trans x y) =
        (if x = y then negPLogP (1-ε) else 0) +
        (if G.Adj x y then negPLogP (ε / d) else 0) := by
      by_cases hxy : x = y
      · subst y
        simp [W, graphNoise]
      · by_cases hadj : G.Adj x y <;> simp [W, graphNoise, hxy, hadj, negPLogP]
    simp_rw [he, Finset.sum_add_distrib]
    rw [show (∑ y : V, if x = y then negPLogP (1-ε) else 0) = negPLogP (1-ε) by simp,
      ← Finset.sum_filter, Finset.sum_const, hreg, nsmul_eq_mul]
    simp only [binaryEntropy, negPLogP, if_neg hε.not_ge, if_neg hε'.not_ge,
      if_neg (div_pos hε hd').not_ge, log2]
    rw [Real.log_div hε.ne' hd'.ne']
    field_simp [hd'.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    ring
  have hMI (P : ProbDist V) :
      W.mutualInfo P = shannonEntropy (W.joint P).snd - (binaryEntropy ε + ε * log2 (d : ℝ)) := by
    rw [Known.mutualInfo_eq_entropy_output_sub]
    simp_rw [hrow, ← Finset.sum_mul, P.sum_one, one_mul]
  have hsym (x y : V) : W.trans x y = W.trans y x := by
    dsimp only [W, graphNoise]
    rw [eq_comm (a := x), G.adj_comm x y]
  have hout (y : V) :
      (W.joint ProbDist.uniform).snd.pmf y = (ProbDist.uniform : ProbDist V).pmf y := by
    change (∑ x, (1 / (Fintype.card V : ℝ)) * W.trans x y) = 1 / (Fintype.card V : ℝ)
    rw [← Finset.mul_sum, Finset.sum_congr rfl (fun x _ => hsym x y), W.sum_one, mul_one]
  refine Known.capacity_eq_of_le_of_eq W ?_ ProbDist.uniform ?_
  · intro P
    rw [hMI]
    have h := Bridge.shannonEntropy_le_log2_card ((W.joint P).snd)
    linarith
  · have hH : shannonEntropy (W.joint ProbDist.uniform).snd =
        shannonEntropy (ProbDist.uniform : ProbDist V) := by
      unfold shannonEntropy
      simp_rw [hout]
    rw [hMI, hH, Known.shannonEntropy_uniform]
    ring

/-- The separation from ordinary capacity is the KL divergence of two Bernoulli
laws. This gives strictness at every interior noise level other than the
tangency point. -/
theorem regularGraphNoise_linear_lt_capacity_expression {N T D ε : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hTN : T < N) (hD : 0 < D) (hε : 0 < ε)
    (hε₁ : ε < 1) (hneq : ε ≠ 1-T/N) :
    (1-ε)*log2 T + ε*log2 ((N-T)/D) < log2 N - binaryEntropy ε - ε*log2 D := by
  have hq : 0 < 1-T/N := sub_pos.mpr ((div_lt_one hN).mpr hTN)
  have hq' : 0 < T/N := div_pos hT hN
  have hε' := sub_pos.mpr hε₁
  let P := ProbDist.bernoulli ε hε.le hε₁.le
  let Q := ProbDist.bernoulli (1-T/N) hq.le (by linarith)
  have hac : AbsCont P Q := by
    intro x hx
    cases x
    · exact (hq'.ne' (by simpa [Q,ProbDist.bernoulli] using hx)).elim
    · exact (hq.ne' hx).elim
  have hpos : 0 < klDivergence P Q := by
    by_contra! h
    have he := (Bridge.klDivergence_eq_zero_iff P Q hac).mp
      (le_antisymm h (Bridge.klDivergence_nonneg P Q hac))
    exact hneq (congrArg (fun R : ProbDist Bool => R.pmf true) he)
  have hdiff : klDivergence P Q =
      (log2 N - binaryEntropy ε - ε*log2 D) - ((1-ε)*log2 T + ε*log2 ((N-T)/D)) := by
    unfold klDivergence
    simp only [P,Q,ProbDist.bernoulli,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,sub_sub_cancel,
      if_neg hε.not_ge,if_neg hε'.not_ge, binaryEntropy,negPLogP,log2]
    rw [show 1-T/N = (N-T)/N by field_simp [hN.ne'],
      Real.log_div hε.ne' (div_pos (sub_pos.mpr hTN) hN).ne',
      Real.log_div hε'.ne' hq'.ne', Real.log_div (sub_pos.mpr hTN).ne' hN.ne',
      Real.log_div hT.ne' hN.ne', Real.log_div (sub_pos.mpr hTN).ne' hD.ne']
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    ring
  rw [hdiff] at hpos
  exact sub_pos.mp hpos

/-- The low-noise affine branch has the same value and derivative as the
ordinary capacity curve at the transition to the high-noise branch. -/
theorem regularGraphNoise_capacity_tangency {N T D : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hTN : T < N) (hD : 0 < D) :
    let t := 1 - T/N
    let L := fun ε : ℝ => (1-ε)*log2 T + ε*log2 ((N-T)/D)
    let C := fun ε : ℝ => log2 N - binaryEntropy ε - ε*log2 D
    let slope := log2 ((N-T)/D) - log2 T
    L t = C t ∧ HasDerivAt L slope t ∧ HasDerivAt C slope t := by
  let t := 1 - T/N
  have hpos : 0 < t := sub_pos.mpr ((div_lt_one hN).mpr hTN)
  have ht₁ : t < 1 := by dsimp [t]; linarith [div_pos hT hN]
  have ht' := sub_pos.mpr ht₁
  have ht : t = (N-T)/N := by dsimp [t]; field_simp [hN.ne']
  have htc : 1-t = T/N := by dsimp [t]; ring
  have hdiff : Real.log (1-t) - Real.log t = Real.log T - Real.log (N-T) := by
    rw [htc, ht, Real.log_div hT.ne' hN.ne', Real.log_div (sub_pos.mpr hTN).ne' hN.ne']
    ring
  have hder : HasDerivAt binaryEntropy ((Real.log (1-t) - Real.log t) / Real.log 2) t := by
    have hbin : HasDerivAt Real.binEntropy (Real.log (1-t) - Real.log t) t := by
      have hd := (Real.differentiableAt_binEntropy hpos.ne' ht₁.ne).hasDerivAt
      rwa [Real.deriv_binEntropy] at hd
    apply (hbin.div_const (Real.log 2)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hpos ht₁] with z hz
    exact Known.binaryEntropy_eq_binEntropy hz.1.le hz.2.le
  have hline := (((hasDerivAt_const (x := t) (1 : ℝ)).sub (hasDerivAt_id t)).mul_const
    (log2 T)).add ((hasDerivAt_id t).mul_const (log2 ((N-T)/D)))
  have hcurve := (((hasDerivAt_const (x := t) (log2 N)).sub hder).sub
    ((hasDerivAt_id t).mul_const (log2 D)))
  change (1-t)*log2 T + t*log2 ((N-T)/D) = log2 N - binaryEntropy t - t*log2 D ∧
      HasDerivAt _ _ t ∧ HasDerivAt _ _ t
  refine ⟨?_, ?_, ?_⟩
  · have hlt : Real.log t = Real.log (N-T) - Real.log N := by
      rw [ht, Real.log_div (sub_pos.mpr hTN).ne' hN.ne']
    have hltc : Real.log (1-t) = Real.log T - Real.log N := by
      rw [htc, Real.log_div hT.ne' hN.ne']
    simp only [binaryEntropy, negPLogP, if_neg hpos.not_ge, if_neg ht'.not_ge, log2]
    rw [hlt, hltc, Real.log_div (sub_pos.mpr hTN).ne' hD.ne']
    ring
  · convert hline using 1 <;> first | rfl | ring
  · rw [hdiff] at hcurve
    convert hcurve using 1 <;> first
    | rfl
    | unfold log2
      rw [Real.log_div (sub_pos.mpr hTN).ne' hD.ne']
      ring

/-- An equitable maximum independent set of a noncomplete graph gives strict
separation from both zero and the ordinary capacity at interior noise levels. -/
theorem graphNoise_equitableCapacity_separation {V : Type} [Fintype V] [Nonempty V]
    (hForney : ForneyOneLetterLowerBound) (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hsmall : ε < 1 - lovaszTheta G / (Fintype.card V : ℝ))
    (I : Finset V) (hmax : I.card = indepNumber G) (hncomplete : G ≠ ⊤)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hcard : (I.card : ℝ) = lovaszTheta G)
    (hequitable : ∀ y ∉ I, (outsideNeighborCount G I y : ℝ) =
      (d : ℝ) * I.card / ((Fintype.card V : ℝ) - I.card)) :
    let W := graphNoise G d hreg hd ε hε hε₁
    0 < zeroUndetectedErrorCapacity W ∧ zeroUndetectedErrorCapacity W < W.capacity := by
  classical
  have hcard₂ : 2 ≤ I.card := by
    obtain ⟨a,b,hab,hn⟩ : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra! h
      exact hncomplete (SimpleGraph.eq_top_iff_forall_ne_adj.mpr h)
    rw [hmax]
    refine Known.le_indepNumber_iff.mpr ⟨{a,b}, ?_, by simp [hab]⟩
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact G.irrefl
    · exact hn
    · exact fun h => hn h.symm
    · exact G.irrefl
  have hI₀ : I.Nonempty := Finset.card_pos.mp (by omega)
  let N : ℝ := Fintype.card V
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hI₂ : (2 : ℝ) ≤ I.card := by exact_mod_cast hcard₂
  have hIpos : (0 : ℝ) < I.card := by linarith
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [← hcard] at hsmall
  have hcardN : (I.card : ℝ) < N :=
    (div_lt_one hN).mp (by linarith only [hsmall, hε])
  have hproper : I ⊂ Finset.univ := (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by
    intro he
    simp [N, he] at hcardN⟩)
  have hy : ∃ y : V, y ∉ I := by
    obtain ⟨y, _, hy⟩ := Finset.exists_of_ssubset hproper
    exact ⟨y,hy⟩
  obtain ⟨y,hy⟩ := hy
  have hcount : (outsideNeighborCount G I y : ℝ) ≤ I.card := by
    exact_mod_cast Finset.card_filter_le _ _
  rw [hequitable y hy] at hcount
  have hnd : (1 : ℝ) ≤ (N-I.card) / d := by
    apply (le_div_iff₀ hd').mpr
    have h := (div_le_iff₀ (sub_pos.mpr hcardN)).mp hcount
    have he := le_of_mul_le_mul_left (by simpa only [mul_comm (d : ℝ) (I.card : ℝ)] using h) hIpos
    simpa using he
  have hEq := (graphNoise_equitableCapacity hForney G d hreg hd ε hε hε₁
    (hcard ▸ hsmall.le) I hI₀ hind hcard hequitable).1
  dsimp only
  rw [hEq, graphNoise_capacity]
  refine ⟨add_pos_of_pos_of_nonneg ?_ (mul_nonneg hε.le ?_), ?_⟩
  · exact mul_pos (sub_pos.mpr hε₁) (div_pos (Real.log_pos (by linarith))
      (Real.log_pos (by norm_num)))
  · exact div_nonneg (Real.log_nonneg hnd) (Real.log_nonneg (by norm_num))
  · exact regularGraphNoise_linear_lt_capacity_expression hN hIpos hcardN hd' hε hε₁ hsmall.ne

/-- When every pair of inputs shares a possible output, the exact ordinary
zero-error code size is one at every blocklength. For graph noise the pair
condition is the closed-neighborhood form of diameter at most two. -/
theorem graphNoise_zeroError_codeSize (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hdiam : ∀ x y, x = y ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj y z)
    (n M : ℕ) :
    let W := graphNoise G d hreg hd ε hε hε₁
    (∃ (enc : Fin M → Fin n → V) (dec : (Fin n → V) → Option (Fin M)),
      ∀ m y, 0 < (W.power n).trans (enc m) y → dec y = some m) ↔ M ≤ 1 := by
  classical
  let W := graphNoise G d hreg hd ε hε hε₁
  have hs := positive_graphNoise_iff G d hreg hd ε hε hε₁
  have hpair (x y : V) : ∃ z, 0 < W.trans x z ∧ 0 < W.trans y z := by
    rcases hdiam x y with hxy | hxy | ⟨z,hxz,hyz⟩
    · subst y
      exact ⟨x, (hs _ _).mpr (Or.inl rfl), (hs _ _).mpr (Or.inl rfl)⟩
    · exact ⟨y, (hs _ _).mpr (Or.inr hxy), (hs _ _).mpr (Or.inl rfl)⟩
    · exact ⟨z, (hs _ _).mpr (Or.inr hxz), (hs _ _).mpr (Or.inr hyz)⟩
  constructor
  · rintro ⟨enc,dec,hc⟩
    by_contra! hM
    let a : Fin M := ⟨0,by omega⟩
    let b : Fin M := ⟨1,by omega⟩
    obtain ⟨y,hy⟩ := Classical.axiomOfChoice (fun i : Fin n => hpair (enc a i) (enc b i))
    have ha := hc a y ((power_trans_pos_iff W _ _).mpr fun i => (hy i).1)
    have hb := hc b y ((power_trans_pos_iff W _ _).mpr fun i => (hy i).2)
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (Option.some.inj (ha.symm.trans hb)))
  · intro hM
    haveI : Subsingleton (Fin M) := ⟨fun a b => Fin.ext (by omega)⟩
    refine ⟨fun _ _ => Classical.arbitrary V,
      fun _ => if h : Nonempty (Fin M) then some (Classical.choice h) else none,
      fun m _ _ => ?_⟩
    rw [dif_pos ⟨m⟩, Subsingleton.elim (Classical.choice ⟨m⟩) m]

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

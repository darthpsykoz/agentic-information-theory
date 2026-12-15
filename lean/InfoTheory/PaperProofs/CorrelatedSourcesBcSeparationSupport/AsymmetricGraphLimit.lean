import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.AsymmetricGraphConverse
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GrayWynerDirect

/-! Compactness of the asymmetric LP transfers the finite graph converse to its limit. -/

open Filter InfoTheory.Bridge InfoTheory.Known.Operational InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private def SlackedHan (h : LPEntropies) (e : ℝ) (ν μ : Fin 4 → ℝ) : Prop :=
  lpSimplex μ ∧
    lpDemand0 h ν ≤ lpReceiver1 h μ + e ∧ lpDemand0 h ν ≤ lpReceiver2 h μ + e ∧
    lpDemand0 h ν + lpDemand1 h ν ≤ h.h₁ + e ∧
    lpDemand0 h ν + lpDemand2 h ν ≤ h.h₂ + e ∧
    lpDemand0 h ν + lpDemand1 h ν + lpDemand2 h ν ≤ lpReceiver1 h μ + lpJoint h μ + e ∧
    lpDemand0 h ν + lpDemand1 h ν + lpDemand2 h ν ≤ lpReceiver2 h μ + lpJoint h μ + e

private theorem slackedHan_of_approximations {h : LPEntropies} {L η H ρ : ℝ}
    (hL : 0 < L) (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {r : Rates}
    (hs : ApproximateGrayWyner h L η H r)
    (hc : ApproximateHanChannel h L η 0 (ρ • r)) :
    ∃ ν μ : Fin 4 → ℝ, ν ∈ Set.Icc 0 1 ∧ lpObjective ν = ρ ∧
      SlackedHan h ((|H - L*h.h₁₂| + 2*η + 3)/L) ν μ := by
  obtain ⟨w,hw,hw₀,hw₁,hw₂⟩ := hs
  obtain ⟨μ,hμ,hc₁,hc₂,hcp₁,hcp₂,ht₁,ht₂⟩ := hc
  let ν (i : Fin 4) := ρ*w i
  have hwsum := hw.2
  unfold lpObjective at hwsum
  have hw' (j : Fin 4) : w j ≤ 1 := by
    have hs : ∑ j, w j = 1 := by simpa only [Fin.sum_univ_four] using hwsum
    rw [← hs]
    exact Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ j)
  have hν : ν ∈ Set.Icc 0 1 := ⟨fun j => mul_nonneg hρ (hw.1 j),
    fun j => (mul_le_of_le_one_right hρ (hw' j)).trans hρ₁⟩
  have hobj : lpObjective ν = ρ := by
    unfold lpObjective ν
    linear_combination ρ*hwsum
  have hd : h.h₁₂ - lpJoint h w = lpDemand0 h w := by
    unfold lpJoint lpDemand0 LPEntropies.a LPEntropies.b
    linear_combination -h.h₁₂*hwsum
  have hd₀ : lpDemand0 h ν = ρ*lpDemand0 h w := by unfold lpDemand0 ν; ring
  have hd₁ : lpDemand1 h ν = ρ*lpDemand1 h w := by unfold lpDemand1 ν; ring
  have hd₂ : lpDemand2 h ν = ρ*lpDemand2 h w := by unfold lpDemand2 ν; ring
  have hr₀ : L*lpDemand0 h ν - (|H-L*h.h₁₂|+η) ≤ ρ*r 0 := by
    have ht : L*lpDemand0 h w - (|H-L*h.h₁₂|+η) ≤ r 0 := by
      nlinarith only [hw₀, neg_abs_le (H-L*h.h₁₂), congrArg (L * ·) hd]
    have hp := mul_le_mul_of_nonneg_left ht hρ
    have hq := mul_le_of_le_one_left (add_nonneg (abs_nonneg (H-L*h.h₁₂)) hη) hρ₁
    rw [hd₀]
    nlinarith only [hp,hq]
  have hr₁ : L*lpDemand1 h ν - 1 ≤ ρ*r 1 := by
    rw [hd₁]
    nlinarith only [mul_le_mul_of_nonneg_left hw₁ hρ,hρ₁]
  have hr₂ : L*lpDemand2 h ν - 1 ≤ ρ*r 2 := by
    rw [hd₂]
    nlinarith only [mul_le_mul_of_nonneg_left hw₂ hρ,hρ₁]
  change ρ*r 0 ≤ L*lpReceiver1 h μ+1+0 at hc₁
  change ρ*r 0 ≤ L*lpReceiver2 h μ+1+0 at hc₂
  change ρ*r 0+ρ*r 1 ≤ L*h.h₁+0 at hcp₁
  change ρ*r 0+ρ*r 2 ≤ L*h.h₂+0 at hcp₂
  change ρ*r 0+ρ*r 1+ρ*r 2 ≤ L*(lpReceiver1 h μ+lpJoint h μ)+1+η+0 at ht₁
  change ρ*r 0+ρ*r 1+ρ*r 2 ≤ L*(lpReceiver2 h μ+lpJoint h μ)+1+η+0 at ht₂
  let d := |H - L*h.h₁₂| + 2*η + 3
  have hcancel : L*(d/L) = d := by field_simp
  refine ⟨ν,μ,hν,hobj,hμ,?_ ,?_,?_ ,?_,?_ ,?_⟩
  all_goals
    apply (mul_le_mul_iff_of_pos_left hL).mp
    change _ ≤ L * (_ + d/L)
    simp only [mul_add, hcancel]
    dsimp only [d]
    linarith only [hr₀,hr₁,hr₂,hc₁,hc₂,hcp₁,hcp₂,ht₁,ht₂,hη]

private theorem hanObjective_ge_closed (h : LPEntropies) (q : ℝ) :
    IsClosed {e : ℝ | ∃ ν μ : Fin 4 → ℝ, ν ∈ Set.Icc 0 1 ∧ SlackedHan h e ν μ ∧ q ≤ lpObjective ν} := by
  let K : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := Set.Icc 0 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let B : Set (ℝ × ((Fin 4 → ℝ) × (Fin 4 → ℝ))) :=
    {x | SlackedHan h x.1 x.2.1 x.2.2 ∧ q ≤ lpObjective x.2.1}
  have hB : IsClosed B := by
    dsimp only [B, SlackedHan, lpSimplex]
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Set.ofPred_and]
    repeat' apply IsClosed.inter
    all_goals first | apply isClosed_le | apply isClosed_eq
    all_goals
      try simp only [lpObjective,lpDemand0,lpDemand1,lpDemand2,lpReceiver1,lpReceiver2,lpJoint]
      fun_prop
  let A : Set (ℝ × K) := (fun x => (x.1,x.2.val)) ⁻¹' B
  have hA : IsClosed A := hB.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace A hA using 1
  ext e
  constructor
  · rintro ⟨ν,μ,hν,hf,hq⟩
    have hbound (j : Fin 4) : μ j ≤ 1 := by
      have hs : ∑ i, μ i = 1 := by simpa only [Fin.sum_univ_four,lpObjective] using hf.1.2
      rw [← hs]
      exact Finset.single_le_sum (fun i _ => hf.1.1 i) (Finset.mem_univ j)
    exact ⟨(e,⟨(ν,μ),⟨⟨hν.1,hf.1.1⟩,⟨hν.2,hbound⟩⟩⟩),⟨hf,hq⟩,rfl⟩
  · rintro ⟨⟨e,⟨⟨ν,μ⟩,hK⟩⟩,⟨hf,hq⟩,rfl⟩
    exact ⟨ν,μ,⟨hK.1.1,hK.2.1⟩,hf,hq⟩

private theorem slackedHan_zero_le_kappa {h : LPEntropies} (hh : h.InOpenCone)
    {ν μ : Fin 4 → ℝ} (hν : ν ∈ Set.Icc 0 1) (hf : SlackedHan h 0 ν μ) :
    lpObjective ν ≤ kappaLP h := by
  rcases hf with ⟨hμ,h₁,h₂,h₁',h₂',ht₁,ht₂⟩
  have hHan : HanFeasible h ν μ := by
    refine ⟨hν.1,hμ,le_min (by simpa using h₁) (by simpa using h₂),by simpa using h₁',
      by simpa using h₂',?_⟩
    rw [← min_add_add_right]
    exact le_min (by simpa using ht₁) (by simpa using ht₂)
  rw [asymmetricLp_equalization hh]
  exact (asymmetricLp_attained hh).2.2 ⟨ν,μ,hHan,rfl⟩

private theorem graph_separationRatio_unitInterval {M₁ M₂ : ℕ} (G : Finset (Fin M₁ × Fin M₂))
    (hG : 2 ≤ G.card) :
    separationRatio (edgeSource G (Finset.card_pos.mp ((by decide : 0 < 2).trans_le hG)))
      (graphChannel G) ∈ Set.Icc (0 : ℝ) 1 := by
  have hE : G.Nonempty := Finset.card_pos.mp ((by decide : 0 < 2).trans_le hG)
  let P := edgeSource G hE
  let W := graphChannel G
  let : Nonempty (Fin M₁) := ⟨hE.choose.1⟩
  let : Nonempty (Fin M₂) := ⟨hE.choose.2⟩
  let : Nonempty ↥G := ⟨⟨hE.choose,hE.choose_spec⟩⟩
  have hH : 0 < shannonEntropy P := by
    rw [show P = edgeSource G hE from rfl, shannonEntropy_edgeSource]
    have hc : (2 : ℝ) ≤ G.card := by exact_mod_cast hG
    exact Real.logb_pos (by norm_num) (by linarith)
  have hzeroFeasible : (0 : ℝ) ∈ feasibleRatios (grayWynerRegion P) (commonPrivateCapacity W) := by
    refine ⟨le_rfl,trivialVertices P 0,trivialSplitRegion_subset_grayWynerRegion P
      (trivialVertex_mem_trivialSplitRegion P 0),?_⟩
    simpa only [zero_smul] using zero_mem_commonPrivateCapacity W
  exact ⟨le_csSup (separationRatios_bddAbove P W hH) hzeroFeasible,
    (separation_operational_order_verified P W hH).2.trans (optimalBcTransmissionRatio_graph G hG).le⟩

/-- For any sequence of rectangular graph profiles with vanishing normalized
overhead and joint entropy error, the limsup of the operational separation
ratio is at most the asymmetric LP optimum. -/
theorem asymmetric_graph_operational_upper
    {h : LPEntropies} (hh : h.InOpenCone) (M₁ M₂ : ℕ → ℕ)
    (G : ∀ n, Finset (Fin (M₁ n) × Fin (M₂ n))) (hG : ∀ n, 2 ≤ (G n).card)
    (L η : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hη : ∀ n, 0 ≤ η n)
    (hU : ∀ n, log2 (M₁ n : ℝ) ≤ L n*h.h₁) (hV : ∀ n, log2 (M₂ n : ℝ) ≤ L n*h.h₂)
    (hb : ∀ n (μ : ProbDist (Fin (M₁ n) × Fin (M₂ n))), (∀ z, 0 < μ.pmf z → z ∈ G n) →
      ∃ w : Fin 4 → ℝ, lpSimplex w ∧ L n*lpDemand1 h w-1 ≤ shannonEntropy μ.fst ∧
        L n*lpDemand2 h w-1 ≤ shannonEntropy μ.snd ∧ shannonEntropy μ ≤ L n*lpJoint h w+η n)
    (herror : Tendsto (fun n => (|log2 ((G n).card : ℝ)-L n*h.h₁₂|+2*η n+3)/L n) atTop (𝓝 0))
    : limsup (fun n => separationRatio (edgeSource (G n)
      (Finset.card_pos.mp ((by decide : 0 < 2).trans_le (hG n)))) (graphChannel (G n))) atTop ≤
      kappaLP h := by
  let sep (n : ℕ) := separationRatio (edgeSource (G n)
    (Finset.card_pos.mp ((by decide : 0 < 2).trans_le (hG n)))) (graphChannel (G n))
  have hbdd : IsBoundedUnder (· ≤ ·) atTop sep :=
    ⟨1,eventually_map.mpr (Eventually.of_forall fun n => (graph_separationRatio_unitInterval (G n) (hG n)).2)⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop sep :=
    isCoboundedUnder_le_of_le atTop (fun n => (graph_separationRatio_unitInterval (G n) (hG n)).1)
  apply (limsup_le_iff' hcobdd hbdd).mpr
  intro bound hbound
  let ε := bound - kappaLP h
  have hε : 0 < ε := sub_pos.mpr hbound
  have heq : kappaLP h + ε = bound := by dsimp [ε]; ring
  rw [← heq]
  let A := {e : ℝ | ∃ ν μ : Fin 4 → ℝ, ν ∈ Set.Icc 0 1 ∧ SlackedHan h e ν μ ∧
    kappaLP h+ε ≤ lpObjective ν}
  have hA : IsClosed A := hanObjective_ge_closed h _
  have hzero : (0 : ℝ) ∉ A := by
    rintro ⟨ν,μ,hν,hf,hq⟩
    linarith only [slackedHan_zero_le_kappa hh hν hf,hq,hε]
  filter_upwards [herror.eventually (hA.isOpen_compl.mem_nhds hzero)] with n hn
  let E := G n
  have hE : E.Nonempty := Finset.card_pos.mp ((by decide : 0 < 2).trans_le (hG n))
  let P := edgeSource E hE
  let W := graphChannel E
  let : Nonempty (Fin (M₁ n)) := ⟨hE.choose.1⟩
  let : Nonempty (Fin (M₂ n)) := ⟨hE.choose.2⟩
  let : Nonempty ↥E := ⟨⟨hE.choose,hE.choose_spec⟩⟩
  have hH : 0 < shannonEntropy P := by
    rw [show P = edgeSource E hE from rfl, shannonEntropy_edgeSource]
    have hc : (2 : ℝ) ≤ E.card := by exact_mod_cast hG n
    exact Real.logb_pos (by norm_num) (by linarith)
  have hR : separationRatio P W ≤ 1 :=
    (separation_operational_order_verified P W hH).2.trans (optimalBcTransmissionRatio_graph E (hG n)).le
  have hzeroFeasible : (0 : ℝ) ∈ feasibleRatios (grayWynerRegion P) (commonPrivateCapacity W) := by
    refine ⟨le_rfl,trivialVertices P 0,trivialSplitRegion_subset_grayWynerRegion P
      (trivialVertex_mem_trivialSplitRegion P 0),?_⟩
    simpa only [zero_smul] using zero_mem_commonPrivateCapacity W
  change separationRatio P W ≤ _
  apply csSup_le ⟨0,hzeroFeasible⟩
  intro ρ hfeas
  have hρ₁ : ρ ≤ 1 := (le_csSup (separationRatios_bddAbove P W hH) hfeas).trans hR
  obtain ⟨hρ,r,hs,hc⟩ := hfeas
  change r ∈ grayWynerRegion (edgeSource E hE) at hs
  change ρ • r ∈ commonPrivateCapacity (graphChannel E) at hc
  obtain ⟨ν,μ,hν,hobj,hf⟩ := slackedHan_of_approximations (hL n) (hη n) hρ hρ₁
    (asymmetric_graph_source_approximation E hE h (L n) (η n) (hb n) hs)
    (asymmetric_graph_channel_approximation E hE h (L n) (η n) (by simpa using hU n)
      (by simpa using hV n) (hb n) hc)
  by_contra! ht
  rw [show shannonEntropy P = log2 (E.card : ℝ) from shannonEntropy_edgeSource E hE] at hf
  exact hn ⟨ν,μ,hν,hf,hobj.symm ▸ ht.le⟩

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

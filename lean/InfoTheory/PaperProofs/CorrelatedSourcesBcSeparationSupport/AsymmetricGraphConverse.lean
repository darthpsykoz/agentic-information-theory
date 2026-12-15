import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphChannelConverse
import Mathlib.Topology.Maps.Proper.Basic

/-! From conditional entropy domination on a graph to the operational Han-form constraints. -/

open Filter InfoTheory.Bridge InfoTheory.Known.Operational InfoTheory.Problems.CorrelatedSourcesOverBc
open InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers (map_pair_snd)
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

/-- A common set of normalized channel weights satisfies the two common,
two common/private and two total constraints with finite slack. -/
def ApproximateHanChannel (h : LPEntropies) (L η d : ℝ) (r : Rates) : Prop :=
  ∃ w : Fin 4 → ℝ, lpSimplex w ∧
    r 0 ≤ L*lpReceiver1 h w+1+d ∧ r 0 ≤ L*lpReceiver2 h w+1+d ∧
    r 0+r 1 ≤ L*h.h₁+d ∧ r 0+r 2 ≤ L*h.h₂+d ∧
    r 0+r 1+r 2 ≤ L*(lpReceiver1 h w+lpJoint h w)+1+η+d ∧
    r 0+r 1+r 2 ≤ L*(lpReceiver2 h w+lpJoint h w)+1+η+d

/-- The source bounds retain the same normalized weights for all three rates. -/
def ApproximateGrayWyner (h : LPEntropies) (L η H : ℝ) (r : Rates) : Prop :=
  ∃ w : Fin 4 → ℝ, lpSimplex w ∧
    H-L*lpJoint h w-η ≤ r 0 ∧ L*lpDemand1 h w-1 ≤ r 1 ∧ L*lpDemand2 h w-1 ≤ r 2

private theorem lpSimplex_compact : IsCompact {w : Fin 4 → ℝ | lpSimplex w} := by
  have hclosed : IsClosed {w : Fin 4 → ℝ | lpSimplex w} := by
    have hn : IsClosed {w : Fin 4 → ℝ | ∀ j, 0 ≤ w j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have hs : IsClosed {w : Fin 4 → ℝ | lpObjective w = 1} :=
      isClosed_eq (by unfold lpObjective; fun_prop) continuous_const
    exact hn.inter hs
  refine (isCompact_Icc (a := (0 : Fin 4 → ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
  intro w hw
  refine ⟨hw.1,fun j => ?_⟩
  have hs : ∑ j, w j = 1 := by simpa [Fin.sum_univ_four,lpObjective] using hw.2
  change w j ≤ (1 : ℝ)
  rw [← hs]
  exact Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ j)

private theorem approximateHanChannel_closed (h : LPEntropies) (L η : ℝ) :
    IsClosed {x : Rates × ℝ | ApproximateHanChannel h L η x.2 x.1} := by
  let : CompactSpace {w : Fin 4 → ℝ // lpSimplex w} := isCompact_iff_compactSpace.mp lpSimplex_compact
  let A : Set ((Rates × ℝ) × {w : Fin 4 → ℝ // lpSimplex w}) := {x |
    x.1.1 0 ≤ L*lpReceiver1 h x.2.val+1+x.1.2 ∧ x.1.1 0 ≤ L*lpReceiver2 h x.2.val+1+x.1.2 ∧
    x.1.1 0+x.1.1 1 ≤ L*h.h₁+x.1.2 ∧ x.1.1 0+x.1.1 2 ≤ L*h.h₂+x.1.2 ∧
    x.1.1 0+x.1.1 1+x.1.1 2 ≤ L*(lpReceiver1 h x.2.val+lpJoint h x.2.val)+1+η+x.1.2 ∧
    x.1.1 0+x.1.1 1+x.1.1 2 ≤ L*(lpReceiver2 h x.2.val+lpJoint h x.2.val)+1+η+x.1.2}
  have hc (j : Fin 4) : Continuous (fun x : (Rates × ℝ) × {w : Fin 4 → ℝ // lpSimplex w} => x.2.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have hA : IsClosed A := by
    dsimp only [A]
    simp only [Set.ofPred_and]
    repeat' apply IsClosed.inter
    all_goals apply isClosed_le
    all_goals
      try simp only [lpReceiver1, lpReceiver2, lpJoint]
      fun_prop
  convert isClosedMap_fst_of_compactSpace A hA using 1
  ext x
  constructor
  · rintro ⟨w,hw,hr⟩
    exact ⟨(x,⟨w,hw⟩),hr,rfl⟩
  · rintro ⟨⟨y,w⟩,hr,rfl⟩
    exact ⟨w.val,w.property,hr⟩

private theorem approximateGrayWyner_closed (h : LPEntropies) (L η H : ℝ) :
    IsClosed {r | ApproximateGrayWyner h L η H r} := by
  let : CompactSpace {w : Fin 4 → ℝ // lpSimplex w} := isCompact_iff_compactSpace.mp lpSimplex_compact
  let A : Set (Rates × {w : Fin 4 → ℝ // lpSimplex w}) := {x | H-L*lpJoint h x.2.val-η ≤ x.1 0 ∧
    L*lpDemand1 h x.2.val-1 ≤ x.1 1 ∧ L*lpDemand2 h x.2.val-1 ≤ x.1 2}
  have hc (j : Fin 4) : Continuous (fun x : Rates × {w : Fin 4 → ℝ // lpSimplex w} => x.2.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have hA : IsClosed A := by
    dsimp only [A]
    simp only [Set.ofPred_and]
    repeat' apply IsClosed.inter
    all_goals apply isClosed_le
    all_goals
      try simp only [lpJoint, lpDemand1, lpDemand2]
      fun_prop
  convert isClosedMap_fst_of_compactSpace A hA using 1
  ext x
  constructor
  · rintro ⟨w,hw,hr⟩
    exact ⟨(x,⟨w,hw⟩),hr,rfl⟩
  · rintro ⟨⟨y,w⟩,hr,rfl⟩
    exact ⟨w.val,w.property,hr⟩

/-- The printed Gray–Wyner side of the asymmetric graph converse. The
auxiliary's genuine uniform-edge marginal yields the common-demand bound. -/
theorem asymmetric_graph_source_approximation {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (G : Finset (U × V)) (hG : G.Nonempty) (h : LPEntropies) (L η : ℝ)
    (hB : ∀ μ : ProbDist (U × V), (∀ z, 0 < μ.pmf z → z ∈ G) →
      ∃ ω : Fin 4 → ℝ, lpSimplex ω ∧ L * lpDemand1 h ω - 1 ≤ shannonEntropy μ.fst ∧
        L * lpDemand2 h ω - 1 ≤ shannonEntropy μ.snd ∧ shannonEntropy μ ≤ L * lpJoint h ω + η)
    {r : Rates} (hr : r ∈ grayWynerRegion (edgeSource G hG)) :
    ApproximateGrayWyner h L η (shannonEntropy (edgeSource G hG)) r := by
  rw [grayWynerRegion_eq_closure] at hr
  let S := {r | ApproximateGrayWyner h L η (shannonEntropy (edgeSource G hG)) r}
  have hsub : grayWynerAuxiliaryRates (edgeSource G hG) ⊆ S := by
    rintro x ⟨m,Q,hQ,h₀,h₁,h₂⟩
    have hs (z : U × V) (a : Fin m) (hz : 0 < Q.pmf (z,a)) : z ∈ G := by
      have hpos : 0 < Q.fst.pmf z := hz.trans_le (by
        unfold ProbDist.fst
        exact Finset.single_le_sum (fun a' _ => Q.nonneg (z,a')) (Finset.mem_univ a))
      rw [hQ] at hpos
      by_contra h
      simp [edgeSource,h] at hpos
    obtain ⟨w,hw,hwl,hwr,hwj⟩ := graph_conditional_dominance G Q hs h L η hB
    refine ⟨w,hw,?_,hwl.trans h₁,hwr.trans h₂⟩
    have he : mutualInfo Q = shannonEntropy (edgeSource G hG) - condEntropy Q := by
      unfold mutualInfo condEntropy
      rw [hQ]
      ring
    linarith only [he,h₀,hwj]
  exact closure_minimal hsub (approximateGrayWyner_closed h L η _) hr

private theorem entropy_regroup_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [Nonempty C]
    (P : ProbDist A) (f : A → B) (g : A → C) (hi : Function.Injective (fun a => (f a,g a))) :
    shannonEntropy P ≤ shannonEntropy (P.map f) + log2 (Fintype.card C : ℝ) := by
  let Q := P.map (fun a => (f a,g a))
  have hQ : shannonEntropy Q = shannonEntropy P := shannonEntropy_map_of_injective _ hi P
  have hf : Q.fst = P.map f := by rw [← map_fst_eq_fst]; exact map_comp_eq P _ _
  have hg := shannonEntropy_le_log2_card Q.snd
  have hm := mutualInfo_nonneg Q
  unfold mutualInfo at hm
  rw [hQ,hf] at hm
  linarith

private theorem entropy_word_card_bound {A Y : Type*} [Fintype A] [Fintype Y] [Nonempty Y]
    (P : ProbDist A) {n : ℕ} (y : A → Fin n → Y) :
    shannonEntropy (P.map y) ≤ (n : ℝ)*log2 (Fintype.card Y : ℝ) := by
  refine (shannonEntropy_le_log2_card _).trans_eq ?_
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact Real.logb_pow 2 _ _

section Words

variable {U V Ω A : Type*} [Fintype U] [Fintype V] [Fintype Ω] [Fintype A]

private theorem asymmetric_graph_word_moments (G : Finset (U × V)) (P : ProbDist Ω) {n : ℕ}
    (hn : 0 < n) (y : Ω → Fin n → U × V) (side : Ω → A) (hy : ∀ z i, y z i ∈ G)
    (h : LPEntropies) (L η : ℝ)
    (hb : ∀ μ : ProbDist (U × V), (∀ z, 0 < μ.pmf z → z ∈ G) →
      ∃ ω : Fin 4 → ℝ, lpSimplex ω ∧ L * lpDemand1 h ω - 1 ≤ shannonEntropy μ.fst ∧
        L * lpDemand2 h ω - 1 ≤ shannonEntropy μ.snd ∧ shannonEntropy μ ≤ L * lpJoint h ω + η) :
    ∃ w : Fin 4 → ℝ, lpSimplex w ∧
      (n : ℝ)*(L*lpDemand1 h w-1) ≤ condEntropy (P.map (fun z => (fun i => (y z i).1,side z))) ∧
      (n : ℝ)*(L*lpDemand2 h w-1) ≤ condEntropy (P.map (fun z => (fun i => (y z i).2,side z))) ∧
      condEntropy (P.map (fun z => (y z,side z))) ≤ (n : ℝ)*(L*lpJoint h w+η) := by
  let J (i : Fin n) := P.map (fun z => (y z i,(side z,suffixVec i (y z))))
  let J₁ (i : Fin n) := (J i).map (fun z => (z.1.1,z.2))
  let J₂ (i : Fin n) := (J i).map (fun z => (z.1.2,z.2))
  let S₁ (i : Fin n) := P.map (fun z => ((y z i).1,(side z,suffixVec i (fun j => (y z j).1))))
  let S₂ (i : Fin n) := P.map (fun z => ((y z i).2,(side z,suffixVec i (fun j => (y z j).2))))
  have hd₁ (i : Fin n) : condEntropy (J₁ i) ≤ condEntropy (S₁ i) := by
    have ht := condEntropy_le_map_right (J₁ i) (fun z => (z.1,fun j => (z.2 j).1))
    simp only [J₁,J,S₁,map_comp_eq,Function.comp_def,Prod.map,id_eq] at ht ⊢
    exact ht
  have hd₂ (i : Fin n) : condEntropy (J₂ i) ≤ condEntropy (S₂ i) := by
    have ht := condEntropy_le_map_right (J₂ i) (fun z => (z.1,fun j => (z.2 j).2))
    simp only [J₂,J,S₂,map_comp_eq,Function.comp_def,Prod.map,id_eq] at ht ⊢
    exact ht
  have hJ (i : Fin n) (x : U × V) a (hpos : 0 < (J i).pmf (x,a)) : x ∈ G := by
    by_contra h
    have hz (z : Ω) : (y z i, (side z, suffixVec i (y z))) ≠ (x,a) :=
      fun he => by
        have he' : y z i = x := congrArg Prod.fst he
        exact h (he' ▸ hy z i)
    simp [J, ProbDist.map,hz] at hpos
  choose w hw₀ hw₁ hw₂ hw₃ using fun i => graph_conditional_dominance G (J i) (hJ i) h L η hb
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let u : ProbDist (Fin n) := ProbDist.uniform
  let wAvg (j : Fin 4) := ∑ i, u.pmf i*w i j
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmean (f : Fin n → ℝ) : (n : ℝ)*(∑ i, u.pmf i*f i) = ∑ i, f i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [u, ProbDist.uniform,Fintype.card_fin]
    rw [← mul_assoc, mul_one_div_cancel hn',one_mul]
  have hm₁ : (n : ℝ)*lpDemand1 h wAvg = ∑ i, lpDemand1 h (w i) := by
    rw [show lpDemand1 h wAvg = _ from lpDemand1_average u h w,hmean]
  have hm₂ : (n : ℝ)*lpDemand2 h wAvg = ∑ i, lpDemand2 h (w i) := by
    rw [show lpDemand2 h wAvg = _ from lpDemand2_average u h w,hmean]
  have hm₃ : (n : ℝ)*lpJoint h wAvg = ∑ i, lpJoint h (w i) := by
    rw [show lpJoint h wAvg = _ from lpJoint_average u h w,hmean]
  have hchain := reverse_condEntropyWord_sum P y side
  have hchain₁ := reverse_condEntropyWord_sum P (fun z i => (y z i).1) side
  have hchain₂ := reverse_condEntropyWord_sum P (fun z i => (y z i).2) side
  change condEntropy (P.map (fun z => (y z,side z))) = ∑ i, condEntropy (J i) at hchain
  change condEntropy (P.map (fun z => (fun i => (y z i).1,side z))) = ∑ i, condEntropy (S₁ i) at hchain₁
  change condEntropy (P.map (fun z => (fun i => (y z i).2,side z))) = ∑ i, condEntropy (S₂ i) at hchain₂
  have hs₁ : (∑ i, (L*lpDemand1 h (w i)-1)) ≤ ∑ i, condEntropy (S₁ i) :=
    Finset.sum_le_sum fun i _ => (hw₁ i).trans (hd₁ i)
  have hs₂ : (∑ i, (L*lpDemand2 h (w i)-1)) ≤ ∑ i, condEntropy (S₂ i) :=
    Finset.sum_le_sum fun i _ => (hw₂ i).trans (hd₂ i)
  have hs₃ : (∑ i, condEntropy (J i)) ≤ ∑ i, (L*lpJoint h (w i)+η) :=
    Finset.sum_le_sum fun i _ => hw₃ i
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← hm₁,← hm₂,← hm₃,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs₁ hs₂ hs₃
  exact ⟨wAvg,average_lpSimplex u w hw₀,by linarith only [hchain₁,hs₁],
    by linarith only [hchain₂,hs₂],by linarith only [hchain,hs₃]⟩

end Words

section Codes

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

set_option maxHeartbeats 1800000 in
private theorem asymmetric_graph_code_approximation (G : Finset (U × V)) (hG : G.Nonempty)
    (h : LPEntropies) (L η : ℝ)
    (hU : log2 (Fintype.card U : ℝ) ≤ L*h.h₁) (hV : log2 (Fintype.card V : ℝ) ≤ L*h.h₂)
    (hb : ∀ μ : ProbDist (U × V), (∀ z, 0 < μ.pmf z → z ∈ G) →
      ∃ ω : Fin 4 → ℝ, lpSimplex ω ∧ L * lpDemand1 h ω - 1 ≤ shannonEntropy μ.fst ∧
        L * lpDemand2 h ω - 1 ≤ shannonEntropy μ.snd ∧ shannonEntropy μ ≤ L * lpJoint h ω + η)
    {n : ℕ} (hn : 0 < n) (r : Rates)
    (C : CommonPrivateCode (graphChannel G) n (messageCount n (r 0)) (messageCount n (r 1)) (messageCount n (r 2)))
    (hC : C.averageError ≤ 1/2) : ApproximateHanChannel h L η (4/(n : ℝ)) r := by
  let m₀ := messageCount n (r 0)
  let m₁ := messageCount n (r 1)
  let m₂ := messageCount n (r 2)
  let Msg := Fin m₀ × Fin m₁ × Fin m₂
  have hm (x : ℝ) : 0 < messageCount n x := Nat.zero_lt_one.trans_le (le_max_left 1 _)
  let : Nonempty U := ⟨hG.choose.1⟩
  let : Nonempty V := ⟨hG.choose.2⟩
  let : Nonempty (Fin m₁) := ⟨⟨0,hm _⟩⟩
  let : Nonempty (Fin m₂) := ⟨⟨0,hm _⟩⟩
  let : Nonempty (Fin m₁ × Fin m₂) := inferInstance
  obtain ⟨Good,hGood,hhalf,hdec⟩ := graph_successful_code_messages (hm _) (hm _) (hm _) C hC
  let : Nonempty ↥Good := ⟨⟨hGood.choose,hGood.choose_spec⟩⟩
  let P : ProbDist ↥Good := ProbDist.uniform
  let y (m : ↥Good) (i : Fin n) := (C.encode m.val i).val
  let side (m : ↥Good) := m.val.1
  let y₁ (m : ↥Good) (i : Fin n) := (y m i).1
  let y₂ (m : ↥Good) (i : Fin n) := (y m i).2
  let s₁ (m : ↥Good) := (m.val.1,m.val.2.1)
  let s₂ (m : ↥Good) := (m.val.1,m.val.2.2)
  have hs₁ (m : ↥Good) : C.decode₁ (y₁ m) = s₁ m := (hdec m m.property).1
  have hs₂ (m : ↥Good) : C.decode₂ (y₂ m) = s₂ m := (hdec m m.property).2
  have hinj : Function.Injective y := by
    intro x z he
    have ha := congrArg (fun u : Fin n → U×V => C.decode₁ (fun i => (u i).1)) he
    have hb' := congrArg (fun u : Fin n → U×V => C.decode₂ (fun i => (u i).2)) he
    change C.decode₁ (y₁ x) = C.decode₁ (y₁ z) at ha
    change C.decode₂ (y₂ x) = C.decode₂ (y₂ z) at hb'
    rw [hs₁,hs₁] at ha
    rw [hs₂,hs₂] at hb'
    exact Subtype.ext (Prod.ext (Prod.mk.inj ha).1 (Prod.ext (Prod.mk.inj ha).2 (Prod.mk.inj hb').2))
  obtain ⟨w,hw,hleft,hright,hpair⟩ := asymmetric_graph_word_moments G P hn y side
    (fun m i => (C.encode m.val i).property) h L η hb
  have hsides₁ (m : ↥Good) : (C.decode₁ (y₁ m)).1 = side m := congrArg Prod.fst (hs₁ m)
  have hsides₂ (m : ↥Good) : (C.decode₂ (y₂ m)).1 = side m := congrArg Prod.fst (hs₂ m)
  have hcard₁ := entropy_word_card_bound P y₁ |>.trans (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg n))
  have hcard₂ := entropy_word_card_bound P y₂ |>.trans (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg n))
  change _ ≤ condEntropy (P.map (fun m => (y₁ m,side m))) at hleft
  change _ ≤ condEntropy (P.map (fun m => (y₂ m,side m))) at hright
  rw [graph_condEntropy_recovered_side P y₁ side (fun z => (C.decode₁ z).1) hsides₁] at hleft
  rw [graph_condEntropy_recovered_side P y₂ side (fun z => (C.decode₂ z).1) hsides₂] at hright
  rw [graph_condEntropy_recovered_side P y side (fun z => (C.decode₁ (fun i => (z i).1)).1) hsides₁,
    shannonEntropy_map_of_injective _ hinj] at hpair
  have hc₁ : shannonEntropy (P.map side) ≤ (n : ℝ)*(L*lpReceiver1 h w+1) := by
    unfold lpReceiver1 lpDemand1 at *
    linarith only [hleft,hcard₁]
  have hc₂ : shannonEntropy (P.map side) ≤ (n : ℝ)*(L*lpReceiver2 h w+1) := by
    unfold lpReceiver2 lpDemand2 at *
    linarith only [hright,hcard₂]
  have htotal₁ : shannonEntropy P ≤ (n : ℝ)*(L*(lpReceiver1 h w+lpJoint h w)+1+η) := by
    linarith only [hpair,hc₁]
  have htotal₂ : shannonEntropy P ≤ (n : ℝ)*(L*(lpReceiver2 h w+lpJoint h w)+1+η) := by
    linarith only [hpair,hc₂]
  have hm₀' : (0 : ℝ) < m₀ := by exact_mod_cast hm (r 0)
  have hm₁' : (0 : ℝ) < m₁ := by exact_mod_cast hm (r 1)
  have hm₂' : (0 : ℝ) < m₂ := by exact_mod_cast hm (r 2)
  have hpGood : 0 < (Good.card : ℝ) := by exact_mod_cast hGood.card_pos
  have hUniform : shannonEntropy P = log2 (Good.card : ℝ) := by
    rw [show P = ProbDist.uniform from rfl,InfoTheory.Known.shannonEntropy_uniform,Fintype.card_coe]
  let l₀ := log2 (m₀ : ℝ)
  let l₁ := log2 (m₁ : ℝ)
  let l₂ := log2 (m₂ : ℝ)
  have hlog : log2 ((m₀ : ℝ)*m₁*m₂) = l₀+l₁+l₂ := by
    change Real.logb 2 ((m₀ : ℝ)*m₁*m₂) = _
    rw [Real.logb_mul (mul_pos hm₀' hm₁').ne' hm₂'.ne',Real.logb_mul hm₀'.ne' hm₁'.ne']
    rfl
  have hhalf' : (m₀ : ℝ)*m₁*m₂ ≤ 2*(Good.card : ℝ) := by
    simpa only [Nat.cast_mul] using hhalf
  have hcounts := graph_log2_mono (mul_pos (mul_pos hm₀' hm₁') hm₂') hhalf'
  rw [hlog,graph_log2_two_mul _ hpGood,← hUniform] at hcounts
  have hp : shannonEntropy P ≤ shannonEntropy (P.map side) + log2 ((m₁ : ℝ)*m₂) := by
    have ht := entropy_regroup_le P side (fun m => m.val.2) (fun _ _ he => Subtype.ext he)
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using ht
  have hp₁ : shannonEntropy P ≤ shannonEntropy (P.map s₁) + l₂ := by
    have hi : Function.Injective (fun m : ↥Good => (s₁ m,m.val.2.2)) := by
      intro a b he
      exact Subtype.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj he).1).1
        (Prod.ext (Prod.mk.inj (Prod.mk.inj he).1).2 (Prod.mk.inj he).2))
    simpa only [Fintype.card_fin,l₂] using entropy_regroup_le P s₁ (fun m => m.val.2.2) hi
  have hp₂ : shannonEntropy P ≤ shannonEntropy (P.map s₂) + l₁ := by
    have hi : Function.Injective (fun m : ↥Good => (s₂ m,m.val.2.1)) := by
      intro a b he
      exact Subtype.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj he).1).1
        (Prod.ext (Prod.mk.inj he).2 (Prod.mk.inj (Prod.mk.inj he).1).2))
    simpa only [Fintype.card_fin,l₁] using entropy_regroup_le P s₂ (fun m => m.val.2.1) hi
  have hlog₁₂ : log2 ((m₁ : ℝ)*m₂) = l₁+l₂ := Real.logb_mul hm₁'.ne' hm₂'.ne'
  rw [hlog₁₂] at hp
  have hs₁' : shannonEntropy (P.map s₁) ≤ shannonEntropy (P.map y₁) := by
    rw [show s₁ = C.decode₁ ∘ y₁ from funext fun m => (hs₁ m).symm,← map_comp_eq]
    exact shannonEntropy_map_le _ _
  have hs₂' : shannonEntropy (P.map s₂) ≤ shannonEntropy (P.map y₂) := by
    rw [show s₂ = C.decode₂ ∘ y₂ from funext fun m => (hs₂ m).symm,← map_comp_eq]
    exact shannonEntropy_map_le _ _
  have hR₀ : (n : ℝ)*r 0 ≤ l₀+1 := graph_messageCount_log_lower n _
  have hR₁ : (n : ℝ)*r 1 ≤ l₁+1 := graph_messageCount_log_lower n _
  have hR₂ : (n : ℝ)*r 2 ≤ l₂+1 := graph_messageCount_log_lower n _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfour : (n : ℝ)*(4/(n : ℝ)) = 4 := by field_simp
  refine ⟨w,hw,?_ ,?_,?_ ,?_,?_ ,?_⟩
  all_goals apply (mul_le_mul_iff_of_pos_left hnpos).mp; nlinarith only [hfour,hcounts,hp,hp₁,hp₂,hc₁,hc₂,
    htotal₁,htotal₂,hs₁',hs₂',hcard₁,hcard₂,hR₀,hR₁,hR₂]

/-- The operational graph-channel converse has one witness for both common
cuts and both sum cuts, with no conditional coding assumption. -/
theorem asymmetric_graph_channel_approximation (G : Finset (U × V)) (hG : G.Nonempty)
    (h : LPEntropies) (L η : ℝ)
    (hU : log2 (Fintype.card U : ℝ) ≤ L*h.h₁) (hV : log2 (Fintype.card V : ℝ) ≤ L*h.h₂)
    (hb : ∀ μ : ProbDist (U × V), (∀ z, 0 < μ.pmf z → z ∈ G) →
      ∃ ω : Fin 4 → ℝ, lpSimplex ω ∧ L * lpDemand1 h ω - 1 ≤ shannonEntropy μ.fst ∧
        L * lpDemand2 h ω - 1 ≤ shannonEntropy μ.snd ∧ shannonEntropy μ ≤ L * lpJoint h ω + η)
    {r : Rates} (hr : r ∈ commonPrivateCapacity (graphChannel G)) : ApproximateHanChannel h L η 0 r := by
  let F := {x : Rates × ℝ | ApproximateHanChannel h L η x.2 x.1}
  have hf : IsClosed F := approximateHanChannel_closed _ _ _
  let S := {r | ApproximateHanChannel h L η 0 r}
  have hclosed : IsClosed S := hf.preimage (continuous_id.prodMk continuous_const)
  have hsub : {r | IsCommonPrivateAchievable (graphChannel G) r} ⊆ S := by
    intro a ha
    obtain ⟨N,hN⟩ := ha.2 (1/2) (by norm_num)
    let f (n : ℕ) := (a,4/((n : ℕ) : ℝ))
    have hlim : Tendsto f atTop (𝓝 (a,0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_div_atTop_nhds_zero_nat 4)
    have hev : ∀ᶠ n : ℕ in atTop, f n ∈ F := by
      filter_upwards [eventually_ge_atTop (max N 1)] with n hn
      obtain ⟨C,hC⟩ := hN n ((le_max_left _ _).trans hn)
      exact asymmetric_graph_code_approximation G hG h L η hU hV hb ((le_max_right _ _).trans hn) a C hC
    exact hf.mem_of_tendsto hlim hev
  exact closure_minimal hsub hclosed hr

end Codes

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

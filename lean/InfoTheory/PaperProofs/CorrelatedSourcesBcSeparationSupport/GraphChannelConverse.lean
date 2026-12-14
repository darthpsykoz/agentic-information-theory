import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphBucketing
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.SuperpositionConverse

/-! The operational weighted converse for deterministic bipartite graph channels. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers (map_pair_fst map_pair_snd)
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

section Conditional

variable {U V Ω A : Type*} [Fintype U] [Fintype V] [Fintype Ω] [Fintype A]

private theorem graph_word_entropy_penalty (G : Finset (U × V)) (P : ProbDist Ω)
    {n : ℕ} (y : Ω → Fin n → U × V) (side : Ω → A)
    (hy : ∀ z i, y z i ∈ G) (c B : ℝ) (hc : 0 ≤ c)
    (hB : ∀ μ : ProbDist (U × V), (∀ z, 0 < μ.pmf z → z ∈ G) →
      shannonEntropy μ - c * (shannonEntropy μ.fst + shannonEntropy μ.snd) ≤ B) :
    condEntropy (P.map (fun z => (y z, side z))) -
      c * (condEntropy (P.map (fun z => (fun i => (y z i).1, side z))) +
        condEntropy (P.map (fun z => (fun i => (y z i).2, side z)))) ≤ n * B := by
  let J (i : Fin n) := P.map (fun z => (y z i, (side z, suffixVec i (y z))))
  let J₁ (i : Fin n) := (J i).map (fun z => (z.1.1,z.2))
  let J₂ (i : Fin n) := (J i).map (fun z => (z.1.2,z.2))
  let S₁ (i : Fin n) :=
    P.map (fun z => ((y z i).1, (side z, suffixVec i (fun j => (y z j).1))))
  let S₂ (i : Fin n) :=
    P.map (fun z => ((y z i).2, (side z, suffixVec i (fun j => (y z j).2))))
  have hd₁ (i : Fin n) : condEntropy (J₁ i) ≤ condEntropy (S₁ i) := by
    have h := condEntropy_le_map_right (J₁ i) (fun z => (z.1, fun j => (z.2 j).1))
    simp only [J₁, J, S₁, map_comp_eq, Function.comp_def, Prod.map, id_eq] at h ⊢
    exact h
  have hd₂ (i : Fin n) : condEntropy (J₂ i) ≤ condEntropy (S₂ i) := by
    have h := condEntropy_le_map_right (J₂ i) (fun z => (z.1, fun j => (z.2 j).2))
    simp only [J₂, J, S₂, map_comp_eq, Function.comp_def, Prod.map, id_eq] at h ⊢
    exact h
  have hJ (i : Fin n) (x : U × V) a (hpos : 0 < (J i).pmf (x,a)) : x ∈ G := by
    by_contra h
    have hz (z : Ω) : (y z i, (side z, suffixVec i (y z))) ≠ (x,a) :=
      fun he => by
        have heq : y z i = x := congrArg Prod.fst he
        exact h (heq ▸ hy z i)
    simp [J, ProbDist.map, hz] at hpos
  have hbound (i : Fin n) :
      condEntropy (J i) - c * (condEntropy (S₁ i) + condEntropy (S₂ i)) ≤ B := by
    have h := graph_conditional_entropy_penalty_le G (J i) (hJ i) c B hB
    have hd := mul_le_mul_of_nonneg_left (add_le_add (hd₁ i) (hd₂ i)) hc
    change condEntropy (J i) - c * (condEntropy (J₁ i) + condEntropy (J₂ i)) ≤ B at h
    linarith
  have hchain := reverse_condEntropyWord_sum P y side
  have hchain₁ := reverse_condEntropyWord_sum P (fun z i => (y z i).1) side
  have hchain₂ := reverse_condEntropyWord_sum P (fun z i => (y z i).2) side
  change condEntropy (P.map (fun z => (y z, side z))) = ∑ i, condEntropy (J i) at hchain
  change condEntropy (P.map (fun z => (fun i => (y z i).1, side z))) =
    ∑ i, condEntropy (S₁ i) at hchain₁
  change condEntropy (P.map (fun z => (fun i => (y z i).2, side z))) =
    ∑ i, condEntropy (S₂ i) at hchain₂
  rw [hchain, hchain₁, hchain₂, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hbound i)

theorem graph_condEntropy_recovered_side {Y : Type*} [Fintype Y]
    (P : ProbDist Ω) (y : Ω → Y) (side : Ω → A) (dec : Y → A)
    (h : ∀ z, dec (y z) = side z) :
    condEntropy (P.map (fun z => (y z, side z))) =
      shannonEntropy (P.map y) - shannonEntropy (P.map side) := by
  unfold condEntropy
  rw [map_pair_snd]
  have he : (fun z => (y z, side z)) = (fun x => (x, dec x)) ∘ y :=
    funext (fun z => Prod.ext rfl (h z).symm)
  rw [he, ← map_comp_eq, shannonEntropy_map_of_injective _ (fun _ _ ht => congrArg Prod.fst ht)]

private theorem graph_success_entropy_bound [Nonempty U] [Nonempty V]
    (G : Finset (U × V)) (P : ProbDist Ω) {n : ℕ}
    (y : Ω → Fin n → U × V) (side : Ω → A) (hy : ∀ z i, y z i ∈ G)
    (hinj : Function.Injective y)
    (d₁ : (Fin n → U) → A) (d₂ : (Fin n → V) → A)
    (h₁ : ∀ z, d₁ (fun i => (y z i).1) = side z)
    (h₂ : ∀ z, d₂ (fun i => (y z i).2) = side z)
    (M : ℕ) (hU : Fintype.card U = M) (hV : Fintype.card V = M)
    (l B : ℝ) (hl : 0 ≤ l)
    (hB : ∀ μ : ProbDist (U × V), (∀ z, 0 < μ.pmf z → z ∈ G) →
      shannonEntropy μ - ((1+l)/2) * (shannonEntropy μ.fst + shannonEntropy μ.snd) ≤ B) :
    shannonEntropy P + l * shannonEntropy (P.map side) ≤
      n * ((1 + l) * log2 (M : ℝ) + B) := by
  let y₁ (z : Ω) := fun i => (y z i).1
  let y₂ (z : Ω) := fun i => (y z i).2
  have hc : 0 ≤ (1 + l) / 2 := by linarith
  have hword := graph_word_entropy_penalty G P y side hy ((1 + l)/2) B hc hB
  rw [graph_condEntropy_recovered_side P y side (fun q => d₁ (fun i => (q i).1)) h₁,
    graph_condEntropy_recovered_side P y₁ side d₁ h₁,
    graph_condEntropy_recovered_side P y₂ side d₂ h₂,
    shannonEntropy_map_of_injective y hinj] at hword
  have hsize₁ : shannonEntropy (P.map y₁) ≤ n * log2 (M : ℝ) := by
    refine (shannonEntropy_le_log2_card (P.map y₁)).trans_eq ?_
    simp only [Fintype.card_fun, Fintype.card_fin, hU, Nat.cast_pow]
    change Real.logb 2 ((M : ℝ)^n) = n * Real.logb 2 M
    exact Real.logb_pow 2 M n
  have hsize₂ : shannonEntropy (P.map y₂) ≤ n * log2 (M : ℝ) := by
    refine (shannonEntropy_le_log2_card (P.map y₂)).trans_eq ?_
    simp only [Fintype.card_fun, Fintype.card_fin, hV, Nat.cast_pow]
    change Real.logb 2 ((M : ℝ)^n) = n * Real.logb 2 M
    exact Real.logb_pow 2 M n
  have hs := mul_le_mul_of_nonneg_left (add_le_add hsize₁ hsize₂) hc
  linarith

end Conditional

section Operational

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

theorem graph_log2_two_mul (x : ℝ) (hx : 0 < x) :
    log2 (2 * x) = 1 + log2 x := by
  change Real.logb 2 (2 * x) = 1 + Real.logb 2 x
  rw [Real.logb_mul (by norm_num) hx.ne', Real.logb_self_eq_one (by norm_num)]

theorem graph_log2_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_nonneg (by norm_num))

theorem graph_messageCount_log_lower (n : ℕ) (r : ℝ) :
    n * r ≤ log2 (messageCount n r : ℝ) + 1 := by
  let x := (2 : ℝ) ^ ((n : ℝ) * r)
  let m := messageCount n r
  have hx : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_left 1 ⌊x⌋₊)
  have hf : (⌊x⌋₊ : ℝ) ≤ m := by exact_mod_cast (le_max_right 1 ⌊x⌋₊)
  have h := Nat.lt_floor_add_one x
  have hlog := graph_log2_mono hx (show x ≤ 2 * (m : ℝ) by linarith)
  rw [graph_log2_two_mul _ (by linarith)] at hlog
  have he : log2 x = (n : ℝ) * r := Real.logb_rpow (by norm_num) (by norm_num)
  rw [he] at hlog
  linarith

/-- The tuples decoded correctly by both receivers account for at least half
of all message triples when the actual graph code's average error is at most one half. -/
theorem graph_successful_code_messages {G : Finset (U × V)} {n m₀ m₁ m₂ : ℕ}
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (C : CommonPrivateCode (graphChannel G) n m₀ m₁ m₂) (hC : C.averageError ≤ 1/2) :
    ∃ Good : Finset (Fin m₀ × Fin m₁ × Fin m₂), Good.Nonempty ∧
      ((m₀*m₁*m₂ : ℕ) : ℝ) ≤ 2*Good.card ∧
      ∀ m ∈ Good, C.decode₁ (fun i => (C.encode m i).val.1) = (m.1,m.2.1) ∧
        C.decode₂ (fun i => (C.encode m i).val.2) = (m.1,m.2.2) := by
  let Msg := Fin m₀ × Fin m₁ × Fin m₂
  let y (m : Msg) := fun i => (C.encode m i).val
  let ok (m : Msg) :=
    C.decode₁ (fun i => (y m i).1) = (m.1, m.2.1) ∧
    C.decode₂ (fun i => (y m i).2) = (m.1, m.2.2)
  let Good := (Finset.univ : Finset Msg).filter ok
  have hm (m : Msg) : C.errorAt m = if ok m then 0 else 1 := by
    unfold CommonPrivateCode.errorAt
    simp_rw [graphChannel_power]
    rw [Finset.sum_eq_single (y m)]
    · simp [ok, y]
    · intro z _ hne
      have he : (fun i => (C.encode m i).val) ≠ z := hne.symm
      simp [he]
    · simp
  let N : ℕ := m₀ * m₁ * m₂
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.mul_pos (Nat.mul_pos hm₀ hm₁) hm₂)
  have hsumGood : ∑ m : Msg, (if ok m then (1 : ℝ) else 0) = Good.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hbad : (∑ m : Msg, (if ok m then (0 : ℝ) else 1)) = (N : ℝ) - Good.card := by
    have hsum : (∑ m : Msg, ((if ok m then (0 : ℝ) else 1) + (if ok m then (1 : ℝ) else 0))) =
        ∑ _m : Msg, (1 : ℝ) := by
      refine Finset.sum_congr rfl (fun m _ => ?_)
      by_cases h : ok m <;> simp [h]
    rw [Finset.sum_add_distrib, hsumGood] at hsum
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Msg, Fintype.card_prod,
      Fintype.card_fin, N, Nat.cast_mul] at hsum ⊢
    linarith
  have hhalf : (N : ℝ) ≤ 2 * Good.card := by
    unfold CommonPrivateCode.averageError at hC
    simp_rw [hm] at hC
    change (∑ m : Msg, (if ok m then (0 : ℝ) else 1)) / (N : ℝ) ≤ 1 / 2 at hC
    rw [hbad, div_le_iff₀ hNpos] at hC
    linarith
  have hGpos : (0 : ℝ) < Good.card := by linarith
  have hGood : Good.Nonempty := Finset.card_pos.mp (by exact_mod_cast hGpos)
  exact ⟨Good,hGood,hhalf,fun _ hm => (Finset.mem_filter.mp hm).2⟩

set_option maxHeartbeats 1000000 in
/-- The sum of three message log-counts, with extra weight on their common
message, is bounded for every deterministic graph code of success at least one
half. A uniform successful message tuple loses at most one bit of entropy. -/
theorem graph_code_weighted_log_bound (G : Finset (U × V)) (hG : G.Nonempty)
    {n m₀ m₁ m₂ : ℕ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (C : CommonPrivateCode (graphChannel G) n m₀ m₁ m₂)
    (hC : C.averageError ≤ 1 / 2)
    (M : ℕ) (hU : Fintype.card U = M) (hV : Fintype.card V = M)
    (l B : ℝ) (hl : 0 ≤ l)
    (hB : ∀ μ : ProbDist (U × V), (∀ z, 0 < μ.pmf z → z ∈ G) →
      shannonEntropy μ - ((1+l)/2) * (shannonEntropy μ.fst + shannonEntropy μ.snd) ≤ B) :
    (1 + l) * log2 (m₀ : ℝ) + log2 (m₁ : ℝ) + log2 (m₂ : ℝ) ≤
      n * ((1 + l) * log2 (M : ℝ) + B) + (1 + l) := by
  classical
  let : Nonempty U := ⟨hG.choose.1⟩
  let : Nonempty V := ⟨hG.choose.2⟩
  let : Nonempty (Fin m₀) := ⟨⟨0,hm₀⟩⟩
  let : Nonempty (Fin m₁) := ⟨⟨0,hm₁⟩⟩
  let : Nonempty (Fin m₂) := ⟨⟨0,hm₂⟩⟩
  let Msg := Fin m₀ × Fin m₁ × Fin m₂
  let y (m : Msg) := fun i => (C.encode m i).val
  let N : ℕ := m₀*m₁*m₂
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.mul_pos (Nat.mul_pos hm₀ hm₁) hm₂)
  obtain ⟨Good,hGood,hhalf,hdecoded⟩ := graph_successful_code_messages hm₀ hm₁ hm₂ C hC
  have hGpos : (0 : ℝ) < Good.card := Nat.cast_pos.mpr hGood.card_pos
  let : Nonempty ↥Good := ⟨⟨hGood.choose,hGood.choose_spec⟩⟩
  let P : ProbDist ↥Good := ProbDist.uniform
  let side (m : ↥Good) := m.val.1
  have hsuccess (m : ↥Good) := hdecoded m.val m.property
  have hinj : Function.Injective (fun m : ↥Good => y m.val) := by
    intro x z he
    change y x.val = y z.val at he
    have hx := hsuccess x
    have hz := hsuccess z
    have h₁ : (x.val.1,x.val.2.1) = (z.val.1,z.val.2.1) := by
      rw [← hx.1, ← hz.1]
      exact congrArg (fun y : Fin n → U × V => C.decode₁ (fun i => (y i).1)) he
    have h₂ : (x.val.1,x.val.2.2) = (z.val.1,z.val.2.2) := by
      rw [← hx.2, ← hz.2]
      exact congrArg (fun y : Fin n → U × V => C.decode₂ (fun i => (y i).2)) he
    exact Subtype.ext (Prod.ext (Prod.mk.inj h₁).1
      (Prod.ext (Prod.mk.inj h₁).2 (Prod.mk.inj h₂).2))
  have hbound := graph_success_entropy_bound G P (fun m => y m.val) side
    (fun m i => (C.encode m.val i).property) hinj
    (fun u => (C.decode₁ u).1) (fun v => (C.decode₂ v).1)
    (fun m => congrArg Prod.fst (hsuccess m).1) (fun m => congrArg Prod.fst (hsuccess m).2)
    M hU hV l B hl hB
  have hHP : shannonEntropy P = log2 (Good.card : ℝ) := by
    change shannonEntropy (ProbDist.uniform : ProbDist ↥Good) = _
    rw [InfoTheory.Known.shannonEntropy_uniform, Fintype.card_coe]
  have hlogN : log2 (N : ℝ) ≤ shannonEntropy P + 1 := by
    have hh := graph_log2_mono hNpos hhalf
    rw [graph_log2_two_mul _ hGpos, ← hHP] at hh
    linarith
  have hchain : shannonEntropy P ≤ shannonEntropy (P.map side) +
      log2 ((m₁ : ℝ) * m₂) := by
    let Q := P.map (Subtype.val : ↥Good → Msg)
    have hQ : shannonEntropy P = shannonEntropy Q :=
      (shannonEntropy_map_of_injective _ Subtype.val_injective _).symm
    have hPfst : Q.fst = P.map side := by
      rw [← map_fst_eq_fst]
      exact map_comp_eq P (Subtype.val : ↥Good → Msg) Prod.fst
    have hsnd := shannonEntropy_le_log2_card Q.snd
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hsnd
    have hnonneg := mutualInfo_nonneg Q
    unfold mutualInfo at hnonneg
    rw [hPfst, ← hQ] at hnonneg
    linarith
  have hL : log2 (N : ℝ) = log2 (m₀ : ℝ) + log2 ((m₁ : ℝ) * m₂) := by
    simp only [N, Nat.cast_mul, mul_assoc]
    exact Real.logb_mul (by positivity) (by positivity)
  have hL' : log2 ((m₁ : ℝ) * m₂) = log2 (m₁ : ℝ) + log2 (m₂ : ℝ) :=
    Real.logb_mul (by positivity) (by positivity)
  have hcommon : log2 (m₀ : ℝ) ≤ shannonEntropy (P.map side) + 1 := by
    rw [hL] at hlogN
    linarith
  have hc := mul_le_mul_of_nonneg_left hcommon hl
  rw [hL, hL'] at hlogN
  linarith

/-- Appendix A's operational weighted graph-channel bound. The hypothesis supplies
a bound for the single-letter entropy penalty on the actual edge law. -/
theorem graph_channel_weighted_bound (G : Finset (U × V)) (hG : G.Nonempty)
    (M : ℕ) (hU : Fintype.card U = M) (hV : Fintype.card V = M)
    (l B : ℝ) (hl : 0 ≤ l)
    (hB : ∀ μ : ProbDist (U × V), (∀ z, 0 < μ.pmf z → z ∈ G) →
      shannonEntropy μ - ((1+l)/2) * (shannonEntropy μ.fst + shannonEntropy μ.snd) ≤ B)
    {r : Rates} (hr : r ∈ commonPrivateCapacity (graphChannel G)) :
    weightedRate l r ≤ (1 + l) * log2 (M : ℝ) + B := by
  let D := (1 + l) * log2 (M : ℝ) + B
  have hclosed : IsClosed {r : Rates | weightedRate l r ≤ D} :=
    isClosed_le (by unfold weightedRate; fun_prop) continuous_const
  apply closure_minimal _ hclosed hr
  intro s hs
  change IsCommonPrivateAchievable (graphChannel G) s at hs
  change weightedRate l s ≤ D
  by_contra! h
  have hgap : 0 < weightedRate l s - D := sub_pos.mpr h
  obtain ⟨N,hN⟩ := hs.2 (1 / 2) (by norm_num)
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt ((4 + 2 * l) / (weightedRate l s - D))
  let n := max N n₀
  obtain ⟨C,hC⟩ := hN n (le_max_left _ _)
  have hpos (r : ℝ) : 0 < messageCount n r :=
    Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hbound := graph_code_weighted_log_bound G hG (hpos (s 0)) (hpos (s 1)) (hpos (s 2))
    C hC M hU hV l B hl hB
  have h₀ := mul_le_mul_of_nonneg_left (graph_messageCount_log_lower n (s 0))
    (show 0 ≤ 1 + l by linarith)
  have h₁ := graph_messageCount_log_lower n (s 1)
  have h₂ := graph_messageCount_log_lower n (s 2)
  have hupper : (n : ℝ) * (weightedRate l s - D) ≤ 4 + 2 * l := by
    unfold weightedRate
    change _ ≤ (n : ℝ) * D + (1 + l) at hbound
    linarith only [h₀, h₁, h₂, hbound]
  have hlarge : 4 + 2 * l < (n : ℝ) * (weightedRate l s - D) := by
    rw [← div_lt_iff₀ hgap]
    exact hn₀.trans_le (by exact_mod_cast (le_max_right N n₀))
  exact (not_lt_of_ge hupper) hlarge

/-- The supremum of the entropy penalty over all joint laws supported on the graph. -/
noncomputable def graphEntropyPenalty (G : Finset (U × V)) (c : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ μ : ProbDist (U × V), (∀ z, 0 < μ.pmf z → z ∈ G) ∧
    v = shannonEntropy μ - c * (shannonEntropy μ.fst + shannonEntropy μ.snd)}

private theorem graphEntropyPenalty_ge (G : Finset (U × V)) (hG : G.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (μ : ProbDist (U × V)) (hμ : ∀ z, 0 < μ.pmf z → z ∈ G) :
    shannonEntropy μ - c * (shannonEntropy μ.fst + shannonEntropy μ.snd) ≤
      graphEntropyPenalty G c := by
  let : Nonempty (U × V) := ⟨hG.choose⟩
  unfold graphEntropyPenalty
  refine le_csSup ?_ ⟨μ, hμ, rfl⟩
  refine ⟨log2 (Fintype.card (U × V) : ℝ), ?_⟩
  rintro v ⟨P, _, rfl⟩
  exact (sub_le_self _ (mul_nonneg hc (add_nonneg
    (shannonEntropy_nonneg _) (shannonEntropy_nonneg _)))).trans (shannonEntropy_le_log2_card P)

/-- The exact Appendix A weighted source inequality with the printed supremum. -/
theorem graph_lagrangian_source (G : Finset (U × V)) (hG : G.Nonempty)
    (l : ℝ) (hl : 0 ≤ l) {r : Rates} (hr : r ∈ grayWynerRegion (edgeSource G hG)) :
    (1 + l) * (log2 (G.card : ℝ) - graphEntropyPenalty G (1 / (1 + l))) ≤
      weightedRate l r :=
  graph_grayWyner_weighted_bound G hG hl
    (graphEntropyPenalty_ge G hG (by positivity)) hr

/-- The exact Appendix A weighted channel inequality with the printed supremum. -/
theorem graph_lagrangian_channel (G : Finset (U × V)) (hG : G.Nonempty)
    (M : ℕ) (hU : Fintype.card U = M) (hV : Fintype.card V = M) (l : ℝ) (hl : 0 ≤ l)
    {r : Rates} (hr : r ∈ commonPrivateCapacity (graphChannel G)) :
    weightedRate l r ≤ (1 + l) * log2 (M : ℝ) + graphEntropyPenalty G ((1 + l) / 2) :=
  graph_channel_weighted_bound G hG M hU hV l _ hl
    (graphEntropyPenalty_ge G hG (by positivity)) hr

/-- Proposition 2, equation (prop-sep-bound). The positive denominator is the
printed Gray–Wyner weighted converse evaluated at the reciprocal coefficient. -/
theorem graph_dyadic_separation_bound (G : Finset (U × V)) (hG : G.Nonempty)
    (M : ℕ) (hU : Fintype.card U = M) (hV : Fintype.card V = M) (hM : 2 ≤ M)
    (g : ℝ → ℝ → ℝ) (hg₁ : ∀ b, Monotone (fun a => g a b))
    (hg₂ : ∀ a, Monotone (g a)) (hg₀ : g 0 0 = 0) (K : ℝ) (hK : 0 ≤ K)
    (hprofile : ∀ (S : Finset U) (T : Finset V), (edgeRectangle G S T).Nonempty →
      log2 ((edgeRectangle G S T).card : ℝ) ≤
        g (log2 (S.card : ℝ) / log2 (M : ℝ)) (log2 (T.card : ℝ) / log2 (M : ℝ)) *
          log2 (M : ℝ) + K)
    (l : ℝ) (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    let c := (1 + l) / 2
    let c' := 1 / (1 + l)
    let D := (1 + l) * log2 (G.card : ℝ) -
      (1 + l) * (profilePenalty g c' * log2 (M : ℝ) + bucketingOverhead M K c')
    0 < D → separationRatio (edgeSource G hG) (graphChannel G) ≤
      ((2 * c + profilePenalty g c) * log2 (M : ℝ) + bucketingOverhead M K c) / D := by
  intro c c' D hD
  let : Nonempty ↥G := ⟨⟨hG.choose,hG.choose_spec⟩⟩
  have hc : c ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    constructor <;> dsimp only [c] <;> linarith [hl.1, hl.2]
  have hpos : 0 < 1 + l := by linarith [hl.1]
  have hc' : c' ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    constructor
    · exact (le_div_iff₀ hpos).mpr (by linarith [hl.2])
    · exact (div_le_one hpos).mpr (by linarith [hl.1])
  have hB (a : ℝ) (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (μ : ProbDist (U × V))
      (hμ : ∀ z, 0 < μ.pmf z → z ∈ G) :
      shannonEntropy μ - a * (shannonEntropy μ.fst + shannonEntropy μ.snd) ≤
        profilePenalty g a * log2 (M : ℝ) + bucketingOverhead M K a :=
    graph_dyadic_entropy_bound G μ hμ M hU hV hM g hg₁ hg₂ hg₀ K a hK ha hprofile
  refine separationRatio_le_weighted (edgeSource G hG) (graphChannel G)
    (l := l) hD (fun r hr => ?_) (fun r hr => ?_)
  · have h := graph_grayWyner_weighted_bound G hG hl.1 (hB c' hc') hr
    dsimp only [D]
    rwa [mul_sub] at h
  · have h := graph_channel_weighted_bound G hG M hU hV l _ hl.1 (hB c hc) hr
    refine h.trans_eq ?_
    dsimp only [c]
    ring

end Operational

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TrimmingSimulator
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-! Uniform permutation and exact BSC simulation with known dummy items. -/

open Finset Set
open scoped Pointwise

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- Uniform permutation sends any fixed support to the uniform support law. -/
theorem uniformPermutation_supportAverage {I : Type*} [Fintype I] [DecidableEq I]
    {k : ℕ} (A : Set.powersetCard I k) (f : Set.powersetCard I k → ℝ) :
    (∑ σ : Equiv.Perm I, f (σ • A))/(Fintype.card (Equiv.Perm I) : ℝ) =
      (∑ S, f S)/(Fintype.card (Set.powersetCard I k) : ℝ) := by
  classical
  letI := Set.powersetCard.isPretransitive (α := I) (n := k)
  have hc (B : Set.powersetCard I k) :
      (∑ σ : Equiv.Perm I, f (σ • A)) = ∑ σ : Equiv.Perm I, f (σ • B) := by
    obtain ⟨τ,hτ⟩ := MulAction.exists_smul_eq (Equiv.Perm I) A B
    rw [← hτ]
    simp_rw [← mul_smul]
    exact (Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm I => f (σ • A))).symm
  have hcard₁ : (0 : ℝ) < Fintype.card (Equiv.Perm I) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard₂ : (0 : ℝ) < Fintype.card (Set.powersetCard I k) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨A⟩
  apply (div_eq_div_iff hcard₁.ne' hcard₂.ne').mpr
  calc
    _ = ∑ B : Set.powersetCard I k, ∑ σ : Equiv.Perm I, f (σ • A) := by
      rw [sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ = ∑ B : Set.powersetCard I k, ∑ σ : Equiv.Perm I, f (σ • B) :=
      sum_congr rfl (fun B _ => hc B)
    _ = ∑ σ : Equiv.Perm I, ∑ B : Set.powersetCard I k, f (σ • B) := sum_comm
    _ = _ := by
      simp_rw [show ∀ σ : Equiv.Perm I, (∑ B : Set.powersetCard I k, f (σ • B)) = ∑ B, f B
        from fun σ => Equiv.sum_comp (MulAction.toPerm σ) f]
      rw [sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- A physical pool omits all dummy items after the known relabeling. -/
def projectPaddedPool {I J : Type*} [Fintype I] [DecidableEq J]
    (e : I ↪ J) (pool : Finset J) : Finset I := univ.filter (fun i => e i ∈ pool)

private def dummyRowMass {J : Type*} [DecidableEq J] (p : ℝ)
    (R D : Finset J) (y z : Bool) : ℝ :=
  if (R ∩ D).Nonempty then (if z then 1-p else p) else if z = y then 1 else 0

/-- Independently replace the outputs of rows containing a known defective. -/
def dummySimulationMass {J Test : Type*} [DecidableEq J] [Fintype Test]
    (p : ℝ) (pool : Test → Finset J) (D : Finset J) (y z : Test → Bool) : ℝ :=
  ∏ j, dummyRowMass p (pool j) D (y j) (z j)

theorem dummySimulationMass_nonneg {J Test : Type*} [DecidableEq J] [Fintype Test]
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (pool : Test → Finset J) (D : Finset J)
    (y z : Test → Bool) : 0 ≤ dummySimulationMass p pool D y z := by
  apply prod_nonneg
  intro j _
  unfold dummyRowMass
  split_ifs <;> linarith [hp.1,hp.2]

theorem dummySimulationMass_sum {J Test : Type*} [DecidableEq J] [Fintype Test]
    [DecidableEq Test] (p : ℝ) (pool : Test → Finset J) (D : Finset J) (y : Test → Bool) :
    ∑ z, dummySimulationMass p pool D y z = 1 := by
  classical
  unfold dummySimulationMass
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  refine prod_eq_one fun j _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : (pool j ∩ D).Nonempty
  · simp [dummyRowMass,h]
  · cases y j <;> simp [dummyRowMass,h]

private theorem dummyRow_simulated {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p : ℝ) (e : I ↪ J) (R D : Finset J)
    (S : Finset I) (z : Bool) :
    (∑ y, noisyRowMass p (projectPaddedPool e R) S y * dummyRowMass p R D y z) =
      noisyRowMass p R (S.map e ∪ D) z := by
  by_cases hD : (R ∩ D).Nonempty
  · have hhit : (R ∩ (S.map e ∪ D)).Nonempty := by
      obtain ⟨j,hj⟩ := hD
      exact ⟨j,mem_inter.mpr ⟨(mem_inter.mp hj).1,mem_union_right _ (mem_inter.mp hj).2⟩⟩
    have hs : ∑ y, noisyRowMass p (projectPaddedPool e R) S y = 1 := by
      rw [Fintype.sum_bool]
      by_cases h : (projectPaddedPool e R ∩ S).Nonempty <;> simp [noisyRowMass,h]
    simp only [dummyRowMass,if_pos hD, ← sum_mul,hs,one_mul]
    cases z <;> simp [noisyRowMass,hhit]
  · have hhit : (projectPaddedPool e R ∩ S).Nonempty ↔
        (R ∩ (S.map e ∪ D)).Nonempty := by
      constructor
      · rintro ⟨i,hi⟩
        have hh := mem_inter.mp hi
        exact ⟨e i,mem_inter.mpr ⟨(mem_filter.mp hh.1).2,
          mem_union_left _ (mem_map.mpr ⟨i,hh.2,rfl⟩)⟩⟩
      · rintro ⟨j,hj⟩
        obtain ⟨hR,hSD⟩ := mem_inter.mp hj
        rcases mem_union.mp hSD with hm | hd
        · obtain ⟨i,hi,rfl⟩ := mem_map.mp hm
          exact ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hR⟩,hi⟩⟩
        · exact (hD ⟨j,mem_inter.mpr ⟨hR,hd⟩⟩).elim
    rw [Fintype.sum_bool]
    cases z <;> simp [dummyRowMass,hD,noisyRowMass,hhit]

/-- Dummy padding preserves the actual product law of the entire noisy
word, including repeated and empty pools. -/
theorem dummySimulation_pushforward {I J Test : Type*} [Fintype I] [Fintype J]
    [Fintype Test] [DecidableEq Test] [DecidableEq I] [DecidableEq J] (p : ℝ) (e : I ↪ J)
    (pool : Test → Finset J) (D : Finset J) (S : Finset I) (z : Test → Bool) :
    (∑ y, (∏ j, noisyRowMass p (projectPaddedPool e (pool j)) S (y j)) *
      dummySimulationMass p pool D y z) =
        ∏ j, noisyRowMass p (pool j) (S.map e ∪ D) (z j) := by
  classical
  simp only [dummySimulationMass, ← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset
    (g := fun j y => noisyRowMass p (projectPaddedPool e (pool j)) S y *
      dummyRowMass p (pool j) D y (z j))]
  exact prod_congr rfl fun j _ => dummyRow_simulated p e (pool j) D S (z j)

/-- Decoder success pulled back through the padded observation, with the
unassigned mass standing for a failed padded decode. -/
noncomputable def paddedDecoder {I J Test : Type*} [Fintype Test] [DecidableEq Test]
    [DecidableEq I] [DecidableEq J] (p : ℝ) (e : I ↪ J) (pool : Test → Finset J)
    (D : Finset J) (decoder : Finset J → (Test → Bool) → ℝ) (S : Finset I)
    (y : Test → Bool) : ℝ :=
  ∑ z, dummySimulationMass p pool D y z * decoder (S.map e ∪ D) z

/-- Equality of success at each input support for the actual simulated channel. -/
theorem paddedDecoder_successAt {n N : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (p : ℝ) (e : Fin n ↪ Fin N) (pool : Test → Finset (Fin N)) (D : Finset (Fin N))
    (decoder : Finset (Fin N) → (Test → Bool) → ℝ) (S : Finset (Fin n)) :
    originalSuccessAt p (fun j => projectPaddedPool e (pool j))
      (paddedDecoder p e pool D decoder) S =
        originalSuccessAt p pool decoder (S.map e ∪ D) := by
  classical
  unfold originalSuccessAt paddedDecoder
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, dummySimulation_pushforward]

private theorem union_dummy_injective {I J : Type*} [Fintype I]
    [DecidableEq J] [DecidableEq I] (e : I ↪ J) (D : Finset J)
    (hD : Disjoint D (univ.map e)) :
    Function.Injective (fun S : Finset I => S.map e ∪ D) := by
  intro S U h
  ext i
  have hn : e i ∉ D := fun hi => Finset.disjoint_left.mp hD hi
    (Finset.mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  change S.map e ∪ D = U.map e ∪ D at h
  have he : e i ∈ S.map e ∪ D ↔ e i ∈ U.map e ∪ D := by rw [h]
  simpa [hn] using he

/-- The pulled-back decoder is a subprobability kernel on the actual
fixed-size supports. Its missing mass can be assigned to any fixed
valid support. -/
theorem paddedDecoder_subprobability {I J Test : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype Test] [DecidableEq Test]
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (e : I ↪ J) (pool : Test → Finset J)
    (D : Finset J) (hD : Disjoint D (univ.map e)) {k K : ℕ} (hk : k+D.card = K)
    (decoder : Finset J → (Test → Bool) → ℝ) (hd : ∀ S y, 0 ≤ decoder S y)
    (hnorm : ∀ y, ∑ S ∈ supports K, decoder S y ≤ 1) :
    (∀ S y, 0 ≤ paddedDecoder p e pool D decoder S y) ∧
      ∀ y, ∑ S ∈ supports k, paddedDecoder p e pool D decoder S y ≤ 1 := by
  classical
  constructor
  · intro S y
    exact sum_nonneg (fun z _ => mul_nonneg (dummySimulationMass_nonneg hp pool D y z) (hd _ _))
  · intro y
    unfold paddedDecoder
    rw [sum_comm]
    simp_rw [← mul_sum]
    have hsub : (supports k).image (fun S : Finset I => S.map e ∪ D) ⊆ supports K := by
      intro U hU
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hU
      have hsd : Disjoint (S.map e) D :=
        (hD.mono_right (map_subset_map.mpr (subset_univ _))).symm
      have hc : S.card = k := by simpa [supports] using hS
      simp [supports, card_union_of_disjoint hsd, hc, hk]
    calc
      _ ≤ ∑ z, dummySimulationMass p pool D y z * 1 := by
        apply sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (dummySimulationMass_nonneg hp pool D y z)
        calc
          _ = ∑ U ∈ (supports k).image (fun S : Finset I => S.map e ∪ D), decoder U z :=
            (sum_image (f := fun U => decoder U z) (fun _ _ _ _ h => union_dummy_injective e D hD h)).symm
          _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => hd S z)).trans (hnorm z)
      _ = 1 := by simp [dummySimulationMass_sum]

private theorem supportAverage_eq {n k : ℕ} (f : Finset (Fin n) → ℝ) :
    (∑ S ∈ supports k, f S)/(n.choose k : ℝ) =
      (∑ S : Set.powersetCard (Fin n) k, f S)/
        (Fintype.card (Set.powersetCard (Fin n) k) : ℝ) := by
  classical
  have hc : Fintype.card (Set.powersetCard (Fin n) k) = n.choose k := by
    rw [← Nat.card_eq_fintype_card,Set.powersetCard.card,Nat.card_eq_fintype_card,Fintype.card_fin]
  rw [hc]
  congr 1
  exact Finset.sum_subtype (supports k)
    (fun S => by simp [supports,Set.powersetCard.mem_iff]) f

private def addKnownDefectives {n N k K : ℕ} (e : Fin n ↪ Fin N) (D : Finset (Fin N))
    (hD : Disjoint D (univ.map e)) (hk : k+D.card = K)
    (S : Set.powersetCard (Fin n) k) : Set.powersetCard (Fin N) K :=
  ⟨(S : Finset (Fin n)).map e ∪ D, Set.powersetCard.mem_iff.mpr (by
    have hDS := (hD.mono_right (map_subset_map.mpr (subset_univ (S : Finset (Fin n))))).symm
    simpa [card_union_of_disjoint hDS] using hk)⟩

private theorem permutedKnownDefectives {n N k K : ℕ} (e : Fin n ↪ Fin N) (D : Finset (Fin N))
    (hD : Disjoint D (univ.map e)) (hk : k+D.card = K) (S : Set.powersetCard (Fin n) k)
    (σ : Equiv.Perm (Fin N)) :
    ((σ • addKnownDefectives e D hD hk S : Set.powersetCard (Fin N) K) : Finset (Fin N)) =
      (S : Finset (Fin n)).map (e.trans σ.toEmbedding) ∪ σ • D := by
  rw [Set.powersetCard.coe_smul]
  change σ • ((S : Finset (Fin n)).map e ∪ D) = _
  rw [smul_finset_union]
  congr 1
  ext i
  simp only [mem_smul_finset,mem_map]
  change (∃ a, (∃ b ∈ (S : Finset (Fin n)), e b = a) ∧ σ a = i) ↔
    ∃ b ∈ (S : Finset (Fin n)), σ (e b) = i
  constructor
  · rintro ⟨a,⟨b,hb,rfl⟩,hi⟩
    exact ⟨b,hb,hi⟩
  · rintro ⟨b,hb,hi⟩
    exact ⟨e b,⟨b,hb,rfl⟩,hi⟩

/-- Uniform padding and permutation preserve the success probability of
the padded decoder's exact-recovery event. -/
theorem dummyPadding_success_average {n N k K : ℕ} {Test : Type*}
    [Fintype Test] [DecidableEq Test] (p : ℝ) (e : Fin n ↪ Fin N)
    (pool : Test → Finset (Fin N)) (D : Finset (Fin N))
    (hD : Disjoint D (univ.map e)) (hk : k+D.card = K) (hn : k ≤ n)
    (decoder : Finset (Fin N) → (Test → Bool) → ℝ) :
    (∑ σ : Equiv.Perm (Fin N),
      originalDecoderSuccess p (fun j => projectPaddedPool (e.trans σ.toEmbedding) (pool j)) k
        (paddedDecoder p (e.trans σ.toEmbedding) pool (σ • D) decoder)) /
          (Fintype.card (Equiv.Perm (Fin N)) : ℝ) =
      originalDecoderSuccess p pool K decoder := by
  classical
  have hkc : 0 < Fintype.card (Set.powersetCard (Fin n) k) := by
    rw [← Nat.card_eq_fintype_card,Set.powersetCard.card,Nat.card_eq_fintype_card,Fintype.card_fin]
    exact Nat.choose_pos hn
  let C : ℝ := Fintype.card (Set.powersetCard (Fin n) k)
  let P : ℝ := Fintype.card (Equiv.Perm (Fin N))
  let f := fun U : Set.powersetCard (Fin N) K => originalSuccessAt p pool decoder U
  let g := fun (σ : Equiv.Perm (Fin N)) (S : Set.powersetCard (Fin n) k) =>
    f (σ • addKnownDefectives e D hD hk S)
  let a := (∑ U, f U)/(Fintype.card (Set.powersetCard (Fin N) K) : ℝ)
  have hg (S : Set.powersetCard (Fin n) k) : (∑ σ, g σ S)/P = a :=
    uniformPermutation_supportAverage (addKnownDefectives e D hD hk S) f
  simp only [originalDecoderSuccess, supportAverage_eq, paddedDecoder_successAt,
    ← permutedKnownDefectives e D hD hk]
  change (∑ σ, (∑ S, g σ S)/C)/P = a
  calc
    _ = ((∑ σ, ∑ S, g σ S)/C)/P := by
      congr 1
      rw [sum_div]
    _ = (∑ S, (∑ σ, g σ S)/P)/C := by rw [← sum_div,div_div,div_div,mul_comm C P,sum_comm]
    _ = _ := by
      simp only [hg,sum_const,card_univ,nsmul_eq_mul]
      change C*a/C = a
      have hC : C ≠ 0 := by dsimp [C]; exact_mod_cast hkc.ne'
      rw [mul_comm,mul_div_cancel_right₀ _ hC]

/-- Output a fixed valid support on the decoder's unused probability mass. -/
noncomputable def fillDecoder {I Obs : Type*} [Fintype I] [DecidableEq I] (k : ℕ)
    (A : Finset I) (decoder : Finset I → Obs → ℝ) (S : Finset I) (y : Obs) : ℝ :=
  decoder S y + if S = A then 1-(∑ U ∈ supports k, decoder U y) else 0

theorem fillDecoder_kernel {I Obs : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    {A : Finset I} (hA : A ∈ supports k) {decoder : Finset I → Obs → ℝ}
    (hd : ∀ S y, 0 ≤ decoder S y) (hn : ∀ y, ∑ U ∈ supports k, decoder U y ≤ 1) :
    (∀ S y, decoder S y ≤ fillDecoder k A decoder S y) ∧
      (∀ S y, 0 ≤ fillDecoder k A decoder S y) ∧
      ∀ y, ∑ U ∈ supports k, fillDecoder k A decoder U y = 1 := by
  have hle (S : Finset I) (y : Obs) : decoder S y ≤ fillDecoder k A decoder S y := by
    unfold fillDecoder
    split_ifs <;> linarith only [hn y]
  refine ⟨hle,fun S y => (hd S y).trans (hle S y),?_⟩
  intro y
  simp [fillDecoder,Finset.sum_add_distrib,hA]

theorem originalDecoderSuccess_mono {n k : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (pool : Test → Finset (Fin n))
    {decoder other : Finset (Fin n) → (Test → Bool) → ℝ}
    (hle : ∀ S y, decoder S y ≤ other S y) :
    originalDecoderSuccess p pool k decoder ≤ originalDecoderSuccess p pool k other := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro S _
  unfold originalSuccessAt
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left (hle S z)
  apply prod_nonneg
  intro j _
  unfold noisyRowMass
  split_ifs <;> linarith [hp.1,hp.2]

/-- One physical design at size `n` matches the success of the given
padded design at size `n+2`, with identical test count. -/
theorem dummyPadding_transfer {n k K T : ℕ} (hk : k ≤ n) (hkK : k ≤ K) (hK : K ≤ k+2)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (pool : Fin T → Finset (Fin (n+2)))
    (decoder : Finset (Fin (n+2)) → (Fin T → Bool) → ℝ)
    (hd : ∀ S y, 0 ≤ decoder S y) (hn : ∀ y, ∑ S ∈ supports K, decoder S y ≤ 1) :
    ∃ (poolSmall : Fin T → Finset (Fin n)) (decoderSmall : Finset (Fin n) → (Fin T → Bool) → ℝ),
      (∀ S y, 0 ≤ decoderSmall S y) ∧ (∀ y, ∑ S ∈ supports k, decoderSmall S y = 1) ∧
        originalDecoderSuccess p pool K decoder ≤ originalDecoderSuccess p poolSmall k decoderSmall := by
  classical
  let e : Fin n ↪ Fin (n+2) := Fin.castAddEmb 2
  let d := K-k
  have hd₂ : d ≤ 2 := by dsimp [d]; omega
  let D : Finset (Fin (n+2)) := univ.map ((Fin.castLEEmb hd₂).trans (Fin.natAddEmb n))
  have hc : D.card = d := by simp [D]
  have hdk : k+D.card = K := by rw [hc]; dsimp [d]; omega
  have hD : Disjoint D (univ.map e) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨a,_,ha⟩ := mem_map.mp hi
    obtain ⟨b,_,hb⟩ := mem_map.mp hi'
    have ha' : n+a.val = i.val := congrArg Fin.val ha
    have hb' : b.val = i.val := congrArg Fin.val hb
    have hbₙ := b.isLt
    omega
  let eσ := fun σ : Equiv.Perm (Fin (n+2)) => e.trans σ.toEmbedding
  let P := fun σ j => projectPaddedPool (eσ σ) (pool j)
  let Q := fun σ => paddedDecoder p (eσ σ) pool (σ • D) decoder
  let f := fun σ => originalDecoderSuccess p (P σ) k (Q σ)
  obtain ⟨σ,_,hσ⟩ := (univ : Finset (Equiv.Perm (Fin (n+2)))).exists_max_image f univ_nonempty
  have hcard : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (n+2))) := by exact_mod_cast Fintype.card_pos
  have havg : originalDecoderSuccess p pool K decoder ≤ f σ := by
    rw [← dummyPadding_success_average p e pool D hD hdk hk decoder]
    apply (div_le_iff₀ hcard).mpr
    calc
      _ ≤ ∑ _τ : Equiv.Perm (Fin (n+2)), f σ := sum_le_sum hσ
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  have hsD : Disjoint (σ • D) (univ.map (eσ σ)) := by
    apply Finset.disjoint_left.mpr
    intro i h₁ h₂
    obtain ⟨j,hj,he⟩ := mem_smul_finset.mp h₁
    obtain ⟨a,_,ha⟩ := mem_map.mp h₂
    have hje : j = e a := σ.injective (he.trans ha.symm)
    exact Finset.disjoint_left.mp hD (hje ▸ hj) (mem_map.mpr ⟨a,mem_univ _,rfl⟩)
  have hsc : k+(σ • D).card = K := by simpa only [card_smul_finset] using hdk
  have ⟨hq,hqn⟩ := paddedDecoder_subprobability hp (eσ σ) pool (σ • D) hsD hsc decoder hd hn
  have hne : (supports k : Finset (Finset (Fin n))).Nonempty := by
    apply Finset.card_pos.mp
    simpa [supports] using Nat.choose_pos hk
  obtain ⟨A,hA⟩ := hne
  obtain ⟨hfill,hf,hfn⟩ := fillDecoder_kernel hA hq hqn
  exact ⟨P σ,fillDecoder k A (Q σ),hf,hfn,havg.trans (originalDecoderSuccess_mono hp _ hfill)⟩

/-- Actual output simulation from a seed of independent positive-pool
bits. The known dummy mask and the seed can be prepared before decoding. -/
def simulateDummyWord {J Test : Type*} [DecidableEq J]
    (pool : Test → Finset J) (D : Finset J) (seed y : Test → Bool) : Test → Bool :=
  fun j => if (pool j ∩ D).Nonempty then seed j else y j

/-- The executable coordinatewise simulation realizes the exact
probability kernel used in the padding proof. -/
theorem simulateDummyWord_mass {J Test : Type*} [DecidableEq J] [Fintype Test]
    [DecidableEq Test] (p : ℝ) (pool : Test → Finset J) (D : Finset J) (y z : Test → Bool) :
    (∑ seed : Test → Bool,
      if simulateDummyWord pool D seed y = z then ∏ j, (if seed j then 1-p else p) else 0) =
        dummySimulationMass p pool D y z := by
  classical
  have hFactor (seed : Test → Bool) :
      (if simulateDummyWord pool D seed y = z then ∏ j, (if seed j then 1-p else p) else 0) =
      ∏ j, if (if (pool j ∩ D).Nonempty then seed j else y j) = z j then
        (if seed j then 1-p else p) else 0 := by
    rw [Fintype.prod_ite_zero]
    simp only [funext_iff,simulateDummyWord]
  simp only [hFactor,dummySimulationMass]
  rw [← Fintype.piFinset_univ,Finset.sum_prod_piFinset
    (g := fun j bit => if (if (pool j ∩ D).Nonempty then bit else y j) = z j then
      (if bit then 1-p else p) else 0)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  by_cases hm : (pool j ∩ D).Nonempty
  · cases z j <;> simp [dummyRowMass,hm]
  · by_cases hy : z j = y j
    · rw [hy]
      simp [dummyRowMass,hm]
    · simp [dummyRowMass,hm,hy,Ne.symm hy]

open Lean in
run_cmd do
  for decl in #[``uniformPermutation_supportAverage, ``dummySimulationMass_nonneg,
      ``dummySimulationMass_sum, ``dummySimulation_pushforward,
      ``paddedDecoder_successAt, ``paddedDecoder_subprobability,
      ``dummyPadding_success_average, ``fillDecoder_kernel, ``originalDecoderSuccess_mono, ``dummyPadding_transfer,
      ``simulateDummyWord_mass] do
    let forbidden := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless forbidden.isEmpty do
      throwError "{decl} depends on disallowed axioms: {forbidden}"

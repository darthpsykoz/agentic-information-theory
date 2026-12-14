import InfoTheory.Known.Certificates.FixFreeCodesThreeQuarters
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Iteration
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.TwoLengthSeed

/-! Fix-free chains using the maximum length with positive multiplicity. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open InfoTheory.Known.Certificates.FixFreeCodesThreeQuarters (exists_perm_map_eq)
open InfoTheory.Problems.FixFreeCodesThreeQuarters (IsFixFree kraftSum)

def profileKraft (q : ℕ) (ls : List ℕ) : ℚ :=
  (ls.map fun n => ((q : ℚ) ^ n)⁻¹).sum

@[simp] private theorem profileKraft_append (q : ℕ) (ls ms : List ℕ) :
    profileKraft q (ls ++ ms) = profileKraft q ls + profileKraft q ms := by
  simp [profileKraft, List.sum_append]

@[simp] private theorem profileKraft_replicate (q r n : ℕ) :
    profileKraft q (List.replicate r n) = (r : ℚ) / (q : ℚ) ^ n := by
  simp [profileKraft, nsmul_eq_mul, div_eq_mul_inv]

private theorem profileKraft_nonneg (q : ℕ) (ls : List ℕ) : 0 ≤ profileKraft q ls := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
  positivity

private theorem profileKraft_posLengths {q : ℕ} {ls : List ℕ} (hK : profileKraft q ls ≤ 3 / 4) :
    ∀ n ∈ ls, 0 < n := by
  have hsum : (1 : ℚ) ≤ profileKraft q ls → False := by
    intro hle
    linarith
  intro n hn
  by_contra! he
  have hn0 : n = 0 := by omega
  subst n
  apply hsum
  refine List.single_le_sum (l := ls.map fun n => ((q : ℚ) ^ n)⁻¹) ?_ 1 ?_
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    positivity
  · simpa using List.mem_map_of_mem (f := fun n => ((q : ℚ) ^ n)⁻¹) hn

private theorem kraft_profile {α : Type*} [Fintype α] (C : List (List α)) :
    kraft C = profileKraft (Fintype.card α) (C.map List.length) := by
  simp [kraft, profileKraft, List.map_map, Function.comp_def]

theorem profile_realizable_of_perm {α : Type*} {ls ms : List ℕ} (h : ls.Perm ms)
    (hr : ∃ C : List (List α), IsBifix C ∧ C.map List.length = ls) :
    ∃ C : List (List α), IsBifix C ∧ C.map List.length = ms := by
  obtain ⟨C, hc, hls⟩ := hr
  obtain ⟨D, hd, hms⟩ := exists_perm_map_eq List.length h C hls
  exact ⟨D, ⟨hd.nodup_iff.mpr hc.1,
    fun u hu v hv => hc.2 u (hd.mem_iff.mp hu) v (hd.mem_iff.mp hv)⟩, hms⟩

/-- The q-ary two-length seed as a statement about arbitrary ordered profiles.
The Kraft budget also rules out occupied length zero. -/
theorem twoLengthProfile_realizable {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    {ls : List ℕ} (hs : ls.toFinset.card ≤ 2)
    (hK : profileKraft (Fintype.card α) ls ≤ 3 / 4) :
    ∃ C : List (List α), IsBifix C ∧ C.map List.length = ls := by
  classical
  have hpos := profileKraft_posLengths hK
  obtain ⟨k, L, hk, hkL, hls⟩ : ∃ k L : ℕ, 0 < k ∧ k < L ∧
      ∀ n ∈ ls, n = k ∨ n = L := by
    rcases show ls.toFinset.card = 0 ∨ ls.toFinset.card = 1 ∨ ls.toFinset.card = 2 by omega with
      h | h | h
    · exact ⟨1, 2, by decide, by decide, fun n hn => by
        have hn' := List.mem_toFinset.mpr hn
        simp [Finset.card_eq_zero.mp h] at hn'⟩
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
      have hkm : k ∈ ls := List.mem_toFinset.mp (by simp [hk])
      exact ⟨k, k + 1, hpos k hkm, by omega, fun n hn => Or.inl (by
        simpa [hk] using List.mem_toFinset.mpr hn)⟩
    · obtain ⟨a, b, hab, habs⟩ := Finset.card_eq_two.mp h
      have ha : a ∈ ls := List.mem_toFinset.mp (by simp [habs])
      have hb : b ∈ ls := List.mem_toFinset.mp (by simp [habs])
      have hm (n : ℕ) (hn : n ∈ ls) : n = a ∨ n = b := by
        simpa [habs] using List.mem_toFinset.mpr hn
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨a, b, hpos a ha, hlt, hm⟩
      · exact ⟨b, a, hpos b hb, hlt, fun n hn => (hm n hn).symm⟩
  let r := ls.count k
  let s := ls.count L
  have hperm : ls.Perm (List.replicate r k ++ List.replicate s L) := by
    refine List.perm_iff_count.mpr fun n => ?_
    simp only [List.count_append, List.count_replicate, beq_iff_eq]
    by_cases hnk : n = k
    · subst n
      simp [r, Ne.symm (ne_of_lt hkL)]
    by_cases hnL : n = L
    · subst n
      simp [s, ne_of_lt hkL]
    have hn : n ∉ ls := fun hin => (hls n hin).elim hnk hnL
    simp [List.count_eq_zero_of_not_mem hn, Ne.symm hnk, Ne.symm hnL]
  have hK' : (r : ℚ) / (Fintype.card α : ℚ) ^ k + (s : ℚ) / (Fintype.card α : ℚ) ^ L ≤ 3 / 4 := by
    have h := (hperm.map (fun n => (((Fintype.card α : ℚ) ^ n)⁻¹))).sum_eq
    change profileKraft (Fintype.card α) ls =
      profileKraft (Fintype.card α) (List.replicate r k ++ List.replicate s L) at h
    rw [h, profileKraft_append, profileKraft_replicate, profileKraft_replicate] at hK
    exact hK
  obtain ⟨D, E, hDE, hD, hE⟩ := twoLength_seed hk hkL hK'
  exact profile_realizable_of_perm hperm.symm
    ⟨D ++ E, by simpa using hDE, by simp [hD, hE]⟩

/-- The effective maximum is the longest occupied length, with value zero
when the profile is empty. Each step is checked against that maximum. -/
def OccupiedPairPlan (spacing : ℕ → ℕ → ℕ → Prop) : List ℕ → List PairLayer → Prop
  | _, [] => True
  | ls, p :: ps => spacing (ls.max?.getD 0) p.first p.last ∧
    OccupiedPairPlan spacing (ls ++ p.profile) ps

private theorem realizable_occupiedPairPlan {α : Type*} [Fintype α]
    (spacing : ℕ → ℕ → ℕ → Prop)
    (extend : ∀ (C : List (List α)) (p : PairLayer), IsBifix C →
      spacing ((C.map List.length).max?.getD 0) p.first p.last →
      kraft C + p.qaryWeight (Fintype.card α) ≤ 3 / 4 →
      ExtendsBy C p.first p.last p.firstCount p.lastCount)
    {ls : List ℕ} {ps : List PairLayer} (hp : OccupiedPairPlan spacing ls ps)
    {C : List (List α)} (hC : IsBifix C) (hls : C.map List.length = ls)
    (hK : profileKraft (Fintype.card α) (ls ++ ps.flatMap PairLayer.profile) ≤ 3 / 4) :
    ∃ E : List (List α), IsBifix (C ++ E) ∧ E.map List.length = ps.flatMap PairLayer.profile := by
  induction ps generalizing ls C with
  | nil => exact ⟨[], by simpa using hC, rfl⟩
  | cons p ps ih =>
    obtain ⟨hspacing, htail⟩ := hp
    have hK' : profileKraft (Fintype.card α) ((ls ++ p.profile) ++ ps.flatMap PairLayer.profile)
        ≤ 3 / 4 := by simpa only [List.flatMap_cons, List.append_assoc] using hK
    have hStep : kraft C + p.qaryWeight (Fintype.card α) ≤ 3 / 4 := by
      have hnonneg := profileKraft_nonneg (Fintype.card α) (ps.flatMap PairLayer.profile)
      rw [kraft_profile, hls]
      simp only [profileKraft_append, PairLayer.profile, profileKraft_replicate] at hK'
      unfold PairLayer.qaryWeight
      linarith
    obtain ⟨D, E, hDE, hD, hE⟩ := extend C p hC (by simpa only [hls] using hspacing) hStep
    have hFirst : (C ++ D ++ E).map List.length = ls ++ p.profile := by
      simp [hls, hD, hE, PairLayer.profile, List.append_assoc]
    obtain ⟨F, hF, hf⟩ := ih htail hDE hFirst hK'
    exact ⟨D ++ E ++ F, by simpa only [List.append_assoc] using hF,
      by simp [hD, hE, hf, PairLayer.profile, List.append_assoc]⟩

/-- The shared-block spacing in Corollary 1(b). -/
def QaryChainSpacing (m k L : ℕ) : Prop :=
  0 < k ∧ k < L ∧ 3 * k ≤ 2 * L ∧ L + m ≤ 2 * k

/-- The three binary extension regimes in Corollary 1(a). For an empty
preceding profile the least admissible length bound is one. -/
def BinaryChainSpacing (m k L : ℕ) : Prop :=
  PairSpacing (max 1 m) k L

/-- Corollary 1(b), including zero multiplicities and an empty initial profile.
The arbitrary alphabet may be identified with any linearly ordered q-letter set. -/
theorem qaryChain_realizable {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (hq : 2 ≤ Fintype.card α) {ls : List ℕ} {ps : List PairLayer}
    (hs : ls.toFinset.card ≤ 2) (hp : OccupiedPairPlan QaryChainSpacing ls ps)
    (hK : profileKraft (Fintype.card α) (ls ++ ps.flatMap PairLayer.profile) ≤ 3 / 4) :
    ∃ C : List (List α), IsBifix C ∧ C.map List.length = ls ++ ps.flatMap PairLayer.profile := by
  obtain ⟨C, hC, hls⟩ := twoLengthProfile_realizable (α := α) hs (by
    have h := profileKraft_nonneg (Fintype.card α) (ps.flatMap PairLayer.profile)
    rw [profileKraft_append] at hK
    linarith)
  have hExt (D : List (List α)) (p : PairLayer) (hD : IsBifix D)
      (hspacing : QaryChainSpacing ((D.map List.length).max?.getD 0) p.first p.last)
      (hbudget : kraft D + p.qaryWeight (Fintype.card α) ≤ 3 / 4) :
      ExtendsBy D p.first p.last p.firstCount p.lastCount := by
    let m := (D.map List.length).max?.getD 0
    have hb (d : List α) (hd : d ∈ D) : d.length ≤ m :=
      List.le_max?_getD_of_mem (List.mem_map_of_mem hd)
    obtain ⟨hk, hkL, hlo, hhi⟩ := hspacing
    have hK' : kraft D + (p.firstCount : ℚ) / (Fintype.card α : ℚ) ^ p.first +
        (p.lastCount : ℚ) / (Fintype.card α : ℚ) ^ p.last ≤ 3 / 4 := by
      simpa only [PairLayer.qaryWeight, add_assoc] using hbudget
    by_cases hm : 1 ≤ m
    · exact extendsBy_twoLayer hq hD hb hm hlo hhi hK'
    · have hzero : m = 0 := by omega
      have hpos : ∀ n ∈ D.map List.length, 0 < n := by
        refine profileKraft_posLengths (q := Fintype.card α) ?_
        rw [← kraft_profile]
        have h := profileKraft_nonneg (Fintype.card α) p.profile
        simp only [PairLayer.profile, profileKraft_append, profileKraft_replicate] at h
        unfold PairLayer.qaryWeight at hbudget
        linarith
      cases D with
      | nil => exact twoLength_seed hk hkL (by simpa [kraft] using hK')
      | cons d ds =>
        exfalso
        have h₁ := hb d (by simp)
        have h₂ := hpos d.length (by simp)
        omega
  obtain ⟨E, hCE, he⟩ := realizable_occupiedPairPlan QaryChainSpacing hExt hp hC hls hK
  exact ⟨C ++ E, hCE, by simp [hls, he]⟩

/-- Congero and Zeger (IEEE Transactions on Information Theory 69(3),
1452–1485, 2023), Theorem 4.2.1 in the author's published Chapter 4 reprint
(https://escholarship.org/content/qt7933q81d/qt7933q81d.pdf).
The conclusion is stated for the multiset of codeword lengths. -/
def CongeroZegerThreeLengthSeed : Prop :=
  ∀ ls : List ℕ, (∀ n ∈ ls, 0 < n) → ls.toFinset.card ≤ 3 → kraftSum ls ≤ 3 / 4 →
    ∃ C : List (List Bool), IsFixFree C ∧ (C.map List.length).Perm ls

private theorem profileKraft_binary (ls : List ℕ) : profileKraft (Fintype.card Bool) ls = kraftSum ls := by
  simp [profileKraft, kraftSum, inv_pow, one_div]

private theorem binaryChain_fromSeed {ls : List ℕ} {ps : List PairLayer}
    (hp : OccupiedPairPlan BinaryChainSpacing ls ps)
    (hK' : profileKraft (Fintype.card Bool) (ls ++ ps.flatMap PairLayer.profile) ≤ 3 / 4)
    (hseed : ∃ D : List (List Bool), IsBifix D ∧ D.map List.length = ls) :
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls ++ ps.flatMap PairLayer.profile := by
  obtain ⟨D, hD, hd⟩ := hseed
  have hExt (D : List (List Bool)) (p : PairLayer) (hD : IsBifix D)
      (hspacing : BinaryChainSpacing ((D.map List.length).max?.getD 0) p.first p.last)
      (hbudget : kraft D + p.qaryWeight (Fintype.card Bool) ≤ 3 / 4) :
      ExtendsBy D p.first p.last p.firstCount p.lastCount := by
    let m := max 1 ((D.map List.length).max?.getD 0)
    have hm : 1 ≤ m := le_max_left _ _
    have hb (d : List Bool) (hd : d ∈ D) : d.length ≤ m :=
      (List.le_max?_getD_of_mem (k := 0) (List.mem_map_of_mem (f := List.length) hd)).trans
        (le_max_right _ _)
    have hb' : kraft D + (p.firstCount : ℚ) / 2 ^ p.first +
        (p.lastCount : ℚ) / 2 ^ p.last ≤ 3 / 4 := by
      simpa [PairLayer.qaryWeight, add_assoc] using hbudget
    change PairSpacing m p.first p.last at hspacing
    cases hspacing with
    | shared hlo hhi => exact extendsBy_twoLayer (by decide) hD hb hm hlo hhi (by simpa using hb')
    | oneBit hk hl => rw [hl]; exact extendsBy_oneBit hD hb hm hk (by simpa [hl] using hb')
    | adjacent hk hl => rw [hl]; exact extendsBy_adjacent hD hb hm hk (by simpa [hl] using hb')
  obtain ⟨E, hDE, he⟩ := realizable_occupiedPairPlan BinaryChainSpacing hExt hp hD hd hK'
  exact ⟨D ++ E, hDE, by simp [hd, he]⟩

/-- Corollary 1(a) from the published binary three-length seed. All extension
steps use the maximum of the occupied lengths, including after a zero count. -/
theorem binaryChain_realizable (seed : CongeroZegerThreeLengthSeed)
    {ls : List ℕ} {ps : List PairLayer} (hs : ls.toFinset.card ≤ 3)
    (hp : OccupiedPairPlan BinaryChainSpacing ls ps)
    (hK : kraftSum (ls ++ ps.flatMap PairLayer.profile) ≤ 3 / 4) :
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls ++ ps.flatMap PairLayer.profile := by
  have hK' : profileKraft (Fintype.card Bool) (ls ++ ps.flatMap PairLayer.profile) ≤ 3 / 4 := by
    rwa [profileKraft_binary]
  have hseed : profileKraft (Fintype.card Bool) ls ≤ 3 / 4 := by
    have h := profileKraft_nonneg (Fintype.card Bool) (ps.flatMap PairLayer.profile)
    rw [profileKraft_append] at hK'
    linarith
  obtain ⟨C, hC, hc⟩ := seed ls (profileKraft_posLengths hseed) hs
    (by simpa only [profileKraft_binary] using hseed)
  obtain ⟨D, hD, hd⟩ := profile_realizable_of_perm hc ⟨C, hC, rfl⟩
  exact binaryChain_fromSeed hp hK' ⟨D, hD, hd⟩

/-- The binary chain also follows without an external seed theorem when
its initial profile has at most two distinct lengths. -/
theorem binaryChain_twoLength_realizable
    {ls : List ℕ} {ps : List PairLayer} (hs : ls.toFinset.card ≤ 2)
    (hp : OccupiedPairPlan BinaryChainSpacing ls ps)
    (hK : kraftSum (ls ++ ps.flatMap PairLayer.profile) ≤ 3 / 4) :
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls ++ ps.flatMap PairLayer.profile := by
  have hK' : profileKraft (Fintype.card Bool) (ls ++ ps.flatMap PairLayer.profile) ≤ 3 / 4 := by
    rwa [profileKraft_binary]
  apply binaryChain_fromSeed hp hK'
  apply twoLengthProfile_realizable hs
  have h := profileKraft_nonneg (Fintype.card Bool) (ps.flatMap PairLayer.profile)
  rw [profileKraft_append] at hK'
  linarith

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.FixFreeKraftExtensions
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"

end InfoTheory.PaperProofs.FixFreeKraftExtensions

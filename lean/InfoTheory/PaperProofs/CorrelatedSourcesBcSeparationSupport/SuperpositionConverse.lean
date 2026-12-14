import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.StabilityConverse
import InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers

/-! The common-message and hybrid entropy chains for the actual JSCC broadcast law. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers (ent_congr map_pair_fst map_pair_snd)
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private noncomputable abbrev projectedEntropy {Ω A : Type*} [Fintype Ω] [Fintype A]
    (P : ProbDist Ω) (a : Ω → A) : ℝ := shannonEntropy (P.map a)

private noncomputable abbrev projectedCondEntropy {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) : ℝ := condEntropy (P.map (fun z => (a z,b z)))

private lemma projectedCondEntropy_eq {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) :
    projectedCondEntropy P a b = projectedEntropy P (fun z => (a z,b z)) - projectedEntropy P b := by
  rw [projectedCondEntropy, condEntropy, map_pair_snd]

private lemma projectedCondEntropy_coarsen {Ω A B C : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) (f : B → C) :
    projectedCondEntropy P a b ≤ projectedCondEntropy P a (f ∘ b) := by
  simpa only [projectedCondEntropy, map_comp_eq, Function.comp_def, Prod.map, id_eq] using
    condEntropy_le_map_right (P.map (fun z => (a z,b z))) f

private lemma projectedCondEntropy_le_entropy {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) : projectedCondEntropy P a b ≤ projectedEntropy P a := by
  exact (condEntropy_le_shannonEntropy _).trans_eq (congrArg shannonEntropy (map_pair_fst P a b))

private lemma projectedMutualInfo_eq {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) :
    mutualInfo (P.map (fun z => (a z,b z))) = projectedEntropy P b - projectedCondEntropy P b a := by
  rw [mutualInfo, map_pair_fst, map_pair_snd, projectedCondEntropy_eq]
  have he : projectedEntropy P (fun z => (b z,a z)) = projectedEntropy P (fun z => (a z,b z)) :=
    ent_congr P _ _ (Equiv.prodComm A B) (fun _ => rfl)
  rw [he]
  ring

private lemma condEntropy_const_side {Ω A : Type*} [Fintype Ω] [Fintype A]
    (P : ProbDist Ω) (a : Ω → A) :
    projectedCondEntropy P a (fun _ => ()) = projectedEntropy P a := by
  rw [projectedCondEntropy_eq]
  have hz : projectedEntropy P (fun _ => ()) = 0 := by
    have hu := shannonEntropy_le_log2_card (P.map (fun _ => ()))
    simp [Fintype.card_unique, log2] at hu
    exact le_antisymm hu (shannonEntropy_nonneg _)
  rw [hz, sub_zero]
  exact ent_congr P a _ (Equiv.prodPUnit A).symm (fun _ => rfl)

/-- Receiver history at position `i`: side information, receiver 1's strict prefix,
and receiver 2's strict suffix, in that order. -/
def bcConverseHistory {Ω A B Z : Type*} {n : ℕ} (side : Ω → Z)
    (x : Ω → Fin n → A) (y : Ω → Fin n → B) (i : Fin n) (z : Ω) :
    Z × (Fin i.val → A) × (Fin (n-1-i.val) → B) :=
  (side z, prefixVec i (x z), suffixVec i (y z))

private def suffixAt {B : Type*} {n : ℕ} (j : Fin (n+1)) (y : Fin n → B) : Fin (n-j.val) → B :=
  fun q => y ⟨j.val + q.val, by omega⟩

private def prefixAt {A : Type*} {n : ℕ} (j : Fin (n+1)) (x : Fin n → A) : Fin j.val → A :=
  fun q => x ⟨q.val, by omega⟩

private def prependSuffix {B : Type*} {n : ℕ} (i : Fin n) :
    (B × (Fin (n-1-i.val) → B)) ≃ (Fin (n-i.val) → B) where
  toFun bg j := if h : j.val = 0 then bg.1 else bg.2 ⟨j.val-1, by omega⟩
  invFun g := (g ⟨0, by omega⟩, fun j => g ⟨j.val+1, by omega⟩)
  left_inv := by
    rintro ⟨b,g⟩
    apply Prod.ext
    · simp
    · funext j
      simp
  right_inv := by
    intro g
    funext j
    dsimp only
    split_ifs with h
    · exact congrArg g (Fin.ext h.symm)
    · exact congrArg g (Fin.ext (by dsimp only; omega))

private lemma prependSuffix_apply {B : Type*} {n : ℕ} (i : Fin n) (y : Fin n → B) :
    prependSuffix i (y i,suffixVec i y) = suffixAt i.castSucc y := by
  funext j
  change (if h : j.val = 0 then y i else suffixVec i y ⟨j.val-1, by omega⟩) =
    y ⟨i.val + j.val, by omega⟩
  unfold suffixVec
  split_ifs with h <;> apply congrArg y <;> apply Fin.ext <;> dsimp only <;> omega

private def suffixReindex {B : Type*} {n : ℕ} (i : Fin n) :
    (Fin (n-1-i.val) → B) ≃ (Fin (n-i.succ.val) → B) where
  toFun g j := g ⟨j.val, by have hj := j.isLt; simp only [Fin.val_succ] at hj; omega⟩
  invFun g j := g ⟨j.val, by simp only [Fin.val_succ]; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma suffixReindex_apply {B : Type*} {n : ℕ} (i : Fin n) (y : Fin n → B) :
    suffixReindex (B := B) i (suffixVec i y) = suffixAt i.succ y := rfl

private lemma prefixAt_next {A : Type*} {n : ℕ} (i : Fin n) (x : Fin n → A) :
    (Fin.snocEquiv (fun _ : Fin (i.val+1) => A)) (x i, prefixVec i x) = prefixAt i.succ x := by
  have h : (Fin.snocEquiv (fun _ : Fin (i.val+1) => A)).symm (prefixAt i.succ x) = (x i, prefixVec i x) := by
    rfl
  rw [← h, Equiv.apply_symm_apply]

private lemma sum_cut_telescope (n : ℕ) (h : Fin (n+1) → ℝ) :
    ∑ i : Fin n, (h i.succ - h i.castSucc) = h (Fin.last n) - h 0 := by
  induction n with
  | zero => simp [show Fin.last 0 = (0 : Fin 1) by decide]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, (h i.succ.castSucc - h i.castSucc.castSucc)) +
      (h (Fin.last n).succ - h (Fin.last n).castSucc) = _
    rw [ih (fun j => h j.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero]
    ring

/-- The conditional entropy of the second word is the sum of its reverse
conditional entropy increments, with an arbitrary common side variable. -/
theorem reverse_condEntropyWord_sum {Ω B Z : Type*} [Fintype Ω] [Fintype B] [Fintype Z]
    {n : ℕ} (P : ProbDist Ω) (y : Ω → Fin n → B) (side : Ω → Z) :
    projectedCondEntropy P y side =
      ∑ i : Fin n, projectedCondEntropy P (fun z => y z i) (fun z => (side z, suffixVec i (y z))) := by
  let h (j : Fin (n+1)) := projectedEntropy P (fun z => (suffixAt j (y z), side z))
  have ht (i : Fin n) :
      projectedCondEntropy P (fun z => y z i) (fun z => (side z, suffixVec i (y z))) =
        h i.castSucc - h i.succ := by
    rw [projectedCondEntropy_eq]
    have h₁ : projectedEntropy P (fun z => (y z i, side z, suffixVec i (y z))) = h i.castSucc := by
      let e : (B × Z × (Fin (n-1-i.val) → B)) ≃ (Fin (n-i.val) → B) × Z :=
        { toFun := fun z => (prependSuffix i (z.1,z.2.2), z.2.1)
          invFun := fun z => (((prependSuffix i).symm z.1).1, z.2, ((prependSuffix i).symm z.1).2)
          left_inv := fun _ => by simp
          right_inv := fun _ => by simp }
      change projectedEntropy P _ = projectedEntropy P (fun z => (suffixAt i.castSucc (y z),side z))
      exact (ent_congr P (fun z => (y z i,side z,suffixVec i (y z)))
        (fun z => (suffixAt i.castSucc (y z),side z)) e
        (fun z => Prod.ext (prependSuffix_apply i (y z)).symm rfl)).symm
    have h₂ : projectedEntropy P (fun z => (side z,suffixVec i (y z))) = h i.succ := by
      let e := (Equiv.prodComm Z (Fin (n-1-i.val) → B)).trans
        (Equiv.prodCongr (suffixReindex (B := B) i) (Equiv.refl Z))
      exact (ent_congr P _ _ e (fun z => Prod.ext (suffixReindex_apply i (y z)).symm rfl)).symm
    rw [h₁,h₂]
  have hzero : h 0 = projectedEntropy P (fun z => (y z,side z)) := by
    have h00 (z : Ω) : suffixAt (0 : Fin (n+1)) (y z) = y z := by
      funext j
      apply congrArg (y z)
      apply Fin.ext
      simp
    simp only [h, h00]
    rfl
  have hlast : h (Fin.last n) = projectedEntropy P side := by
    let e : (Fin (n-(Fin.last n).val) → B) × Z ≃ Z :=
      { toFun := Prod.snd
        invFun := fun z => (fun i => (by have hi := i.isLt; simp at hi : False).elim, z)
        left_inv := fun q => by
          apply Prod.ext
          · funext i
            have hi := i.isLt
            simp at hi
          · rfl
        right_inv := fun _ => rfl }
    exact (ent_congr P _ _ e (fun _ => rfl)).symm
  rw [projectedCondEntropy_eq, ← hzero, ← hlast]
  simp_rw [ht]
  symm
  calc
    _ = -(∑ i : Fin n, (h i.succ - h i.castSucc)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [sum_cut_telescope]; ring

/-- A conditional hybrid entropy identity. Each step removes the current
second-receiver output and inserts the current first-receiver output. -/
theorem bcHybrid_condEntropy_sum {Ω A B Z : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype Z]
    {n : ℕ} (P : ProbDist Ω) (x : Ω → Fin n → A) (y : Ω → Fin n → B) (side : Ω → Z) :
    projectedCondEntropy P x side - projectedCondEntropy P y side =
      ∑ i : Fin n, (projectedCondEntropy P (fun z => x z i) (bcConverseHistory side x y i) -
        projectedCondEntropy P (fun z => y z i) (bcConverseHistory side x y i)) := by
  let cut (j : Fin (n+1)) (z : Ω) := (side z, prefixAt j (x z), suffixAt j (y z))
  let h (j : Fin (n+1)) := projectedEntropy P (cut j)
  have hstep (i : Fin n) : projectedCondEntropy P (fun z => x z i) (bcConverseHistory side x y i) -
      projectedCondEntropy P (fun z => y z i) (bcConverseHistory side x y i) =
        h i.succ - h i.castSucc := by
    rw [projectedCondEntropy_eq, projectedCondEntropy_eq]
    let Q := Z × (Fin i.val → A) × (Fin (n-1-i.val) → B)
    let left (z : Ω) : A × Q := (x z i, bcConverseHistory side x y i z)
    let right (z : Ω) : B × Q := (y z i, bcConverseHistory side x y i z)
    let px := Fin.snocEquiv (fun _ : Fin (i.val+1) => A)
    let sy := suffixReindex (B := B) i
    let eL : (A × Q) ≃ Z × (Fin i.succ.val → A) × (Fin (n-i.succ.val) → B) :=
      { toFun := fun z => (z.2.1, px (z.1,z.2.2.1), sy z.2.2.2)
        invFun := fun z => ((px.symm z.2.1).1,z.1,(px.symm z.2.1).2,sy.symm z.2.2)
        left_inv := fun ⟨a,z,p,s⟩ => by simp
        right_inv := fun ⟨z,p,s⟩ => by simp }
    let eR : (B × Q) ≃ Z × (Fin i.castSucc.val → A) × (Fin (n-i.castSucc.val) → B) :=
      { toFun := fun z => (z.2.1, z.2.2.1, prependSuffix i (z.1,z.2.2.2))
        invFun := fun z => (((prependSuffix i).symm z.2.2).1,z.1,z.2.1,((prependSuffix i).symm z.2.2).2)
        left_inv := fun ⟨b,z,p,s⟩ => by simp
        right_inv := fun ⟨z,p,s⟩ => by simp }
    have hL : projectedEntropy P left = h i.succ := by
      symm
      refine ent_congr P left (cut i.succ) eL fun z => ?_
      change (side z,prefixAt i.succ (x z),suffixAt i.succ (y z)) =
        (side z,px (x z i,prefixVec i (x z)),sy (suffixVec i (y z)))
      rw [prefixAt_next, suffixReindex_apply]
    have hR : projectedEntropy P right = h i.castSucc := by
      symm
      refine ent_congr P right (cut i.castSucc) eR fun z => ?_
      change (side z,prefixVec i (x z),suffixAt i.castSucc (y z)) =
        (side z,prefixVec i (x z),prependSuffix i (y z i,suffixVec i (y z)))
      rw [prependSuffix_apply]
    change projectedEntropy P left - _ - (projectedEntropy P right - _) = _
    rw [hL,hR]
    ring
  have h0 : h 0 = projectedEntropy P (fun z => (y z,side z)) := by
    let e : Z × (Fin 0 → A) × (Fin n → B) ≃ (Fin n → B) × Z :=
      { toFun := fun z => (z.2.2,z.1)
        invFun := fun z => (z.2,fun i => Fin.elim0 i,z.1)
        left_inv := fun z => by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · funext i
              exact Fin.elim0 i
            · rfl
        right_inv := fun _ => rfl }
    symm
    refine ent_congr P (cut 0) _ e fun z => ?_
    apply Prod.ext
    · funext j
      apply congrArg (y z)
      apply Fin.ext
      change j.val = 0 + j.val
      simp
    · rfl
  have hn : h (Fin.last n) = projectedEntropy P (fun z => (x z,side z)) := by
    let e : Z × (Fin n → A) × (Fin (n-n) → B) ≃ (Fin n → A) × Z :=
      { toFun := fun z => (z.2.1,z.1)
        invFun := fun z => (z.2,z.1,fun i => (by have hi := i.isLt; simp at hi : False).elim)
        left_inv := fun z => by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · funext i
              have hi := i.isLt
              simp at hi
        right_inv := fun _ => rfl }
    exact (ent_congr P (cut (Fin.last n)) (fun z => (x z,side z)) e (fun _ => rfl)).symm
  simp_rw [hstep]
  rw [sum_cut_telescope, hn, h0, projectedCondEntropy_eq, projectedCondEntropy_eq]
  ring

/-- The same auxiliary gives a common-message bound for any finite joint law. -/
theorem commonInfo_le_sum_historyInfo {Ω A B Z : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype Z]
    {n : ℕ} (P : ProbDist Ω) (x : Ω → Fin n → A) (y : Ω → Fin n → B) (side : Ω → Z) :
    mutualInfo (P.map (fun z => (side z,y z))) ≤
      ∑ i : Fin n, mutualInfo (P.map (fun z => (bcConverseHistory side x y i z, y z i))) := by
  have hY : projectedEntropy P y ≤ ∑ i : Fin n, projectedEntropy P (fun z => y z i) := by
    rw [← condEntropy_const_side P y, reverse_condEntropyWord_sum]
    exact Finset.sum_le_sum (fun i _ => projectedCondEntropy_le_entropy P _ _)
  rw [projectedMutualInfo_eq, reverse_condEntropyWord_sum P y side]
  calc
    _ ≤ (∑ i : Fin n, projectedEntropy P (fun z => y z i)) -
        (∑ i : Fin n, projectedCondEntropy P (fun z => y z i) (fun z => (side z, suffixVec i (y z)))) :=
      sub_le_sub_right hY _
    _ ≤ _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [projectedMutualInfo_eq]
      have h := projectedCondEntropy_coarsen P (fun z => y z i) (bcConverseHistory side x y i)
        (fun z => (z.1,z.2.2))
      exact sub_le_sub_left h _

private theorem sum_insertNth {Y : Type*} [Fintype Y] {n : ℕ} (i : Fin (n+1))
    (f : (Fin (n+1) → Y) → ℝ) : ∑ y, f y =
      ∑ s : Fin n → Y, ∑ y : Y, f (i.insertNth y s) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1) => Y) i
  calc
    _ = ∑ q : Y × (Fin n → Y), f (e q) :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type_right _

private theorem code_coordinate_joint_eq {S X Y Z : Type*}
    [Fintype S] [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ}
    (P : ProbDist S) (W : DMC X Y) (enc : S → Fin n → X) (i : Fin n)
    (history : S × (Fin n → Y) → Z)
    (hupdate : ∀ s (ys : Fin n → Y) a, history (s,Function.update ys i a) = history (s,ys)) :
    let J := (dmcPrecomp (W.power n) enc).joint P
    let Q := J.map (fun p => (history p,enc p.1 i))
    J.map (fun p => ((history p,enc p.1 i),p.2 i)) = (dmcPrecomp W Prod.snd).joint Q := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    dsimp only
    refine probDist_eq_of_pmf fun ⟨⟨h,x⟩,a⟩ => ?_
    simp only [ProbDist.map, DMC.joint, dmcPrecomp]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sum_insertNth i, sum_insertNth i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ys _ => ?_
    let ins (b : Y) : Fin (n+1) → Y := Fin.insertNth (α := fun _ => Y) i b ys
    have hh (b : Y) : history (s,ins b) = history (s,ins a) := by
      have hxy : Function.update (ins a) i b = ins b :=
        Fin.update_insertNth (α := fun _ => Y) i a b ys
      rw [← hxy, hupdate]
    let mass : ℝ := P.pmf s * ∏ j : Fin n, W.trans (enc s (i.succAbove j)) (ys j)
    have hterm (b : Y) : P.pmf s * (W.power (n+1)).trans (enc s) (ins b) =
        mass * W.trans (enc s i) b := by
      change P.pmf s * ∏ j, W.trans (enc s j) (ins b j) = _
      rw [Fin.prod_univ_succAbove _ i]
      simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      dsimp only [mass]
      ring
    have hd (b : Y) : ((history (s,ins b),enc s i),ins b i) = ((h,x),a) ↔
        (history (s,ins a),enc s i) = (h,x) ∧ b = a := by
      rw [hh]
      simp [ins]
    dsimp only
    dsimp only [ins] at hd hterm hh
    simp_rw [hd, hterm, hh]
    by_cases hp : (history (s,ins a),enc s i) = (h,x)
    · have hx : enc s i = x := congrArg Prod.snd hp
      simp only [show (history (s,i.insertNth a ys),enc s i) = (h,x) from hp,
        true_and,ite_true]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a), ← Finset.mul_sum, W.sum_one, mul_one, hx]
    · simp [show ¬ (history (s,i.insertNth a ys),enc s i) = (h,x) from hp]

private theorem condInfo_eq_projectedCondEntropy_sub {Ω A B C : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) (c : Ω → C) :
    condMutualInfo (P.map (fun z => (a z,b z,c z))) =
      projectedCondEntropy P b c - projectedCondEntropy P b (fun z => (c z,a z)) := by
  have h₁ : projectedEntropy P (fun z => (a z,c z)) = projectedEntropy P (fun z => (c z,a z)) :=
    ent_congr P _ _ (Equiv.prodComm C A) (fun _ => rfl)
  have h₂ : projectedEntropy P (fun z => (a z,b z,c z)) =
      projectedEntropy P (fun z => (b z,c z,a z)) :=
    ent_congr P _ _ (Equiv.prodComm A (B × C) |>.trans (Equiv.prodAssoc B C A)).symm (fun _ => rfl)
  unfold condMutualInfo
  simp only [map_comp_eq, Function.comp_def]
  change projectedEntropy P (fun z => (a z,c z)) + projectedEntropy P (fun z => (b z,c z)) -
      projectedEntropy P (fun z => (a z,b z,c z)) - projectedEntropy P c = _
  rw [projectedCondEntropy_eq, projectedCondEntropy_eq, h₁, h₂]
  have h₃ : projectedEntropy P (fun z => (b z,(c z,a z))) =
      projectedEntropy P (fun z => (b z,c z,a z)) := rfl
  rw [h₃]
  ring

private theorem sourceEntropy_broadcastCut {Ω S A B Y₁ Y₂ : Type*}
    [Fintype Ω] [Fintype S] [Fintype A] [Fintype B] [Fintype Y₁] [Fintype Y₂]
    (P : ProbDist Ω) (s : Ω → S) (e : S ≃ A × B) (x : Ω → Y₁) (y : Ω → Y₂) :
    let u := fun z => (e (s z)).1
    let v := fun z => (e (s z)).2
    projectedEntropy P s ≤ mutualInfo (P.map (fun z => (v z,y z))) +
      (projectedCondEntropy P x v - projectedCondEntropy P x s) +
      projectedCondEntropy P u x + projectedCondEntropy P v y := by
  dsimp only
  let u (z : Ω) := (e (s z)).1
  let v (z : Ω) := (e (s z)).2
  let uvx : S × Y₁ ≃ A × B × Y₁ :=
    (Equiv.prodCongr e (Equiv.refl Y₁)).trans (Equiv.prodAssoc A B Y₁)
  let xv : B × Y₁ ≃ Y₁ × B := Equiv.prodComm B Y₁
  have hs : projectedEntropy P (fun z => (s z,x z)) =
      projectedEntropy P (fun z => (u z,v z,x z)) :=
    (ent_congr P _ _ uvx (fun _ => rfl)).symm
  have hs' : projectedEntropy P (fun z => (x z,s z)) =
      projectedEntropy P (fun z => (u z,v z,x z)) :=
    (ent_congr P (fun z => (s z,x z)) (fun z => (x z,s z))
      (Equiv.prodComm S Y₁) (fun _ => rfl)).trans hs
  have hxv : projectedEntropy P (fun z => (x z,v z)) =
      projectedEntropy P (fun z => (v z,x z)) :=
    ent_congr P _ _ xv (fun _ => rfl)
  have hcoarsen := projectedCondEntropy_coarsen P u (fun z => (v z,x z)) Prod.snd
  change projectedCondEntropy P u (fun z => (v z,x z)) ≤ projectedCondEntropy P u x at hcoarsen
  rw [projectedCondEntropy_eq] at hcoarsen
  have hinfo : mutualInfo (P.map (fun z => (v z,y z))) + projectedCondEntropy P v y =
      projectedEntropy P v := by
    rw [mutualInfo, map_pair_fst, map_pair_snd, projectedCondEntropy_eq]
    ring
  change projectedEntropy P s ≤ mutualInfo (P.map (fun z => (v z,y z))) +
    (projectedCondEntropy P x v - projectedCondEntropy P x s) +
    projectedCondEntropy P u x + projectedCondEntropy P v y
  rw [projectedCondEntropy_eq P x v, projectedCondEntropy_eq P x s, hxv, hs']
  linarith only [hcoarsen,hinfo]

section Jscc

open InfoTheory.Problems.CorrelatedSourcesOverBc

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- The joint source-word and broadcast-output law of the actual JSCC encoder. -/
noncomputable def jsccBroadcastLaw (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) :
    ProbDist ((Fin k → U × V) × (Fin n → Y₁ × Y₂)) :=
  (dmcPrecomp (W.power n) enc).joint (iidDist P k)

/-- The auxiliary `W_i` of the paper, evaluated on a source/output block. -/
def jsccConverseHistory {k n : ℕ} (i : Fin n) (z : (Fin k → U × V) × (Fin n → Y₁ × Y₂)) :
    (Fin k → V) × (Fin i.val → Y₁) × (Fin (n-1-i.val) → Y₂) :=
  bcConverseHistory (fun z j => (z.1 j).2) (fun z j => (z.2 j).1) (fun z j => (z.2 j).2) i z

/-- The auxiliary and current channel input under the actual block encoder. -/
noncomputable def jsccConverseInputLaw (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) (i : Fin n) :
    ProbDist (((Fin k → V) × (Fin i.val → Y₁) × (Fin (n-1-i.val) → Y₂)) × X) :=
  (jsccBroadcastLaw P W enc).map (fun z => (jsccConverseHistory i z,enc z.1 i))

omit [Fintype U] [Fintype V] [Fintype Y₁] [Fintype Y₂] in
private theorem jsccConverseHistory_update {k n : ℕ} (i : Fin n) (s : Fin k → U × V)
    (y : Fin n → Y₁ × Y₂) (a : Y₁ × Y₂) :
    jsccConverseHistory i (s,Function.update y i a) = jsccConverseHistory i (s,y) := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Prod.ext
    · funext j
      have hji : (⟨j.val, by omega⟩ : Fin n) ≠ i := by
        intro h
        have hv : j.val = i.val := congrArg Fin.val h
        exact j.isLt.ne hv
      exact congrArg Prod.fst (Function.update_of_ne hji a y)
    · funext j
      have hji : (⟨i.val+1+j.val, by omega⟩ : Fin n) ≠ i := by
        intro h
        have hv : i.val + 1 + j.val = i.val := congrArg Fin.val h
        omega
      exact congrArg Prod.snd (Function.update_of_ne hji a y)

/-- The actual one-use Markov law `W_i-X_i-(Y₁i,Y₂i)` on the joint JSCC distribution.
Receiver 1's prefix and receiver 2's suffix omit coordinate `i`. -/
theorem jscc_converseAuxiliary_joint (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) (i : Fin n) :
    (jsccBroadcastLaw P W enc).map (fun z => ((jsccConverseHistory i z,enc z.1 i),z.2 i)) =
      bcAuxJoint W (jsccConverseInputLaw P W enc i) := by
  exact code_coordinate_joint_eq (iidDist P k) W enc i (jsccConverseHistory i)
    (jsccConverseHistory_update i)

/-- The joint channel factorization also holds when the first source word
is retained alongside the auxiliary, as in the Markov claim of Theorem 5(3). -/
theorem jscc_converseAuxiliary_with_firstSource_joint (P : ProbDist (U × V))
    (W : BroadcastChannel X Y₁ Y₂) {k n : ℕ}
    (enc : (Fin k → U × V) → Fin n → X) (i : Fin n) :
    let J := jsccBroadcastLaw P W enc
    let h := fun z => ((fun j => (z.1 j).1), jsccConverseHistory i z)
    J.map (fun z => ((h z,enc z.1 i),z.2 i)) = bcAuxJoint W (J.map (fun z => (h z,enc z.1 i))) := by
  dsimp only
  exact code_coordinate_joint_eq (iidDist P k) W enc i _ (by
    intro s y a
    exact Prod.ext rfl (jsccConverseHistory_update i s y a))

private theorem jsccBroadcastLaw_marginal_first (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) :
    (jsccBroadcastLaw P W enc).map (fun z => (z.1,fun j => (z.2 j).1)) =
      (dmcPrecomp ((marginalFst W).power n) enc).joint (iidDist P k) := by
  apply probDist_eq_of_pmf
  rintro ⟨s,b⟩
  unfold ProbDist.map
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp only [Prod.mk.injEq, true_and, jsccBroadcastLaw, DMC.joint, dmcPrecomp]
    have h : (∑ y : Fin n → Y₁ × Y₂, if (fun j => (y j).1) = b then
        (iidDist P k).pmf s * (W.power n).trans (enc s) y else 0) =
        (iidDist P k).pmf s * ∑ y : Fin n → Y₁ × Y₂,
          if (fun j => (y j).1) = b then (W.power n).trans (enc s) y else 0 := by
      rw [Finset.mul_sum]
      simp_rw [mul_ite, mul_zero]
    rw [h, sum_ite_fst_power W (enc s) (fun b' => b' = b), Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ b)]
  · intro s' _ hne
    simp [hne]
  · simp

private theorem jsccBroadcastLaw_marginal_second (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) :
    (jsccBroadcastLaw P W enc).map (fun z => (z.1,fun j => (z.2 j).2)) =
      (dmcPrecomp ((marginalSnd W).power n) enc).joint (iidDist P k) := by
  apply probDist_eq_of_pmf
  rintro ⟨s,b⟩
  unfold ProbDist.map
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp only [Prod.mk.injEq, true_and, jsccBroadcastLaw, DMC.joint, dmcPrecomp]
    have h : (∑ y : Fin n → Y₁ × Y₂, if (fun j => (y j).2) = b then
        (iidDist P k).pmf s * (W.power n).trans (enc s) y else 0) =
        (iidDist P k).pmf s * ∑ y : Fin n → Y₁ × Y₂,
          if (fun j => (y j).2) = b then (W.power n).trans (enc s) y else 0 := by
      rw [Finset.mul_sum]
      simp_rw [mul_ite, mul_zero]
    rw [h, sum_ite_snd_power W (enc s) (fun b' => b' = b), Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ b)]
  · intro s' _ hne
    simp [hne]
  · simp

private theorem jsccBroadcastLaw_target_second (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) :
    (jsccBroadcastLaw P W enc).map (fun z => (fun j => (z.1 j).2,fun j => (z.2 j).2)) =
      jsccSecondJoint P W enc := by
  rw [jsccSecondJoint, ← jsccBroadcastLaw_marginal_second P W enc, map_comp_eq]
  rfl

private theorem jsccBroadcastLaw_target_first (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) :
    (jsccBroadcastLaw P W enc).map (fun z => (fun j => (z.1 j).1,fun j => (z.2 j).1)) =
      jsccFirstJoint P W enc := by
  rw [jsccFirstJoint, ← jsccBroadcastLaw_marginal_first P W enc, map_comp_eq]
  rfl

private theorem iidDist_word_second (P : ProbDist (U × V)) (k : ℕ) :
    (iidDist P k).map (fun s j => (s j).2) = iidDist P.snd k := by
  have hz : (iidDist P k).map (zipEquiv U V k).symm = jointIidDist P k := by
    apply probDist_eq_of_pmf
    intro v
    let e := zipEquiv U V k
    simp only [ProbDist.map, jointIidDist_pmf]
    rw [Finset.sum_eq_single (e v)]
    · simp [e]
    · intro a _ ha
      have hne : e.symm a ≠ v := fun h => ha ((Equiv.symm_apply_eq e).mp h)
      exact ite_eq_right hne
    · simp
  rw [← jointIidDist_snd, ← hz, ← map_snd_eq_snd, map_comp_eq]
  rfl

/-- The actual common-message information sum in Theorem 5(3)(a), with
exact second-receiver decoding entropy as a finite-block remainder. -/
theorem jscc_common_message_cut (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) :
    (k : ℝ) * shannonEntropy P.snd ≤
      (∑ i : Fin n, mutualInfo ((jsccBroadcastLaw P W enc).map
        (fun z => (jsccConverseHistory i z, (z.2 i).2)))) + condEntropy (jsccSecondJoint P W enc) := by
  let J := jsccBroadcastLaw P W enc
  let v (z : (Fin k → U × V) × (Fin n → Y₁ × Y₂)) (j : Fin k) := (z.1 j).2
  let x (z : (Fin k → U × V) × (Fin n → Y₁ × Y₂)) (j : Fin n) := (z.2 j).1
  let y (z : (Fin k → U × V) × (Fin n → Y₁ × Y₂)) (j : Fin n) := (z.2 j).2
  have hh := commonInfo_le_sum_historyInfo J x y v
  have hmap : J.map (fun z => (v z,y z)) = jsccSecondJoint P W enc :=
    jsccBroadcastLaw_target_second P W enc
  have hV : (jsccSecondJoint P W enc).fst = iidDist P.snd k := by
    rw [← hmap, map_pair_fst]
    change J.map ((fun s j => (s j).2) ∘ Prod.fst) = _
    dsimp only [J]
    rw [← map_comp_eq, map_fst_eq_fst, jsccBroadcastLaw, dmc_joint_fst, iidDist_word_second]
  rw [hmap] at hh
  have hyd : (k : ℝ) * shannonEntropy P.snd =
      mutualInfo (jsccSecondJoint P W enc) + condEntropy (jsccSecondJoint P W enc) := by
    rw [← shannonEntropy_iidDist, ← hV, mutualInfo, condEntropy]
    ring
  rw [hyd]
  exact add_le_add hh le_rfl

private theorem jscc_first_block_row_entropy (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) :
    projectedCondEntropy (jsccBroadcastLaw P W enc) (fun z j => (z.2 j).1) Prod.fst =
      ∑ i : Fin n, ∑ s : Fin k → U × V, (iidDist P k).pmf s *
        shannonEntropy (dmcRow (marginalFst W) (enc s i)) := by
  let J := jsccBroadcastLaw P W enc
  let Q := iidDist P k
  let K := dmcPrecomp ((marginalFst W).power n) enc
  let x (z : (Fin k → U × V) × (Fin n → Y₁ × Y₂)) (j : Fin n) := (z.2 j).1
  have hmap : J.map (fun z => (z.1,x z)) = K.joint Q := jsccBroadcastLaw_marginal_first P W enc
  have hsource : J.map Prod.fst = Q := by
    rw [map_fst_eq_fst]
    exact dmc_joint_fst _ _
  have hswap : projectedEntropy J (fun z => (x z,z.1)) = projectedEntropy J (fun z => (z.1,x z)) :=
    ent_congr J _ _ (Equiv.prodComm (Fin k → U × V) (Fin n → Y₁)) (fun _ => rfl)
  change projectedCondEntropy J x Prod.fst = _
  rw [projectedCondEntropy_eq, hswap]
  change shannonEntropy (J.map (fun z => (z.1,x z))) - shannonEntropy (J.map Prod.fst) = _
  rw [hmap, hsource, dmc_joint_shannonEntropy, add_sub_cancel_left]
  have hrow (s : Fin k → U × V) : dmcRow K s =
      piProdDist (fun i : Fin n => dmcRow (marginalFst W) (enc s i)) := rfl
  simp_rw [hrow, shannonEntropy_piProdDist, Finset.mul_sum]
  exact Finset.sum_comm

private theorem jscc_first_letter_row_entropy (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) (i : Fin n) :
    projectedCondEntropy (jsccBroadcastLaw P W enc) (fun z => (z.2 i).1)
      (fun z => (jsccConverseHistory i z,enc z.1 i)) =
        ∑ s : Fin k → U × V, (iidDist P k).pmf s * shannonEntropy (dmcRow (marginalFst W) (enc s i)) := by
  let J := jsccBroadcastLaw P W enc
  let H (z : (Fin k → U × V) × (Fin n → Y₁ × Y₂)) := (jsccConverseHistory i z,enc z.1 i)
  let Q := jsccConverseInputLaw P W enc i
  have hmap : J.map (fun z => (H z,(z.2 i).1)) = (dmcPrecomp (marginalFst W) Prod.snd).joint Q := by
    calc
      _ = (J.map (fun z => (H z,z.2 i))).map (fun q => (q.1,q.2.1)) := by rw [map_comp_eq]; rfl
      _ = _ := by
        rw [show J.map (fun z => (H z,z.2 i)) = bcAuxJoint W Q from jscc_converseAuxiliary_joint P W enc i]
        exact InfoTheory.Known.Certificates.BroadcastChannel.joint_map_fst_eq
          W Q Prod.snd (bcAuxJoint W Q) (fun _ => rfl)
  have hswap : projectedEntropy J (fun z => ((z.2 i).1,H z)) = projectedEntropy J (fun z => (H z,(z.2 i).1)) :=
    ent_congr J _ _ (Equiv.prodComm _ Y₁) (fun _ => rfl)
  change projectedCondEntropy J (fun z => (z.2 i).1) H = _
  rw [projectedCondEntropy_eq, hswap]
  change shannonEntropy (J.map (fun z => (H z,(z.2 i).1))) - shannonEntropy Q = _
  rw [hmap, dmc_joint_shannonEntropy, add_sub_cancel_left]
  have hs : J.map Prod.fst = iidDist P k := by
    rw [map_fst_eq_fst]
    exact dmc_joint_fst _ _
  have hef := sum_pmf_mul_comp J H (fun q => shannonEntropy (dmcRow (marginalFst W) q.2))
  have hes := sum_pmf_mul_comp J Prod.fst (fun s => shannonEntropy (dmcRow (marginalFst W) (enc s i)))
  rw [hs] at hes
  exact hef.symm.trans hes

/-- The finite-block superposition cut from Theorem 5(3)(b) for the actual JSCC
law and the same auxiliary as the common-message cut. -/
theorem jscc_superposition_cut (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) :
    (k : ℝ) * shannonEntropy P ≤
      (∑ i : Fin n, (mutualInfo ((jsccBroadcastLaw P W enc).map
        (fun z => (jsccConverseHistory i z, (z.2 i).2))) +
        condMutualInfo ((jsccBroadcastLaw P W enc).map
          (fun z => (enc z.1 i, (z.2 i).1, jsccConverseHistory i z))))) +
        condEntropy (jsccFirstJoint P W enc) + condEntropy (jsccSecondJoint P W enc) := by
  let J := jsccBroadcastLaw P W enc
  let Source := Fin k → U × V
  let Ω := Source × (Fin n → Y₁ × Y₂)
  let s (z : Ω) := z.1
  let v (z : Ω) (j : Fin k) := (z.1 j).2
  let x (z : Ω) (j : Fin n) := (z.2 j).1
  let y (z : Ω) (j : Fin n) := (z.2 j).2
  have ht := sourceEntropy_broadcastCut J s (zipEquiv U V k).symm x y
  change projectedEntropy J s ≤ mutualInfo (J.map (fun z => (v z,y z))) +
    (projectedCondEntropy J x v - projectedCondEntropy J x s) +
    condEntropy (J.map (fun z => (fun i => (z.1 i).1,x z))) +
    condEntropy (J.map (fun z => (v z,y z))) at ht
  have hfirst : J.map (fun z => (fun i => (z.1 i).1,x z)) = jsccFirstJoint P W enc :=
    jsccBroadcastLaw_target_first P W enc
  have hsecond : J.map (fun z => (v z,y z)) = jsccSecondJoint P W enc :=
    jsccBroadcastLaw_target_second P W enc
  rw [projectedMutualInfo_eq, hfirst, hsecond] at ht
  have hhy := bcHybrid_condEntropy_sum J x y v
  have hy : projectedEntropy J y ≤ ∑ i : Fin n, projectedEntropy J (fun z => y z i) := by
    simpa only [map_comp_eq, Function.comp_def] using shannonEntropy_pi_le_sum n (J.map y)
  have hrow := jscc_first_block_row_entropy P W enc
  have hsource : J.map s = iidDist P k := by
    change J.map Prod.fst = _
    rw [map_fst_eq_fst]
    exact dmc_joint_fst _ _
  have hsingle (i : Fin n) : mutualInfo (J.map (fun z => (jsccConverseHistory i z,y z i))) +
      condMutualInfo (J.map (fun z => (enc (s z) i,x z i,jsccConverseHistory i z))) =
        projectedEntropy J (fun z => y z i) +
          (projectedCondEntropy J (fun z => x z i) (bcConverseHistory v x y i) -
            projectedCondEntropy J (fun z => y z i) (bcConverseHistory v x y i)) -
        ∑ s : Source, (iidDist P k).pmf s * shannonEntropy (dmcRow (marginalFst W) (enc s i)) := by
    rw [projectedMutualInfo_eq, condInfo_eq_projectedCondEntropy_sub]
    rw [show (projectedCondEntropy J (fun z => x z i) (fun z => (jsccConverseHistory i z,enc (s z) i))) = _
      from jscc_first_letter_row_entropy P W enc i]
    change projectedEntropy J (fun z => y z i) -
        projectedCondEntropy J (fun z => y z i) (bcConverseHistory v x y i) +
        (projectedCondEntropy J (fun z => x z i) (bcConverseHistory v x y i) - _) = _
    ring
  rw [← shannonEntropy_iidDist, ← hsource]
  change projectedEntropy J s ≤
    (∑ i : Fin n, (mutualInfo (J.map (fun z => (jsccConverseHistory i z,y z i))) +
      condMutualInfo (J.map (fun z => (enc (s z) i,x z i,jsccConverseHistory i z))))) +
    condEntropy (jsccFirstJoint P W enc) + condEntropy (jsccSecondJoint P W enc)
  simp_rw [hsingle, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change projectedCondEntropy J x s = _ at hrow
  linarith only [ht,hhy,hy,hrow]

/-- The common-message and superposition cuts in Theorem 5(3)(a)–(b), for the same
auxiliaries and with both Fano remainders controlled by the actual joint error. -/
theorem jscc_superposition_cuts_fano [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) {k n : ℕ}
    (enc : (Fin k → U × V) → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin k → U)
    (dec₂ : (Fin n → Y₂) → Fin k → V) {ε : ℝ} (hε : bcJsccError P W k n enc dec₁ dec₂ ≤ ε) :
    let J := jsccBroadcastLaw P W enc
    let common := fun i : Fin n => mutualInfo (J.map (fun z => (jsccConverseHistory i z,(z.2 i).2)))
    let privateInfo := fun i : Fin n => condMutualInfo (J.map
      (fun z => (enc z.1 i,(z.2 i).1,jsccConverseHistory i z)))
    (k : ℝ) * shannonEntropy P.snd ≤ (∑ i : Fin n, common i) + 1 +
      k * ε * log2 (Fintype.card V : ℝ) ∧
    (k : ℝ) * shannonEntropy P ≤ (∑ i : Fin n, (common i + privateInfo i)) + 2 +
      k * ε * (log2 (Fintype.card U : ℝ) + log2 (Fintype.card V : ℝ)) := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := jscc_decoding_entropy_bounds P W enc dec₁ dec₂ hε
  have hcommon := jscc_common_message_cut P W enc
  have hsuper := jscc_superposition_cut P W enc
  exact ⟨by linarith only [hcommon,h₂], by linarith only [hsuper,h₁,h₂]⟩

end Jscc

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

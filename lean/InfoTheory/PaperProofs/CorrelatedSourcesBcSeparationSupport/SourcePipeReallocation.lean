import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.Composition
import InfoTheory.Bridge.CoverThomas

/-! Exact refactoring of source-code indices when a channel pipe carries no
information. These operations preserve successful decoding under the iid law. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

private theorem sourceError_le_of_preserves_decoding (P : ProbDist (U × V))
    {k a b c d e f : ℕ} (S : GrayWynerCode U V k a b c) (T : GrayWynerCode U V k d e f)
    (h : ∀ s : Fin k → U × V, 0 < (∏ i, P.pmf (s i)) →
      (S.decode₁ ((S.encode s).1,(S.encode s).2.1) = (fun i => (s i).1) ∧
        S.decode₂ ((S.encode s).1,(S.encode s).2.2) = (fun i => (s i).2)) →
      (T.decode₁ ((T.encode s).1,(T.encode s).2.1) = (fun i => (s i).1) ∧
        T.decode₂ ((T.encode s).1,(T.encode s).2.2) = (fun i => (s i).2))) :
    T.error P ≤ S.error P := by
  unfold GrayWynerCode.error
  apply Finset.sum_le_sum
  intro s _
  have hp : 0 ≤ ∏ i, P.pmf (s i) := Finset.prod_nonneg fun i _ => P.nonneg _
  by_cases hw : 0 < ∏ i, P.pmf (s i)
  · split_ifs with ht hs hs
    · exact le_rfl
    · simpa only [mul_zero,mul_one] using hp
    · exact (ht (h s hw hs)).elim
    · exact le_rfl
  · rw [le_antisymm (le_of_not_gt hw) hp, zero_mul, zero_mul]

def movedSourceCount (active : Bool) (m : ℕ) : ℕ :=
  if active then 1 else m

def retainedSourceCount (active : Bool) (m : ℕ) : ℕ :=
  if active then m else 1

private def sourcePrivateSplit (active : Bool) (m : ℕ) :
    Fin m ≃ Fin (movedSourceCount active m) × Fin (retainedSourceCount active m) := by
  cases active
  · exact (Equiv.prodUnique (Fin m) (Fin 1)).symm
  · exact (Equiv.uniqueProd (Fin m) (Fin 1)).symm

private theorem movedSourceCount_pos (active : Bool) {m : ℕ} (h : 0 < m) :
    0 < movedSourceCount active m := by
  cases active <;> simp [movedSourceCount,h]

/-- An active common pipe transports the original common index together with
the private indices whose channel pipes are inactive. An inactive private pipe
requires just one channel message. -/
theorem sourceCode_reallocateToCommon (P : ProbDist (U × V))
    {k m₀ m₁ m₂ M₀ M₁ M₂ : ℕ} [NeZero m₀] [NeZero m₁] [NeZero m₂]
    (S : GrayWynerCode U V k m₀ m₁ m₂) (active₁ active₂ : Bool)
    (h₀ : m₀ * (movedSourceCount active₁ m₁ * movedSourceCount active₂ m₂) ≤ M₀)
    (h₁ : retainedSourceCount active₁ m₁ ≤ M₁) (h₂ : retainedSourceCount active₂ m₂ ≤ M₂) :
    ∃ T : GrayWynerCode U V k M₀ M₁ M₂, T.error P ≤ S.error P := by
  let a₁ := movedSourceCount active₁ m₁
  let a₂ := movedSourceCount active₂ m₂
  let b₁ := retainedSourceCount active₁ m₁
  let b₂ := retainedSourceCount active₂ m₂
  let : NeZero a₁ := ⟨(movedSourceCount_pos active₁ (NeZero.pos m₁)).ne'⟩
  let : NeZero a₂ := ⟨(movedSourceCount_pos active₂ (NeZero.pos m₂)).ne'⟩
  let : Nonempty (Fin b₁) := ⟨(sourcePrivateSplit active₁ m₁ 0).2⟩
  let : Nonempty (Fin b₂) := ⟨(sourcePrivateSplit active₂ m₂ 0).2⟩
  let e₀ : (Fin m₀ × Fin a₁ × Fin a₂) ↪ Fin M₀ :=
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).toEmbedding.trans (Fin.castLEEmb h₀)
  let e₁ : Fin b₁ ↪ Fin M₁ := Fin.castLEEmb h₁
  let e₂ : Fin b₂ ↪ Fin M₂ := Fin.castLEEmb h₂
  let d₀ := Function.invFun e₀
  let d₁ := Function.invFun e₁
  let d₂ := Function.invFun e₂
  let sp₁ := sourcePrivateSplit active₁ m₁
  let sp₂ := sourcePrivateSplit active₂ m₂
  let T : GrayWynerCode U V k M₀ M₁ M₂ :=
    ⟨fun s => ((e₀ ((S.encode s).1,(sp₁ (S.encode s).2.1).1,(sp₂ (S.encode s).2.2).1)),
       e₁ (sp₁ (S.encode s).2.1).2, e₂ (sp₂ (S.encode s).2.2).2),
     fun z => S.decode₁ ((d₀ z.1).1, sp₁.symm ((d₀ z.1).2.1,d₁ z.2)),
     fun z => S.decode₂ ((d₀ z.1).1, sp₂.symm ((d₀ z.1).2.2,d₂ z.2))⟩
  refine ⟨T,sourceError_le_of_preserves_decoding P S T ?_⟩
  intro s _ hs
  have he₀ : Function.LeftInverse d₀ e₀ := Function.leftInverse_invFun e₀.injective
  have he₁ : Function.LeftInverse d₁ e₁ := Function.leftInverse_invFun e₁.injective
  have he₂ : Function.LeftInverse d₂ e₂ := Function.leftInverse_invFun e₂.injective
  simpa only [T,Function.LeftInverse,Prod.mk.eta,Equiv.symm_apply_apply,he₀ _,he₁ _,he₂ _] using hs

private theorem sourcePrivatePipe_recover {S B : Type*} {m₀ m₁ M : ℕ}
    [NeZero M] [NeZero m₀] [NeZero m₁] (labels : S → Fin m₀ × Fin m₁)
    (decode : Fin m₀ × Fin m₁ → B) (target : S → B) (live : S → Prop)
    (h : m₀*m₁ ≤ M ∨ ∃ b : B, ∀ s, live s → target s = b) :
    ∃ (enc : S → Fin M) (dec : Fin M → B),
      ∀ s, live s → decode (labels s) = target s → dec (enc s) = target s := by
  rcases h with h | ⟨b,hb⟩
  · let e : Fin m₀ × Fin m₁ ↪ Fin M := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
    have he := Function.leftInverse_invFun e.injective
    refine ⟨fun s => e (labels s),fun m => decode (Function.invFun e m),?_⟩
    intro s hs hd
    change decode (Function.invFun e (e (labels s))) = _
    rw [he]
    exact hd
  · exact ⟨fun _ => 0,fun _ => b,fun s hs _ => (hb s hs).symm⟩

/-- With a single common channel index, the source common index can instead
be copied into each active private pipe. A deterministic source component
needs no index at its decoder. -/
theorem sourceCode_reallocateToPrivate (P : ProbDist (U × V))
    {k m₀ m₁ m₂ M₀ M₁ M₂ : ℕ} [NeZero m₀] [NeZero m₁] [NeZero m₂] [NeZero M₀] [NeZero M₁] [NeZero M₂]
    (S : GrayWynerCode U V k m₀ m₁ m₂)
    (h₁ : m₀*m₁ ≤ M₁ ∨ ∃ u : U, ∀ s : Fin k → U × V, 0 < (∏ i, P.pmf (s i)) →
      (fun i => (s i).1) = (fun _ => u))
    (h₂ : m₀*m₂ ≤ M₂ ∨ ∃ v : V, ∀ s : Fin k → U × V, 0 < (∏ i, P.pmf (s i)) →
      (fun i => (s i).2) = (fun _ => v)) :
    ∃ T : GrayWynerCode U V k M₀ M₁ M₂, T.error P ≤ S.error P := by
  let live (s : Fin k → U × V) := 0 < ∏ i, P.pmf (s i)
  have h₁' : m₀*m₁ ≤ M₁ ∨ ∃ u : Fin k → U, ∀ s, live s → (fun i => (s i).1) = u := by
    rcases h₁ with h | ⟨u,hu⟩
    · exact Or.inl h
    · exact Or.inr ⟨fun _ => u,hu⟩
  have h₂' : m₀*m₂ ≤ M₂ ∨ ∃ v : Fin k → V, ∀ s, live s → (fun i => (s i).2) = v := by
    rcases h₂ with h | ⟨v,hv⟩
    · exact Or.inl h
    · exact Or.inr ⟨fun _ => v,hv⟩
  obtain ⟨e₁,d₁,hdec₁⟩ := sourcePrivatePipe_recover (fun s => ((S.encode s).1,(S.encode s).2.1))
    S.decode₁ (fun s i => (s i).1) live h₁'
  obtain ⟨e₂,d₂,hdec₂⟩ := sourcePrivatePipe_recover (fun s => ((S.encode s).1,(S.encode s).2.2))
    S.decode₂ (fun s i => (s i).2) live h₂'
  let T : GrayWynerCode U V k M₀ M₁ M₂ :=
    ⟨fun s => (0,e₁ s,e₂ s),fun z => d₁ z.2,fun z => d₂ z.2⟩
  exact ⟨T,sourceError_le_of_preserves_decoding P S T
    (fun s hw h => ⟨hdec₁ s hw h.1,hdec₂ s hw h.2⟩)⟩

private theorem deterministic_of_entropy_zero {A : Type*} [Fintype A] (P : ProbDist A)
    (h : shannonEntropy P = 0) : ∃ a : A, ∀ x, 0 < P.pmf x → x = a := by
  have hp (x : A) (hx : 0 < P.pmf x) : P.pmf x = 1 := by
    by_contra hn
    have hl : P.pmf x < 1 := lt_of_le_of_ne (pmf_le_one P x) hn
    have hlog : log2 (P.pmf x) < 0 := div_neg_of_neg_of_pos (Real.log_neg hx hl) (Real.log_pos (by norm_num))
    have hp' : 0 < negPLogP (P.pmf x) := by
      unfold negPLogP
      rw [ite_eq_right (not_le.mpr hx)]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hx) hlog
    exact (not_lt_of_ge h.le) (hp'.trans_le (Finset.single_le_sum
      (fun i _ => negPLogP_nonneg (pmf_le_one P i)) (Finset.mem_univ x)))
  have he : ∃ a : A, 0 < P.pmf a := by
    by_contra! hz
    have hz' (x : A) : P.pmf x = 0 := (hz x).antisymm (P.nonneg x)
    simpa [hz'] using P.sum_one
  obtain ⟨a,ha⟩ := he
  refine ⟨a,fun x hx => ?_⟩
  by_contra hn
  have hcut := Finset.sum_le_sum_of_subset_of_nonneg
    (s := {x,a}) (t := Finset.univ) (f := P.pmf) (Finset.subset_univ _) (fun z _ _ => P.nonneg z)
  rw [P.sum_one] at hcut
  norm_num [hn,hp x hx,hp a ha] at hcut

omit [DecidableEq U] [DecidableEq V] in
private theorem iid_word_coord_positive (P : ProbDist (U × V)) {k : ℕ}
    {s : Fin k → U × V} (hs : 0 < ∏ i, P.pmf (s i)) (i : Fin k) :
    0 < P.pmf (s i) := by
  apply lt_of_le_of_ne (P.nonneg _)
  intro h
  exact hs.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h.symm)

omit [DecidableEq U] [DecidableEq V] in
theorem sourceFirstWord_deterministic_of_entropy_zero (P : ProbDist (U × V)) {k : ℕ}
    (h : shannonEntropy P.fst = 0) :
    ∃ u : U, ∀ s : Fin k → U × V, 0 < (∏ i, P.pmf (s i)) →
      (fun i => (s i).1) = (fun _ => u) := by
  obtain ⟨u,hu⟩ := deterministic_of_entropy_zero P.fst h
  refine ⟨u,fun s hs => funext fun i => hu _ ?_⟩
  apply (iid_word_coord_positive P hs i).trans_le
  exact Finset.single_le_sum (fun v _ => P.nonneg ((s i).1,v)) (Finset.mem_univ (s i).2)

omit [DecidableEq U] [DecidableEq V] in
theorem sourceSecondWord_deterministic_of_entropy_zero (P : ProbDist (U × V)) {k : ℕ}
    (h : shannonEntropy P.snd = 0) :
    ∃ v : V, ∀ s : Fin k → U × V, 0 < (∏ i, P.pmf (s i)) →
      (fun i => (s i).2) = (fun _ => v) := by
  obtain ⟨v,hv⟩ := deterministic_of_entropy_zero P.snd h
  refine ⟨v,fun s hs => funext fun i => hv _ ?_⟩
  apply (iid_word_coord_positive P hs i).trans_le
  exact Finset.single_le_sum (fun u _ => P.nonneg (u,(s i).2)) (Finset.mem_univ (s i).1)

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

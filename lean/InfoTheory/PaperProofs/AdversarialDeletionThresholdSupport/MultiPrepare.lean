import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiAssemble
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MiddleRegularity

/-! Assigning compatible signatures to arbitrary input words. -/
noncomputable section
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation
open Finset Filter
open scoped Classical

variable {B f n M T d a J r x y j : ℕ} {m k D η t : ℝ}

theorem padded_suffix (xs : List ℕ) (p i : ℕ) :
    (pairPaddedGap xs ((p:ℤ)+i):ℝ) = array (xs.drop p) i := by
  rw [← Int.natCast_add]
  simp only [pairPaddedGap,array,Int.natCast_nonneg,ite_eq_left,Int.toNat_natCast,
    List.getD_eq_getElem?_getD,List.getElem?_drop]

theorem regular_suffix (xs : List ℕ) (p : ℕ)
    (h : ∀ v : ℕ, 0 < v → (v:ℝ) ≤ η*B →
      m*deficit (pairPaddedGap xs) p B v - (2*m+3)*η*B -
        2*(1+m)*η*gapCount (pairPaddedGap xs) p B ≤
        deficit (pairPaddedGap xs) ((p:ℤ)+a) J v) :
    RegularAt (xs.drop p) B a J m η := by
  intro v hv hv'
  have hg : (gapCount (pairPaddedGap xs) p B:ℝ) = windowZeroCount (array (xs.drop p)) 0 B := by
    simp only [gapCount,Nat.cast_sum,padded_suffix,windowZeroCount,zero_add]
  have he := h v hv hv'
  rw [hg] at he
  have hshift (i : ℕ) : (pairPaddedGap xs ((p:ℤ)+a+i):ℝ) = array (xs.drop p) (a+i) := by
    rw [add_assoc,← Int.natCast_add,padded_suffix]
  simp only [deficit,hshift,padded_suffix] at he
  exact he

theorem stamp_all (xs : List ℕ) (hxs : xs.sum ≤ n) (hM : M ≤ 2^d * B) (hB : 0 < B)
    (ha : a+J ≤ B) (hf : f ∣ B) (hη : 0 < η) (hj : η*B ≤ J)
    (ex : Finset (Fin (2^d))) (hex : (ex.card:ℝ)*B ≤ η*M)
    (hreg : ∀ i ∉ ex, RegularAt (suffixAt xs B i.val) B a J m η) (k D : ℝ) :
    ∃ u : Fin (M/B) → BlockRecord,
      (∀ i, RecordedBlock n B f m k (u i)) ∧
      ((exceptions u).card:ℝ)*B ≤ η*M ∧
      (∀ i, Stamped (suffixAt xs B i.val) B f a J m k η D (u i)) ∧
      ∀ i, (u i).1 = false → RegularAt (suffixAt xs B i.val) B a J m η := by
  have hN : M/B ≤ 2^d := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self M B).trans hM) hB
  let emb : Fin (M/B) ↪ Fin (2^d) := Fin.castLEEmb hN
  have hs (i : Fin (M/B)) : (suffixAt xs B i.val).sum ≤ n := by
    have he : (xs.take (i.val*B)).sum + (xs.drop (i.val*B)).sum = xs.sum := by
      rw [← List.sum_append,List.take_append_drop]
    unfold suffixAt
    omega
  choose u hu hr hstamp using fun i => make_stamp _ (decide (emb i ∈ ex)) (hs i)
    ha hB hf hη hj m k D
  refine ⟨u,hr,?_,hstamp,?_⟩
  · have hh : (exceptions u).map emb ⊆ ex := by
      intro l hl
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hl
      simpa [exceptions,hu] using hi
    have hh' := card_le_card hh
    rw [card_map] at hh'
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh') (Nat.cast_nonneg B)).trans hex
  · intro i hi
    exact hreg (emb i) (by simpa [hu] using hi)

/-- An individual signature, including the majority orientation. Depth
selection uses the padded array. Only actual full blocks are recorded. -/
theorem prepared_words (hmid : x+y+x = 2^r) (hy : 0 < y)
    (hm : 0 < m) (he : (y:ℝ) = m*2^r) (ht : 0 < t) (hD : 0 < D)
    (hs : t+m*D ≤ (1-m)/2) (hη : 0 < η) (hem : η < m) (he1 : η < 1) (k : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : List Bool, w.length = n →
      ∃ s, Prepared n r x y m D t k η w s := by
  obtain ⟨L,hL⟩ := exists_nat_gt (1 / η^2)
  filter_upwards [dyadic_room r hm hη,width_large r hm hη L,eventually_ge_atTop (1:ℕ)]
    with n hroom hwidth hn w hw
  let W := pairOrientWord (pairMajorityFlag w) w
  let xs := (pairParseUnits W).2
  let lead := (pairParseUnits W).1
  let M := xs.length
  let T := Nat.clog 2 M
  have hcount : M = W.count true := (pairParseUnits_counts W).1
  have hz : lead + xs.sum = W.count false := (pairParseUnits_counts W).2
  have hlen : W.length = n := (pairOrientWord_length _ _).trans hw
  have hmaj : n ≤ 2*M := by rw [hcount,← hw]; exact pairOrientWord_majority _
  have hbits := pairCountBits W
  have hM : 0 < M := by omega
  have hMn : M ≤ n := by omega
  have hxs : xs.sum ≤ n := by omega
  obtain ⟨hpad,hpad'⟩ : M ≤ 2^T ∧ 2^T < 2*M := pairPadExtent_bounds M hM
  have hp : n ≤ 2*2^T := by omega
  have hp' : 2^T ≤ 2*n := by omega
  have hfit := hroom T hp hp'
  obtain ⟨d,_,hd,hpow,_,hsmall,ha,hJ,ex,hex,hreg⟩ :=
    middle_regularity (pairPaddedGap xs) hpad' hmid hy hm he hη he1 hfit
  let B : ℕ := 2^(T-d)
  let b : ℕ := 2^(T-(d+r))
  let a := x*b
  let J := y*b
  let f := fineSize η B
  have hB : 0 < B := by unfold B; positivity
  have hb : a+J+a = B := by
    unfold a J b B
    rw [← Nat.add_mul,← Nat.add_mul,hmid,← pow_add,show r+(T-(d+r)) = T-d by omega]
  have hBM : B ≤ M := by
    have hh := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) M) he1.le
    exact_mod_cast hsmall.trans hh
  have hwid : L < B := hwidth _ _ _ hp hp' hd hpow.symm
  have hlarge : 1 ≤ η^2*(B:ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < η^2)).mp
      (hL.trans (by exact_mod_cast hwid : (L:ℝ) < B))).le
  have hlarge' : 1 ≤ η^2*(2:ℝ)^(T-d) := by simpa [B] using hlarge
  have hfacts : 0 < f ∧ f ∣ B ∧ (f:ℝ) ≤ η^2*B ∧ η^2*B < 2*(f:ℝ) := by
    simpa [f,fineSize,B] using fine_width hη he1 hlarge'
  obtain ⟨hf,hdiv,hfs,hfl⟩ := hfacts
  have hmargin : ⌊t*B⌋₊ + ⌊m*D*B⌋₊ ≤ a := by
    have hh := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg B)
    have he' : (a:ℝ) = (1-m)/2*B := ha
    have hh' : (⌊t*B⌋₊:ℝ) + (⌊m*D*B⌋₊:ℝ) ≤ a := by
      linarith only [hh,he',Nat.floor_le (show 0 ≤ t*B by positivity),
        Nat.floor_le (show 0 ≤ m*D*B by positivity)]
    exact_mod_cast hh'
  have hηJ : η*B ≤ J := (mul_le_mul_of_nonneg_right hem.le (Nat.cast_nonneg B)).trans_eq hJ.symm
  have hregular (i) (hi : i ∉ ex) : RegularAt (suffixAt xs B i.val) B a J m η :=
    regular_suffix xs (i.val*B) (hreg i hi)
  obtain ⟨u,hu,hex',hstamp,hgood⟩ := stamp_all xs hxs (hpad.trans_eq hpow.symm)
    hB (show a+J ≤ B by omega) hdiv hη hηJ ex hex hregular k D
  let z := (suffixAt xs B (M/B)).sum
  have hz' : z ≤ n := by
    have hh := mass_partition xs B (M/B)
    unfold z
    omega
  let head := (pairMajorityFlag w,M,d,lead,z)
  let s : Signature := (head,List.ofFn u)
  have hrec : Recorded n r m η k s := by
    refine ⟨hMn,by change lead ≤ n; omega,hz',2^T,B,f,hpad,hpad'.le,hpow.symm,hd,
      hB,hBM,hfl,List.length_ofFn,?_⟩
    intro b hb'
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb'
    exact hu i
  refine ⟨s,hrec,hM,hmaj,hp',hd,hpow.symm,hsmall,hf,hdiv,hfs,hb,hJ,hmargin,?_⟩
  change ((exceptions (readRows (M/B) s)).card:ℝ)*B ≤ η*M ∧
    WordFields W M B f a J lead z m k η D (readRows (M/B) s)
  rw [show readRows (M/B) s = u from readRows_encode u head]
  exact ⟨hex',rfl,rfl,rfl,hstamp,hgood⟩

/-- Theorem 1. The rational parameters D, t and r can in fact be
positive reals. The middle fraction is dyadic as in the paper. -/
theorem parametric {r c : ℝ} (hj : 2 ≤ j) (hm : 0 < m) (hm' : m < 1)
    (hdy : ∃ p q : ℕ, m = (p:ℝ)/2^q)
    (hD : 0 < D) (ht : 0 < t) (hr : 0 < r) (hs : t+m*D ≤ (1-m)/2)
    (hc : c = 1/(j:ℝ) - lossRate j D t) (hc' : 0 < c)
    (hk : 0 < k) (hk' : k ≤ 1) (hck : k = lossRate j D t / c)
    (hside : D ≤ k*(1-D))
    (hmaster : (m*k)^(1-1/(j:ℝ)) * r^(1/(j:ℝ)) < m*D - (2*m+2+1/c)*r) :
    ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, ∀ C : Finset (List Bool), (∀ w ∈ C, w.length = n) →
      (2:ℝ)^((Real.logb 2 n)^A) < (C.card:ℝ) → HasWord C j n r := by
  obtain ⟨p,q,hpq⟩ := hdy
  have he := (eq_div_iff (by positivity : (2:ℝ)^q ≠ 0)).mp hpq
  have hp : 0 < p := by
    have hh : (0:ℝ) < p := by rw [← he]; positivity
    exact_mod_cast hh
  have hpq' : p ≤ 2^q := by
    have hh : (p:ℝ) ≤ 2^q := by rw [← he]; exact mul_le_of_le_one_left (by positivity) hm'.le
    exact_mod_cast hh
  have hmid : (2^q-p) + 2*p + (2^q-p) = 2^(q+1) := by rw [pow_succ]; omega
  have hmu : ((2*p:ℕ):ℝ) = m*2^(q+1) := by
    push_cast
    rw [pow_succ,← mul_assoc,he,mul_comm]
  have hck' : c*k = lossRate j D t := by rw [hck,mul_div_cancel₀ _ hc'.ne']
  apply from_compatible (q+1) hj hm hm' hD ht hr hs hc hc' hk hk' hck' hside hmaster
  intro ε hε hem _ he1
  filter_upwards [prepared_words hmid (by positivity) hm hmu ht hD hs hε hem (by linarith) k]
    with n h
  exact compatible_of_prepared hj h

run_cmd do
  for result in #[``padded_suffix, ``regular_suffix, ``stamp_all, ``prepared_words, ``parametric] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

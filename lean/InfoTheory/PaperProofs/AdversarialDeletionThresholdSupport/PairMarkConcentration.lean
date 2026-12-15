import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairMarking
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Finite product laws and the marked-excess concentration bound. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

section Product

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {Ω : J → Type*} [∀ j, Fintype (Ω j)]

/-- The finite product law of the independent choices in the pieces. -/
noncomputable def pairPieceProductWeight (p : ∀ j, Ω j → ℝ) (ω : ∀ j, Ω j) : ℝ :=
  ∏ j, p j (ω j)

omit [DecidableEq J] [∀ j, Fintype (Ω j)] in
theorem pairPieceProductWeight_nonneg (p : ∀ j, Ω j → ℝ) (hp : ∀ j x, 0 ≤ p j x) (ω : ∀ j, Ω j) :
    0 ≤ pairPieceProductWeight p ω := Finset.prod_nonneg fun j _ => hp j (ω j)

private theorem productWeight_product_mean (p f : ∀ j, Ω j → ℝ) :
    (∑ ω : ∀ j, Ω j, pairPieceProductWeight p ω * ∏ j, f j (ω j)) =
      ∏ j, ∑ x, p j x * f j x := by
  simp_rw [pairPieceProductWeight,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j (x : Ω j) => p j x * f j x)).symm

private def momentAt (i : J) (f : Ω i → ℝ) (j : J) (x : Ω j) : ℝ :=
  if h : j=i then f (h ▸ x) else 1

omit [∀ j, Fintype (Ω j)] in
private theorem prod_momentAt (i : J) (f : Ω i → ℝ) (ω : ∀ j, Ω j) :
    (∏ j, momentAt i f j (ω j)) = f (ω i) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => momentAt i f j (ω j)) (Finset.mem_univ i)]
  have he : ∏ j ∈ Finset.univ.erase i, momentAt i f j (ω j) = 1 :=
    Finset.prod_eq_one fun j hj => by simp [momentAt,(Finset.mem_erase.mp hj).1]
  rw [he,mul_one]
  simp [momentAt]

private theorem productWeight_one_mean (p : ∀ j, Ω j → ℝ) (hp : ∀ j, ∑ x, p j x = 1)
    (i : J) (f : Ω i → ℝ) :
    (∑ ω : ∀ j, Ω j, pairPieceProductWeight p ω * f (ω i)) = ∑ x, p i x*f x := by
  have hm := productWeight_product_mean p (momentAt i f)
  simp only [prod_momentAt] at hm
  rw [hm,← Finset.mul_prod_erase Finset.univ
    (fun j => ∑ x, p j x*momentAt i f j x) (Finset.mem_univ i)]
  have he : ∏ j ∈ Finset.univ.erase i, ∑ x, p j x*momentAt i f j x = 1 :=
    Finset.prod_eq_one fun j hj => by simp [momentAt,(Finset.mem_erase.mp hj).1,hp]
  rw [he,mul_one]
  simp [momentAt]

theorem pairPieceProductWeight_sum_one (p : ∀ j, Ω j → ℝ)
    (hp : ∀ j, ∑ x, p j x = 1) : ∑ ω, pairPieceProductWeight p ω = 1 := by
  classical
  simpa only [Finset.prod_const_one,mul_one,hp] using
    productWeight_product_mean p (fun _ _ => 1)

theorem pairPieceProduct_sum_mean (p f : ∀ j, Ω j → ℝ)
    (hp : ∀ j, ∑ x, p j x = 1) :
    (∑ ω : ∀ j, Ω j, pairPieceProductWeight p ω * (∑ j, f j (ω j))) =
      ∑ j, ∑ x, p j x*f j x := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => productWeight_one_mean p hp i (f i)

private theorem productWeight_two_mean (p : ∀ j, Ω j → ℝ) (hp : ∀ j, ∑ x, p j x = 1)
    {i j : J} (hij : j ≠ i) (f : Ω i → ℝ) (g : Ω j → ℝ) :
    (∑ ω : ∀ k, Ω k, pairPieceProductWeight p ω * (f (ω i)*g (ω j))) =
      (∑ x, p i x*f x)*(∑ y, p j y*g y) := by
  let F (k : J) (x : Ω k) := momentAt i f k x*momentAt j g k x
  let z (k : J) := ∑ x, p k x * F k x
  have hprod (ω : ∀ k, Ω k) : (∏ k, F k (ω k)) = f (ω i)*g (ω j) := by
    dsimp only [F]
    rw [Finset.prod_mul_distrib,prod_momentAt,prod_momentAt]
  have hm := productWeight_product_mean p F
  simp only [hprod] at hm
  rw [hm]
  change (∏ k, z k) = _
  have hi : z i = ∑ x, p i x*f x := by simp [z,F,momentAt,Ne.symm hij]
  have hj : z j = ∑ x, p j x*g x := by simp [z,F,momentAt,hij]
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) z hjmem,hi,hj]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, z k = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simpa only [z,F,momentAt,hki,hkj,dite_false,one_mul,mul_one] using hp k
  rw [hrest,mul_one]

private theorem centered_product_second_moment (p f : ∀ j, Ω j → ℝ)
    (hp : ∀ j, ∑ x, p j x = 1) (hf : ∀ j, ∑ x, p j x*f j x = 0) :
    (∑ ω : ∀ j, Ω j, pairPieceProductWeight p ω * (∑ j, f j (ω j))^2) =
      ∑ j, ∑ x, p j x*(f j x)^2 := by
  have hsq (ω : ∀ j, Ω j) : (∑ j, f j (ω j))^2 = ∑ i, ∑ j, f i (ω i)*f j (ω j) := by
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hsq,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.sum_eq_single i]
  · simp_rw [← pow_two]
    exact productWeight_one_mean p hp i (fun x => (f i x)^2)
  · intro j _ hne
    rw [productWeight_two_mean p hp hne,hf i,zero_mul]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- One-sided finite Chebyshev for a sum of independent bounded contributions
under the literal product law. -/
theorem pairPieceProduct_tail (p f : ∀ j, Ω j → ℝ)
    (hp : ∀ j, ∑ x, p j x = 1) (hp₀ : ∀ j x, 0 ≤ p j x) {D t : ℝ}
    (_hD : 0 ≤ D) (ht : 0 < t) (hf : ∀ j x, f j x ∈ Set.Icc (0 : ℝ) D) :
    let μ := ∑ j, ∑ x, p j x*f j x
    (∑ ω : ∀ j, Ω j, if μ+t < ∑ j, f j (ω j) then pairPieceProductWeight p ω else 0) ≤
      (Fintype.card J : ℝ)*D^2/t^2 := by
  classical
  let m (j : J) := ∑ x, p j x*f j x
  let c (j : J) (x : Ω j) := f j x-m j
  have hm (j : J) : 0 ≤ m j ∧ m j ≤ D := by
    constructor
    · exact Finset.sum_nonneg fun x _ => mul_nonneg (hp₀ j x) (hf j x).1
    · calc
        _ ≤ ∑ x, p j x*D := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hf j x).2 (hp₀ j x)
        _ = _ := by rw [← Finset.sum_mul,hp,one_mul]
  have hc (j : J) : ∑ x, p j x*c j x = 0 := by
    unfold c
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,one_mul]
    exact sub_self _
  have hvar : (∑ ω : ∀ j, Ω j, pairPieceProductWeight p ω*(∑ j, c j (ω j))^2) ≤
      (Fintype.card J : ℝ)*D^2 := by
    rw [centered_product_second_moment p c hp hc]
    calc
      _ ≤ ∑ j, D^2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc
          _ ≤ ∑ x, p j x*D^2 := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp₀ _ _)
            apply sq_le_sq'
            · dsimp [c]; linarith only [(hf j x).1,(hm j).2]
            · dsimp [c]; linarith only [(hf j x).2,(hm j).1]
          _ = D^2 := by rw [← Finset.sum_mul,hp,one_mul]
      _ = _ := by simp [nsmul_eq_mul]
  have hmarkov (ω : ∀ j, Ω j) :
      (if (∑ j, m j)+t < ∑ j, f j (ω j) then pairPieceProductWeight p ω else 0) ≤
        pairPieceProductWeight p ω*(∑ j, c j (ω j))^2/t^2 := by
    have hpω := pairPieceProductWeight_nonneg p hp₀ ω
    split_ifs with h
    · apply (le_div_iff₀ (by positivity)).mpr
      have h' : t ≤ ∑ j, c j (ω j) := by
        dsimp only [c]
        rw [Finset.sum_sub_distrib]
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h' 2) hpω
    · exact div_nonneg (mul_nonneg hpω (sq_nonneg _)) (sq_nonneg _)
  exact (Finset.sum_le_sum fun ω _ => hmarkov ω).trans
    (by rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hvar (sq_nonneg _))

end Product

/-- With piece excess at most `B / ν + 9 B / l`, the bad event has the
two explicit terms stated in Lemma 11. -/
theorem pairMarkConcentration {ν : ℕ} (hν : 0 < ν) {Ω : Fin ν → Type*}
    [∀ i, Fintype (Ω i)] (p f : ∀ j, Ω j → ℝ)
    (hp : ∀ j, ∑ x, p j x = 1) (hp₀ : ∀ j x, 0 ≤ p j x) {B l τ : ℝ}
    (hB : 0 < B) (hl : 0 < l) (hτ : 0 < τ)
    (hf : ∀ j x, f j x ∈ Set.Icc (0 : ℝ) (B/ν+9*B/l)) :
    let μ := ∑ j, ∑ x, p j x*f j x
    (∑ ω : ∀ j, Ω j, if μ+τ*B/4 < ∑ j, f j (ω j) then pairPieceProductWeight p ω else 0) ≤
      32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*l^2) := by
  have hν' : 0 < (ν : ℝ) := Nat.cast_pos.mpr hν
  have ht : 0 < τ*B/4 := by positivity
  have hD : 0 ≤ B/(ν : ℝ)+9*B/l := by positivity
  refine (pairPieceProduct_tail p f hp hp₀ hD ht hf).trans ?_
  simp only [Fintype.card_fin]
  have hsq : (B/(ν : ℝ)+9*B/l)^2 ≤ 2*((B/(ν : ℝ))^2+(9*B/l)^2) := by
    nlinarith only [sq_nonneg (B/(ν : ℝ)-9*B/l)]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hν'.le) (sq_nonneg _) |>.trans ?_
  apply le_of_eq
  field_simp
  ring

private theorem phaseCells_apart {N v φ x y : ℕ} (hv : 0 < v) (hφ : φ < v)
    (hx : x ∈ phaseWindowStarts N v φ) (hy : y ∈ phaseWindowStarts N v φ) (hxy : x ≠ y) :
    x+v ≤ y ∨ y+v ≤ x := by
  obtain ⟨i,rfl,_⟩ := (mem_phaseWindowStarts hv hφ).mp hx
  obtain ⟨j,rfl,_⟩ := (mem_phaseWindowStarts hv hφ).mp hy
  have hn : i ≠ j := fun h => hxy (by rw [h])
  rcases lt_or_gt_of_ne hn with hh | hh
  · left
    have h := Nat.mul_le_mul_right v (Nat.succ_le_of_lt hh)
    rw [Nat.succ_mul] at h
    omega
  · right
    have h := Nat.mul_le_mul_right v (Nat.succ_le_of_lt hh)
    rw [Nat.succ_mul] at h
    omega

/-- Complete cells of a phase count each contained unit at most once. -/
theorem phaseCells_zeroMass_le (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (a N : ℕ)
    {v φ : ℕ} (hv : 0 < v) (hφ : φ < v) :
    (∑ x ∈ phaseWindowStarts N v φ, windowZeroCount g (a+x) v) ≤ windowZeroCount g a N := by
  let R := (phaseWindowStarts N v φ) ×ˢ Finset.range v
  let f (p : ℕ × ℕ) := p.1+p.2
  have hinj : Set.InjOn f (R : Set (ℕ × ℕ)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx',hi⟩ := Finset.mem_product.mp (show (x,i) ∈ R from hx)
    obtain ⟨hy',hj⟩ := Finset.mem_product.mp (show (y,j) ∈ R from hy)
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    change x+i=y+j at he
    by_cases eq : x=y
    · exact Prod.ext eq (by omega)
    · rcases phaseCells_apart hv hφ hx' hy' eq with hh | hh <;> omega
  have hR : R.image f ⊆ Finset.range N := by
    intro z hz
    obtain ⟨⟨x,i⟩,hmem,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hi⟩ := Finset.mem_product.mp hmem
    obtain ⟨j,hj,hend⟩ := (mem_phaseWindowStarts hv hφ).mp hx
    have hi' := Finset.mem_range.mp hi
    apply Finset.mem_range.mpr
    change x+i < N
    omega
  have he : (∑ x ∈ phaseWindowStarts N v φ, windowZeroCount g (a+x) v) =
      ∑ p ∈ R, g (a+f p) := by
    rw [Finset.sum_product]
    simp only [windowZeroCount,f,Nat.add_assoc]
  have himage : (∑ z ∈ R.image f, g (a+z)) = ∑ p ∈ R, g (a+f p) :=
    Finset.sum_image hinj
  rw [he,← himage]
  exact Finset.sum_le_sum_of_subset_of_nonneg hR fun i _ _ => hg (a+i)

/-- A piece outcome consists of a uniform phase and the marks of its complete cells. -/
abbrev PairPieceOutcome (N v : ℕ) :=
  Σ φ : Fin v, (↥(phaseWindowStarts N v φ.val) → Bool)

noncomputable def pairPieceMarkWeight (g : ℕ → ℝ) (a N v : ℕ) (k β : ℝ)
    (ω : PairPieceOutcome N v) : ℝ :=
  pairMarkWeight (fun x : phaseWindowStarts N v ω.1.val =>
    pairMarkProbability (pairCellExcess g (a+x.val) v) k β v) ω.2/(v : ℝ)

noncomputable def pairPieceMarkedExcess (g : ℕ → ℝ) (a N v : ℕ)
    (ω : PairPieceOutcome N v) : ℝ :=
  ∑ x : phaseWindowStarts N v ω.1.val, if ω.2 x then pairCellExcess g (a+x.val) v else 0

theorem pairPieceMarkWeight_nonneg (g : ℕ → ℝ) (a N v : ℕ) (k : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (ω : PairPieceOutcome N v) : 0 ≤ pairPieceMarkWeight g a N v k β ω := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply pairMarkWeight_nonneg
  intro x
  exact ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) (by positivity)),min_le_left _ _⟩

theorem pairPieceMarkWeight_sum_one (g : ℕ → ℝ) (a N : ℕ) {v : ℕ} (hv : 0 < v) (k β : ℝ) :
    ∑ ω : PairPieceOutcome N v, pairPieceMarkWeight g a N v k β ω = 1 := by
  rw [Fintype.sum_sigma]
  unfold pairPieceMarkWeight
  simp only [← Finset.sum_div]
  have hφ (i : Fin v) :
      (∑ m : ↥(phaseWindowStarts N v i.val) → Bool,
        pairMarkWeight (fun x : phaseWindowStarts N v i.val =>
          pairMarkProbability (pairCellExcess g (a+x.val) v) k β v) m) = 1 :=
    pairMarkWeight_sum_one _
  simp only [hφ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact div_self (Nat.cast_pos.mpr hv : 0 < (v : ℝ)).ne'

/-- The marked-excess mean on literal outcomes is the phase-averaged first
moment that enters the printed marking inequalities. -/
theorem pairPieceMarkedExcess_mean (g : ℕ → ℝ) (a N v : ℕ) (k β : ℝ) :
    (∑ ω : PairPieceOutcome N v, pairPieceMarkWeight g a N v k β ω *
      pairPieceMarkedExcess g a N v ω) =
      pairMarksMean g a N v k β (fun x => pairCellExcess g (a+x) v) := by
  rw [Fintype.sum_sigma,pairMarksMean_eq_sum_marks]
  simp only [pairPieceMarkWeight,pairPieceMarkedExcess,div_mul_eq_mul_div,← Finset.sum_div]
  congr 1
  let F (φ : ℕ) := ∑ mark : ↥(phaseWindowStarts N v φ) → Bool,
    pairMarkWeight (fun x : phaseWindowStarts N v φ =>
      pairMarkProbability (pairCellExcess g (a+x.val) v) k β v) mark *
      ∑ x : phaseWindowStarts N v φ, if mark x then pairCellExcess g (a+x.val) v else 0
  change (∑ φ : Fin v, F φ.val) = ∑ φ ∈ Finset.range v, F φ
  exact Fin.sum_univ_eq_sum_range F v

/-- Total width of the complete cells marked in a realized piece. -/
noncomputable def pairPieceMarkedWidth (N v : ℕ) (ω : PairPieceOutcome N v) : ℝ :=
  ∑ x : phaseWindowStarts N v ω.1.val, if ω.2 x then (v : ℝ) else 0

theorem pairPieceMarkedWidth_mean (g : ℕ → ℝ) (a N v : ℕ) (k β : ℝ) :
    (∑ ω : PairPieceOutcome N v, pairPieceMarkWeight g a N v k β ω *
      pairPieceMarkedWidth N v ω) =
      pairMarksMean g a N v k β (fun _ => v) := by
  rw [Fintype.sum_sigma,pairMarksMean_eq_sum_marks]
  simp only [pairPieceMarkWeight,pairPieceMarkedWidth,div_mul_eq_mul_div,← Finset.sum_div]
  congr 1
  let F (φ : ℕ) := ∑ mark : ↥(phaseWindowStarts N v φ) → Bool,
    pairMarkWeight (fun x : phaseWindowStarts N v φ =>
      pairMarkProbability (pairCellExcess g (a+x.val) v) k β v) mark *
      ∑ x : phaseWindowStarts N v φ, if mark x then (v : ℝ) else 0
  change (∑ φ : Fin v, F φ.val) = ∑ φ ∈ Finset.range v, F φ
  exact Fin.sum_univ_eq_sum_range F v

/-- Each realized piece contributes at most its number of zeros to the
total marked excess. -/
theorem pairPieceMarkedExcess_bounds (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x)
    (a N : ℕ) {v : ℕ} (hv : 0 < v) (ω : PairPieceOutcome N v) :
    0 ≤ pairPieceMarkedExcess g a N v ω ∧ pairPieceMarkedExcess g a N v ω ≤ windowZeroCount g a N := by
  unfold pairPieceMarkedExcess
  constructor
  · exact Finset.sum_nonneg fun x _ => by split_ifs; exacts [le_max_right _ _,le_rfl]
  · calc
      _ ≤ ∑ x : phaseWindowStarts N v ω.1.val, windowZeroCount g (a+x.val) v := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hcount : 0 ≤ windowZeroCount g (a+x.val) v := Finset.sum_nonneg fun j _ => hg _
        split_ifs
        · exact max_le (sub_le_self _ (Nat.cast_nonneg v)) hcount
        · exact hcount
      _ = ∑ x ∈ phaseWindowStarts N v ω.1.val, windowZeroCount g (a+x) v :=
        Finset.sum_coe_sort (phaseWindowStarts N v ω.1.val) (fun x : ℕ => windowZeroCount g (a+x) v)
      _ ≤ _ := phaseCells_zeroMass_le g hg a N hv ω.1.isLt

set_option maxHeartbeats 800000 in
/-- The printed bound on the probability of exceeding the marked-excess
mean by tau B/4, for the actual independent outcomes of the pieces. -/
theorem pairActualMarks_tail (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) {ν B l v : ℕ}
    (hν : 0 < ν) (hv : 0 < v) (hl : 0 < l) (hBl : l ≤ B) {τ β : ℝ}
    (hτ : 0 < τ) (hβ : 0 ≤ β) (k : ℝ)
    (start width : Fin ν → ℕ)
    (hw : ∀ i, (width i : ℝ) ≤ (B : ℝ)/(2*(ν : ℝ))+1)
    (hz : ∀ i, windowZeroCount g (start i) (width i) ≤ 2*(width i : ℝ)+7*(B : ℝ)/l) :
    let Ω (i : Fin ν) := PairPieceOutcome (width i) v
    let p (i : Fin ν) : Ω i → ℝ := pairPieceMarkWeight g (start i) (width i) v k β
    let e (i : Fin ν) : Ω i → ℝ := pairPieceMarkedExcess g (start i) (width i) v
    let μ := ∑ i, pairMarksMean g (start i) (width i) v k β
      (fun x => pairCellExcess g (start i+x) v)
    (∑ ω : ∀ i, Ω i, if μ+τ*(B : ℝ)/4 < ∑ i, e i (ω i) then pairPieceProductWeight p ω else 0) ≤
      32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*(l : ℝ)^2) := by
  let Ω (i : Fin ν) := PairPieceOutcome (width i) v
  let p (i : Fin ν) : Ω i → ℝ := pairPieceMarkWeight g (start i) (width i) v k β
  let e (i : Fin ν) : Ω i → ℝ := pairPieceMarkedExcess g (start i) (width i) v
  have hBp : 0 < (B : ℝ) := Nat.cast_pos.mpr (hl.trans_le hBl)
  have hlp : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hνp : 0 < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hBL' : (1 : ℝ) ≤ (B : ℝ)/l :=
    (le_div_iff₀ hlp).mpr (by simpa using (show (l : ℝ) ≤ B by exact_mod_cast hBl))
  have hpiece (i : Fin ν) (ω : Ω i) : e i ω ∈ Set.Icc (0 : ℝ) ((B : ℝ)/ν+9*(B : ℝ)/l) := by
    have h := pairPieceMarkedExcess_bounds g hg (start i) (width i) hv ω
    refine ⟨h.1,h.2.trans ((hz i).trans ?_)⟩
    have ht := hw i
    have hdiv : (B : ℝ)/(2*(ν : ℝ)) = ((B : ℝ)/ν)/2 := by
      field_simp
    rw [hdiv] at ht
    ring_nf at hBL' ht ⊢
    linarith only [ht,hBL']
  have h := pairMarkConcentration hν p e
    (fun i => pairPieceMarkWeight_sum_one g (start i) (width i) hv k β)
    (fun i ω => pairPieceMarkWeight_nonneg g (start i) (width i) v k hβ ω) hBp hlp hτ hpiece
  have hmean : (∑ i, ∑ ω, p i ω*e i ω) = ∑ i, pairMarksMean g (start i) (width i) v k β
      (fun x => pairCellExcess g (start i+x) v) := by
    exact Finset.sum_congr rfl (fun i _ => pairPieceMarkedExcess_mean g (start i) (width i) v k β)
  dsimp only at h ⊢
  rw [hmean] at h
  exact h

end InfoTheory.PaperProofs.AdversarialDeletionThreshold

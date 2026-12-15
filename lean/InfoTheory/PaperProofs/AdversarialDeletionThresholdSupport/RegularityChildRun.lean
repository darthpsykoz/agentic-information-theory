import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityDyadicLaw

/-! Literal complete-child runs inside arbitrary half-open unit intervals. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- The first child boundary at or above the left endpoint. -/
def regularityFirstChild (a b : ℕ) : ℕ := a/b + if a%b = 0 then 0 else 1

/-- The boundary after the last full child, including an empty run. -/
def regularityLastChild (a N b : ℕ) : ℕ := (a+N)/b

/-- Width of the actual complete-child run. -/
def regularityRunCount (a N b : ℕ) : ℕ := regularityLastChild a N b - regularityFirstChild a b

/-- Width of the left fragment, clipped when there is no complete child. -/
def regularityHeadWidth (a N b : ℕ) : ℕ := min N (regularityFirstChild a b*b-a)

theorem regularityFirstChild_bounds (a : ℕ) {b : ℕ} (hb : 0 < b) :
    a ≤ regularityFirstChild a b*b ∧ regularityFirstChild a b*b < a+b ∧
      regularityFirstChild a b ≤ a/b+1 := by
  have hm := Nat.mod_add_div a b
  have hmod := Nat.mod_lt a hb
  unfold regularityFirstChild
  rw [Nat.add_mul]
  by_cases he : a%b=0 <;> simp [he,Nat.mul_comm (a/b)] <;> omega

private theorem regularityLastChild_bounds (a N : ℕ) {b : ℕ} (hb : 0 < b) :
    regularityLastChild a N b*b ≤ a+N ∧ a+N < regularityLastChild a N b*b+b := by
  have hm := Nat.mod_add_div (a+N) b
  have hh := Nat.mod_lt (a+N) hb
  unfold regularityLastChild
  rw [Nat.mul_comm ((a+N)/b) b]
  omega

set_option maxHeartbeats 850000 in
/-- Identify the full child run, its two boundary fragments, and the exact
missing-width bound. The statement includes an interval shorter than a child
and intervals aligned at either boundary. -/
theorem regularityChildRun_geometry (a N : ℕ) {m b : ℕ} (hb : 0 < b) (hJ : a+N≤m*b) :
    let first := regularityFirstChild a b
    let last := regularityLastChild a N b
    let count := regularityRunCount a N b
    let head := regularityHeadWidth a N b
    let U := count*b
    let tail := N-head-U
    first+count≤m ∧ head+U≤N ∧ N-U≤2*b ∧
      (0<count → a+head=first*b) ∧
      (0<head → a/b<m ∧ (a/b)*b≤a ∧ a+head≤(a/b+1)*b) ∧
      (0<tail → last<m ∧ a+head+U=last*b ∧ a+N≤(last+1)*b) := by
  let first := regularityFirstChild a b
  let last := regularityLastChild a N b
  let count := last-first
  let head := min N (first*b-a)
  let U := count*b
  let tail := N-head-U
  have hleft := regularityFirstChild_bounds a hb
  have hright := regularityLastChild_bounds a N hb
  change a≤first*b ∧ first*b<a+b ∧ first≤a/b+1 at hleft
  change last*b≤a+N ∧ a+N<last*b+b at hright
  have hlm : last≤m := Nat.le_of_mul_le_mul_right (hright.1.trans hJ) hb
  have hfm : first≤m := by
    have hh : first*b<m.succ*b := by rw [Nat.succ_mul]; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hh)
  have hfirst : first+count≤m := by dsimp only [count]; omega
  have hhead : head≤N := min_le_left _ _
  have hlend : a+head≤first*b := by dsimp only [head]; have := min_le_right N (first*b-a); omega
  have hJ' : a+N < (last+1)*b := by rw [Nat.add_mul,Nat.one_mul]; exact hright.2
  have hlhs (hh : 0<head) : a/b<m ∧ (a/b)*b≤a ∧ a+head≤(a/b+1)*b := by
    have hab : a < m*b := by omega
    refine ⟨(Nat.div_lt_iff_lt_mul hb).mpr hab,Nat.div_mul_le_self a b,?_⟩
    exact hlend.trans (Nat.mul_le_mul_right b hleft.2.2)
  change first+count≤m ∧ head+U≤N ∧ N-U≤2*b ∧
      (0<count → a+head=first*b) ∧
      (0<head → a/b<m ∧ (a/b)*b≤a ∧ a+head≤(a/b+1)*b) ∧
      (0<tail → last<m ∧ a+head+U=last*b ∧ a+N≤(last+1)*b)
  by_cases hmid : first≤last
  · have hlen : first*b+U=last*b := by
      dsimp only [U,count]
      rw [← Nat.add_mul,Nat.add_sub_of_le hmid]
    have hx : first*b≤a+N := (Nat.mul_le_mul_right b hmid).trans hright.1
    have hlpos : a+head=first*b := by dsimp only [head]; rw [min_eq_right (by omega)]; omega
    have hspan : a+head+U=last*b := by rw [hlpos,hlen]
    have hfit : head+U≤N := by omega
    have hmissing : N-U≤2*b := by omega
    refine ⟨hfirst,hfit,hmissing,fun _ => hlpos,hlhs,?_⟩
    intro ht
    refine ⟨?_,hspan,hJ'.le⟩
    have hlt : last*b<m*b := by dsimp only [tail] at ht; omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  · have hlast : last<first := Nat.lt_of_not_ge hmid
    have hlzero : count=0 := by dsimp only [count]; omega
    have hUzero : U=0 := by simp [U,hlzero]
    have hend : a+N<first*b := hJ'.trans_le (Nat.mul_le_mul_right b hlast)
    have hhn : head=N := by dsimp only [head]; rw [min_eq_left (by omega)]
    have htail : tail=0 := by dsimp only [tail]; omega
    refine ⟨hfirst,by omega,?_,by omega,hlhs,by omega⟩
    omega

/-- The zero count splits exactly across adjacent unit intervals. -/
theorem regularityGapCount_add (g : ℤ → ℕ) (left : ℤ) (a b : ℕ) :
    gapCount g left (a+b) = gapCount g left a+gapCount g (left+(a : ℤ)) b := by
  unfold gapCount
  rw [Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by push_cast; congr 1; ring

theorem regularityGapCount_inner_le (g : ℤ → ℕ) (left : ℤ) {a N b : ℕ}
    (h : a+b≤N) : gapCount g (left+(a : ℤ)) b ≤ gapCount g left N := by
  rw [← Nat.add_sub_of_le h,regularityGapCount_add,regularityGapCount_add]
  omega

set_option maxHeartbeats 1100000 in
/-- The exact zero-count discrepancy of Proposition 3 on an arbitrary
half-open subinterval, derived from all its parent's child densities. -/
theorem regularity_zeroCount (g : ℤ → ℕ) (left : ℤ) {m b a N l : ℕ}
    (hm : 0 < m) (hb : 0 < b) (hl : 0 < l) (hJ : a+N≤m*b) (hlm : l≤m)
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ≤2)
    (hchild : ∀ j : Fin m,
      |(gapCount g (left+((j.val*b : ℕ) : ℤ)) b : ℝ)/(b : ℝ)-ρ| ≤ 1/(l : ℝ)) :
    |(gapCount g (left+(a : ℤ)) N : ℝ)-ρ*(N : ℝ)| ≤ 7*((m*b : ℕ) : ℝ)/l := by
  let f := regularityFirstChild a b
  let e := regularityLastChild a N b
  let n := regularityRunCount a N b
  let head := regularityHeadWidth a N b
  let U := n*b
  let tail := N-head-U
  let B := m*b
  let η := 1/(l : ℝ)
  let s := left+(a : ℤ)
  let D (x : ℕ) := (gapCount g (left+((x*b : ℕ) : ℤ)) b : ℝ)
  obtain ⟨hf,hfit,hmiss,hU,hhead,htail⟩ := regularityChildRun_geometry a N hb hJ
  change f+n≤m at hf
  change head+U≤N at hfit
  change N-U≤2*b at hmiss
  change 0<n → a+head=f*b at hU
  change 0<head → a/b<m ∧ (a/b)*b≤a ∧ a+head≤(a/b+1)*b at hhead
  change 0<tail → e<m ∧ a+head+U=e*b ∧ a+N≤(e+1)*b at htail
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlR : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hη₁ : η ≤ 1 := (div_le_one hlR).mpr (by exact_mod_cast (Nat.one_le_of_lt hl))
  have hbwidth : (b : ℝ) ≤ (B : ℝ)/l := by
    apply (le_div_iff₀ hlR).mpr
    dsimp [B]
    push_cast
    rw [mul_comm (b : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlm) hbR.le
  have hchild' (x : ℕ) (hx : x<m) : |D x-ρ*b| ≤ η*b := by
    have h := hchild ⟨x,hx⟩
    change |(D x)/(b : ℝ)-ρ| ≤ η at h
    have hh := mul_le_mul_of_nonneg_right h hbR.le
    have he : D x-ρ*b = (D x/(b : ℝ)-ρ)*b := by field_simp
    rw [he,abs_mul,abs_of_pos hbR]
    exact hh
  have hchild_upper (x : ℕ) (hx : x<m) : D x ≤ 3*(B : ℝ)/l := by
    have h₁ := (abs_le.mp (hchild' x hx)).2
    have h₂ := mul_le_mul_of_nonneg_right (show ρ+η ≤ 3 by linarith only [hρ.2,hη₁]) hbR.le
    ring_nf at hbwidth ⊢
    linarith only [h₁,h₂,hbwidth]
  let zH := (gapCount g s head : ℝ)
  let zU := (gapCount g (s+(head : ℤ)) U : ℝ)
  let zT := (gapCount g (s+(head : ℤ)+(U : ℤ)) tail : ℝ)
  have hH : zH ≤ 3*(B : ℝ)/l := by
    by_cases hg : 0<head
    · obtain ⟨ht,hlo,hhi⟩ := hhead hg
      let q := a/b
      change q*b≤a at hlo
      change a+head≤(q+1)*b at hhi
      have he : left+((q*b : ℕ) : ℤ)+((a-q*b : ℕ) : ℤ) = s := by
        dsimp only [s]
        push_cast [Nat.cast_sub hlo]
        ring
      have hh := regularityGapCount_inner_le g (left+((q*b : ℕ) : ℤ))
        (a:=a-q*b) (b:=head) (N:=b) (by rw [Nat.add_mul,Nat.one_mul] at hhi; omega)
      rw [he] at hh
      exact (Nat.cast_le.mpr hh).trans (hchild_upper q ht)
    · have hzero : head=0 := by omega
      simp [zH,hzero,gapCount]
      positivity
  have hT : zT ≤ 3*(B : ℝ)/l := by
    by_cases hg : 0<tail
    · obtain ⟨ht,hlo,hhi⟩ := htail hg
      have he : s+(head : ℤ)+(U : ℤ) = left+((e*b : ℕ) : ℤ) := by dsimp only [s]; omega
      unfold zT
      rw [he]
      have hh := regularityGapCount_inner_le g (left+((e*b : ℕ) : ℤ))
        (a:=0) (b:=tail) (N:=b) (by rw [Nat.add_mul,Nat.one_mul] at hhi; dsimp [tail]; omega)
      simp only [Nat.cast_zero,add_zero] at hh
      exact (Nat.cast_le.mpr hh).trans (hchild_upper e ht)
    · have hzero : tail=0 := by omega
      simp [zT,hzero,gapCount]
      positivity
  have hzU : |zU-ρ*(U : ℝ)| ≤ (B : ℝ)/l := by
    by_cases hg : 0<n
    · have hsum : zU = ∑ i : Fin n, D (f+i.val) := by
        have he : s+(head : ℤ) = left+((f*b : ℕ) : ℤ) := by dsimp only [s]; have := hU hg; omega
        unfold zU U
        rw [he,regularityGapCount_refine,Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold D
        congr 2
        push_cast
        ring
      rw [hsum,show ρ*(U : ℝ) = ∑ _ : Fin n, ρ*(b : ℝ) by simp [U,nsmul_eq_mul]; ring,
        ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ i : Fin n, |D (f+i.val)-ρ*(b : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin n, η*(b : ℝ) := Finset.sum_le_sum fun i _ => hchild' _ (by have := i.isLt; omega)
        _ = η*(U : ℝ) := by simp [U,nsmul_eq_mul]; ring
        _ ≤ _ := by
          have hu : (U : ℝ) ≤ B := Nat.cast_le.mpr (by dsimp only [U]; exact Nat.mul_le_mul_right b (by omega))
          calc
            _ ≤ η*(B : ℝ) := mul_le_mul_of_nonneg_left hu hη
            _ = _ := by dsimp only [η]; ring
    · have hzero : U=0 := by simp [U,show n=0 by omega]
      simp [zU,hzero,gapCount]
      positivity
  have hsum : (gapCount g s N : ℝ) = zH + zU+zT := by
    have he : N=(head+U)+tail := by dsimp only [tail]; omega
    conv_lhs => rw [he,regularityGapCount_add,regularityGapCount_add,Nat.cast_add,Nat.cast_add]
    dsimp only [zH,zU,zT]
    push_cast
    rw [← add_assoc s]
  have hmiss' : (N : ℝ)-(U : ℝ) ≤ 2*(B : ℝ)/l := by
    have h₁ : ((N-U : ℕ) : ℝ) ≤ 2*(b : ℝ) := by exact_mod_cast hmiss
    rw [Nat.cast_sub (by omega : U≤N)] at h₁
    ring_nf at hbwidth ⊢
    linarith only [h₁,hbwidth]
  have hdiff : 0 ≤ (N : ℝ)-(U : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
  have hρD := mul_le_mul hρ.2 hmiss' hdiff (by norm_num : (0 : ℝ) ≤ 2)
  have hρD₀ := mul_nonneg hρ.1 hdiff
  have hzH : 0 ≤ zH := Nat.cast_nonneg _
  have hzT : 0 ≤ zT := Nat.cast_nonneg _
  change |(gapCount g s N : ℝ)-ρ*(N : ℝ)| ≤ 7*(B : ℝ)/l
  rw [hsum]
  have hscale : 0 ≤ (B : ℝ)/l := by positivity
  ring_nf at hzU hH hT hρD hρD₀ hscale ⊢
  exact abs_le.mpr ⟨by nlinarith only [(abs_le.mp hzU).1,hρD,hzH,hzT,hscale],
    by nlinarith only [(abs_le.mp hzU).2,hH,hT,hρD₀]⟩

end InfoTheory.PaperProofs.AdversarialDeletionThreshold

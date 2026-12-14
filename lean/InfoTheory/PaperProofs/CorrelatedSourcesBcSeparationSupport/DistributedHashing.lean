import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.VirtualExtraction
import InfoTheory.Bridge.ChannelCoding
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.StabilityConverse
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.RegionBounds

/-! A finite second-moment bound for distributed independent random binning. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private noncomputable def uniformHashLaw (A : Type*) [Fintype A] (M : ℕ) [NeZero M] :
    ProbDist (A → Fin M) :=
  ⟨fun f => ∏ i, (ProbDist.uniform : ProbDist (Fin M)).pmf (f i),
    fun f => Finset.prod_nonneg (fun i _ => (ProbDist.uniform : ProbDist (Fin M)).nonneg (f i)),
    by rw [← Fintype.prod_sum]; simp [ProbDist.sum_one]⟩

private theorem uniformHash_pair_assign {A : Type*} [Fintype A] (M : ℕ) [NeZero M]
    {u v : A} (hne : u ≠ v) (m : Fin M) :
    ∑ f : A → Fin M, (uniformHashLaw A M).pmf f * (if f u = m ∧ f v = m then (1 : ℝ) else 0) =
      (1 / (M : ℝ))^2 := by
  let Q := (ProbDist.uniform : ProbDist (Fin M))
  let J := ({u,v} : Finset A)
  let F (i : A) (x : Fin M) := if i ∈ J → x = m then Q.pmf x else 0
  have hfactor (f : A → Fin M) :
      (uniformHashLaw A M).pmf f * (if f u = m ∧ f v = m then (1 : ℝ) else 0) =
        ∏ i, F i (f i) := by
    unfold F
    rw [Fintype.prod_ite_zero]
    have htest : (∀ i, i ∈ J → f i = m) ↔ f u = m ∧ f v = m := by
      simp [J]
    by_cases h : f u = m ∧ f v = m <;> simp [h, htest, uniformHashLaw, Q]
  simp_rw [hfactor, ← Fintype.prod_sum F]
  have hsum (i : A) : ∑ x, F i x = if i ∈ J then 1 / (M : ℝ) else 1 := by
    by_cases hi : i ∈ J
    · simp only [F, hi, true_implies, ite_true]
      rw [Finset.sum_eq_single m]
      · simp [Q, ProbDist.uniform]
      · intro x _ hx; simp [hx]
      · simp
    · simp [F, hi, Q.sum_one]
  simp_rw [hsum]
  rw [← Finset.prod_filter]
  have hJ : ((Finset.univ : Finset A).filter (fun i => i ∈ J)) = J := by simp
  rw [hJ, Finset.prod_const, Finset.card_pair hne]

private theorem uniformHash_collision {A : Type*} [Fintype A] (M : ℕ) [NeZero M] (u v : A) :
    ∑ f : A → Fin M, (uniformHashLaw A M).pmf f * (if f u = f v then (1 : ℝ) else 0) =
      if u = v then 1 else 1/(M : ℝ) := by
  by_cases he : u = v
  · subst v
    simp [ProbDist.sum_one]
  rw [ite_eq_right he]
  have htest (f : A → Fin M) :
      (if f u = f v then (1 : ℝ) else 0) =
        ∑ m : Fin M, if f u = m ∧ f v = m then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single (f u)]
    · simp [eq_comm]
    · intro m _ hm; simp [Ne.symm hm]
    · simp
  simp_rw [htest, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [uniformHash_pair_assign M he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne M)]

private noncomputable def labelMass {S T : Type*} [Fintype S] (a : S → ℝ)
    (h : S → T) (t : T) : ℝ :=
  ∑ x, if h x = t then a x else 0

private theorem labelMass_sum {S T : Type*} [Fintype S] [Fintype T]
    (a : S → ℝ) (h : S → T) : ∑ t, labelMass a h t = ∑ x, a x := by
  unfold labelMass
  rw [Finset.sum_comm]
  simp

private theorem labelMass_sq_sum {S T : Type*} [Fintype S] [Fintype T]
    (a : S → ℝ) (h : S → T) :
    ∑ t, (labelMass a h t)^2 =
      ∑ x, ∑ y, a x * a y * (if h x = h y then 1 else 0) := by
  have hp (t : T) : (labelMass a h t)^2 =
      ∑ x, ∑ y, if h x = t ∧ h y = t then a x * a y else 0 := by
    unfold labelMass
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hx : h x = t <;> by_cases hy : h y = t <;> simp [hx, hy]
  simp_rw [hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_eq_single (h x)]
  · by_cases he : h x = h y <;> simp [he, eq_comm]
  · intro t _ ht; simp [Ne.symm ht]
  · simp

private theorem labelMass_fst {U V : Type*} [Fintype U] [Fintype V]
    (a : U × V → ℝ) (u : U) : labelMass a Prod.fst u = ∑ v, a (u,v) := by
  unfold labelMass
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · simp
  · intro v _ h; simp [h]
  · simp

private theorem labelMass_snd {U V : Type*} [Fintype U] [Fintype V]
    (a : U × V → ℝ) (v : V) : labelMass a Prod.snd v = ∑ u, a (u,v) := by
  unfold labelMass
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single v]
  · simp
  · intro u _ h; simp [h]
  · simp

private theorem labelMass_id {S : Type*} [Fintype S] (a : S → ℝ) (x : S) :
    labelMass a id x = a x := by simp [labelMass]

section Hash

variable {U V : Type*} [Fintype U] [Fintype V]
variable {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]

private abbrev HashPair (U V : Type*) (M₁ M₂ : ℕ) := (U → Fin M₁) × (V → Fin M₂)

private noncomputable def hashPairLaw : ProbDist (HashPair U V M₁ M₂) :=
  (uniformHashLaw U M₁).prod (uniformHashLaw V M₂)

private def hashLabel (b : HashPair U V M₁ M₂) (x : U × V) := (b.1 x.1,b.2 x.2)

private noncomputable def hashCollisionMean (x y : U × V) : ℝ :=
  ∑ b : HashPair U V M₁ M₂, (hashPairLaw : ProbDist (HashPair U V M₁ M₂)).pmf b *
    (if hashLabel b x = hashLabel b y then 1 else 0)

private theorem hashCollisionMean_factor (x y : U × V) :
    hashCollisionMean (M₁ := M₁) (M₂ := M₂) x y =
      (if x.1 = y.1 then 1 else 1/(M₁ : ℝ)) * (if x.2 = y.2 then 1 else 1/(M₂ : ℝ)) := by
  have hfac (b : HashPair U V M₁ M₂) :
      (hashPairLaw : ProbDist (HashPair U V M₁ M₂)).pmf b *
          (if hashLabel b x = hashLabel b y then 1 else 0) =
        ((uniformHashLaw U M₁).pmf b.1 * (if b.1 x.1 = b.1 y.1 then 1 else 0)) *
        ((uniformHashLaw V M₂).pmf b.2 * (if b.2 x.2 = b.2 y.2 then 1 else 0)) := by
    unfold hashLabel
    by_cases h₁ : b.1 x.1 = b.1 y.1 <;> by_cases h₂ : b.2 x.2 = b.2 y.2 <;>
      simp [hashPairLaw, ProbDist.prod, h₁,h₂]
  simp only [hashCollisionMean, hfac]
  let h₁ (f : U → Fin M₁) := (uniformHashLaw U M₁).pmf f * (if f x.1 = f y.1 then 1 else 0)
  let h₂ (g : V → Fin M₂) := (uniformHashLaw V M₂).pmf g * (if g x.2 = g y.2 then 1 else 0)
  rw [Fintype.sum_prod_type]
  change (∑ f, ∑ g, h₁ f * h₂ g) = _
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  dsimp only [h₁,h₂]
  rw [uniformHash_collision M₁, uniformHash_collision M₂]

private theorem scaled_hashCollisionMean (x y : U × V) :
    ((M₁ : ℝ)*(M₂ : ℝ)) * hashCollisionMean (M₁ := M₁) (M₂ := M₂) x y - 1 =
      ((M₁ : ℝ)-1) * (if x.1 = y.1 then 1 else 0) +
      ((M₂ : ℝ)-1) * (if x.2 = y.2 then 1 else 0) +
      (((M₁ : ℝ)-1)*((M₂ : ℝ)-1)) * (if x = y then 1 else 0) := by
  rw [hashCollisionMean_factor]
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
    simp only [h₁, h₂, Prod.ext_iff, true_and, false_and, and_false, ite_true, ite_false,
      mul_zero, mul_one, add_zero, zero_add] <;>
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne M₁), Nat.cast_ne_zero.mpr (NeZero.ne M₂)] <;> ring

private theorem mean_labelMass_sq (a : U × V → ℝ) :
    (∑ b : HashPair U V M₁ M₂, (hashPairLaw (U := U) (V := V)).pmf b *
      ∑ t, (labelMass a (hashLabel b) t)^2) =
      ∑ x, ∑ y, a x * a y * hashCollisionMean (M₁ := M₁) (M₂ := M₂) x y := by
  simp_rw [labelMass_sq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [hashCollisionMean, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => by ring)

private theorem mean_hashVariance (a : U × V → ℝ) :
    ∑ b : HashPair U V M₁ M₂, (hashPairLaw (U := U) (V := V)).pmf b *
      (((M₁ : ℝ)*(M₂ : ℝ)) * (∑ t, (labelMass a (hashLabel b) t)^2) - (∑ x, a x)^2) =
    ((M₁ : ℝ)-1) * (∑ u, (∑ v, a (u,v))^2) +
    ((M₂ : ℝ)-1) * (∑ v, (∑ u, a (u,v))^2) +
    (((M₁ : ℝ)-1)*((M₂ : ℝ)-1)) * (∑ x, (a x)^2) := by
  let ν : ProbDist (HashPair U V M₁ M₂) := hashPairLaw
  let M := (M₁ : ℝ)*(M₂ : ℝ)
  let A := ((M₁ : ℝ)-1)
  let B := ((M₂ : ℝ)-1)
  let p (b : HashPair U V M₁ M₂) := ∑ t, (labelMass a (hashLabel b) t)^2
  let w := ∑ x, a x
  have hw : w^2 = ∑ x, ∑ y, a x * a y := by
    dsimp only [w]
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hcov : (∑ b, ν.pmf b * (M * p b - w^2)) =
      ∑ x, ∑ y, a x * a y * (M * hashCollisionMean (M₁ := M₁) (M₂ := M₂) x y - 1) := by
    have hc : (∑ b, ν.pmf b * (M * p b - w^2)) = M * (∑ b, ν.pmf b * p b) - w^2 := by
      simp only [mul_sub, mul_left_comm _ M, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ν.sum_one, one_mul]
    rw [hc, show (∑ b, ν.pmf b * p b) = _ from mean_labelMass_sq a, hw]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
  calc
    _ = ∑ x, ∑ y, a x * a y * (M * hashCollisionMean (M₁ := M₁) (M₂ := M₂) x y - 1) := hcov
    _ = ∑ x, ∑ y, (A * (a x * a y * (if x.1 = y.1 then 1 else 0)) +
        B * (a x * a y * (if x.2 = y.2 then 1 else 0)) +
          (A*B) * (a x * a y * (if x = y then 1 else 0))) := by
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      dsimp only [M,A,B]
      rw [scaled_hashCollisionMean]
      ring
    _ = _ := by
      have hid : (∑ x, ∑ y, a x * a y * (if x = y then (1 : ℝ) else 0)) =
          ∑ x, (a x)^2 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_eq_single x]
        · simp [pow_two]
        · intro y _ hy; simp [Ne.symm hy]
        · simp
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
        ← labelMass_sq_sum a Prod.fst, ← labelMass_sq_sum a Prod.snd,
        labelMass_fst, labelMass_snd, A, B]
      rw [hid]

/-- The distributed hashing second moment, with exact coefficients even when
one or both hash ranges are singletons. -/
private theorem exists_distributed_hash_variance_le (a : U × V → ℝ) :
    ∃ (f : U → Fin M₁) (g : V → Fin M₂),
      ((M₁ : ℝ)*(M₂ : ℝ)) * (∑ t, (labelMass a (fun x => (f x.1,g x.2)) t)^2) -
        (∑ x, a x)^2 ≤
      ((M₁ : ℝ)-1) * (∑ u, (∑ v, a (u,v))^2) +
        ((M₂ : ℝ)-1) * (∑ v, (∑ u, a (u,v))^2) +
        (((M₁ : ℝ)-1)*((M₂ : ℝ)-1)) * (∑ x, (a x)^2) := by
  let ν : ProbDist (HashPair U V M₁ M₂) := hashPairLaw
  let score (b : HashPair U V M₁ M₂) :=
    ((M₁ : ℝ)*(M₂ : ℝ)) * (∑ t, (labelMass a (hashLabel b) t)^2) - (∑ x, a x)^2
  obtain ⟨b,_,hb⟩ := Finset.exists_min_image (Finset.univ : Finset (HashPair U V M₁ M₂))
    score Finset.univ_nonempty
  have hscore : ∑ b', ν.pmf b' * score b ≤ ∑ b', ν.pmf b' * score b' :=
    Finset.sum_le_sum (fun b' _ => mul_le_mul_of_nonneg_left
      (hb b' (Finset.mem_univ _)) (ν.nonneg b'))
  rw [← Finset.sum_mul, ν.sum_one, one_mul] at hscore
  exact ⟨b.1,b.2,hscore.trans_eq (mean_hashVariance a)⟩

private theorem sum_sq_le_uniform_bound {S : Type*} [Fintype S] (a : S → ℝ) (K : ℝ)
    (ha₀ : ∀ x, 0 ≤ a x) (ha : ∀ x, a x ≤ K) (hK : 0 ≤ K) (hs : ∑ x, a x ≤ 1) :
    ∑ x, (a x)^2 ≤ K := by
  calc
    _ ≤ ∑ x, K * a x := Finset.sum_le_sum (fun x _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (ha x) (ha₀ x))
    _ ≤ K := by rw [← Finset.mul_sum]; simpa using mul_le_mul_of_nonneg_left hs hK

set_option maxHeartbeats 900000 in
/-- A single finite distributed leftover-hash bound, with arbitrary deleted
mass and exact one-bin degeneracies. The three envelopes bound the retained
joint mass and its two marginal masses. -/
theorem distributed_hash_totalVariation_le (P : ProbDist (U × V)) (a : U × V → ℝ)
    (ha₀ : ∀ x, 0 ≤ a x) (haP : ∀ x, a x ≤ P.pmf x)
    (K₁ K₂ K₁₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₁₂ : 0 ≤ K₁₂)
    (ha₁ : ∀ u, (∑ v, a (u,v)) ≤ K₁) (ha₂ : ∀ v, (∑ u, a (u,v)) ≤ K₂)
    (ha₁₂ : ∀ x, a x ≤ K₁₂) :
    ∃ (f : U → Fin M₁) (g : V → Fin M₂),
      tvDistance (P.map (fun x => (f x.1,g x.2))) (ProbDist.uniform : ProbDist (Fin M₁ × Fin M₂)) ≤
        1 - (∑ x, a x) + (1/2) * Real.sqrt
          (((M₁ : ℝ)-1)*K₁ + ((M₂ : ℝ)-1)*K₂ + (((M₁ : ℝ)-1)*((M₂ : ℝ)-1))*K₁₂) := by
  let w := ∑ x, a x
  let N := (M₁ : ℝ)*(M₂ : ℝ)
  let A := (M₁ : ℝ)-1
  let B := (M₂ : ℝ)-1
  let E := A*K₁ + B*K₂ + (A*B)*K₁₂
  have hM₁ : (1 : ℝ) ≤ M₁ := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M₁))
  have hM₂ : (1 : ℝ) ≤ M₂ := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M₂))
  have hN : 0 < N := mul_pos (zero_lt_one.trans_le hM₁) (zero_lt_one.trans_le hM₂)
  have hA : 0 ≤ A := sub_nonneg.mpr hM₁
  have hB : 0 ≤ B := sub_nonneg.mpr hM₂
  have hw : w ≤ 1 := (Finset.sum_le_sum (fun x _ => haP x)).trans_eq P.sum_one
  have hv₁ : ∑ u, (∑ v, a (u,v))^2 ≤ K₁ :=
    sum_sq_le_uniform_bound _ _ (fun u => Finset.sum_nonneg (fun v _ => ha₀ (u,v))) ha₁ hK₁
      (by rwa [← Fintype.sum_prod_type])
  have hv₂ : ∑ v, (∑ u, a (u,v))^2 ≤ K₂ :=
    sum_sq_le_uniform_bound _ _ (fun v => Finset.sum_nonneg (fun u _ => ha₀ (u,v))) ha₂ hK₂
      (by rwa [← Fintype.sum_prod_type_right])
  have hv₁₂ : ∑ x, (a x)^2 ≤ K₁₂ := sum_sq_le_uniform_bound _ _ ha₀ ha₁₂ hK₁₂ hw
  obtain ⟨f,g,hh⟩ := exists_distributed_hash_variance_le (M₁ := M₁) (M₂ := M₂) a
  refine ⟨f,g,?_⟩
  let label (x : U × V) := (f x.1,g x.2)
  let p := (P.map label).pmf
  let s := labelMass a label
  let e (t : Fin M₁ × Fin M₂) := s t - w/N
  have htotal : ∑ t, s t = w := labelMass_sum a label
  have hcard : (Fintype.card (Fin M₁ × Fin M₂) : ℝ) = N := by
    simp [N]
  have henergy : N * (∑ t, (s t)^2) - w^2 ≤ E := hh.trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv₁ hA)
      (mul_le_mul_of_nonneg_left hv₂ hB)) (mul_le_mul_of_nonneg_left hv₁₂ (mul_nonneg hA hB)))
  have hdev : N * (∑ t, (e t)^2) = N * (∑ t, (s t)^2) - w^2 := by
    have hterm (t : Fin M₁ × Fin M₂) : (e t)^2 = (s t)^2 - 2*(w/N)*s t + (w/N)^2 := by
      dsimp [e]
      ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      htotal, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
    field_simp [hN.ne']
    ring
  have hl₁ : ∑ t, |e t| ≤ Real.sqrt E := by
    apply Real.le_sqrt_of_sq_le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M₁ × Fin M₂))
      (fun _ => (1 : ℝ)) (fun t => |e t|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard,
      mul_one, sq_abs] at hcs
    exact hcs.trans (hdev ▸ henergy)
  have hps (t : Fin M₁ × Fin M₂) : s t ≤ p t := by
    change labelMass a label t ≤ labelMass P.pmf label t
    unfold labelMass
    refine Finset.sum_le_sum (fun x _ => ?_)
    split_ifs <;> simp [haP x]
  have hTV : tvDistance (P.map label) (ProbDist.uniform : ProbDist (Fin M₁ × Fin M₂)) =
      (1/2) * ∑ t, |p t - 1/N| := by
    simp only [tvDistance, p, ProbDist.uniform, hcard]
  rw [hTV]
  have hsplit (t : Fin M₁ × Fin M₂) :
      |p t - 1/N| ≤ (p t - s t) + |e t| + (1-w)/N := by
    have heq : p t - 1/N = (p t - s t) + e t + (w-1)/N := by
      dsimp [e]
      ring
    rw [heq]
    calc
      _ ≤ |p t - s t + e t| + |(w-1)/N| := abs_add_le _ _
      _ ≤ |p t - s t| + |e t| + |(w-1)/N| := add_le_add (abs_add_le _ _) le_rfl
      _ = _ := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hps t)), abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr hw) hN.le)]
        ring
  have hsum : ∑ t, |p t - 1/N| ≤ (1-w) + (∑ t, |e t|) + (1-w) := by
    refine (Finset.sum_le_sum (fun t _ => hsplit t)).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, htotal, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, hcard, p, ProbDist.sum_one]
    field_simp [hN.ne']
  linarith [hsum, hl₁]

/-- The iid variance term for fixed hash sizes and typicality tolerance. -/
noncomputable def iidHashVarianceBudget (P : ProbDist (U × V))
    (k M₁ M₂ : ℕ) (δ : ℝ) : ℝ :=
  ((M₁ : ℝ)-1) * (2 : ℝ)^(-(k * (shannonEntropy P.fst - δ))) +
  ((M₂ : ℝ)-1) * (2 : ℝ)^(-(k * (shannonEntropy P.snd - δ))) +
  (((M₁ : ℝ)-1)*((M₂ : ℝ)-1)) * (2 : ℝ)^(-(k * (shannonEntropy P - δ)))

/-- The finite-block leftover hash bound with deletion of the atypical mass
under the actual iid joint source law. -/
theorem distributed_iid_hash_totalVariation_le (P : ProbDist (U × V)) (k : ℕ) (δ η : ℝ)
    (htyp : 1 - η ≤ ∑ x ∈ jointTypicalSet P k δ, (jointIidDist P k).pmf x) :
    ∃ (f : (Fin k → U) → Fin M₁) (g : (Fin k → V) → Fin M₂),
      tvDistance ((jointIidDist P k).map (fun x => (f x.1,g x.2)))
        (ProbDist.uniform : ProbDist (Fin M₁ × Fin M₂)) ≤
      η + (1/2) * Real.sqrt (iidHashVarianceBudget P k M₁ M₂ δ) := by
  let Q := jointIidDist P k
  let T := jointTypicalSet P k δ
  let a (x : (Fin k → U) × (Fin k → V)) := if x ∈ T then Q.pmf x else 0
  let K₁ := (2 : ℝ)^(-(k * (shannonEntropy P.fst - δ)))
  let K₂ := (2 : ℝ)^(-(k * (shannonEntropy P.snd - δ)))
  let K₁₂ := (2 : ℝ)^(-(k * (shannonEntropy P - δ)))
  have hK₁ : 0 ≤ K₁ := Real.rpow_nonneg (by norm_num) _
  have hK₂ : 0 ≤ K₂ := Real.rpow_nonneg (by norm_num) _
  have hK₁₂ : 0 ≤ K₁₂ := Real.rpow_nonneg (by norm_num) _
  have ha₀ (x : (Fin k → U) × (Fin k → V)) : 0 ≤ a x := by
    dsimp only [a]
    split_ifs <;> simp [Q.nonneg x]
  have haP (x : (Fin k → U) × (Fin k → V)) : a x ≤ Q.pmf x := by
    dsimp only [a]
    split_ifs <;> simp [Q.nonneg x]
  have hbound₁ (u : Fin k → U) : ∑ v, a (u,v) ≤ K₁ := by
    by_cases hu : u ∈ weakTypicalSet P.fst k δ
    · refine (Finset.sum_le_sum (fun v _ => haP (u,v))).trans ?_
      change Q.fst.pmf u ≤ K₁
      rw [show Q.fst = iidDist P.fst k from jointIidDist_fst P k]
      simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hu.2
    · have hz (v : Fin k → V) : a (u,v) = 0 :=
        ite_eq_right (fun h => hu (mem_jointTypicalSet.mp h).1)
      simpa only [hz, Finset.sum_const_zero] using hK₁
  have hbound₂ (v : Fin k → V) : ∑ u, a (u,v) ≤ K₂ := by
    by_cases hv : v ∈ weakTypicalSet P.snd k δ
    · refine (Finset.sum_le_sum (fun u _ => haP (u,v))).trans ?_
      change Q.snd.pmf v ≤ K₂
      rw [show Q.snd = iidDist P.snd k from jointIidDist_snd P k]
      simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hv.2
    · have hz (u : Fin k → U) : a (u,v) = 0 :=
        ite_eq_right (fun h => hv (mem_jointTypicalSet.mp h).2.1)
      simpa only [hz, Finset.sum_const_zero] using hK₂
  have hbound₁₂ (x : (Fin k → U) × (Fin k → V)) : a x ≤ K₁₂ := by
    dsimp only [a]
    split_ifs with hx
    · have h := (mem_jointTypicalSet.mp hx).2.2
      simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h.2
    · exact hK₁₂
  obtain ⟨f,g,h⟩ := distributed_hash_totalVariation_le (M₁ := M₁) (M₂ := M₂)
    Q a ha₀ haP K₁ K₂ K₁₂ hK₁ hK₂ hK₁₂ hbound₁ hbound₂ hbound₁₂
  refine ⟨f,g,h.trans ?_⟩
  have hsum : ∑ x, a x = ∑ x ∈ T, Q.pmf x := by
    calc
      _ = ∑ x ∈ Finset.univ.filter (fun x => x ∈ T), Q.pmf x := by rw [Finset.sum_filter]
      _ = _ := by simp
  have hdel : 1 - ∑ x, a x ≤ η := by
    rw [hsum]
    change 1 - η ≤ ∑ x ∈ T, Q.pmf x at htyp
    linarith
  exact add_le_add hdel (le_refl _)

end Hash

private theorem messageCount_hash_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (messageCount n r : ℝ) ≤ (2 : ℝ)^((n : ℝ)*r) := by
  unfold messageCount
  rw [Nat.cast_max, Nat.cast_one]
  apply max_le _ (Nat.floor_le (by positivity))
  rw [← Real.rpow_zero (2 : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)

private theorem source_floor_exponential_small {ρ s H ε : ℝ}
    (hρ : 0 < ρ) (hs : 0 ≤ s) (hgap : s < ρ*H) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (2 : ℝ)^((n : ℝ)*s) * (2 : ℝ)^(-((⌊ρ*(n : ℝ)⌋₊ : ℕ) * H)) ≤ ε := by
  have hH : 0 < H := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hρ.le h]
  have hd : 0 < ρ*H-s := sub_pos.mpr hgap
  obtain ⟨N,hN⟩ := exists_nat_ge ((H-log2 ε)/(ρ*H-s))
  refine ⟨N,fun n hn => ?_⟩
  have hn' : (H-log2 ε)/(ρ*H-s) ≤ n := hN.trans (by exact_mod_cast hn)
  have hlarge := (div_le_iff₀ hd).mp hn'
  have hfloor := Nat.lt_floor_add_one (ρ*(n : ℝ))
  have hfloor' := mul_lt_mul_of_pos_right hfloor hH
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (2 : ℝ) ^ log2 ε := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = ε := Real.rpow_logb (by norm_num) (by norm_num) hε

private theorem iidHashVarianceBudget_small {U V : Type*} [Fintype U] [Fintype V]
    (P : ProbDist (U × V)) {ρ t₁ t₂ : ℝ} (hρ : 0 < ρ) (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (h₁' : t₁ = 0 ∨ t₁ < ρ*shannonEntropy P.fst)
    (h₂' : t₂ = 0 ∨ t₂ < ρ*shannonEntropy P.snd)
    (hs : t₁+t₂ < ρ*shannonEntropy P) :
    ∃ δ > 0, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      iidHashVarianceBudget P ⌊ρ*(n : ℝ)⌋₊ (messageCount n t₁) (messageCount n t₂) δ ≤ ε := by
  let A := if t₁ = 0 then 1 else ρ*shannonEntropy P.fst - t₁
  let B := if t₂ = 0 then 1 else ρ*shannonEntropy P.snd - t₂
  let C := ρ*shannonEntropy P - (t₁+t₂)
  have hA : 0 < A := by
    dsimp only [A]
    split_ifs with h
    · norm_num
    · exact sub_pos.mpr (h₁'.resolve_left h)
  have hB : 0 < B := by
    dsimp only [B]
    split_ifs with h
    · norm_num
    · exact sub_pos.mpr (h₂'.resolve_left h)
  have hC : 0 < C := sub_pos.mpr hs
  let δ := min A (min B C) / (2*ρ)
  have hδ : 0 < δ := div_pos (lt_min hA (lt_min hB hC)) (by positivity)
  have hδA : 2*ρ*δ ≤ A := by
    dsimp only [δ]
    rw [mul_div_cancel₀ _ (by positivity : (2*ρ : ℝ) ≠ 0)]
    exact min_le_left _ _
  have hδB : 2*ρ*δ ≤ B := by
    dsimp only [δ]
    rw [mul_div_cancel₀ _ (by positivity : (2*ρ : ℝ) ≠ 0)]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδC : 2*ρ*δ ≤ C := by
    dsimp only [δ]
    rw [mul_div_cancel₀ _ (by positivity : (2*ρ : ℝ) ≠ 0)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hd : 0 < ρ*δ := mul_pos hρ hδ
  refine ⟨δ,hδ,fun ε hε => ?_⟩
  have hε₃ : 0 < ε/3 := by positivity
  have he₁ : ∃ N : ℕ, ∀ n ≥ N,
      ((messageCount n t₁ : ℝ)-1) *
        (2 : ℝ)^(-((⌊ρ*(n : ℝ)⌋₊ : ℕ)*(shannonEntropy P.fst-δ))) ≤ ε/3 := by
    by_cases hz : t₁ = 0
    · exact ⟨0,fun n _ => by simpa [hz] using hε₃.le⟩
    have hgap : t₁ < ρ*(shannonEntropy P.fst-δ) := by
      dsimp only [A] at hδA
      rw [ite_eq_right hz] at hδA
      linarith
    obtain ⟨N,hN⟩ := source_floor_exponential_small hρ h₁ hgap hε₃
    exact ⟨N,fun n hn => (mul_le_mul_of_nonneg_right
      ((sub_le_self _ (by norm_num)).trans (messageCount_hash_le n h₁)) (by positivity)).trans (hN n hn)⟩
  have he₂ : ∃ N : ℕ, ∀ n ≥ N,
      ((messageCount n t₂ : ℝ)-1) *
        (2 : ℝ)^(-((⌊ρ*(n : ℝ)⌋₊ : ℕ)*(shannonEntropy P.snd-δ))) ≤ ε/3 := by
    by_cases hz : t₂ = 0
    · exact ⟨0,fun n _ => by simpa [hz] using hε₃.le⟩
    have hgap : t₂ < ρ*(shannonEntropy P.snd-δ) := by
      dsimp only [B] at hδB
      rw [ite_eq_right hz] at hδB
      linarith
    obtain ⟨N,hN⟩ := source_floor_exponential_small hρ h₂ hgap hε₃
    exact ⟨N,fun n hn => (mul_le_mul_of_nonneg_right
      ((sub_le_self _ (by norm_num)).trans (messageCount_hash_le n h₂)) (by positivity)).trans (hN n hn)⟩
  have hgap : t₁+t₂ < ρ*(shannonEntropy P-δ) := by
    dsimp only [C] at hδC
    linarith
  obtain ⟨N₁,hN₁⟩ := he₁
  obtain ⟨N₂,hN₂⟩ := he₂
  obtain ⟨N₃,hN₃⟩ := source_floor_exponential_small hρ (add_nonneg h₁ h₂) hgap hε₃
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  have h₁n := hN₁ n ((le_max_left _ _).trans hn)
  have h₂n := hN₂ n ((le_max_left N₂ N₃).trans ((le_max_right _ _).trans hn))
  have h₃n := hN₃ n ((le_max_right N₂ N₃).trans ((le_max_right _ _).trans hn))
  let M₁ := messageCount n t₁
  let M₂ := messageCount n t₂
  have hM₂ : 0 ≤ (M₂ : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (le_max_left 1 _))
  have hprod : ((M₁ : ℝ)-1)*((M₂ : ℝ)-1) ≤ (2 : ℝ)^((n : ℝ)*(t₁+t₂)) := by
    calc
      _ ≤ (2 : ℝ)^((n : ℝ)*t₁) * (2 : ℝ)^((n : ℝ)*t₂) :=
        mul_le_mul ((sub_le_self _ (by norm_num)).trans (messageCount_hash_le n h₁))
          ((sub_le_self _ (by norm_num)).trans (messageCount_hash_le n h₂)) hM₂ (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_add]
  have h₃n' := (mul_le_mul_of_nonneg_right hprod
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((⌊ρ*(n : ℝ)⌋₊ : ℕ)*(shannonEntropy P-δ))))).trans h₃n
  unfold iidHashVarianceBudget
  linarith only [h₁n,h₂n,h₃n']

section PrivateExtraction

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V] [Nonempty X]

omit [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V] in
private theorem iidDist_map_unzip (P : ProbDist (U × V)) (k : ℕ) :
    (iidDist P k).map (zipEquiv U V k).symm = jointIidDist P k := by
  apply probDist_eq_of_pmf
  intro x
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single ((zipEquiv U V k) x)]
  · simp only [Equiv.symm_apply_apply, ite_true]
    exact (jointIidDist_pmf P k x).symm
  · intro y _ hy
    rw [ite_eq_right]
    exact fun h => hy ((zipEquiv U V k).symm.injective (h.trans ((zipEquiv U V k).symm_apply_apply x).symm))
  · simp

omit [Nonempty X] in
/-- Strict interior private rates extracted from any achievable positive
source–channel rate. A zero-rate private pipe uses its singleton message set. -/
theorem extract_private_interior (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) {ρ t₁ t₂ : ℝ}
    (hρ : 0 < ρ) (hBC : IsBcTransmissibleAtRatio P W ρ)
    (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (h₁' : t₁ = 0 ∨ t₁ < ρ*shannonEntropy P.fst) (h₂' : t₂ = 0 ∨ t₂ < ρ*shannonEntropy P.snd)
    (hs : t₁+t₂ < ρ*shannonEntropy P) :
    IsCommonPrivateAchievable W (rates 0 t₁ t₂) := by
  refine ⟨fun i => ?_, fun ε hε => ?_⟩
  · fin_cases i <;> simp [rates,h₁,h₂]
  obtain ⟨δ,hδ,hbudget⟩ := iidHashVarianceBudget_small P hρ h₁ h₂ h₁' h₂' hs
  have hε₂ : 0 < ε/2 := by positivity
  have hε₄ : 0 < ε/4 := by positivity
  obtain ⟨K,hK⟩ := joint_aep_prob_tendsto_one P hδ hε₄
  obtain ⟨N₁,hN₁⟩ := hbudget ((ε/2)^2) (by positivity)
  obtain ⟨N₂,hN₂⟩ := hBC.2 (ε/2) hε₂
  obtain ⟨N₃,hN₃⟩ := exists_nat_ge ((K : ℝ) / ρ)
  refine ⟨max N₁ (max N₂ N₃),fun n hn => ?_⟩
  let k := ⌊ρ*(n : ℝ)⌋₊
  have hn₁ := (le_max_left N₁ _).trans hn
  have hn₂ := (le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hn)
  have hn₃ := (le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans hn)
  have hk : K ≤ k := Nat.le_floor (by
    rw [mul_comm ρ, ← div_le_iff₀ hρ]
    exact hN₃.trans (by exact_mod_cast hn₃))
  let M₁ := messageCount n t₁
  let M₂ := messageCount n t₂
  let : NeZero M₁ := ⟨(Nat.zero_lt_one.trans_le (le_max_left 1 _)).ne'⟩
  let : NeZero M₂ := ⟨(Nat.zero_lt_one.trans_le (le_max_left 1 _)).ne'⟩
  obtain ⟨f,g,hfg⟩ := distributed_iid_hash_totalVariation_le (M₁ := M₁) (M₂ := M₂) P k δ (ε/4) (hK k hk)
  obtain ⟨enc,dec₁,dec₂,hcode⟩ := hN₂ n hn₂
  obtain ⟨C,hC⟩ := extractPrivateCode P W enc dec₁ dec₂ f g
  have he : (iidDist P k).map (fun s => (f (fun i => (s i).1), g (fun i => (s i).2))) =
      (jointIidDist P k).map (fun z => (f z.1,g z.2)) := by
    rw [← iidDist_map_unzip P k, map_comp_eq]
    rfl
  change C.averageError ≤ bcJsccError P W k n enc dec₁ dec₂ +
    tvDistance ((iidDist P k).map (fun s => (f (fun i => (s i).1), g (fun i => (s i).2)))) _ at hC
  rw [he] at hC
  have hv := Real.sqrt_le_sqrt (hN₁ n hn₁)
  rw [Real.sqrt_sq hε₂.le] at hv
  have hp : tvDistance ((jointIidDist P k).map (fun z => (f z.1,g z.2))) ProbDist.uniform ≤ ε/2 := by
    change Real.sqrt (iidHashVarianceBudget P k M₁ M₂ δ) ≤ ε/2 at hv
    linarith only [hfg,hv]
  have hC' : C.averageError ≤ ε := by
    change bcJsccError P W k n enc dec₁ dec₂ ≤ ε/2 at hcode
    linarith only [hC,hcode,hp]
  change ∃ C : CommonPrivateCode W n (messageCount n 0) M₁ M₂, C.averageError ≤ ε
  rw [messageCount_zero]
  exact ⟨C,hC'⟩

set_option maxHeartbeats 900000 in
/-- Lemma 1(a): exact private-rate pentagon extracted from the frozen
operational JSCC ratio, including the corner and zero-entropy cases. -/
theorem private_rates_mem_capacity (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (h₁' : r₁ ≤ shannonEntropy P.fst) (h₂' : r₂ ≤ shannonEntropy P.snd)
    (hs : r₁+r₂ ≤ shannonEntropy P) :
    let ρ := optimalBcTransmissionRatio P W
    rates 0 (ρ*r₁) (ρ*r₂) ∈ commonPrivateCapacity W := by
  intro ρ
  have hzero : rates 0 0 0 = (0 : Rates) := by
    funext j
    fin_cases j <;> rfl
  by_cases hP : shannonEntropy P = 0
  · have he₁ : r₁ = 0 := by linarith
    have he₂ : r₂ = 0 := by linarith
    simpa [he₁,he₂,hzero] using zero_mem_commonPrivateCapacity W
  have hp : 0 < shannonEntropy P := lt_of_le_of_ne (shannonEntropy_nonneg _) (Ne.symm hP)
  have hnonempty : {s : ℝ | IsBcTransmissibleAtRatio P W s}.Nonempty := ⟨0,zero_transmissible P W⟩
  have hbd := bcTransmissibleRates_bddAbove P W hp
  have hρ : 0 ≤ ρ := le_csSup hbd (zero_transmissible P W)
  rcases eq_or_lt_of_le hρ with hz | hpos
  · have hz' : ρ = 0 := hz.symm
    simpa [hz',hzero] using zero_mem_commonPrivateCapacity W
  let f (s : ℝ) := rates 0 (s*r₁) (s*r₂)
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [f,rates] <;> fun_prop
  have hend : ρ ∈ closure (Set.Ioo (0 : ℝ) ρ) := by
    rw [closure_Ioo hpos.ne]
    exact ⟨hρ,le_rfl⟩
  have him := mem_closure_image hf.continuousAt hend
  refine closure_mono (fun r hr => ?_) him
  obtain ⟨s,⟨hs₀,hsρ⟩,rfl⟩ := hr
  obtain ⟨ρ',hBC,hs'⟩ := exists_lt_of_lt_csSup hnonempty hsρ
  have hρ' : 0 < ρ' := hs₀.trans hs'
  have ht (r H : ℝ) (hr₀ : 0 ≤ r) (hr : r ≤ H) : s*r = 0 ∨ s*r < ρ'*H := by
    rcases eq_or_lt_of_le hr₀ with hr' | hr'
    · exact Or.inl (by simp [← hr'])
    · exact Or.inr ((mul_lt_mul_of_pos_right hs' hr').trans_le (mul_le_mul_of_nonneg_left hr hρ'.le))
  have hsum : s*r₁+s*r₂ < ρ'*shannonEntropy P := by
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left hs hs₀.le).trans_lt (mul_lt_mul_of_pos_right hs' hp)
  exact extract_private_interior P W hρ' hBC (mul_nonneg hs₀.le h₁) (mul_nonneg hs₀.le h₂)
    (ht r₁ _ h₁ h₁') (ht r₂ _ h₂ h₂') hsum

/-- The pure-private lower-bound clause of Theorem 1 on the actual
operational trivial separation ratio. -/
theorem private_factor_operational_lower [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hP : 0 < shannonEntropy P) :
    optimalBcTransmissionRatio P W *
      (shannonEntropy P / (shannonEntropy P.fst + shannonEntropy P.snd)) ≤
      trivialSeparationRatio P W := by
  let ρ := optimalBcTransmissionRatio P W
  let H := shannonEntropy P
  let H₁ := shannonEntropy P.fst
  let H₂ := shannonEntropy P.snd
  let a := H / (H₁+H₂)
  have hmi := mutualInfo_nonneg P
  change 0 ≤ H₁+H₂-H at hmi
  have hd : 0 < H₁+H₂ := by linarith
  have ha₀ : 0 ≤ a := div_nonneg hP.le hd.le
  have ha₁ : a ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hρ : 0 ≤ ρ := le_csSup (bcTransmissibleRates_bddAbove P W hP) (zero_transmissible P W)
  have hl₁ : 0 ≤ H₁ := shannonEntropy_nonneg _
  have hl₂ : 0 ≤ H₂ := shannonEntropy_nonneg _
  have hs : a*H₁+a*H₂ ≤ H := by
    rw [← mul_add]
    exact (div_mul_cancel₀ _ hd.ne').le
  have hcap := private_rates_mem_capacity P W (mul_nonneg ha₀ hl₁) (mul_nonneg ha₀ hl₂)
    (mul_le_of_le_one_left hl₁ ha₁) (mul_le_of_le_one_left hl₂ ha₁) hs
  change ρ*a ≤ trivialSeparationRatio P W
  have hf : BddAbove (feasibleRatios (trivialSplitRegion P) (commonPrivateCapacity W)) :=
    (separationRatios_bddAbove P W hP).mono
      (fun ρ' hρ' => by
        obtain ⟨hρ',r,hr,hc⟩ := hρ'
        exact ⟨hρ',r,trivialSplitRegion_subset_grayWynerRegion P hr,hc⟩)
  apply le_csSup hf
  refine ⟨mul_nonneg hρ ha₀, trivialVertices P 0, trivialVertex_mem_trivialSplitRegion P 0, ?_⟩
  convert hcap using 1
  funext i
  fin_cases i <;> simp [trivialVertices, rates, ρ,H₁,H₂] <;> ring

end PrivateExtraction

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

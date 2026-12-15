import InfoTheory.PaperProofs.MimoIcConstantDofSupport.HullFlag

/-! Filling the interference layers in the converse, including perturbations
of the normalized entropy bounds before taking the limit. -/

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Finset Filter Configuration
open scoped Topology
variable {K M N L : ℕ}

def layerX (p : ℕ → DimensionPair M N) (i : ℕ) : ℝ := (p i).1.val
def layerCost (p : ℕ → DimensionPair M N) (i : ℕ) := edgeSlope (p i) (p (i+1))
def layerWidth (p : ℕ → DimensionPair M N) (i : ℕ) := layerX p (i+1) - layerX p i

/-- The same ordered affine edges used by the configuration flag. -/
structure Layers (K L : ℕ) (p : ℕ → DimensionPair M N) : Prop where
  count : 0 < L
  start : p 0 = origin M N
  finish : (p L).1 = Fin.last M
  increasing : ∀ i < L, (p i).1 < (p (i+1)).1
  graph : ∀ i < L, ∀ x ∈ Set.Icc (layerX p i) (layerX p (i+1)),
    envelope K M N x = (p i).2.val + layerCost p i * (x - layerX p i)
  ordered : ∀ i, i+1 < L → layerCost p i < layerCost p (i+1)

variable {p : ℕ → DimensionPair M N}

theorem Layers.mono (h : Layers K L p) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) :
    layerX p i ≤ layerX p j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.cast_le.mpr (h.increasing j hj).le)

theorem Layers.slope_mono (h : Layers K L p) {i j : ℕ} (hij : i ≤ j) (hj : j < L) :
    layerCost p i ≤ layerCost p j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.ordered j hj).le

theorem Layers.locate (h : Layers K L p) {x : ℝ} (hx : x ∈ Set.Icc 0 (M:ℝ)) :
    ∃ k < L, x ∈ Set.Icc (layerX p k) (layerX p (k+1)) := by
  have h0 : layerX p 0 = 0 := by simp [layerX,h.start,origin]
  have hL : layerX p L = M := by simp [layerX,h.finish]
  have ht : ∃ i, i < L ∧ x ≤ layerX p (i+1) := by
    refine ⟨L-1,by have := h.count; omega,?_⟩
    rw [Nat.sub_add_cancel h.count,hL]
    exact hx.2
  obtain ⟨hk,hu⟩ := Nat.find_spec ht
  refine ⟨Nat.find ht,hk,?_,hu⟩
  by_cases he : Nat.find ht = 0
  · rw [he,h0]; exact hx.1
  · by_contra! hh
    exact Nat.find_min ht (show Nat.find ht - 1 < Nat.find ht by omega)
      ⟨by omega,by rw [Nat.sub_add_cancel (by omega)]; exact hh.le⟩

def filling (p : ℕ → DimensionPair M N) (x : ℝ) (i : ℕ) :=
  min x (layerX p (i+1)) - min x (layerX p i)

theorem Layers.fill (h : Layers K L p) (hK : 2 ≤ K) (hM : 0 < M)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (M:ℝ)) :
    (∀ i < L, filling p x i ∈ Set.Icc 0 (layerWidth p i)) ∧
    (∑ i ∈ range L, filling p x i) = x ∧
    (∑ i ∈ range L, layerCost p i * filling p x i) = envelope K M N x := by
  have h0 : layerX p 0 = 0 := by simp [layerX,h.start,origin]
  have hL : layerX p L = M := by simp [layerX,h.finish]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hh := h.mono (Nat.le_succ i) hi
    refine ⟨sub_nonneg.mpr (min_le_min_left _ hh),?_⟩
    unfold filling layerWidth
    rcases le_total x (layerX p i) with hh'|hh'
    · rw [min_eq_left hh',min_eq_left (hh'.trans hh)]; linarith
    · rw [min_eq_right hh']; linarith [min_le_right x (layerX p (i+1))]
  · unfold filling
    rw [sum_range_sub (fun i => min x (layerX p i)),h0,hL,min_eq_right hx.1,min_eq_left hx.2,sub_zero]
  · let F i := envelope K M N (min x (layerX p i))
    have he (i) (hi : i ∈ range L) : layerCost p i * filling p x i = F (i+1)-F i := by
      have hi' := mem_range.mp hi
      have hh := h.mono (Nat.le_succ i) hi'
      unfold F filling
      rcases le_total x (layerX p i) with hh'|hh'
      · rw [min_eq_left hh',min_eq_left (hh'.trans hh),sub_self,sub_self,mul_zero]
      · rw [min_eq_right hh',h.graph i hi' _ ⟨le_min hh' hh,min_le_right _ _⟩,
          h.graph i hi' _ ⟨le_rfl,hh⟩]
        ring
    rw [sum_congr rfl he,sum_range_sub]
    unfold F
    rw [h0,hL,min_eq_right hx.1,min_eq_left hx.2,
      (envelope_monotone_endpoints (N:=N) hK hM).2.1,sub_zero]

/-- A supporting slope compares the cost of an arbitrary allocation to
the greedy one. The error term allows both endpoints of every box to
move by ε, as happens for the normalized conditional entropies. -/
theorem Layers.support (h : Layers K L p) (hK : 2 ≤ K) (hM : 0 < M)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (M:ℝ)) :
    ∃ s C : ℝ, 0 ≤ s ∧ 0 ≤ C ∧ ∀ (z : ℕ → ℝ) (ε : ℝ), 0 ≤ ε →
      (∀ i < L, -ε ≤ z i ∧ z i ≤ layerWidth p i + ε) →
      envelope K M N x + s*((∑ i ∈ range L, z i)-x) ≤
        (∑ i ∈ range L, layerCost p i*z i) + C*ε := by
  obtain ⟨k,hk,hxk⟩ := h.locate hx
  let s := layerCost p k
  have h0 : layerX p 0 = 0 := by simp [layerX,h.start,origin]
  have hL : layerX p L = M := by simp [layerX,h.finish]
  have hlt : layerX p k < layerX p (k+1) := Nat.cast_lt.mpr (h.increasing k hk)
  have hs : 0 ≤ s := by
    have hlo : (0:ℝ) ≤ layerX p k := h0.symm.trans_le (h.mono (Nat.zero_le _) hk.le)
    have hhi : layerX p (k+1) ≤ M := (h.mono (show k+1 ≤ L from hk) le_rfl).trans_eq hL
    have hh := (envelope_monotone_endpoints (N:=N) hK hM).1
      ⟨hlo,hlt.le.trans hhi⟩ ⟨hlo.trans hlt.le,hhi⟩ hlt.le
    rw [h.graph k hk _ ⟨le_rfl,hlt.le⟩,h.graph k hk _ ⟨hlt.le,le_rfl⟩] at hh
    apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hlt)
    unfold s
    linarith
  refine ⟨s,∑ i ∈ range L, |layerCost p i-s|,hs,by positivity,?_⟩
  intro z ε _ hz
  have hstep (i) (hi : i ∈ range L) :
      (layerCost p i - s)*filling p x i ≤ (layerCost p i-s)*z i + |layerCost p i-s| * ε := by
    have hi' := mem_range.mp hi
    obtain ⟨hlo,hhi⟩ := hz i hi'
    rcases lt_trichotomy i k with hik|hik|hik
    · have hc : layerCost p i ≤ s := h.slope_mono hik.le hk
      have hu := (h.mono (show i+1 ≤ k from hik) hk.le).trans hxk.1
      have hl := (h.mono hik.le hk.le).trans hxk.1
      rw [filling,min_eq_right hu,min_eq_right hl,abs_of_nonpos (sub_nonpos.mpr hc)]
      unfold layerWidth at hhi
      linarith only [mul_le_mul_of_nonpos_left hhi (sub_nonpos.mpr hc)]
    · subst i; simp [s]
    · have hc : s ≤ layerCost p i := h.slope_mono hik.le hi'
      have hl := hxk.2.trans (h.mono (show k+1 ≤ i from hik) hi'.le)
      have hu := hl.trans (h.mono (Nat.le_succ _) hi')
      rw [filling,min_eq_left hu,min_eq_left hl,abs_of_nonneg (sub_nonneg.mpr hc)]
      linarith only [mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hc)]
  have hh := sum_le_sum hstep
  simp only [sub_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
    (h.fill hK hM hx).2.1,(h.fill hK hM hx).2.2] at hh
  linarith only [hh]

theorem Layers.greedy_minimum (h : Layers K L p) (hK : 2 ≤ K) (hM : 0 < M)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (M:ℝ)) :
    IsLeast {y : ℝ | ∃ z : ℕ → ℝ, (∀ i < L, z i ∈ Set.Icc 0 (layerWidth p i)) ∧
      (∑ i ∈ range L, z i) = x ∧ (∑ i ∈ range L, layerCost p i*z i) = y}
      (envelope K M N x) := by
  refine ⟨⟨filling p x,h.fill hK hM hx⟩,?_⟩
  rintro _ ⟨z,hz,he,rfl⟩
  obtain ⟨s,C,_,_,hs⟩ := h.support hK hM hx
  simpa [he] using hs z 0 le_rfl (fun i hi => by simpa using hz i hi)

private theorem remove_slack {x y C : ℝ} (hc : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y+C*ε) : x ≤ y := by
  by_contra! hh
  have h' := h ((x-y)/C/2) (by have := sub_pos.mpr hh; positivity)
  rw [← mul_div_assoc,mul_div_cancel₀ _ hc.ne'] at h'
  linarith

/-- Last step of the converse. The two normalized inequalities and the
entropy box bounds may all have vanishing errors. No limiting choice of
an optimizer or convergence of the individual layers is required. -/
theorem Layers.converse (h : Layers K L p) (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ z : ℕ → ℝ,
      (∀ i < L, -ε ≤ z i ∧ z i ≤ layerWidth p i + ε) ∧
      D ≤ (∑ i ∈ range L, z i)+ε ∧
      D + (∑ i ∈ range L, layerCost p i*z i) ≤ N+ε) :
    D ≤ envelopeDoF K M N := by
  have hd : D ≤ M := by
    apply remove_slack (C:=(L:ℝ)+1) (by positivity)
    intro ε hε
    obtain ⟨z,hz,hu,_⟩ := hb ε hε
    have hi := sum_le_sum (s:=range L) (fun i hi => (hz i (mem_range.mp hi)).2)
    simp only [layerWidth,sum_add_distrib,sum_range_sub,sum_const,card_range,nsmul_eq_mul] at hi
    rw [show layerX p 0 = 0 by simp [layerX,h.start,origin],
      show layerX p L = M by simp [layerX,h.finish]] at hi
    linarith
  obtain ⟨s,C,hs,hC,hcost⟩ := h.support hK hM (x:=D) ⟨hD,hd⟩
  apply (envelope_crossing_bounds hK hM hN).2.2.1.2
  refine ⟨⟨hD,hd⟩,?_⟩
  change D + envelope K M N D ≤ N
  apply remove_slack (C:=C+s+1) (by positivity)
  intro ε hε
  obtain ⟨z,hz,hu,hv⟩ := hb ε hε
  linarith only [hcost z ε hε.le hz,hv,mul_le_mul_of_nonneg_left hu hs]

run_cmd do
  for result in #[``Layers.mono, ``Layers.slope_mono, ``Layers.locate, ``Layers.fill, ``Layers.support, ``Layers.greedy_minimum, ``Layers.converse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof

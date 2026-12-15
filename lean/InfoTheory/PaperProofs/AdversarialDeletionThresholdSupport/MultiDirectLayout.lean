import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiDirectActual

/-! The direct matching of Section IV-B from the actual unit gaps.
Build one ordered partition from the common block data, including unrecorded
blocks and the final remainder. -/

noncomputable section
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation
open Finset

abbrev Piece := ClockDirectPiece

def spanWidth (ps : List Piece) := (ps.map ClockDirectPiece.width).sum

def mass (k S : ℝ) (ps : List Piece) := (ps.map (fun p => p.capacity k S)).sum

def credits (k S : ℝ) : List Piece → List ℕ → ℝ
  | [], _ => 0
  | p::ps, g => p.credit k S (g.take p.width) + credits k S ps (g.drop p.width)

private theorem credits_append (k S : ℝ) (ps qs : List Piece) (g : List ℕ) :
    credits k S (ps++qs) g =
      credits k S ps g + credits k S qs (g.drop (spanWidth ps)) := by
  induction ps generalizing g with
  | nil => simp [spanWidth,credits]
  | cons p ps ih => simp [credits,spanWidth,ih,List.drop_drop,add_assoc]

private theorem repeat_credit (k S : ℝ) (p : Piece) (n : ℕ) (g : List ℕ) :
    credits k S (List.replicate n p) g =
      ∑ i ∈ range n, p.credit k S ((g.drop (i*p.width)).take p.width) := by
  induction n generalizing g with
  | zero => simp [credits]
  | succ n ih =>
    rw [List.replicate_succ,credits,ih,sum_range_succ']
    simp only [List.drop_drop, zero_mul,List.drop_zero,Nat.succ_mul]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.add_comm p.width]

/-- Full block or remainder as seen by the direct matcher. The phase
constructor stores B, the middle interval [a,a+J), cutoff v and phase φ. -/
inductive Region
  | skip (B : ℕ)
  | zero (B : ℕ)
  | phase (B a J v φ : ℕ)

def Region.size : Region → ℕ
  | .skip B | .zero B | .phase B _ _ _ _ => B

def Region.fits (m : ℝ) : Region → Prop
  | .skip _ | .zero _ => True
  | .phase B a J v φ => 0 < v ∧ φ < v ∧ v ≤ J ∧ a+J ≤ B ∧ (J:ℝ) ≤ m*B

def Region.parts : Region → List Piece
  | .skip B => [.uncovered B]
  | .zero B => List.replicate B .zeroScaleUnit
  | .phase B a J v φ =>
      .uncovered (a+φ) :: (List.replicate ((J-φ)/v) (.phaseCell v) ++
        [.uncovered (B - (a+φ+((J-φ)/v)*v))])

/-- The literal truncated-excess field for a block, evaluated on the
remaining suffix of the word at the start of this block. -/
def Region.value (k S : ℝ) (g : List ℕ) : Region → ℝ
  | .skip _ => 0
  | .zero B => S * ((range B).filter fun i => 1 ≤ g.getD i 0).card
  | .phase _ a J v φ =>
      ∑ x ∈ phaseWindowStarts J v φ, min
        (((((g.drop (a+x)).take v).sum - v) : ℕ) : ℝ) (k*v)

theorem region_width {m : ℝ} (R : Region) (hR : R.fits m) :
    spanWidth R.parts = R.size := by
  cases R with
  | skip B => simp [Region.parts,spanWidth,ClockDirectPiece.width,Region.size]
  | zero B => simp [Region.parts,spanWidth,ClockDirectPiece.width,Region.size,List.sum_replicate]
  | phase B a J v φ =>
    obtain ⟨_,hφ,hv,ha,_⟩ := hR
    have := Nat.div_mul_le_self (J-φ) v
    simp [Region.parts,spanWidth,ClockDirectPiece.width,Region.size,List.sum_replicate]
    omega

theorem region_mass {m k : ℝ} (hk : 0 ≤ k) (hmk : 0 ≤ m*k)
    (R : Region) (hR : R.fits m) : mass k (m*k) R.parts ≤ (m*k)*R.size := by
  cases R with
  | skip B =>
    simp only [mass,Region.parts,Region.size,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      ClockDirectPiece.capacity,add_zero]
    positivity
  | zero B =>
    simp [mass,Region.parts,Region.size,ClockDirectPiece.capacity,List.sum_replicate,mul_comm]
  | phase B a J v φ =>
    obtain ⟨hv,hφ,_,_,hJ⟩ := hR
    have h := multiDirect_phase_capacity hv hφ hk hJ
    rw [phaseWindowStarts_eq_map hv hφ] at h
    simpa [mass,Region.parts,Region.size,ClockDirectPiece.capacity,List.sum_replicate] using h

private theorem one_gap (g : List ℕ) (i : ℕ) :
    ((g.drop i).take 1).sum = g.getD i 0 := by
  induction i generalizing g with
  | zero => cases g <;> simp [List.getD]
  | succ i ih => cases g <;> simp [ih]

theorem region_credit (m k : ℝ) (g : List ℕ) (R : Region) (hR : R.fits m) :
    credits k (m*k) R.parts g = R.value k (m*k) g := by
  cases R with
  | skip B => simp [Region.parts,Region.value,credits,ClockDirectPiece.credit]
  | zero B =>
    rw [Region.parts,repeat_credit,Region.value]
    simp only [ClockDirectPiece.credit, ClockDirectPiece.width,mul_one,one_gap]
    rw [← sum_boole,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp_all; omega
  | phase B a J v φ =>
    obtain ⟨hv,hφ,_,_,_⟩ := hR
    rw [Region.parts,credits,credits_append,repeat_credit,Region.value,phaseWindowStarts_eq_map hv hφ,
      sum_map]
    simp only [credits,ClockDirectPiece.credit,ClockDirectPiece.capacity,ClockDirectPiece.width,
      add_zero,zero_add,List.drop_drop,add_assoc]
    rfl


def raw (k S : ℝ) : List Region → List ℕ → ℝ
  | [], _ => 0
  | R::Rs, g => R.value k S g + raw k S Rs (g.drop R.size)

theorem layout {m k : ℝ} (hk : 0 ≤ k) (hmk : 0 ≤ m*k)
    (Rs : List Region) (hr : ∀ R ∈ Rs, R.fits m) :
    let ps := Rs.flatMap Region.parts
    spanWidth ps = (Rs.map Region.size).sum ∧
    mass k (m*k) ps ≤ (m*k)*(Rs.map Region.size).sum ∧
    ∀ g, credits k (m*k) ps g = raw k (m*k) Rs g := by
  induction Rs with
  | nil => simp [spanWidth,mass,credits,raw]
  | cons R Rs ih =>
    have h := hr R (by simp)
    obtain ⟨ha,hb,hc⟩ := ih (fun r hr' => hr r (by simp [hr']))
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    refine ⟨?_,?_,?_⟩
    · simpa [spanWidth] using congrArg₂ Nat.add (region_width R h) ha
    · simpa [mass] using add_le_add (region_mass hk hmk R h) hb
    · intro g
      rw [credits_append,region_credit m k g R h,region_width R h,hc,raw]

private theorem split_word (k S : ℝ) (ps : List Piece) (g : List ℕ)
    (hg : g.length = spanWidth ps) :
    ∃ t : Fin ps.length → List ℕ,
      (∀ i, (t i).length = (ps.get i).width) ∧
      unitGapWord false g = (List.ofFn fun i => unitGapWord false (t i)).flatten ∧
      ∑ i, (ps.get i).credit k S (t i) = credits k S ps g := by
  induction ps generalizing g with
  | nil =>
    have : g = [] := List.length_eq_zero_iff.mp (by simpa [spanWidth] using hg)
    exact ⟨Fin.elim0,by simp [this,unitGapWord,credits]⟩
  | cons p ps ih =>
    have h : g.length = p.width + spanWidth ps := by simpa [spanWidth] using hg
    obtain ⟨t,ht,hw,hc⟩ := ih (g.drop p.width) (by rw [List.length_drop,h]; omega)
    refine ⟨Fin.cons (g.take p.width) t,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp [List.length_take,h]
      | succ i => simpa using ht i
    · rw [List.ofFn_succ,List.flatten_cons]
      simp only [Fin.cons_zero,Fin.cons_succ,← hw]
      simp [unitGapWord,← List.flatMap_append]
    · erw [Fin.sum_univ_succ,credits]
      simp only [Fin.cons_zero,Fin.cons_succ,List.get_cons_zero]
      exact congrArg (_ + ·) hc

/-- Proposition 2. Given the common leading count and the surviving regions
of the signature, no ordered pieces or capacity bound are assumed. The
hypothesis on L evaluates the literal signature formula on each word. -/
theorem direct_from_gaps {j M : ℕ} (hj : 2 ≤ j) (hM : 0 < M)
    (C : Finset (List Bool)) (hC : j ≤ C.card)
    (lead : ℕ) (g : ↥C → List ℕ) (hg : ∀ w, (g w).length = M)
    (hw : ∀ w : ↥C, w.val = List.replicate lead false ++ unitGapWord false (g w))
    {m k r L : ℝ} (hk : 0 ≤ k) (hmk : m*k ∈ Set.Ioc 0 1) (hr : 0 < r)
    (Rs : List Region) (hfit : ∀ R ∈ Rs, R.fits m) (hsize : (Rs.map Region.size).sum = M)
    (hL : ∀ w, raw k (m*k) Rs (g w) = L)
    (hbad : ∀ f : Fin j → ↥C, Function.Injective f →
      ∀ z : List Bool, (∀ i, z.Sublist (f i).val) → (z.length : ℝ)<(1+r)*M) :
    L/M < (m*k)^(1-1/(j : ℝ)) * (r+(j.choose 2 : ℝ)/(C.card : ℝ))^(1/(j : ℝ)) := by
  let ps := Rs.flatMap Region.parts
  obtain ⟨hwidth,hcap,hcredit⟩ := layout hk hmk.1.le Rs hfit
  rw [hsize] at hwidth hcap
  choose t ht hw' hc using fun w => split_word k (m*k) ps (g w) ((hg w).trans hwidth.symm)
  refine multiDirect_signature_bound hj hM C hC ps.get t (List.replicate lead false) ht
    (fun w => by rw [hw w,hw' w]) ?_ hk hmk hr ?_
    (fun w => (hc w).trans ((hcredit (g w)).trans (hL w))) hbad
  · change spanWidth ps = M at hwidth
    simpa [spanWidth,List.map_ofFn,Function.comp_def] using
      (show spanWidth (List.ofFn ps.get) = M by simpa using hwidth)
  · change mass k (m*k) ps ≤ m*k*M at hcap
    simpa [mass,List.map_ofFn,Function.comp_def] using
      (show mass k (m*k) (List.ofFn ps.get) ≤ m*k*M by simpa using hcap)


run_cmd do
  for result in #[``region_width, ``region_mass, ``region_credit, ``layout, ``direct_from_gaps] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

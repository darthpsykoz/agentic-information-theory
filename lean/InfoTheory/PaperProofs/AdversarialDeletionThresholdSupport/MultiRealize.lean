import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiStamp
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiLength

/-! Simultaneous realization of the clock cells from equal signature fields. -/
noncomputable section
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation
open Finset

variable {j B M a J f v φ T b : ℕ} {m k η D : ℝ}

def cellsAt (g : Fin j → List ℕ) (p a J v φ : ℕ) : List (Cell j) :=
  List.ofFn fun i : Fin ((J-φ)/v) =>
    let x := p+(a+(φ+i.val*v))
    ⟨p,x,fun l => (((g l).drop x).take v).sum - v⟩

theorem cells_order (g : Fin j → List ℕ) (p a J v φ : ℕ) :
    (cellsAt g p a J v φ).Pairwise (fun c d => c.x + v ≤ d.x) := by
  rw [cellsAt,List.pairwise_ofFn]
  intro i t h
  have hh := Nat.mul_le_mul_right v (show i.val + 1 ≤ t.val from h)
  rw [Nat.succ_mul] at hh
  dsimp
  omega

theorem cells_credit (g : Fin j → List ℕ) (l : Fin j) (p a J B : ℕ)
    (hv : 0 < v) (hp : φ < v) (k m : ℝ) :
    ((cellsAt g p a J v φ).map (credit l v k)).sum =
      (zone B a J v φ).value k (m*k) ((g l).drop p) := by
  simp only [zone,ite_eq_right hv.ne',Region.value,phaseWindowStarts_eq_map hv hp,sum_map,
    cellsAt,List.map_ofFn,Function.comp_def,Fin.sum_ofFn,sum_range,List.drop_drop,credit]
  rfl

theorem cells_excess (g : Fin j → List ℕ) (l : Fin j) (p a J : ℕ)
    (hv : 0 < v) (hp : φ < v) :
    ((cellsAt g p a J v φ).map (fun c => (c.excess l:ℝ))).sum =
      phaseTotal (array ((g l).drop p)) a J v φ := by
  unfold array
  simp only [phaseTotal,phaseWindowStarts_eq_map hv hp,sum_map,cellsAt,List.map_ofFn,
    Function.comp_def,Fin.sum_ofFn,sum_range,real_window_gain_of_nat,pairNatCellExcess,
    List.drop_drop]
  rfl

def assembled (g : Fin j → List ℕ) (base : List ℕ) (p B f a J : ℕ) (u : BlockRecord) :
    Block j :=
  ⟨p,scaleOf u,cellsAt g p a J (scaleOf u) (phaseOf u),paid u,
    fine (array (base.drop p)) f B, ((base.drop p).take B).sum⟩

def RegularAt (xs : List ℕ) (B a J : ℕ) (m η : ℝ) :=
  ∀ v : ℕ, 0 < v → (v:ℝ) ≤ η*B →
    m*slidingDeficit (array xs) B 1 v - (2*m+3)*η*B -
      2*(1+m)*η*windowZeroCount (array xs) 0 B ≤
        slidingDeficit (fun i => array xs (a+i)) J 1 v

variable {g : Fin j → List ℕ} {base : List ℕ} {p : ℕ} {u : BlockRecord}

theorem assembled_fits (g : Fin j → List ℕ) (base : List ℕ)
    (h : Chosen (base.drop p) B a J η D (scaleOf u) (phaseOf u))
    (hp : p+B ≤ M) (ha : a+J+a = B) (ht : T+b ≤ a) :
    Fits M B T b (assembled g base p B f a J u) := by
  refine ⟨hp,?_,cells_order _ _ _ _ _ _⟩
  intro c hc
  change c ∈ cellsAt g p a J (scaleOf u) (phaseOf u) at hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  have hv : 0 < scaleOf u := by
    by_contra! hz
    have hi : 0 < (J - phaseOf u) / scaleOf u := Nat.zero_lt_of_lt i.isLt
    rw [Nat.eq_zero_of_le_zero hz,Nat.div_zero] at hi
    omega
  have hφ := (h.pos hv).2.1
  have hj := h.fits
  have hi := (Nat.le_div_iff_mul_le hv).mp i.isLt
  rw [Nat.succ_mul] at hi
  simp only [assembled]
  exact ⟨trivial,hv,by omega,by omega⟩

theorem assembled_realized (base : List ℕ) (hl : live u)
    (hg : ∀ l, Stamped ((g l).drop p) B f a J m k η D u) :
    Realized g D B (assembled g base p B f a J u) := by
  constructor
  · intro c hc l
    change c ∈ cellsAt g p a J (scaleOf u) (phaseOf u) at hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    rfl
  · intro h hv hb i
    exact ((hg i).choice hl).cutoff h hv hb

theorem assembled_survivor (hB : 0 < B) (hf : f ∣ B) (ha : a+J ≤ B) (hl : live u)
    (hb : Stamped (base.drop p) B f a J m k η D u)
    (hg : ∀ l, Stamped ((g l).drop p) B f a J m k η D u)
    (hr : ∀ l, RegularAt ((g l).drop p) B a J m η) :
    Survivor m D η k f B (assembled g base p B f a J u) := by
  let v := scaleOf u
  let φ := phaseOf u
  have hv := hb.choice hl
  constructor
  · simp only [assembled,cellsAt,List.length_ofFn]
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le _ _).trans (by omega))
  · intro hz
    change scaleOf u = 0 at hz
    refine ⟨by simp [assembled,hz,cellsAt],fun x => (base.drop p).getD x 0,
      hv.cutoff 1 (by omega) hB,?_⟩
    have he := hb.value
    rw [blockZone,ite_eq_left hl,zone,ite_eq_left hz] at he
    exact he.symm
  · intro hp l
    change 0 < v at hp
    have h := hg l
    have hc := h.choice hl
    obtain ⟨hd,hφ,hmax⟩ := hc.pos hp
    have he := h.value
    rw [blockZone,ite_eq_left hl] at he
    have hm := fields_eq hf (hb.grid.symm.trans h.grid)
    refine ⟨(cells_credit g l p a J B hp hφ k m).trans he,
      array ((g l).drop p),a,J,φ,fun i => by unfold array; positivity,hm.2,?_,
      ha,hc.fits,hd,hr l v hp hc.small.le,hmax,cells_excess g l p a J hp hφ⟩
    unfold array
    rw [windowZeroCount_list,List.drop_zero]
    exact congrArg (Nat.cast (R:=ℝ)) hm.1.symm

run_cmd do
  for result in #[``cells_order, ``cells_credit, ``cells_excess, ``assembled_fits, ``assembled_realized, ``assembled_survivor] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

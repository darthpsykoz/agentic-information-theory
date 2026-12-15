import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiLength
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiFineAccounting
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiClass
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairWordBlocks

/-! Combining the direct match and the single-ended clock on one class. -/
noncomputable section
open Filter Finset
open scoped List Classical
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

variable {j n : ℕ} {m D t r k c η : ℝ}

/-- The local data needed from a shared signature. The direct matching
uses the whole class. The clock needs the cells of just one injective
tuple. No bound on the direct matching, net gain or LCS is assumed. -/
structure ClassLayout (C : Finset (List Bool)) (n j : ℕ) (m D t k η : ℝ) where
  M : ℕ
  B : ℕ
  N : ℕ
  f : ℕ
  lead : ℕ
  tailWidth : ℕ
  tailZeros : ℕ
  gaps : ↥C → List ℕ
  pick : Fin j ↪ ↥C
  pieces : Fin j → List (List Bool)
  grid : Fin N → ℕ → ℕ
  ex : Finset (Fin N)
  ids : List (Fin N)
  block : Fin N → Block j
  regions : List Region
  majority : n ≤ 2*M
  positive : 0 < M
  gapLength : ∀ w, (gaps w).length = M
  expand : ∀ w : ↥C, w.val = List.replicate lead false ++ unitGapWord false (gaps w)
  parts : ∀ i, (pieces i).flatten = (pick i).val
  counts : ∀ i, (pieces i).map tally = allPieces grid f B lead tailWidth tailZeros
  width : 0 < B
  small : (B:ℝ) ≤ η*M
  fineWidth : 0 < f
  fineSmall : (f:ℝ) ≤ η^2*B
  partition : N*B+tailWidth = M
  remainder : (tailWidth:ℝ) ≤ η*M
  exceptional : (ex.card:ℝ)*B ≤ η*M
  distinct : ids.Nodup
  discarded : ∀ i ∉ ex, i ∉ ids → ∃ v : ℕ,
    0 < v ∧ v ≤ B ∧ η*B ≤ v ∧ D*B ≤ slidingDeficit (fun x => (grid i x:ℝ)) B 1 v
  zerosTotal : lead + (∑ i, (block i).z) + tailZeros = n-M
  gridValue : ∀ i ∈ ids, (block i).U = fine (fun x => (grid i x:ℝ)) f B
  surviving : ∀ i ∈ ids, Survivor m D η k f B (block i)
  placement : ∀ I ∈ ids.map block, Fits M B ⌊t*B⌋₊ ⌊m*D*B⌋₊ I
  order : (ids.map block).Pairwise fun I J => I.left+B ≤ J.left
  actual : ∀ I ∈ ids.map block, Realized (fun i => gaps (pick i)) D B I
  valid : ∀ R ∈ regions, R.fits m
  covered : (regions.map Region.size).sum = M
  common : ∀ w, raw k (m*k) regions (gaps w) = ((ids.map block).map Block.L).sum

def HasWord (C : Finset (List Bool)) (j n : ℕ) (r : ℝ) :=
  ∃ S : Finset (List Bool), S ⊆ C ∧ j ≤ S.card ∧ ∃ y : List Bool,
    (1+r)*n/2 ≤ (y.length:ℝ) ∧ ∀ w ∈ S, y <+ w

theorem class_word (hj : 2 ≤ j) (hm : 0 < m) (hm' : m < 1)
    (hD : 0 < D) (ht : 0 < t) (hr : 0 < r) (hs : t+m*D ≤ (1-m)/2)
    (hc : c = 1/(j:ℝ) - lossRate j D t) (hc' : 0 < c)
    (hk : 0 < k) (hk' : k ≤ 1) (hck : c*k = lossRate j D t)
    (hside : D ≤ k*(1-D)) (hη : 0 < η) (hη' : η < 1/2) (hetaD : η < D/4)
    (C : Finset (List Bool)) (hlen : ∀ w ∈ C, w.length = n)
    (a : ClassLayout C n j m D t k η) (hB : 1 < 2*t*a.B)
    (hslack : r ≤ slack j m D t r k c η a.B C.card) :
    HasWord C j n r := by
  let _ : NeZero j := ⟨by omega⟩
  by_contra hno
  have hbad (s : Fin j → ↥C) (hi : Function.Injective s)
      (y : List Bool) (hy : ∀ i, y <+ (s i).val) : (y.length:ℝ) < (1+r)*n/2 := by
    by_contra! hle
    let v := fun i => (s i).val
    have hin : Function.Injective v := Subtype.val_injective.comp hi
    apply hno
    refine ⟨univ.image v,?_,?_,y,hle,?_⟩
    · intro w hw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact (s i).property
    · rw [card_image_of_injective _ hin,card_univ,Fintype.card_fin]
    · intro w hw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact hy i
  have hC : j ≤ C.card := by simpa using Fintype.card_le_of_embedding a.pick
  have hmk : m*k ∈ Set.Ioc 0 1 := ⟨by positivity,
    (mul_le_of_le_one_right hm.le hk').trans hm'.le⟩
  have hd := direct_from_gaps hj a.positive C hC a.lead a.gaps a.gapLength a.expand hk.le
    hmk hr a.regions a.valid a.covered a.common (by
      intro s hi y hy
      have hn : (n:ℝ) ≤ 2*a.M := by exact_mod_cast a.majority
      exact (hbad s hi y hy).trans_le (by
        linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ 1+r by positivity)]))
  have hS : m*D ≤ 1 := by linarith
  obtain ⟨_,hbudget,hres,hres',hnet⟩ := signature_schedule a.majority hr.le
    (fun i => (a.pick i).val) a.pieces a.grid (fun i => hlen _ (a.pick i).property)
    a.parts a.counts (hbad a.pick a.pick.injective) hm.le hD hS hk.le hside
    a.fineWidth a.width hη.le (by linarith) a.fineSmall hetaD a.partition a.remainder
    a.ex a.exceptional a.ids a.distinct a.discarded a.block a.zerosTotal a.gridValue a.surviving
  have hT : ⌊t*a.B⌋₊ ≤ a.M := by
    have h1 : t ≤ 1 := by linarith [mul_pos hm hD]
    have h2 := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) a.B) h1
    have h3 := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) a.M) (show η ≤ 1 by linarith)
    exact_mod_cast (Nat.floor_le (show 0 ≤ t*a.B by positivity)).trans
      (h2.trans (a.small.trans h3))
  obtain ⟨y,hy,hy'⟩ := finite_gain hj hD ht hB a.width a.positive hT hc hc' hk.le hck
    hm'.le hs a.small hbudget (a.ids.map a.block) a.placement a.order (fun _ => a.lead)
    (fun i => a.gaps (a.pick i)) (fun i => a.gapLength _) a.actual
    (hres.trans hres') hnet hd hslack
  have hn : (n:ℝ) ≤ 2*a.M := by exact_mod_cast a.majority
  have hlt := hbad a.pick a.pick.injective y (fun i => by rw [a.expand]; exact hy i)
  linarith only [hlt,hy',mul_le_mul_of_nonneg_left hn (show 0 ≤ 1+r by positivity)]

theorem unorient {C U : Finset (List Bool)} (hU : U ⊆ C) (flip : Bool)
    (hw : HasWord (U.image (pairOrientWord flip)) j n r) : HasWord C j n r := by
  obtain ⟨S,hS,hj,y,hy,hsub⟩ := hw
  have hi : Function.Injective (pairOrientWord flip) :=
    (show Function.LeftInverse (pairOrientWord flip) (pairOrientWord flip) from
      pairOrientWord_involutive flip).injective
  refine ⟨S.image (pairOrientWord flip),?_,by rwa [card_image_of_injective _ hi],
    pairOrientWord flip y,by rwa [pairOrientWord_length],?_⟩
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hS hx)
    rw [pairOrientWord_involutive]
    exact hU hz
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact pairOrientWord_sublist flip (hsub x hx)

/-- Remaining construction problem. Assign records to individual words,
then recover compatible grid, phase and direct-matching data from any
collection with equal records. This predicate contains no LCS conclusion. -/
def Compatible (a₀ n j : ℕ) (m D t k η : ℝ) :=
  ∃ sg : List Bool → Signature,
    (∀ x : List Bool, x.length = n → Recorded n a₀ m η k (sg x)) ∧
    ∀ (s : Signature) (U : Finset (List Bool)), j ≤ U.card →
      (∀ x ∈ U, x.length = n ∧ sg x = s) →
      ∃ a : ClassLayout (U.image (pairOrientWord s.1.1)) n j m D t k η,
        ∃ P : ℕ, n ≤ 2*P ∧ P ≤ 2*n ∧ s.1.2.2.1 ≤ depthLimit a₀ m η P ∧
          P = 2^s.1.2.2.1 * a.B

/-- The parametric conclusion given only the local record construction.
All size, matching and gain estimates are derived here. -/
theorem from_compatible (a₀ : ℕ) (hj : 2 ≤ j) (hm : 0 < m) (hm' : m < 1)
    (hD : 0 < D) (ht : 0 < t) (hr : 0 < r) (hs : t+m*D ≤ (1-m)/2)
    (hc : c = 1/(j:ℝ) - lossRate j D t) (hc' : 0 < c)
    (hk : 0 < k) (hk' : k ≤ 1) (hck : c*k = lossRate j D t)
    (hside : D ≤ k*(1-D))
    (hmaster : (m*k)^(1-1/(j:ℝ)) * r^(1/(j:ℝ)) < m*D - (2*m+2+1/c)*r)
    (hbuild : ∀ ε : ℝ, 0 < ε → ε < m → ε < D/4 → ε < 1/2 →
      ∀ᶠ n : ℕ in atTop, Compatible a₀ n j m D t k ε) :
    ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, ∀ C : Finset (List Bool), (∀ w ∈ C, w.length = n) →
      (2:ℝ)^((Real.logb 2 n)^A) < (C.card:ℝ) → HasWord C j n r := by
  obtain ⟨ε,hε,he₁,he₂,he₃,B₀,K₀,hsl⟩ := eventual_slack hm hD ht hr hc' hmaster
  obtain ⟨L,hL⟩ := exists_nat_gt (1/(2*t))
  refine ⟨2 + depthExponent a₀ m ε + 1,?_⟩
  filter_upwards [hbuild ε hε he₁ he₂ he₃, signature_class a₀ hm hε k (max j K₀),
    width_large a₀ hm hε (max L B₀)] with n hbuild' hclass hwidth C hlen hsize
  obtain ⟨sg,hsg,hlayout⟩ := hbuild'
  obtain ⟨s,_,hsz⟩ := hclass C sg (fun x hx => hsg x (hlen x hx)) hsize
  let U := C.filter fun x => sg x = s
  have hU : U ⊆ C := filter_subset _ _
  have hcard : max j K₀ < U.card := hsz
  obtain ⟨a,P,hP,hP',hd,hb⟩ := hlayout s U ((le_max_left _ _).trans hcard.le)
    (fun x hx => ⟨hlen x (hU hx),(mem_filter.mp hx).2⟩)
  have hB := hwidth P _ a.B hP hP' hd hb
  have hB' : 1 < 2*t*a.B := by
    rw [mul_comm (2*t)]
    exact (div_lt_iff₀ (by positivity : 0 < 2*t)).mp (hL.trans
      (by exact_mod_cast ((le_max_left _ _).trans_lt hB)))
  have hi : Function.Injective (pairOrientWord s.1.1) :=
    (show Function.LeftInverse (pairOrientWord s.1.1) (pairOrientWord s.1.1) from
      pairOrientWord_involutive s.1.1).injective
  apply unorient hU s.1.1
  refine class_word hj hm hm' hD ht hr hs hc hc' hk hk' hck hside hε he₃ he₂ _ ?_ a hB' ?_
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    rw [pairOrientWord_length]
    exact hlen x (hU hx)
  · rw [card_image_of_injective _ hi]
    exact (hsl _ ((le_max_right _ _).trans hB.le) _ ((le_max_right _ _).trans hcard.le)).le

run_cmd do
  for result in #[``class_word, ``unorient, ``from_compatible] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

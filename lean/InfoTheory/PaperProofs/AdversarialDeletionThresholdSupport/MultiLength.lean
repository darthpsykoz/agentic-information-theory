import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiShift
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiDirectLayout
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Finite gain estimate in the proof of the parametric LCS theorem. -/

noncomputable section
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation
open scoped List
variable {j M B T b : ℕ} {D k t : ℝ}

/-- Literal cell excesses and maximality of the scale in each surviving
block, measured on the expanded words' own gap lists. -/
structure Realized (g : Fin j → List ℕ) (D : ℝ) (B : ℕ) (I : Block j) : Prop where
  excess : ∀ c ∈ I.cells, ∀ i, c.excess i = (((g i).drop c.x).take I.v).sum - I.v
  maximal : ∀ h, I.v < h → h ≤ B → ∀ i,
    slidingDeficit (fun n => (((g i).drop I.left).getD n 0 : ℝ)) B 1 h < D*B

theorem scan_cutoff (g : Fin j → List ℕ) (I : Block j) (hI : Realized g D B I)
    (hf : Fits M B T b I) (hk : 0 ≤ k) (l : Fin j)
    (cs : List (Cell j)) (hcs : cs ⊆ I.cells) (d : ℕ) (hd : d ≤ b) :
    ∀ e ∈ scan l I.v k d cs, Cutoff g T B D e := by
  induction cs generalizing d with
  | nil => simp [scan]
  | cons c cs ih =>
    have hc := hcs (List.mem_cons_self ..)
    obtain ⟨hl,_,hx,hr⟩ := hf.cells c hc
    have ht : cs ⊆ I.cells := fun _ hu => hcs (List.mem_cons_of_mem _ hu)
    rw [scan]
    split
    · rename_i h
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · have hp : 0 < c.excess l := by
          exact_mod_cast lt_of_le_of_lt (by positivity : (0:ℝ) ≤ k*I.v) h.1
        have heq := hI.excess c hc l
        simp only [Cutoff,Event.h,hl]
        refine ⟨by omega,by omega,fun i _ => ?_⟩
        have := h.2
        exact (hI.maximal _ (by omega) (by omega) i).le
      · exact ih ht _ (by omega) e he
    · exact ih ht d hd

variable [NeZero j]

theorem schedule_cutoff (g : Fin j → List ℕ) (Is : List (Block j))
    (hI : ∀ I ∈ Is, Realized g D B I) (hf : ∀ I ∈ Is, Fits M B T b I)
    (hk : 0 ≤ k) (a : Fin j → ℕ) :
    ∀ e ∈ schedule k b a Is, Cutoff g T B D e := by
  induction Is generalizing a with
  | nil => simp [schedule]
  | cons I Is ih =>
    rw [schedule]
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact scan_cutoff g I (hI I (by simp)) (hf I (by simp)) hk (leader a)
        _ (by exact fun _ hx => hx) _ le_rfl e he
    · exact ih (fun J hJ => hI J (by simp [hJ])) (fun J hJ => hf J (by simp [hJ])) _ e he

def lossRate (j : ℕ) (D t : ℝ) := ((j:ℝ)-1)*D/t * (if j=2 then 1/2 else 1)

omit [NeZero j] in
theorem floor_rate (hj : 2 ≤ j) (hD : 0 < D) (ht : 0 < t) (hB : 1 < 2*t*B) :
    let T := ⌊t*B⌋₊
    ((j-1:ℕ):ℝ) * (D * B) / ((if j=2 then 2*T+1 else T+1 : ℕ):ℝ) ≤
      lossRate j D t + lossRate j D t / (2*t*B-1) := by
  let T := ⌊t*B⌋₊
  have hT : t*B < (T:ℝ)+1 := Nat.lt_floor_add_one _
  have hpos : 0 < 2*t*B-1 := by linarith
  have h1 : 1 ≤ j := by omega
  dsimp only
  rw [Nat.cast_sub h1,Nat.cast_one]
  by_cases hj2 : j = 2
  · subst j
    norm_num [lossRate]
    have hn : 2*t*B-1 ≤ 2*(T:ℝ)+1 := by linarith
    calc
      _ ≤ D*B / (2*t*B-1) := by gcongr
      _ = _ := by
        apply (div_eq_iff hpos.ne').mpr
        rw [add_mul,div_mul_cancel₀ _ hpos.ne']
        field_simp
        ring
  · simp only [lossRate,ite_eq_right hj2,Nat.cast_add,Nat.cast_one,mul_one]
    have hj' : 0 ≤ (j:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast h1)
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply (div_le_div_iff₀ (by positivity) ht).mpr
    have hh := mul_le_mul_of_nonneg_left hT.le (show 0 ≤ ((j:ℝ)-1)*D by positivity)
    unfold T at hh
    linarith only [hh]

omit [NeZero j] in
theorem net_identity (es : List (Event j)) (ρ c : ℝ)
    (hc : c = 1/(j:ℝ) - ρ) (hk : c*k = ρ) :
    ((es.map Event.s).sum:ℝ) / j - ρ * (es.map Event.h).sum =
      c * (es.map (Event.net k)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Event.h,Event.net]
    have hv := congrArg (fun x : ℝ => x * (e.v:ℝ)) hk
    have hs := congrArg (fun x : ℝ => x * (e.s:ℝ)) hc
    simp only [div_eq_mul_inv] at ih hs ⊢
    linarith only [ih,hv,hs]

/-- Gain in the common word, including the finite rounding term for
the two-word law. The bound applies to shifts of the actual gap lists. -/
theorem length_gain (hj : 2 ≤ j) (hD : 0 < D) (ht : 0 < t) (hB : 1 < 2*t*B)
    (hT : ⌊t*B⌋₊ ≤ M) {c : ℝ} (hc : c = 1/(j:ℝ) - lossRate j D t)
    (hk : 0 ≤ k) (hck : c*k = lossRate j D t)
    (Is : List (Block j)) (hf : ∀ I ∈ Is, Fits M B ⌊t*B⌋₊ b I)
    (ho : Is.Pairwise fun I J => I.left+B ≤ J.left)
    (lead : Fin j → ℕ) (g : Fin j → List ℕ) (hg : ∀ i, (g i).length = M)
    (hI : ∀ I ∈ Is, Realized g D B I)
    (hres : (((schedule k b (fun _ => 0) Is).map Event.h).sum:ℝ) ≤ 2*M) :
    let es := schedule k b (fun _ => 0) Is
    ∃ y : List Bool, (∀ i, y <+ (List.replicate (lead i) false ++ unitGapWord false (g i))) ∧
      (M:ℝ) - t*B - b + c * (es.map (Event.net k)).sum -
        2*lossRate j D t/(2*t*B-1)*M ≤ y.length := by
  let a : Fin j → ℕ := fun _ => 0
  let es := schedule k b a Is
  let T := ⌊t*B⌋₊
  let den := if j=2 then 2*T+1 else T+1
  let ρ := lossRate j D t
  obtain ⟨y,hy,hy'⟩ := shifted_word hj hT hk Is hf ho lead g hg (schedule_cutoff g Is hI hf hk a)
  refine ⟨y,hy,?_⟩
  have hp : 0 ≤ ρ := by
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    unfold ρ lossRate
    split <;> have := sub_nonneg.mpr h1 <;> positivity
  have hρ := div_nonneg hp (sub_nonneg.mpr hB.le)
  let H : ℝ := (es.map Event.h).sum
  have h₁ := mul_le_mul_of_nonneg_right (floor_rate hj hD ht hB) (show 0 ≤ H by unfold H; positivity)
  have h₂ := mul_le_mul_of_nonneg_left hres hρ
  have h₃ := Nat.floor_le (show 0 ≤ t*B by positivity)
  have h₄ := net_identity es ρ c hc hck
  change ((j-1:ℕ):ℝ) * (D*B) / den * H ≤ (ρ+ρ/(2*t*B-1))*H at h₁
  change ρ/(2*t*B-1)*H ≤ _ at h₂
  change (T:ℝ) ≤ t*B at h₃
  change _ - ρ * H = _ at h₄
  change (M:ℝ) - T - b + ((es.map Event.s).sum:ℝ) / j -
    ((j-1:ℕ):ℝ) * (D*B) * H / den ≤ y.length at hy'
  change (M:ℝ) - t*B - b + c * (es.map (Event.net k)).sum -
    2*ρ/(2*t*B-1)*M ≤ y.length
  simp only [div_eq_mul_inv] at hy' h₁ h₂ h₄ ⊢
  linarith only [hy',h₁,h₂,h₃,h₄]

/-- The finite inequality that remains after dividing the gain estimate
by M. We bound the number of full blocks divided by M by 1/B. -/
def slack (j : ℕ) (m D t r k c η : ℝ) (B K : ℕ) :=
  c * (m*D - (2*m+2)*r - (m*k)^(1-1/(j:ℝ)) *
    (r+(j.choose 2 : ℝ)/(K:ℝ))^(1/(j:ℝ))) -
  (c*(2*m*D + 8*m*r/D + 4*m+7) + (1-m)/2)*η -
  c/B - 2*lossRate j D t/(2*t*B-1)

theorem finite_gain {m c η r : ℝ} {K : ℕ} (hj : 2 ≤ j)
    (hD : 0 < D) (ht : 0 < t) (hB : 1 < 2*t*B) (hb : 0 < B) (hM : 0 < M)
    (hT : ⌊t*B⌋₊ ≤ M) (hc : c = 1/(j:ℝ) - lossRate j D t)
    (hpos : 0 < c) (hk : 0 ≤ k) (hck : c*k = lossRate j D t)
    (hm : m ≤ 1) (hts : t + m*D ≤ (1-m)/2) (hη : (B:ℝ) ≤ η*M)
    (hbudget : (b:ℝ) ≤ m*D*B)
    (Is : List (Block j)) (hf : ∀ I ∈ Is, Fits M B ⌊t*B⌋₊ b I)
    (ho : Is.Pairwise fun I J => I.left+B ≤ J.left)
    (lead : Fin j → ℕ) (g : Fin j → List ℕ) (hg : ∀ i, (g i).length = M)
    (hI : ∀ I ∈ Is, Realized g D B I)
    (hres : (((schedule k b (fun _ => 0) Is).map Event.h).sum:ℝ) ≤ 2*M)
    (hnet : (m*D - (2*m+2)*r - (2*m*D + 8*m*r/D + 4*m+7)*η)*M -
      (Is.map Block.L).sum - ((M / B : ℕ) : ℝ) ≤
        ((schedule k b (fun _ => 0) Is).map (Event.net k)).sum)
    (hdirect : (Is.map Block.L).sum/M < (m*k)^(1-1/(j:ℝ)) *
      (r+(j.choose 2 : ℝ)/(K:ℝ))^(1/(j:ℝ)))
    (hslack : r ≤ slack j m D t r k c η B K) :
    ∃ y : List Bool, (∀ i, y <+ (List.replicate (lead i) false ++ unitGapWord false (g i))) ∧
      (1+r)*M < (y.length:ℝ) := by
  obtain ⟨y,hy,hgain⟩ := length_gain hj hD ht hB hT hc hk hck Is hf ho lead g hg hI hres
  refine ⟨y,hy,?_⟩
  have hside := mul_le_mul_of_nonneg_right hts (Nat.cast_nonneg B)
  have hmargin := mul_le_mul_of_nonneg_left hη
    (show 0 ≤ (1-m)/2 by linarith)
  have hnum : ((M / B : ℕ):ℝ) ≤ (M:ℝ) / B := by
    rw [le_div_iff₀ (by positivity : 0 < (B:ℝ))]
    exact_mod_cast Nat.div_mul_le_self M B
  have hfull := mul_lt_mul_of_pos_left
    ((div_lt_iff₀ (by positivity : (0:ℝ) < M)).mp hdirect) hpos
  have hcount := mul_le_mul_of_nonneg_left hnum hpos.le
  have htotal := mul_le_mul_of_nonneg_left hnet hpos.le
  have htarget := mul_le_mul_of_nonneg_right hslack (Nat.cast_nonneg M)
  unfold slack at htarget
  simp only [div_eq_mul_inv] at hgain htarget hcount htotal hfull hmargin hside
  linarith only [hgain,htarget,hcount,htotal,hfull,hbudget,hside,hmargin]

open Filter Topology

omit [NeZero j] in
/-- The master inequality gives a single choice of η and independent
thresholds on the block width and class size. -/
theorem eventual_slack {m c r : ℝ} (hm : 0 < m) (hD : 0 < D)
    (ht : 0 < t) (hr : 0 < r) (hc : 0 < c)
    (hmaster : (m*k)^(1-1/(j:ℝ)) * r^(1/(j:ℝ)) < m*D - (2*m+2+1/c)*r) :
    ∃ η : ℝ, 0 < η ∧ η < m ∧ η < D/4 ∧ η < 1/2 ∧
      ∃ B₀ K₀ : ℕ, ∀ B ≥ B₀, ∀ K ≥ K₀, r < slack j m D t r k c η B K := by
  let P := (m*k)^(1-1/(j:ℝ))
  let C := c*(2*m*D + 8*m*r/D + 4*m+7) + (1-m)/2
  let G := c * (m*D - (2*m+2)*r - P*r^(1/(j:ℝ)))
  have hG : r < G := by
    have hh := mul_lt_mul_of_pos_left hmaster hc
    have hcancel : c*(1/c)*r = r := by field_simp
    unfold G P
    linarith only [hh,hcancel]
  let η := min (min (m/2) (D/8)) (min (1/4) ((G-r)/(2*(|C|+1))))
  have hp : 0 < η := by unfold η; have := sub_pos.mpr hG; positivity
  have hmin : η ≤ min (min (m/2) (D/8)) (min (1/4) ((G-r)/(2*(|C|+1)))) := le_rfl
  simp only [le_min_iff] at hmin
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hmin
  refine ⟨η,hp,by linarith,by linarith,by linarith,?_⟩
  have hgap : r < G - C*η := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(|C|+1))).mp h₄
    linarith only [hh,hG,hp,mul_le_mul_of_nonneg_right (le_abs_self C) hp.le]
  have hB : Tendsto (fun p : ℕ × ℕ => (p.1:ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (show Tendsto Prod.fst atTop atTop from ?_)
    exact tendsto_atTop.2 fun n => (eventually_ge_atTop (n,0)).mono fun _ h => h.1
  have hK : Tendsto (fun p : ℕ × ℕ => (p.2:ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (show Tendsto Prod.snd atTop atTop from ?_)
    exact tendsto_atTop.2 fun n => (eventually_ge_atTop (0,n)).mono fun _ h => h.2
  have hden : Tendsto (fun p : ℕ × ℕ => 2*t*p.1-1) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [(hB.const_mul_atTop (show 0 < 2*t by positivity)).eventually_ge_atTop
      (x+1)] with p hh
    linarith
  have ha := ((hK.const_div_atTop (j.choose 2:ℝ)).const_add r)
  rw [add_zero] at ha
  have hb := (ha.rpow_const (p:=1/(j:ℝ)) (Or.inl hr.ne')).const_mul P
  have hu := (((((hb.const_sub (m*D-(2*m+2)*r)).const_mul c).sub_const (C*η)).sub
    (hB.const_div_atTop c)).sub (hden.const_div_atTop (2*lossRate j D t)))
  rw [sub_zero,sub_zero] at hu
  obtain ⟨⟨B₀,K₀⟩,hh⟩ := eventually_atTop.mp (hu.eventually (Ioi_mem_nhds hgap))
  exact ⟨B₀,K₀,fun B hB' K hK' => hh (B,K) ⟨hB',hK'⟩⟩

run_cmd do
  for result in #[``scan_cutoff, ``schedule_cutoff, ``floor_rate, ``net_identity, ``length_gain, ``finite_gain, ``eventual_slack] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

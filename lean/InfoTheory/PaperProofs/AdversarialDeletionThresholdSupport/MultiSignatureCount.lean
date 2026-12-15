import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiSchedule
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

/-! The single-ended signature count with the real exponent in Lemma 4.
A credit can be recorded by two integer sums and a zero-scale count,
so the proof also works when k and m are real. -/

open Filter
open scoped Topology
noncomputable section
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

variable {α β : Type} {n p q : ℕ} {P : α → Prop} {Q : β → Prop}

/-- A finite alphabet of at most n^p values covers every permitted record. -/
private def Cover (n p : ℕ) (P : α → Prop) :=
  ∃ S : Finset α, S.card ≤ n^p ∧ ∀ a, P a → a ∈ S

private theorem Cover.both (h : Cover n p P) (g : Cover n q Q) :
    Cover n (p+q) (fun a : α × β => P a.1 ∧ Q a.2) := by
  obtain ⟨S,hs,hs'⟩ := h
  obtain ⟨T,ht,ht'⟩ := g
  exact ⟨S ×ˢ T,by rw [Finset.card_product,pow_add]; exact Nat.mul_le_mul hs ht,
    fun a ha => Finset.mem_product.mpr ⟨hs' _ ha.1,ht' _ ha.2⟩⟩

private theorem Cover.map (h : Cover n p P) (f : α → β)
    (hf : ∀ y, Q y → ∃ x, P x ∧ f x = y) : Cover n p Q := by
  classical
  obtain ⟨S,hs,hs'⟩ := h
  refine ⟨S.image f,Finset.card_image_le.trans hs,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hf y hy
  exact Finset.mem_image.mpr ⟨x,hs' _ hx,rfl⟩

private theorem extra (hn : 2 ≤ n) (p : ℕ) : n^p + 1 ≤ n^(p+1) := by
  have hp := pow_pos (show 0 < n by omega) p
  rw [pow_succ]
  have := Nat.mul_le_mul_left (n^p) hn
  omega

private theorem Cover.maybe (h : Cover n p P) (hn : 2 ≤ n) :
    Cover n (p+1) (fun x : Option α => ∀ a ∈ x, P a) := by
  classical
  obtain ⟨S,hs,hs'⟩ := h
  refine ⟨insert none (S.image some),?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right
      (Finset.card_image_le.trans hs) 1).trans (extra hn p))
  · rintro (_|a) ha
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,hs' a (ha a rfl),rfl⟩)

private theorem Cover.rows (h : Cover n p P) (hn : 2 ≤ n) (s : ℕ) :
    Cover n ((p+1)*s) (fun xs : List α => xs.length ≤ s ∧ ∀ x ∈ xs, P x) := by
  induction s with
  | zero => exact ⟨{[]},by simp,fun xs hx => by simpa using hx.1⟩
  | succ s ih =>
    rw [Nat.mul_succ,add_comm,show p+1+(p+1)*s = p+(p+1)*s+1 by omega]
    apply ((h.both ih).maybe hn |>.map (fun o => match o with
      | none => []
      | some (x,xs) => x::xs))
    intro xs
    cases xs with
    | nil => intro hx; exact ⟨none,by simp,rfl⟩
    | cons x xs =>
      intro hx
      refine ⟨some (x,xs),?_,rfl⟩
      simpa [and_left_comm] using hx

private theorem natCover (hn : 2 ≤ n) : Cover n 2 (fun x : ℕ => x ≤ n) := by
  exact ⟨Finset.range (n+1),by simpa using extra hn 1,
    fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le hx)⟩

private theorem bitCover (hn : 2 ≤ n) : Cover n 1 (fun _ : Bool => True) :=
  ⟨Finset.univ,by simpa using hn,fun _ _ => Finset.mem_univ _⟩

/-- Both definitions of the credit recorded at a surviving block. The positive
scale uses actual cell excesses, whose sum is bounded by the total number of
zeros. The zero scale counts positions having a nonempty gap. -/
def CreditField (n : ℕ) (m k : ℝ) (v : ℕ) (L : ℝ) :=
  (v = 0 ∧ ∃ c : ℕ, c ≤ n ∧ L = m*k*c) ∨
  (0 < v ∧ ∃ es : List ℕ, es.sum ≤ n ∧ es.length*v ≤ n ∧
    L = (es.map (fun e : ℕ => min (e:ℝ) (k*v))).sum)

theorem credit_digits (k : ℝ) (v : ℕ) (es : List ℕ) :
    ∃ a b : ℕ, a ≤ es.sum ∧ b ≤ es.length*v ∧
      (es.map (fun e : ℕ => min (e:ℝ) (k*v))).sum = (a:ℝ) + k*b := by
  induction es with
  | nil => exact ⟨0,0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,b,ha,hb,ht⟩ := ih
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul,List.map_cons,ht]
    rcases le_total (x:ℝ) (k*v) with h | h
    · refine ⟨x+a,b,by omega,by omega,?_⟩
      rw [min_eq_left h,Nat.cast_add]
      ring
    · refine ⟨a,b+v,by omega,by omega,?_⟩
      rw [min_eq_right h,Nat.cast_add]
      ring

private theorem creditCover (hn : 2 ≤ n) (m k : ℝ) :
    Cover n 6 (fun L => ∃ v, CreditField n m k v L) := by
  have h := natCover hn
  apply (h.both (h.both h)).map (fun u => (u.1:ℝ) + k*u.2.1 + m*k*u.2.2)
  rintro L ⟨v, h0 | hp⟩
  · obtain ⟨_,c,hc,rfl⟩ := h0
    exact ⟨(0,0,c),by simp [hc]⟩
  · obtain ⟨_,es,hs,hw,rfl⟩ := hp
    obtain ⟨a,b,ha,hb,ht⟩ := credit_digits k v es
    exact ⟨(a,b,0),⟨ha.trans hs,hb.trans hw,Nat.zero_le _⟩,by simp [ht]⟩


/-- The two flags, ordered fine counts and optional survivor fields
(scale, optional phase and real truncated excess). -/
abbrev BlockRecord := Bool × Bool × List ℕ × Option (ℕ × Option ℕ × ℝ)

/-- Majority bit and count, depth, leading and remainder counts, then the
full block records in actual order. -/
abbrev Signature := (Bool × ℕ × ℕ × ℕ × ℕ) × List BlockRecord

def BlockOk (n F : ℕ) (m k : ℝ) (u : BlockRecord) :=
  (u.2.2.1.length ≤ F ∧ ∀ x ∈ u.2.2.1, x ≤ n) ∧
    ∀ w ∈ u.2.2.2, w.1 ≤ n ∧ (∀ x ∈ w.2.1, x ≤ n) ∧ CreditField n m k w.1 w.2.2

private theorem blockCover (hn : 2 ≤ n) (F : ℕ) (m k : ℝ) :
    Cover n (14+3*F) (BlockOk n F m k) := by
  have a := natCover hn
  have b := bitCover hn
  have h := b.both (b.both ((a.rows hn F).both
    ((a.both ((a.maybe hn).both (creditCover hn m k))).maybe hn)))
  rw [show 14+3*F = 1+(1+((2+1)*F+(2+(2+1+6)+1))) by omega]
  apply h.map id
  intro u hu
  refine ⟨u,⟨trivial,trivial,hu.1,?_⟩,rfl⟩
  intro w hw
  obtain ⟨h₁,h₂,h₃⟩ := hu.2 w hw
  exact ⟨h₁,h₂,w.1,h₃⟩

def depthLimit (a₀ : ℕ) (m η : ℝ) (P : ℕ) :=
  ⌈Real.logb 2 (2/η)⌉₊ + a₀ * ⌊(⌈2/η⌉₊ : ℝ) * Real.logb 2 (2 + Real.logb 2 P) / (m*η^3)⌋₊

def depthExponent (a₀ : ℕ) (m η : ℝ) : ℝ := a₀ * (⌈2/η⌉₊ : ℝ) / (m*η^3)

/-- An envelope for all records, permitting arbitrary flag choices and
arbitrary counts within the field ranges. We need no uniqueness of depth
or maximizing phase. P is allowed anywhere up to twice the word length. -/
def Permitted (n a₀ : ℕ) (m η k : ℝ) (s : Signature) : Prop :=
  let d := s.1.2.2.1
  s.1.2.1 ≤ n ∧ s.1.2.2.2.1 ≤ n ∧ s.1.2.2.2.2 ≤ n ∧
  (∃ P : ℕ, 2^d ≤ P ∧ P ≤ 2*n ∧ d ≤ depthLimit a₀ m η P) ∧
  s.2.length ≤ 2^d ∧ ∀ u ∈ s.2, BlockOk n ⌈2/η^2⌉₊ m k u

theorem depth_slots {a₀ P : ℕ} {m η : ℝ} (hm : 0 < m) (hη : 0 < η)
    (hP : 1 ≤ P) (hPn : P ≤ 2*n) :
    (2 : ℝ) ^ depthLimit a₀ m η P ≤
      2 ^ ⌈Real.logb 2 (2/η)⌉₊ * (2 + Real.logb 2 (2*n)) ^ depthExponent a₀ m η := by
  let b := 2 + Real.logb 2 P
  let t := (⌈2/η⌉₊ : ℝ) * Real.logb 2 b / (m*η^3)
  let D := depthExponent a₀ m η
  have hP' : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hb : 1 ≤ b := by
    unfold b
    linarith [Real.logb_nonneg (show (1:ℝ) < 2 by norm_num) hP']
  have ht : 0 ≤ t := div_nonneg
    (mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) hb)) (by positivity)
  have hb' : b ≤ 2 + Real.logb 2 (2*n) := add_le_add_right
    (Real.logb_le_logb_of_le (by norm_num) (zero_lt_one.trans_le hP') (by exact_mod_cast hPn)) _
  have hD : 0 ≤ D := by unfold D depthExponent; positivity
  rw [depthLimit,pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    (2:ℝ) ^ (a₀ * ⌊t⌋₊) = 2 ^ (↑(a₀ * ⌊t⌋₊) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ 2 ^ (Real.logb 2 b * D) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_mul]
      apply (mul_le_mul_of_nonneg_left (Nat.floor_le ht) (Nat.cast_nonneg a₀)).trans_eq
      unfold t D depthExponent
      ring
    _ = b ^ D := by
      rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hb)]
    _ ≤ _ := Real.rpow_le_rpow (zero_le_one.trans hb) hb' hD


private theorem signatureCover {m η k : ℝ} {a₀ : ℕ} (hn : 2 ≤ n)
    (hm : 0 < m) (hη : 0 < η) :
    let F := ⌈2/η^2⌉₊
    let N := ⌊(2:ℝ) ^ ⌈Real.logb 2 (2/η)⌉₊ *
      (2 + Real.logb 2 (2*n)) ^ depthExponent a₀ m η⌋₊
    Cover n (9 + (14+3*F+1)*N) (Permitted n a₀ m η k) := by
  intro F N
  have h := natCover hn
  have hc := ((bitCover hn).both (h.both (h.both (h.both h)))).both
    ((blockCover hn F m k).rows hn N)
  apply hc.map id
  intro s hs
  let d := s.1.2.2.1
  obtain ⟨hM,hg,hr,⟨P,hP,hPn,hd⟩,hlen,hblocks⟩ := hs
  have hpow : 2*n ≤ 2^n := by
    clear * - hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have hd' : d ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hP.trans (hPn.trans hpow))
  refine ⟨s,⟨⟨trivial,hM,hd',hg,hr⟩,?_,hblocks⟩,rfl⟩
  apply Nat.le_floor
  have ht := depth_slots (a₀ := a₀) hm hη ((show 1 ≤ 2^d by exact Nat.one_le_pow _ _ (by decide)).trans hP) hPn
  exact le_trans (by exact_mod_cast hlen.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hd)) ht

/-- Polylogarithmically many slots, with a possibly nonintegral exponent.
The extra two powers absorb the header, the fixed coefficient and log n. -/
private theorem absorb_slots (K D : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (9+C*⌊K*(2+Real.logb 2 (2*n))^D⌋₊) ≤
      (2:ℝ)^((Real.logb 2 n)^(2+D)) := by
  let A : ℝ := 9 + C*K*4^D
  have ht : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),(tendsto_atTop.mp ht) (max 1 A)] with n hn hL
  let L := Real.logb 2 n
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hL₀ := zero_lt_one.trans_le hL₁
  have hLA : A ≤ L := (le_max_right _ _).trans hL
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  let x := 2 + Real.logb 2 (2*n)
  have hx : x = 3 + L := by
    unfold x L
    rw [Real.logb_mul (by norm_num) hn'.ne',Real.logb_self_eq_one (b := 2) (by norm_num)]
    ring
  have hx₀ : 0 ≤ x := by linarith
  have hN : (⌊K*x^D⌋₊ : ℝ) ≤ K * (4^D*L^D) := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hL₀.le]
    exact (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₀ (by linarith) hD) hK)
  have hcount : (↑(9+C*⌊K*x^D⌋₊) : ℝ) * L ≤ L^(2+D) := by
    have h1 := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α := ℝ) C)
    have h2 := Real.one_le_rpow hL₁ hD
    have hc : (↑(9+C*⌊K*x^D⌋₊) : ℝ) ≤ A * L^D := by
      unfold A
      push_cast
      linarith only [h1,h2]
    calc
      _ ≤ L*L^D*L := mul_le_mul_of_nonneg_right
        (hc.trans (mul_le_mul_of_nonneg_right hLA (by positivity))) hL₀.le
      _ = _ := by rw [Real.rpow_add hL₀,Real.rpow_two]; ring
  calc
    _ = (2:ℝ) ^ (↑(9+C*⌊K*x^D⌋₊) * L : ℝ) := by
      rw [mul_comm (↑(9+C*⌊K*x^D⌋₊) : ℝ) L,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      simp [L,x,Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hn']
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hcount

/-- Lemma 4. A single finite set simultaneously covers every choice of
majority bit, padded length, admissible depth, phase and truncation data. -/
theorem signature_count (a₀ : ℕ) {m η : ℝ} (hm : 0 < m) (hη : 0 < η) (k : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset Signature,
      (S.card : ℝ) ≤ (2:ℝ)^((Real.logb 2 n)^(2 + (a₀:ℝ)*⌈2/η⌉₊/(m*η^3))) ∧
      ∀ s, Permitted n a₀ m η k s → s ∈ S := by
  have hD : 0 ≤ depthExponent a₀ m η := by unfold depthExponent; positivity
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    absorb_slots (2 ^ ⌈Real.logb 2 (2/η)⌉₊) _ (by positivity) hD (14+3*⌈2/η^2⌉₊+1)] with n hn ht
  obtain ⟨S,hS,hcov⟩ := signatureCover (a₀ := a₀) (k := k) hn hm hη
  exact ⟨S,le_trans (by exact_mod_cast hS) ht,hcov⟩


/-- Raw fields before any encoding. The lists are counts of zeros in
disjoint fine cells and in disjoint complete phase cells, respectively.
At zero scale, the list is the actual block of B gaps. -/
def RecordedBlock (n B f : ℕ) (m k : ℝ) (u : BlockRecord) : Prop :=
  u.2.2.1.length * f = B ∧ u.2.2.1.sum ≤ n ∧
  ∀ w ∈ u.2.2.2, w.1 ≤ B ∧
    ((w.1 = 0 ∧ w.2.1 = none ∧ ∃ g : List ℕ, g.length = B ∧
      w.2.2 = m*k*(g.filter (fun z => decide (1 ≤ z))).length) ∨
    (0 < w.1 ∧ ∃ φ < w.1, w.2.1 = some φ ∧ ∃ zs : List ℕ,
      zs.sum ≤ n ∧ zs.length*w.1 ≤ B ∧
      w.2.2 = (zs.map (fun z : ℕ => min ((z-w.1 : ℕ):ℝ) (k*w.1))).sum))

/-- Every valid signature has these fields. This allows arbitrary choices
of flags and phases, and even different words for the different cell counts. -/
def Recorded (n a₀ : ℕ) (m η k : ℝ) (s : Signature) : Prop :=
  let M := s.1.2.1
  let d := s.1.2.2.1
  M ≤ n ∧ s.1.2.2.2.1 ≤ n ∧ s.1.2.2.2.2 ≤ n ∧
  ∃ P B f : ℕ, M ≤ P ∧ P ≤ 2*M ∧ P = 2^d * B ∧
    d ≤ depthLimit a₀ m η P ∧ 0 < B ∧ B ≤ M ∧ η^2*B < 2*(f:ℝ) ∧
    s.2.length = M/B ∧ ∀ u ∈ s.2, RecordedBlock n B f m k u

theorem recorded_permitted {a₀ : ℕ} {m η k : ℝ} (hη : 0 < η) (s : Signature)
    (hs : Recorded n a₀ m η k s) : Permitted n a₀ m η k s := by
  obtain ⟨hM,hg,hr,P,B,f,hMP,hP,hPB,hd,hB,hBM,hf,hlen,hblocks⟩ := hs
  have hBn := hBM.trans hM
  have hPB' := hPB.ge
  refine ⟨hM,hg,hr,⟨P,?_,by omega,hd⟩,?_,?_⟩
  · exact le_trans (Nat.le_mul_of_pos_right _ hB) hPB'
  · rw [hlen]
    exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans
      (hMP.trans hPB.le)) hB
  intro u hu
  obtain ⟨hfB,hfs,hfields⟩ := hblocks u hu
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hf' : 0 < (f:ℝ) := by
      have : 0 < η^2 * B := by positivity
      linarith
    have he : (u.2.2.1.length:ℝ)*f = B := by exact_mod_cast hfB
    have hh : (u.2.2.1.length:ℝ) ≤ 2/η^2 := by
      apply (le_div_iff₀ (by positivity : 0 < η^2)).mpr
      apply le_of_mul_le_mul_right _ hf'
      linarith only [hf,congrArg (fun z : ℝ => η^2*z) he]
    exact_mod_cast hh.trans (Nat.le_ceil _)
  · intro x hx
    exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hx).trans hfs
  intro w hw
  obtain ⟨hv,hcase⟩ := hfields w hw
  refine ⟨hv.trans hBn,?_⟩
  rcases hcase with ⟨hz,hφ,g,hg',hL⟩ | ⟨hp,φ,hφ,hphase,zs,hz,hw',hL⟩
  · refine ⟨by simp [hφ],Or.inl ⟨hz,_,?_,hL⟩⟩
    exact (List.length_filter_le _ _).trans (hg'.le.trans hBn)
  · refine ⟨by simpa [hphase] using hφ.le.trans (hv.trans hBn),
      Or.inr ⟨hp,zs.map (fun z => z-w.1),?_,by simpa using hw'.trans hBn,?_⟩⟩
    · apply le_trans _ hz
      clear hL hw' hz
      induction zs with
      | nil => simp
      | cons z zs ih => simp only [List.map_cons,List.sum_cons]; omega
    · simpa [List.map_map,Function.comp_def] using hL

/-- The printed bound on the number of distinct signatures, for every
finite family of actual records, with the exact real-valued A₀. -/
theorem recorded_signature_count (a₀ : ℕ) {m η : ℝ} (hm : 0 < m) (hη : 0 < η) (k : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset Signature,
      (∀ s ∈ S, Recorded n a₀ m η k s) →
      (S.card : ℝ) ≤ (2:ℝ)^((Real.logb 2 n)^(2 + (a₀:ℝ)*⌈2/η⌉₊/(m*η^3))) := by
  filter_upwards [signature_count a₀ hm hη k] with n hn
  obtain ⟨T,ht,hmem⟩ := hn
  intro S hS
  have hsub : S ⊆ T := fun s hs => hmem s (recorded_permitted hη s (hS _ hs))
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ht

run_cmd do
  for result in #[``credit_digits, ``depth_slots, ``signature_count, ``recorded_permitted, ``recorded_signature_count] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation

import InfoTheory.PaperProofs.MimoIcConstantDofSupport.HullFlag
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GenericFeasibility

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Module Configuration Filter Set
open scoped Classical Topology

private theorem uniform_functional {K M N : ℕ} {H : CrossLink K M N}
    {p : DimensionPair M N} {C : Configuration H} {s : ℝ} (hC : C.Uniform p) :
    C.functional s = K * ((p.2.val : ℝ) - s * (p.1.val : ℝ)) := by
  simp [Configuration.functional, Configuration.transmitDim, Configuration.receiveDim,
    hC.1, hC.2, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Two attainable pairs on one supporting line can be placed below a
single uniform largest minimizer. -/
theorem nested_uniform_common_support {K M N : ℕ} (hK : 0 < K)
    (H : CrossLink K M N) (hH : UniversalTuples H)
    (p q : DimensionPair M N) (hp : Attainable K M N p) (hq : Attainable K M N q)
    (s : ℝ)
    (hs : ∀ z : DimensionPair M N, Attainable K M N z →
      (p.2.val : ℝ) - s * p.1.val ≤ (z.2.val : ℝ) - s * z.1.val)
    (he : (p.2.val : ℝ) - s * p.1.val = (q.2.val : ℝ) - s * q.1.val) :
    ∃ (C D : Configuration H) (z : DimensionPair M N),
      C.Uniform p ∧ D.Uniform z ∧ Attainable K M N z ∧ C.Included D ∧
      p.1.val ≤ z.1.val ∧ p.2.val ≤ z.2.val ∧ q.1.val ≤ z.1.val ∧ q.2.val ≤ z.2.val ∧
      (p.2.val : ℝ) - s * p.1.val = (z.2.val : ℝ) - s * z.1.val := by
  obtain ⟨C,hC⟩ := exists_uniform_configuration hp H
  obtain ⟨Q,hQ⟩ := exists_uniform_configuration hq H
  have hCm : C.Minimizes s := uniform_minimizes_of_support hK hH hC hs
  have hQm : Q.Minimizes s := uniform_minimizes_of_support hK hH hQ (by
    intro z hz
    rw [← he]
    exact hs z hz)
  obtain ⟨D,hDm,hDmax⟩ := exists_largest_minimizer H s
  obtain ⟨z,hz,hDz⟩ := largest_minimizer_uniform hK hH hDm hDmax
  have hCD := hDmax C hCm
  have hQD := hDmax Q hQm
  let i : Fin K := ⟨0,hK⟩
  have h1 := Submodule.finrank_mono (hCD.1 i)
  have h2 := Submodule.finrank_mono (hCD.2 i)
  have h3 := Submodule.finrank_mono (hQD.1 i)
  have h4 := Submodule.finrank_mono (hQD.2 i)
  rw [hC.1 i,hDz.1 i] at h1
  rw [hC.2 i,hDz.2 i] at h2
  rw [hQ.1 i,hDz.1 i] at h3
  rw [hQ.2 i,hDz.2 i] at h4
  have hval₁ := hCm D
  have hval₂ := hDm C
  rw [uniform_functional hC,uniform_functional hDz] at hval₁ hval₂
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hv : (p.2.val : ℝ) - s*p.1.val = (z.2.val : ℝ) - s*z.1.val := by
    apply mul_left_cancel₀ hk.ne'
    exact le_antisymm hval₁ hval₂
  exact ⟨C,D,z,hC,hDz,hz,hCD,h1,h2,h3,h4,hv⟩

/-- An interior maximizer of the monotone crossing constraint lies on its boundary. -/
theorem envelopeDoF_crossing_eq {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hint : envelopeDoF K M N < (M : ℝ)) :
    envelopeDoF K M N + envelope K M N (envelopeDoF K M N) = N := by
  let d := envelopeDoF K M N
  let F : ℝ → ℝ := fun x => x + envelope K M N x
  obtain ⟨hcont,_,hgreat,_,_⟩ := envelope_crossing_bounds (K := K) (M := M) (N := N) hK hM hN
  have hd : d ∈ Set.Icc 0 (M : ℝ) := hgreat.1.1
  have hle : F d ≤ N := hgreat.1.2
  change F d = N
  by_contra hne
  have hlt : F d < N := lt_of_le_of_ne hle hne
  have hevent : ∀ᶠ x in 𝓝[Set.Icc 0 (M : ℝ)] d, F x < N :=
    (hcont d hd).eventually (Iio_mem_nhds hlt)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hevent
  let y := d + min δ ((M : ℝ)-d) / 2
  have hdiff : 0 < min δ ((M : ℝ)-d) := lt_min hδ (sub_pos.mpr hint)
  have hy : d < y := by dsimp [y]; linarith
  have hyM : y ≤ M := by dsimp [y]; have := min_le_right δ ((M : ℝ)-d); linarith
  have hyd : dist y d < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy)]
    dsimp [y]
    have := min_le_left δ ((M : ℝ)-d)
    linarith
  have hyF : F y < N := hsub ⟨hyd,⟨hd.1.trans hy.le,hyM⟩⟩
  have := hgreat.2 ⟨⟨hd.1.trans hy.le,hyM⟩,hyF.le⟩
  linarith

private theorem exists_supporting_slope {M x : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 M) f) (hx : x ∈ Set.Ioo 0 M) :
    ∃ s : ℝ, ∀ z ∈ Set.Icc 0 M, f x + s * (z-x) ≤ f z := by
  let S := slope f x '' Set.Ico 0 x
  let s := sSup S
  have hne : S.Nonempty := ⟨slope f x 0, 0, ⟨le_rfl, hx.1⟩, rfl⟩
  have hle (u v : ℝ) (hu : u ∈ Set.Ico 0 x) (hv : v ∈ Set.Icc 0 M) (hxv : x < v) :
      slope f x u ≤ slope f x v :=
    hf.slope_mono ⟨hx.1.le, hx.2.le⟩
      ⟨⟨hu.1, hu.2.le.trans hx.2.le⟩, ne_of_lt hu.2⟩
      ⟨hv, ne_of_gt hxv⟩ (hu.2.le.trans hxv.le)
  have hb : BddAbove S := by
    refine ⟨slope f x M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hle u M hu ⟨hx.1.le.trans hx.2.le, le_rfl⟩ hx.2
  refine ⟨s, fun z hz => ?_⟩
  rcases lt_trichotomy z x with hzx | rfl | hxz
  · have hs : slope f x z ≤ s := le_csSup hb ⟨z, ⟨hz.1, hzx⟩, rfl⟩
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hzx)] at hs
    linarith
  · simp
  · have hs : s ≤ slope f x z := by
      apply csSup_le hne
      rintro _ ⟨u, hu, rfl⟩
      exact hle u z hu hz hxz
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxz)] at hs
    linarith


/-- An affine envelope segment through an interior abscissa has one supporting
line containing both attainable endpoints. -/
theorem envelope_segment_common_support {K M N : ℕ} (hM : 0 < M)
    (p q : DimensionPair M N) (hp : Attainable K M N p) (hq : Attainable K M N q)
    (x : ℝ) (hpx : (p.1.val : ℝ) < x) (hxq : x < q.1.val)
    (hline : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      envelope K M N ((1-t) * p.1.val + t * q.1.val) =
        (1-t) * p.2.val + t * q.2.val) :
    ∃ s : ℝ, (∀ z : DimensionPair M N, Attainable K M N z →
      (p.2.val : ℝ) - s*p.1.val ≤ (z.2.val : ℝ) - s*z.1.val) ∧
      (p.2.val : ℝ) - s*p.1.val = (q.2.val : ℝ) - s*q.1.val := by
  have hxi : x ∈ Set.Ioo (0 : ℝ) M :=
    ⟨(abscissa_in_interval p).1.trans_lt hpx, hxq.trans_le (abscissa_in_interval q).2⟩
  obtain ⟨s,hs⟩ := exists_supporting_slope (envelope_convex (K := K) (N := N) hM) hxi
  let t : ℝ := (x - p.1.val) / ((q.1.val : ℝ) - p.1.val)
  have hpq : (0 : ℝ) < (q.1.val : ℝ) - p.1.val := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hpq
  have ht1 : t < 1 := (div_lt_one hpq).mpr (by linarith)
  have hmix : (1-t)*(p.1.val : ℝ)+t*q.1.val = x := by dsimp [t]; field_simp; ring
  have hfp : envelope K M N p.1.val = p.2.val := by simpa using hline 0 ⟨le_rfl,zero_le_one⟩
  have hfq : envelope K M N q.1.val = q.2.val := by simpa using hline 1 ⟨zero_le_one,le_rfl⟩
  have hpv := hs (p.1.val : ℝ) (abscissa_in_interval p)
  have hqv := hs (q.1.val : ℝ) (abscissa_in_interval q)
  rw [hfp] at hpv
  rw [hfq] at hqv
  have hmid := hline t ⟨ht0.le,ht1.le⟩
  rw [hmix] at hmid
  have hzero : (1-t) * ((p.2.val : ℝ) - (envelope K M N x + s*((p.1.val : ℝ)-x))) +
      t * ((q.2.val : ℝ) - (envelope K M N x + s*((q.1.val : ℝ)-x))) = 0 := by
    nlinarith [hmix,hmid]
  have hpzero : (p.2.val : ℝ) = envelope K M N x + s*((p.1.val : ℝ)-x) := by
    have hprod := mul_nonneg ht0.le (sub_nonneg.mpr hqv)
    have hprod2 := mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hpv)
    have hpge := mul_nonneg (sub_pos.mpr ht1).le (sub_nonneg.mpr hpv)
    have hpz : (1-t) * ((p.2.val : ℝ) - (envelope K M N x + s*((p.1.val : ℝ)-x))) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hpz).resolve_left (sub_pos.mpr ht1).ne')
  have hqzero : (q.2.val : ℝ) = envelope K M N x + s*((q.1.val : ℝ)-x) := by
    rw [hpzero, sub_self, mul_zero, zero_add] at hzero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left ht0.ne')
  refine ⟨s,?_,?_⟩
  · intro z hz
    have hzv := hs (z.1.val : ℝ) (abscissa_in_interval z)
    have hza := envelope_le_attainable hM hz
    rw [hpzero]
    linarith
  · rw [hpzero,hqzero]
    ring

/-- Reparametrize a crossing of a supported segment against a farther
endpoint on the same supporting line. -/
theorem supported_nested_crossing (px py qx qy zx zy d N s : ℝ)
    (hpd : px < d) (hdq : d < qx) (hqz : qx ≤ zx)
    (heq : py - s*px = qy - s*qx)
    (hez : py - s*px = zy - s*zx)
    (hdcross : N = d + py + s*(d-px)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ N-py = px + θ*((zx-px)+(zy-py)) ∧
      d = px + θ*(zx-px) := by
  have hpz : px < zx := hpd.trans (hdq.trans_le hqz)
  have hdz : d < zx := hdq.trans_le hqz
  let θ := (d-px)/(zx-px)
  have hden : 0 < zx-px := sub_pos.mpr hpz
  have ht0 : 0 < θ := div_pos (sub_pos.mpr hpd) hden
  have ht1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
  have htx : θ*(zx-px) = d-px := by dsimp [θ]; exact div_mul_cancel₀ _ hden.ne'
  have hz : zy-py = s*(zx-px) := by nlinarith [hez]
  have hty : θ*(zy-py) = s*(d-px) := by
    rw [hz]
    calc
      _ = s*(θ*(zx-px)) := by ring
      _ = _ := by rw [htx]
  refine ⟨θ,ht0,ht1,?_,?_⟩ <;> nlinarith [hdcross,htx,hty]

private theorem envelope_segment_value {K M N : ℕ} (p q : DimensionPair M N)
    (d s : ℝ) (hpd : (p.1.val : ℝ) < d) (hdq : d < q.1.val)
    (he : (p.2.val : ℝ)-s*p.1.val = (q.2.val : ℝ)-s*q.1.val)
    (hline : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      envelope K M N ((1-t)*p.1.val+t*q.1.val) = (1-t)*p.2.val+t*q.2.val) :
    envelope K M N d = (p.2.val : ℝ)+s*(d-p.1.val) := by
  let t : ℝ := (d-p.1.val)/((q.1.val : ℝ)-p.1.val)
  have hd : 0 < (q.1.val : ℝ)-p.1.val := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have htx : t*((q.1.val : ℝ)-p.1.val) = d-p.1.val := by dsimp [t]; exact div_mul_cancel₀ _ hd.ne'
  have hmix : (1-t)*(p.1.val : ℝ)+t*q.1.val = d := by nlinarith
  have hy : (q.2.val : ℝ)-p.2.val = s*((q.1.val : ℝ)-p.1.val) := by nlinarith [he]
  have hh := hline t ⟨ht0,ht1⟩
  rw [hmix] at hh
  calc
    _ = (p.2.val : ℝ)+t*((q.2.val : ℝ)-p.2.val) := by rw [hh]; ring
    _ = (p.2.val : ℝ)+s*(t*((q.1.val : ℝ)-p.1.val)) := by rw [hy]; ring
    _ = _ := by rw [htx]

/-- The envelope crossing is an attainable vertex or a nested supported edge. -/
theorem envelope_crossing_dichotomy {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (Hc : CrossArray K M N) (hgeneric : crossMaps Hc ∉ exceptionalCrossLinks K M N) :
    (∃ p : DimensionPair M N, Attainable K M N p ∧
      (p.1.val : ℝ) = envelopeDoF K M N ∧ p.1.val + p.2.val ≤ N) ∨
    ∃ (C D : Configuration (crossMaps Hc)) (p z : DimensionPair M N) (θ : ℝ),
      C.Uniform p ∧ D.Uniform z ∧ C.Included D ∧
      p.1.val < z.1.val ∧ p.2.val ≤ z.2.val ∧ 0 < θ ∧ θ < 1 ∧
      ((N - p.2.val : ℕ) : ℝ) = (p.1.val : ℝ) + θ *
        (((z.1.val - p.1.val : ℕ) : ℝ) + ((z.2.val - p.2.val : ℕ) : ℝ)) ∧
      envelopeDoF K M N = (p.1.val : ℝ) + θ * ((z.1.val - p.1.val : ℕ) : ℝ) := by
  let d := envelopeDoF K M N
  let F : ℝ → ℝ := fun x => x + envelope K M N x
  obtain ⟨_,hstrict,hgreat,_,_⟩ := envelope_crossing_bounds (K := K) (M := M) (N := N) hK hM hN
  have hd : d ∈ Icc 0 (M : ℝ) := hgreat.1.1
  have hdF : F d ≤ N := hgreat.1.2
  obtain ⟨p,q,hp,hq,hpd,hdq,hline⟩ := envelope_piecewise_linear (K := K) (N := N) hK hM hd
  have hfp : envelope K M N p.1.val = p.2.val := by simpa using hline 0 ⟨le_rfl,zero_le_one⟩
  have hfq : envelope K M N q.1.val = q.2.val := by simpa using hline 1 ⟨zero_le_one,le_rfl⟩
  by_cases hpd' : (p.1.val : ℝ) = d
  · left
    refine ⟨p,hp,hpd',?_⟩
    have hh : (p.1.val : ℝ) + p.2.val ≤ N := by simpa [F,← hpd',hfp] using hdF
    exact_mod_cast hh
  by_cases hdq' : d = (q.1.val : ℝ)
  · left
    refine ⟨q,hq,hdq'.symm,?_⟩
    have hh : (q.1.val : ℝ) + q.2.val ≤ N := by simpa [F,hdq',hfq] using hdF
    exact_mod_cast hh
  have hpdlt : (p.1.val : ℝ) < d := lt_of_le_of_ne hpd hpd'
  have hdqlt : d < (q.1.val : ℝ) := lt_of_le_of_ne hdq hdq'
  have hdM : d < (M : ℝ) := hdqlt.trans_le (abscissa_in_interval q).2
  have hcross : F d = N := envelopeDoF_crossing_eq hK hM hN hdM
  have hFplt : (p.1.val : ℝ) + p.2.val < N := by
    have hh := hstrict (abscissa_in_interval p) hd hpdlt
    simpa [F,hfp,hcross] using hh
  obtain ⟨s,hs,he⟩ := envelope_segment_common_support hM p q hp hq d hpdlt hdqlt hline
  obtain ⟨C,D,z,hCp,hDz,hz,hCD,hpzx,hpzy,hqzx,hqzy,hez⟩ :=
    nested_uniform_common_support (by omega) (crossMaps Hc)
      (universalTuples_of_not_mem_exceptional hgeneric) p q hp hq s hs he
  have hqzxR : (q.1.val : ℝ) ≤ z.1.val := by exact_mod_cast hqzx
  have hpz : (p.1.val : ℝ) < z.1.val := hpdlt.trans (hdqlt.trans_le hqzxR)
  have hpzNat : p.1.val < z.1.val := by exact_mod_cast hpz
  have hed := envelope_segment_value p q d s hpdlt hdqlt he hline
  have hdcross : (N : ℝ) = d + p.2.val + s*(d-p.1.val) := by dsimp [F] at hcross; linarith
  obtain ⟨θ,hθ0,hθ1,hθsum,hθx⟩ := supported_nested_crossing p.1.val p.2.val q.1.val q.2.val
    z.1.val z.2.val d N s hpdlt hdqlt hqzxR he hez hdcross
  have hbN : p.2.val ≤ N := by
    have hh : (p.2.val : ℝ) < N := by linarith [hFplt, (abscissa_in_interval p).1]
    exact_mod_cast hh.le
  have hxsub : ((z.1.val-p.1.val : ℕ) : ℝ) = (z.1.val : ℝ)-p.1.val := by simp [Nat.cast_sub hpzx]
  have hysub : ((z.2.val-p.2.val : ℕ) : ℝ) = (z.2.val : ℝ)-p.2.val := by simp [Nat.cast_sub hpzy]
  have hnsub : ((N-p.2.val : ℕ) : ℝ) = (N : ℝ)-p.2.val := by simp [Nat.cast_sub hbN]
  right
  refine ⟨C,D,p,z,θ,hCp,hDz,hCD,hpzNat,hpzy,hθ0,hθ1,?_,?_⟩
  · simpa only [hnsub,hxsub,hysub] using hθsum
  · simpa only [hxsub] using hθx

open Lean in
run_cmd do
  for decl in #[``nested_uniform_common_support, ``envelopeDoF_crossing_eq, ``envelope_segment_common_support, ``supported_nested_crossing, ``envelope_crossing_dichotomy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof

import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Exact Bernstein certificate for the polynomial in the reverse EPI proof. -/

open Finset BigOperators

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

noncomputable def laplaceScale (r : ℝ) : ℝ := (r + 2) / 3

noncomputable def collisionFactor (x : ℝ) : ℝ := 1 - x ^ 2 / 9

noncomputable def correctedCollision (x : ℝ) : ℝ := (1 - x) * collisionFactor x

noncomputable def numeratorA (r x : ℝ) : ℝ := r ^ 2 + collisionFactor x ^ 2

noncomputable def numeratorB (r x : ℝ) : ℝ := 2 * laplaceScale r ^ 2 * collisionFactor x ^ 2

/-- The scalar polynomial `P(y,x)` in the manuscript, with `y = r - 1`. -/
noncomputable def scalarPolynomial (y x : ℝ) : ℝ :=
  let r := 1 + y
  let L := laplaceScale r
  let c := correctedCollision x
  let A := numeratorA r x
  let B := numeratorB r x
  (3 * A - B) * L * (r + c) - (A + B) * (r * (r + c) + (1 - L ^ 2) * c)

noncomputable def certificateCutoff : ℝ := 27 / 100

/-- The coefficient table incorporates the binomial factors of the tensor
Bernstein basis. Each table is for the excess above `1/100` on a triangle
(after dividing by `u²`) or above `1/99` on the right rectangle. -/
private def expansion {n m : ℕ} (a : Fin (n+1) → Fin (m+1) → ℚ) (u v : ℝ) : ℝ :=
  ∑ i : Fin (n+1), ∑ j : Fin (m+1),
    (a i j : ℝ) * (u ^ i.val * (1 - u) ^ (n - i.val)) *
      (v ^ j.val * (1 - v) ^ (m - j.val))

private theorem expansion_nonneg {n m : ℕ} {a : Fin (n+1) → Fin (m+1) → ℚ}
    (ha : ∀ i j, 0 ≤ a i j) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : 0 ≤ expansion a u v := by
  unfold expansion
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have : 0 ≤ (a i j : ℝ) := by exact_mod_cast ha i j
  have := sub_nonneg.mpr hu1
  have := sub_nonneg.mpr hv1
  positivity

private def lowerTriangleCoeffs : Fin (9 + 1) → Fin (7 + 1) → ℚ :=
  ![![137/2500, 179/625, 1581/2500, 98/125, 311/500, 213/625, 311/2500, 14/625],
    ![50049/100000, 645129/250000, 2799873/500000, 212481/31250, 2646639/500000, 720873/250000, 532827/500000, 24471/125000],
    ![203026707/100000000, 1032303357/100000000, 2199397347/100000000, 2611057797/100000000, 15922701/800000, 215530011/20000000, 404164881/100000000, 75915351/100000000],
    ![480134949/100000000, 240641921283/10000000000, 251430092343/5000000000, 582475244673/10000000000, 108406355961/2500000000, 233282286891/10000000000, 8904542091/1000000000, 17145071493/10000000000],
    ![729512847/100000000, 180119718999/5000000000, 73746061479153/1000000000000, 83145087385317/1000000000000, 60256199000043/1000000000000, 32197913911647/1000000000000, 251100750807/20000000000, 1242740696391/500000000000],
    ![147704949/20000000, 71826584049/2000000000, 14385856363353/200000000000, 1574187220388421/20000000000000, 1382589333528507/25000000000000, 2934002550269943/100000000000000, 293584794138603/25000000000000, 119940776992539/50000000000000],
    ![99631749/20000000, 5960673429/250000000, 4665198639753/100000000000, 246883913102571/5000000000000, 167302751123235111/5000000000000000, 88081845969377133/5000000000000000, 14566697869932471/2000000000000000, 15416261997009081/10000000000000000],
    ![215900847/100000000, 20329084089/2000000000, 1939756092453/100000000000, 197753499586863/10000000000000, 64175910557646933/5000000000000000, 3351099444213065499/500000000000000000, 22551978485834757/7812500000000000, 127262348176824459/200000000000000000],
    ![54554949/100000000, 12624489099/5000000000, 938129409873/200000000000, 11456490551823/2500000000000, 14109282349319133/5000000000000000, 365106733097175549/250000000000000000, 33149096191586780199/50000000000000000000, 7655620194445230099/50000000000000000000],
    ![6123707/100000000, 2784267083/10000000000, 502461186153/1000000000000, 9348335023061/20000000000000, 1347030537420911/5000000000000000, 69032753842783899/500000000000000000, 3358805320850110399/50000000000000000000, 81855381778695213727/5000000000000000000000]]

set_option maxHeartbeats 1600000 in
private theorem lowerTriangle_expansion (u v : ℝ) :
    scalarPolynomial (certificateCutoff * u) (certificateCutoff * u * v) =
      (u ^ 2 * (1 / 100 + expansion lowerTriangleCoeffs u v)) := by
  simp only [scalarPolynomial, laplaceScale, collisionFactor, correctedCollision, numeratorA,
    numeratorB, certificateCutoff, expansion, lowerTriangleCoeffs, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]
  norm_num
  ring

private theorem lowerTriangle_nonneg {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : 0 ≤ expansion lowerTriangleCoeffs u v :=
  expansion_nonneg (by decide +kernel) hu0 hu1 hv0 hv1

private def upperTriangleCoeffs : Fin (9 + 1) → Fin (4 + 1) → ℚ :=
  ![![137/2500, 61/500, 51/500, 143/2500, 14/625],
    ![121113/250000, 276687/250000, 474309/500000, 52209/100000, 24471/125000],
    ![23778639/12500000, 5570919/1250000, 19565037/5000000, 13241061/6250000, 75915351/100000000],
    ![21773440641/5000000000, 5228160249/500000000, 23493838059/2500000000, 12541438437/2500000000, 17145071493/10000000000],
    ![3202264156041/500000000000, 7876211934609/500000000000, 14482763321067/1000000000000, 11936581749/1562500000, 1242740696391/500000000000],
    ![313783427521593/50000000000000, 790134160323717/50000000000000, 59419163354247/4000000000000, 7759277357769/1000000000000, 119940776992539/50000000000000],
    ![51213455561343/12500000000000, 10557059964577197/1000000000000000, 101415832668985599/10000000000000000, 6570989779424511/1250000000000000, 15416261997009081/10000000000000000],
    ![42960918748779/25000000000000, 4529007077065551/1000000000000000, 4444461015534826497/1000000000000000000, 1145424417342059997/500000000000000000, 127262348176824459/200000000000000000],
    ![2626148348109/6250000000000, 1132208328206871/1000000000000000, 567311260442986647/500000000000000000, 145688490456353397/250000000000000000, 7655620194445230099/50000000000000000000],
    ![2281709205193/50000000000000, 125668580462177/1000000000000000, 128571431154956697/1000000000000000000, 32968148735951197/500000000000000000, 81855381778695213727/5000000000000000000000]]

set_option maxHeartbeats 1600000 in
private theorem upperTriangle_expansion (u v : ℝ) :
    scalarPolynomial (certificateCutoff * u * v) (certificateCutoff * u) =
      (u ^ 2 * (1 / 100 + expansion upperTriangleCoeffs u v)) := by
  simp only [scalarPolynomial, laplaceScale, collisionFactor, correctedCollision, numeratorA,
    numeratorB, certificateCutoff, expansion, upperTriangleCoeffs, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]
  norm_num
  ring

private theorem upperTriangle_nonneg {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : 0 ≤ expansion upperTriangleCoeffs u v :=
  expansion_nonneg (by decide +kernel) hu0 hu1 hv0 hv1

private def rightRectangleCoeffs : Fin (4 + 1) → Fin (7 + 1) → ℚ :=
  ![![605246993/9900000000, 274942441217/990000000000, 16511219143049/33000000000000, 918485167283039/1980000000000000, 131606023204670189/495000000000000000, 2243080876811868667/16500000000000000000, 329021726764160929501/4950000000000000000000, 8053682796090826158973/495000000000000000000000],
    ![15482431/19800000, 40751530847/9900000000, 2962654163639/330000000000, 1034973409910773/99000000000000, 34615544987093231/4950000000000000, 89354293925503481/33000000000000000, 5831304956350457183/9900000000000000000, 62805304272846514559/990000000000000000000],
    ![24182891/7920000, 13754968067/792000000, 1098745636763/26400000000, 430486347144241/7920000000000, 3302164248237379/79200000000000, 247627168025524273/13200000000000000, 18174117295792448119/3960000000000000000, 187943926507337795287/396000000000000000000],
    ![398309/95040, 1165745821/47520000, 19216113569/316800000, 38929278239039/475200000000, 1545790525928677/23760000000000, 4791557531297803/158400000000000, 360211543159626589/47520000000000000, 3722305460013985597/4752000000000000000],
    ![390121/228096, 45312821/4561920, 18404740561/760320000, 7272847075187/228096000000, 276749004318661/11404800000000, 3983496171482387/380160000000000, 261266417763061061/114048000000000000, 2023500556290106853/11404800000000000000]]

set_option maxHeartbeats 1600000 in
private theorem rightRectangle_expansion (u v : ℝ) :
    scalarPolynomial (certificateCutoff + (5 / 4 - certificateCutoff) * u) (certificateCutoff * v) =
      (1 / 99 + expansion rightRectangleCoeffs u v) := by
  simp only [scalarPolynomial, laplaceScale, collisionFactor, correctedCollision, numeratorA,
    numeratorB, certificateCutoff, expansion, rightRectangleCoeffs, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]
  norm_num
  ring

private theorem rightRectangle_nonneg {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : 0 ≤ expansion rightRectangleCoeffs u v :=
  expansion_nonneg (by decide +kernel) hu0 hu1 hv0 hv1


/-- The three quantitative bounds of the manuscript's scalar certificate. -/
theorem scalarPolynomial_bounds {y x : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 5 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ certificateCutoff) :
    (certificateCutoff ≤ y → 1 / 100 < scalarPolynomial y x) ∧
    (y ≤ certificateCutoff →
      (1 / 100) * (max y x / certificateCutoff) ^ 2 ≤ scalarPolynomial y x) := by
  have hk : 0 < certificateCutoff := by norm_num [certificateCutoff]
  constructor
  · intro hy
    let u := (y - certificateCutoff) / (5 / 4 - certificateCutoff)
    let v := x / certificateCutoff
    have hlen : 0 < 5 / 4 - certificateCutoff := by norm_num [certificateCutoff]
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy) hlen.le
    have hu1 : u ≤ 1 := (div_le_one hlen).mpr (by linarith)
    have hv0 : 0 ≤ v := div_nonneg hx0 hk.le
    have hv1 : v ≤ 1 := (div_le_one hk).mpr hx1
    have hey : certificateCutoff + (5 / 4 - certificateCutoff) * u = y := by
      dsimp [u]
      norm_num [certificateCutoff]
      ring
    have hex : certificateCutoff * v = x := by dsimp [v]; field_simp
    have h := rightRectangle_expansion u v
    rw [hey, hex] at h
    linarith [rightRectangle_nonneg hu0 hu1 hv0 hv1]
  · intro hy
    rcases le_total x y with hxy | hyx
    · rw [max_eq_left hxy]
      by_cases hzero : y = 0
      · have hxz : x = 0 := by linarith
        subst y
        subst x
        norm_num [scalarPolynomial, certificateCutoff, laplaceScale, collisionFactor,
          correctedCollision, numeratorA, numeratorB]
      have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hzero)
      let u := y / certificateCutoff
      let v := x / y
      have hu0 : 0 ≤ u := div_nonneg hy0 hk.le
      have hu1 : u ≤ 1 := (div_le_one hk).mpr hy
      have hv0 : 0 ≤ v := div_nonneg hx0 hy0
      have hv1 : v ≤ 1 := (div_le_one hypos).mpr hxy
      have hey : certificateCutoff * u = y := by dsimp [u]; field_simp
      have hex : certificateCutoff * u * v = x := by rw [hey]; dsimp [v]; field_simp
      have h := lowerTriangle_expansion u v
      rw [hex, hey] at h
      change (1 / 100) * u ^ 2 ≤ _
      rw [h]
      nlinarith [mul_nonneg (sq_nonneg u) (lowerTriangle_nonneg hu0 hu1 hv0 hv1)]
    · rw [max_eq_right hyx]
      by_cases hzero : x = 0
      · have hyz : y = 0 := by linarith
        subst y
        subst x
        norm_num [scalarPolynomial, certificateCutoff, laplaceScale, collisionFactor,
          correctedCollision, numeratorA, numeratorB]
      have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hzero)
      let u := x / certificateCutoff
      let v := y / x
      have hu0 : 0 ≤ u := div_nonneg hx0 hk.le
      have hu1 : u ≤ 1 := (div_le_one hk).mpr hx1
      have hv0 : 0 ≤ v := div_nonneg hy0 hx0
      have hv1 : v ≤ 1 := (div_le_one hxpos).mpr hyx
      have hex : certificateCutoff * u = x := by dsimp [u]; field_simp
      have hey : certificateCutoff * u * v = y := by rw [hex]; dsimp [v]; field_simp
      have h := upperTriangle_expansion u v
      rw [hey, hex] at h
      change (1 / 100) * u ^ 2 ≤ _
      rw [h]
      nlinarith [mul_nonneg (sq_nonneg u) (upperTriangle_nonneg hu0 hu1 hv0 hv1)]

@[simp] theorem scalarPolynomial_zero : scalarPolynomial 0 0 = 0 := by
  norm_num [scalarPolynomial, laplaceScale, collisionFactor, correctedCollision,
    numeratorA, numeratorB]

theorem scalarPolynomial_pos {y x : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 5 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ certificateCutoff) (hne : y ≠ 0 ∨ x ≠ 0) :
    0 < scalarPolynomial y x := by
  obtain ⟨large, small⟩ := scalarPolynomial_bounds hy0 hy1 hx0 hx1
  rcases le_total certificateCutoff y with h | h
  · exact (by norm_num : (0 : ℝ) < 1 / 100).trans (large h)
  have hmax : 0 < max y x := by
    rcases hne with hy | hx
    · exact (lt_of_le_of_ne hy0 (Ne.symm hy)).trans_le (le_max_left _ _)
    · exact (lt_of_le_of_ne hx0 (Ne.symm hx)).trans_le (le_max_right _ _)
  have hk : 0 < certificateCutoff := by norm_num [certificateCutoff]
  exact (by positivity : 0 < (1 / 100) * (max y x / certificateCutoff) ^ 2).trans_le (small h)

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

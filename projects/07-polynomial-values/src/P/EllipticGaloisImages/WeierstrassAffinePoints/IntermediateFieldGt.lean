module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.XRepIdentity

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma xLeOne {b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0)
    (h : b * c ≤ c) : b ≤ 1 := by
  have h' := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_assoc, mul_inv_cancel₀ hc, mul_one] at h'

open Classical in
theorem xRepLeOne (hW : ValuationWithZeroMultiplicativeData val W) {P Q : W.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (hxP : 1 < val (P.xRep 0)) (hxQ : val (Q.xRep 0) ≤ 1) :
    val ((P + Q).xRep 0) ≤ 1 := by
  set x := P.xRep 0 with gramSchmidtNormedInProof
  set y := Q.xRep 0 with cardInProof_146
  set a := val x with mvPowerSeriesSlice
  have ha1Impl : 1 ≤ a := hxP.le
  have hya : val y ≤ a := hxQ.trans ha1Impl
  have hyx : val y < val x := hxQ.trans_lt hxP
  have hxy : x ≠ y := fun h => hyx.ne (by rw [h])
  have ha0 : a ≠ 0 := ne_of_gt (zero_lt_one.trans hxP)
  have haaImpl : a ≤ a * a := le_mul_of_one_le_left' ha1Impl
  have hMulIdentity_477 : 1 ≤ a * a := ha1Impl.trans haaImpl
  have h2 : val (2 : K) = 1 := hW.dEqFinsupp
  have h4 : val (4 : K) = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, hW.a₁_eq, hW.a₂_eq]
  have hNormLtOne : W.b₄ = 2 * W.a₄ := by simp [WeierstrassCurve.b₄, hW.a₁_eq, hW.a₃_eq]
  have hNormLtOne_2 : W.b₆ = 4 * W.a₆ := by simp [WeierstrassCurve.b₆, hW.a₃_eq]
  have hNormLtOne_3 : W.b₈ = -W.a₄ ^ 2 := by
    simp [WeierstrassCurve.b₈, hW.a₁_eq, hW.a₂_eq, hW.a₃_eq]
  have hsum : val (x + y) ≤ a := Valuation.map_add_le _ le_rfl hya
  have hprodImpl : val (x * y) ≤ a := by
    rw [map_mul]
    simpa using mul_le_mul' (le_refl a) hxQ
  have hKaehlerDifferentialIdentity_2 : val (2 * W.a₄) ≤ 1 := by rw [map_mul, h2, one_mul]; exact hW.hOneBound_10
  have hMulEqMapMul_4 : val (4 * W.a₆) ≤ 1 := by rw [map_mul, h4, one_mul]; exact hW.hOneBound_9
  have hs : val (corollariesInProof_42 W x y) ≤ a * a := by
    unfold corollariesInProof_42
    rw [hb₂, hNormLtOne, hNormLtOne_2]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
    · rw [map_mul, map_mul, h2, one_mul]
      exact mul_le_mul' hsum hprodImpl
    · simp
    · rw [map_mul]
      exact (mul_le_mul' hKaehlerDifferentialIdentity_2 hsum).trans (by rw [one_mul]; exact haaImpl)
    · exact hMulEqMapMul_4.trans hMulIdentity_477
  have ht : val (corollariesInProof_43 W x y) ≤ a * a := by
    unfold corollariesInProof_43
    rw [hNormLtOne, hNormLtOne_2, hNormLtOne_3]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      exact mul_le_mul' hprodImpl hprodImpl
    · rw [map_mul]
      exact (mul_le_mul' hKaehlerDifferentialIdentity_2 hprodImpl).trans (by rw [one_mul]; exact haaImpl)
    · rw [map_mul]
      exact (mul_le_mul' hMulEqMapMul_4 hsum).trans (by rw [one_mul]; exact haaImpl)
    · rw [Valuation.map_neg, map_pow, sq]
      exact (mul_le_mul' hW.hOneBound_10 hW.hOneBound_10).trans (by rw [one_mul]; exact hMulIdentity_477)
  have hU : val ((x - y) ^ 2) = a * a := by
    rw [map_pow, sq, Valuation.map_sub_eq_of_lt_left _ hyx]
  have hPowLeQ_3 : a * a ≠ 0 := mul_ne_zero ha0 ha0
  obtain ⟨hr₁, hr₂⟩ := xRepIdentity_5 W hP hQ hxy
  set X := (P + Q).xRep 0
  set X' := (P - Q).xRep 0
  have ecInProof_2 : val (X + X') ≤ 1 := by
    refine xLeOne hPowLeQ_3 ?_
    rw [← hU, ← map_mul, hr₁, hU]
    exact hs
  have hMulEqBy_13 : val (X * X') ≤ 1 := by
    refine xLeOne hPowLeQ_3 ?_
    rw [← hU, ← map_mul, hr₂, hU]
    exact ht
  by_contra hX
  rw [not_le] at hX
  by_cases hXe : val X' = val X
  · rw [map_mul, hXe] at hMulEqBy_13
    exact (one_lt_mul'' hX hX).not_ge hMulEqBy_13
  · rw [Valuation.map_add_of_distinct_val _ (Ne.symm hXe)] at ecInProof_2
    exact (hX.trans_le (le_max_left _ _)).not_ge ecInProof_2

open Classical in
theorem XRepCondition_2.intermediateFieldGt (hW : ValuationWithZeroMultiplicativeData val W) {S T : W.toAffine.Point}
    (hS : XRepCondition_2 val S) (hT : XRepCondition_2 val T) :
    XRepCondition_2 val (S - T) := by
  rcases hT with rfl | hT
  · simpa using hS
  have hT0Impl : T ≠ 0 := by
    rintro rfl
    simp at hT
  by_contra hST
  unfold XRepCondition_2 at hST
  push Not at hST
  obtain ⟨hSumNonnegIdentity_10, hXRep_25⟩ := hST
  rcases hS with rfl | hS
  · rw [zero_sub, Affine.Point.xRep_neg] at hXRep_25
    exact hT.not_ge hXRep_25
  · have e : T + (S - T) = S := by abel
    have h := xRepLeOne hW            hT0Impl hSumNonnegIdentity_10 hT hXRep_25
    rw [e] at h
    exact hS.not_ge h

end Corollaries

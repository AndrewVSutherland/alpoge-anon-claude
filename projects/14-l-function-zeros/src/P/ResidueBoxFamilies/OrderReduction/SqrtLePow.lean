module

public import P.ResidueBoxFamilies.OrderReduction.AddIdentity

@[expose] public section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition.MulSelfSqrtSqrtNonnegTheory

theorem logBound_255 {k : ℕ} (hk : 1 ≤ k) {c cN : ℕ} {t h η ϖ ε oneMemPow Θ M m S S' η' endInProof A sqrtInProof_30 a : ℝ}
    (ht : 0 < t) (listHeightLog : 0 ≤ h) (hhk : 16 * h ≤ k * t) (hValueNeZero_16 : 0 ≤ ϖ) (hOneStrictBound_5 : ϖ ≤ 1) (hε0 : 0 ≤ ε)
    (hSubMemPow : ε ≤ 1) (hValueNonneg_107 : 0 ≤ oneMemPow) (hOneBound_65 : oneMemPow ≤ 1) (hValuePos_37 : 0 < η) (hOneBound_22 : η ≤ 1) (hOneStrictBound_2 : 1 ≤ Θ)
    (hbig : 10 ^ 8 * Θ ^ (cN + 1) ≤ Θ ^ c) (hM1 : 1 ≤ M) (hMBound_6 : m ≤ Θ) (hA1 : 1 / 2 ≤ A) (hValueNonneg_71 : 0 ≤ sqrtInProof_30)
    (ha1Impl : 1 ≤ a) (ha2Impl : a ≤ 2) (existsCongr : 0 ≤ η')
    (hlowImpl : k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow)) *
      Real.sqrt M) ≤ η')
    (hbasisInr : endInProof ≤ (k * (t * (Real.sqrt S + (ε + 2 * ϖ + oneMemPow) * Real.sqrt M)) - η') * η' +
      (k * (t * (Real.sqrt S + (ε + 2 * ϖ + oneMemPow) * Real.sqrt M)) - η') ^ 2 / (2 * k))
    (ltTransPolynomialIdentityLt : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') (hle : Real.sqrt S' ≤ Real.sqrt S) (hValuationIdentity_2 : S ≤ m * M)
    (transvectionInProof_6 : k * t * (S - S') / 2 ≤ A * h * sqrtInProof_30 + 2 * h * η * M) :
    Real.log a * endInProof ≤ k * t * (A * h * sqrtInProof_30 * Real.log a) +
      k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow))) / 2 := by
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLamEqLtOfLtOfLe : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hSqrtIdentity_14 : ϖ ≤ Real.sqrt ϖ := xLeSqrt_2 hValueNeZero_16 hOneStrictBound_5
  have heightOneSpectrum_6 : oneMemPow ≤ Real.sqrt oneMemPow := xLeSqrt_2 hValueNonneg_107 hOneBound_65
  have hPowEqBy_152 : η ≤ η ^ (1 / 4 : ℝ) := by
    have e := Real.rpow_le_rpow_of_exponent_ge hValuePos_37 hOneBound_22 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at e
  have hLe_72 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hValuePos_37.le _
  have hSqrtNonnegIdentity_3 := Real.sqrt_nonneg ϖ
  have hso := Real.sqrt_nonneg oneMemPow
  set E := ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow with polynomialAeval_29
  have hE0 : 0 ≤ E := by rw [polynomialAeval_29]; linarith
  have hM0Impl : (0 : ℝ) ≤ M := by linarith
  have hSqrtEqSqrtNonneg_2 := Real.sqrt_nonneg M
  have hMulEqOne_2 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0Impl
  have hSqrtEqMulNonneg_5 : 0 ≤ (ε + 2 * ϖ + oneMemPow) * Real.sqrt M := mul_nonneg (by linarith) hSqrtEqSqrtNonneg_2
  have hPowEqOneLePow_105 : (1 : ℝ) ≤ Θ ^ cN := one_le_pow₀ hOneStrictBound_2
  have hSqrtEqBy_36 : 0 ≤ (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow)) * Real.sqrt M := by
    apply mul_nonneg _ hSqrtEqSqrtNonneg_2
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Θ ^ cN)
      (by linarith : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow)
    linarith
  have hAevalGtElim : 0 ≤ A * h * sqrtInProof_30 + 2 * h * η * M := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ A) listHeightLog) hValueNonneg_71
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) listHeightLog) hValuePos_37.le) hM0Impl
    linarith
  have hSqrtBoundIdentity_3 := sqrtBound_10 hk ht.le hSqrtEqMulNonneg_5 hSqrtEqBy_36 existsCongr hlowImpl hbasisInr ltTransPolynomialIdentityLt hle transvectionInProof_6 hAevalGtElim
  have hSLeMul : Real.sqrt S ≤ Θ * Real.sqrt M := by
    have e1 : Real.sqrt S ≤ Real.sqrt (Θ * M) :=
      Real.sqrt_le_sqrt (le_trans hValuationIdentity_2 (mul_le_mul_of_nonneg_right hMBound_6 hM0Impl))
    rw [Real.sqrt_mul hFrameIdentity_4.le] at e1
    exact le_trans e1 (mul_le_mul_of_nonneg_right (sqrtLeX hOneStrictBound_2) hSqrtEqSqrtNonneg_2)
  have hSqrt : (ε + 2 * ϖ + oneMemPow) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow)) * Real.sqrt M ≤
      3 * Θ ^ cN * Real.sqrt M * E := by
    have i1Impl : Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow) ≤ Θ ^ cN * E :=
      mul_le_mul_of_nonneg_left (by rw [polynomialAeval_29]; linarith) (by linarith)
    have i2Impl := mul_le_mul_of_nonneg_right hPowEqOneLePow_105 hE0
    have i3Impl : ε + 2 * ϖ + oneMemPow + ε ≤ 2 * E := by rw [polynomialAeval_29]; linarith
    have i4Impl : ε + 2 * ϖ + oneMemPow + (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow)) ≤
        3 * Θ ^ cN * E := by linarith
    have powBoundInProof_12 := mul_le_mul_of_nonneg_right i4Impl hSqrtEqSqrtNonneg_2
    linarith
  have hSqrtEqBy_20 : ((ε + 2 * ϖ + oneMemPow) * Real.sqrt M) ^ 2 ≤ 8 * (E * M) := by
    have e : ((ε + 2 * ϖ + oneMemPow) * Real.sqrt M) ^ 2 = (ε + 2 * ϖ + oneMemPow) ^ 2 * M := by
      rw [mul_pow, Real.sq_sqrt hM0Impl]
    rw [e]
    have i0 : 0 ≤ ε + 2 * ϖ + oneMemPow := by linarith
    have i1Impl : ε + 2 * ϖ + oneMemPow ≤ 4 := by linarith
    have i2Impl : ε + 2 * ϖ + oneMemPow ≤ 2 * E := by rw [polynomialAeval_29]; linarith
    have i3Impl := mul_le_mul_of_nonneg_left i1Impl i0
    have i4Impl : (ε + 2 * ϖ + oneMemPow) ^ 2 ≤ 8 * E := by linarith
    have powBoundInProof_12 := mul_le_mul_of_nonneg_right i4Impl hM0Impl
    linarith
  have hG : Real.sqrt S * ((ε + 2 * ϖ + oneMemPow) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow)) * Real.sqrt M) +
      ((ε + 2 * ϖ + oneMemPow) * Real.sqrt M) ^ 2 / 2 ≤ 7 * Θ ^ (cN + 1) * (M * E) := by
    have i1Impl := mul_le_mul hSLeMul hSqrt (add_nonneg hSqrtEqMulNonneg_5 hSqrtEqBy_36) (mul_nonneg hFrameIdentity_4.le hSqrtEqSqrtNonneg_2)
    have e1 : Θ * Real.sqrt M * (3 * Θ ^ cN * Real.sqrt M * E) = 3 * Θ ^ (cN + 1) * (M * E) := by
      calc _ = 3 * (Θ ^ cN * Θ) * (Real.sqrt M * Real.sqrt M) * E := by ring
        _ = _ := by rw [hMulEqOne_2, ← pow_succ]; ring
    have i2Impl := mul_le_mul_of_nonneg_right (one_le_pow₀ hOneStrictBound_2 : (1 : ℝ) ≤ Θ ^ (cN + 1)) (mul_nonneg hM0Impl hE0)
    linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have hLamNeZero : 0 ≤ Real.log a := Real.log_nonneg ha1Impl
  have hLogEqBy_148 : Real.log a ≤ 1 := by
    have e1 := Real.log_le_sub_one_of_pos ha0
    linarith
  generalize differentiableAtInProof_33 : Real.sqrt S * ((ε + 2 * ϖ + oneMemPow) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow)) * Real.sqrt M) +
      ((ε + 2 * ϖ + oneMemPow) * Real.sqrt M) ^ 2 / 2 = G at hSqrtBoundIdentity_3 hG
  have hG0Impl : 0 ≤ G := by
    rw [← differentiableAtInProof_33]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg S) (add_nonneg hSqrtEqMulNonneg_5 hSqrtEqBy_36)) (div_nonneg (sq_nonneg _) (by norm_num))
  have hPowEqSqNonneg_8 : 0 ≤ ((k : ℝ) * t) ^ 2 := sq_nonneg _
  have s1 := mul_le_mul_of_nonneg_left hSqrtBoundIdentity_3 hLamNeZero
  have hMulEqMulNonneg_95 : 0 ≤ 2 * h * η * M := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) listHeightLog) hValuePos_37.le) hM0Impl
  have s2 : Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) ≤
      k * t * (2 * h * η * M) + (k * t) ^ 2 * G :=
    mul_le_of_le_one_left (add_nonneg (mul_nonneg hLamEqLtOfLtOfLe.le hMulEqMulNonneg_95) (mul_nonneg hPowEqSqNonneg_8 hG0Impl)) hLogEqBy_148
  have e1 : Real.log a * (k * t * (A * h * sqrtInProof_30 + 2 * h * η * M) + (k * t) ^ 2 * G) =
      k * t * (A * h * sqrtInProof_30 * Real.log a) + Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) := by
    ring
  have hMulEqMulLeMulOfNonnegLeft_10 : h * η ≤ h * E := mul_le_mul_of_nonneg_left (le_trans hPowEqBy_152 (by rw [polynomialAeval_29]; linarith)) listHeightLog
  have s3Impl : 16 * (2 * h * η * M) ≤ 2 * (k * t) * (E * M) := by
    have f1 := mul_le_mul_of_nonneg_right hMulEqMulLeMulOfNonnegLeft_10 hM0Impl
    have f2 := mul_le_mul_of_nonneg_right hhk (mul_nonneg hE0 hM0Impl)
    linarith
  have s4Impl := mul_le_mul_of_nonneg_left hG hPowEqSqNonneg_8
  have cardGt : 7 * Θ ^ (cN + 1) + 1 / 8 ≤ Θ ^ c / 2 := by
    have e3Impl : (1 : ℝ) ≤ Θ ^ (cN + 1) := one_le_pow₀ hOneStrictBound_2
    linarith
  have synthInstanceCheckSynthOrder := mul_le_mul_of_nonneg_left cardGt (mul_nonneg hPowEqSqNonneg_8 (mul_nonneg hM0Impl hE0))
  have valuationSubringMembership := mul_le_mul_of_nonneg_left s3Impl hLamEqLtOfLtOfLe.le
  linarith

theorem sqrtBound_35 {k : ℕ} (hk : 1 ≤ k) {mvPolynomialBound : ℕ} {t h M Θ w o realInProof_39 ε ϖ T V E : ℝ} (ht : 0 < t)
    (listHeightLog : 0 ≤ h) (hM1 : 1 ≤ M) (hOneStrictBound_2 : 1 ≤ Θ) (zeroLeCardDistinct : (k : ℝ) ≤ t) (hw0 : 0 ≤ w) (hV0 : 0 ≤ V) (hONonneg_2 : 0 ≤ o) (hValueNonneg : 0 ≤ realInProof_39)
    (hov : o + 3 * realInProof_39 ≤ 4 * V) (hTvImpl : 20 / T ≤ 20 * V) (hAddLeMul : ε + 9 * ϖ ≤ 9 * E) (hE0 : 0 ≤ E)
    (hW2Impl : k * Real.sqrt M * w ≤
      Real.sqrt (Θ ^ mvPolynomialBound) * M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V))) :
    k * Real.sqrt M * (t * (o + 3 * realInProof_39) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) ≤
      Θ ^ mvPolynomialBound * (M * (9 * (k * t * E) + 5 * t + Real.sqrt (k * (k * t) * h * ϖ) + 26 * ((k * t + h) * V))) := by
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hM0Impl : (0 : ℝ) ≤ M := by linarith
  have hSqrtEqSqrtNonneg_2 := Real.sqrt_nonneg M
  have hMulEqOne_2 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0Impl
  have hSqrtIdentity_10 : Real.sqrt M ≤ M := sqrtLeX hM1
  have hq1Impl : (1 : ℝ) ≤ Θ ^ mvPolynomialBound := one_le_pow₀ hOneStrictBound_2
  have hLamEqLtOfLtOfLe : (0 : ℝ) ≤ k * t := by positivity
  have hAddEqBy_152 : (k : ℝ) * t * V ≤ (k * t + h) * V := by
    have := mul_nonneg listHeightLog hV0
    have e : ((k : ℝ) * t + h) * V = k * t * V + h * V := by ring
    linarith
  have hMulLeMulIdentity_8 := mul_le_mul hSqrtIdentity_10 hov (by linarith) hM0Impl
  have i1Impl := mul_le_mul_of_nonneg_left hMulLeMulIdentity_8 hLamEqLtOfLtOfLe
  have i2Impl := mul_le_mul zeroLeCardDistinct hSqrtIdentity_10 hSqrtEqSqrtNonneg_2 ht.le
  have i3Impl : (k : ℝ) * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) =
      k * t * M * (ε + 9 * ϖ + 20 / T) := by
    calc _ = k * t * (Real.sqrt M * Real.sqrt M) * (ε + 9 * ϖ + 20 / T) := by ring
      _ = _ := by rw [hMulEqOne_2]
  have i4Impl : ε + 9 * ϖ + 20 / T ≤ 9 * E + 20 * V := by linarith
  have powBoundInProof_12 := mul_le_mul_of_nonneg_left i4Impl (mul_nonneg hLamEqLtOfLtOfLe hM0Impl)
  have powDivisibility := mul_le_mul_of_nonneg_left hAddEqBy_152 hM0Impl
  have e : (k : ℝ) * Real.sqrt M * (t * (o + 3 * realInProof_39) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) =
      k * t * (Real.sqrt M * (o + 3 * realInProof_39)) + 4 * (k * Real.sqrt M) +
        k * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) + k * Real.sqrt M * w + k * Real.sqrt M := by
    ring
  have hsq : Real.sqrt (Θ ^ mvPolynomialBound) ≤ Θ ^ mvPolynomialBound := sqrtLeX hq1Impl
  have hValueNonneg_132 := Real.sqrt_nonneg ((k : ℝ) * (k * t) * h * ϖ)
  have hValueNonneg_147 : 0 ≤ ((k : ℝ) * t + h) * V := mul_nonneg (by positivity) hV0
  have hnn : 0 ≤ M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V)) :=
    mul_nonneg hM0Impl (by linarith)
  have j1Impl := mul_le_mul_of_nonneg_right hsq hnn
  have hToRealEqENNReal_3 : 0 ≤ M * (9 * (k * t * E) + 5 * t + 24 * ((k * t + h) * V)) :=
    mul_nonneg hM0Impl (by have := mul_nonneg hLamEqLtOfLtOfLe hE0; linarith)
  have j2Impl := mul_le_mul_of_nonneg_right hq1Impl hToRealEqENNReal_3
  linarith

theorem sqrtLePow_8 {k : ℕ} (hk : 1 ≤ k) {c mvPolynomialBound : ℕ} {t Θ M R₀ L Y err mvPolynomialIff b w E finitePlaceLeHeight aLeCard : ℝ} (ht : 0 < t)
    (hFrameIdentity_4 : 0 < Θ) (hM0Impl : 0 ≤ M) (hR₀ : 0 ≤ R₀) (hL0Impl : 0 ≤ L) (hY0Impl : 0 ≤ Y) (hw0 : 0 ≤ w)
    (he₁ : Real.sqrt err / mvPolynomialIff ≤ w) (he₂ : err / (mvPolynomialIff * b) ≤ w) (finiteIndexInProof_16 : b ≤ w + 1)
    (hτ : R₀ * k ^ 2 * L ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t)
    (hQ1Impl : k * Real.sqrt M * (Y + w + 1) ≤ Θ ^ mvPolynomialBound * (M * (9 * (k * t * E) + 5 * t + finitePlaceLeHeight + 26 * aLeCard)))
    (hE0 : 0 ≤ E) (hValueNonneg_132 : 0 ≤ finitePlaceLeHeight) (hValueNonneg_147 : 0 ≤ aLeCard) (hbig : 10 ^ 8 * Θ ^ (mvPolynomialBound + 3) ≤ Θ ^ c) :
    12 * R₀ * k ^ 2 * L * (2 * (Y + Real.sqrt err / mvPolynomialIff) + b) + 4 * R₀ * k ^ 2 * L * err / (mvPolynomialIff * b) ≤
      k * t * (Θ ^ c * (M * (k * t * E / 2 + t / 2 + finitePlaceLeHeight + aLeCard))) := by
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLamEqLtOfLtOfLe : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have frameInProof_20 := addIdentity_60 hR₀ hL0Impl hY0Impl hw0 he₁ he₂ finiteIndexInProof_16 hτ
  have hErrIdentity : 4 * R₀ * k ^ 2 * L * err / (mvPolynomialIff * b) = 4 * R₀ * k ^ 2 * L * (err / (mvPolynomialIff * b)) := by ring
  have hMulEqMulNonneg_80 : 0 ≤ (k : ℝ) * t * E := mul_nonneg hLamEqLtOfLtOfLe.le hE0
  have hPolynomialGtAlgebraMap : 0 ≤ M * (k * t * E / 2 + t / 2 + finitePlaceLeHeight + aLeCard) := mul_nonneg hM0Impl (by linarith)
  have hZ1 : 16560 * (M * (9 * (k * t * E) + 5 * t + finitePlaceLeHeight + 26 * aLeCard)) ≤
      10 ^ 8 * (M * (k * t * E / 2 + t / 2 + finitePlaceLeHeight + aLeCard)) := by
    have := mul_nonneg hM0Impl hMulEqMulNonneg_80
    have := mul_nonneg hM0Impl ht.le
    have := mul_nonneg hM0Impl hValueNonneg_132
    have := mul_nonneg hM0Impl hValueNonneg_147
    linarith
  have hQ2Impl := mul_le_mul_of_nonneg_left hZ1 (pow_nonneg hFrameIdentity_4.le (mvPolynomialBound + 3))
  have hPowBound_80 := mul_le_mul_of_nonneg_right hbig hPolynomialGtAlgebraMap
  have hMapSubLeIdentity := mul_le_mul_of_nonneg_left hQ1Impl
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16560) hLamEqLtOfLtOfLe.le) (pow_nonneg hFrameIdentity_4.le 3))
  have eA : 40 * (414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t) * (Y + w + 1) =
      16560 * (k * t) * Θ ^ 3 * (k * Real.sqrt M * (Y + w + 1)) := by ring
  have eB : 16560 * ((k : ℝ) * t) * Θ ^ 3 * (Θ ^ mvPolynomialBound * (M * (9 * (k * t * E) + 5 * t + finitePlaceLeHeight + 26 * aLeCard))) =
      k * t * (Θ ^ (mvPolynomialBound + 3) * (16560 * (M * (9 * (k * t * E) + 5 * t + finitePlaceLeHeight + 26 * aLeCard)))) := by ring
  have hLeFloorIdentity := mul_le_mul_of_nonneg_left hQ2Impl hLamEqLtOfLtOfLe.le
  have hMulLeMulOfNonnegLeftIdentity_37 := mul_le_mul_of_nonneg_left hPowBound_80 hLamEqLtOfLtOfLe.le
  have eCImpl : (k : ℝ) * t * (Θ ^ (mvPolynomialBound + 3) * (10 ^ 8 * (M * (k * t * E / 2 + t / 2 + finitePlaceLeHeight + aLeCard)))) =
      k * t * (10 ^ 8 * Θ ^ (mvPolynomialBound + 3) * (M * (k * t * E / 2 + t / 2 + finitePlaceLeHeight + aLeCard))) := by ring
  rw [hErrIdentity]
  linarith only [frameInProof_20, eA, hMapSubLeIdentity, eB, hLeFloorIdentity, eCImpl, hMulLeMulOfNonnegLeftIdentity_37]

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition.MulSelfSqrtSqrtNonnegTheory

module
public import P.ResidueBoxFamilies.ParameterRegimes.AlgebraMapLenLogEnvData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition.NSideTheory_2
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory ArtinLSeries.FilterExpCondition


theorem algebraMapNonneg_6 (algebraMapInProof : ℕ) (c c₁ Θ T h η M N len ϖ o k t : ℝ)
    (hc₁ : (4 * algebraMapInProof + 20 : ℝ) ≤ c₁) (hc : (1000000 : ℝ) * algebraMapInProof + 1000000 * c₁ + 1000000 ≤ c)
    (hΘ : 10 ^ 9 ≤ Θ) (hT : 10 ^ 5000 ≤ T) (hPowLeT : Θ ^ c ≤ T) (hPowBound_3 : Θ ≤ T) (intermediateFieldInProof_131 : T ≤ h)
    (hTLePow_2 : T ^ 30 ≤ h) (hValueNonneg_21 : 0 < η) (hη : η ≤ Θ ^ (-c)) (hONonneg_2 : 0 ≤ o) (ho : o ≤ Θ ^ (-(c / 243)))
    (hM : 2 ≤ M) (inlInr : 0 ≤ N) (hN : N ≤ 2 * Θ) (hAlgebraMapNeZero : 0 ≤ len) (hl : len ≤ N)
    (hk0Impl : 0 ≤ k) (hk : k ≤ 2 * ((Θ ^ 4) ^ algebraMapInProof * Θ ^ 20)) (hValueNeZero_16 : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-(c / 10)))
    (ht0Impl : 0 ≤ t) (ht : t ≤ 2 * h / Θ ^ (4 * algebraMapInProof + 10))
    (B : ℝ) (hB : B = 2 * h * Θ ^ 10 * (Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + t +
      Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) + (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)))
    (X : ℝ) (hDerivativeIdentity_3 : X = (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) :
    0 ≤ M * (Θ ^ 4) ^ algebraMapInProof * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) ∧
    N * (M * (Θ ^ 4) ^ algebraMapInProof * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X ≤
      h * M / (100 * Θ) ∧
    N * ((Θ ^ 4) ^ algebraMapInProof * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o) + len * o ≤ Θ ^ (-c₁) / 100 ∧
    o ≤ Θ ^ (-c₁) / 100 := by
  have hFrameIdentity_4 : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have hNeDistinct_7 : Θ ≠ 0 := hFrameIdentity_4.ne'
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hPowEqPowPos_2 : (10000 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hSqrt_9 : (360000 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (360000 : ℝ) ≤ 10 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have listHeightLog : 0 < h := lt_of_lt_of_le hT0Impl intermediateFieldInProof_131
  have hh1Impl : (1 : ℝ) ≤ h := le_trans coefficientNormInProof intermediateFieldInProof_131
  have hAlgebraMapLeT : (0 : ℝ) ≤ algebraMapInProof := Nat.cast_nonneg _
  have hM0Impl : 0 ≤ M := by linarith
  have hPowEqRpowNatCast_2 : ∀ n : ℕ, Θ ^ n = Θ ^ (n : ℝ) := fun n => (Real.rpow_natCast Θ n).symm
  have mono : ∀ a b : ℝ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 hab
  have hA : (Θ ^ 4) ^ algebraMapInProof = Θ ^ (4 * (algebraMapInProof : ℝ)) := by
    rw [← pow_mul, hPowEqRpowNatCast_2, Nat.cast_mul, Nat.cast_ofNat]
  have hA0Impl : 0 ≤ (Θ ^ 4) ^ algebraMapInProof := by positivity
  have hP : (Θ ^ 4) ^ algebraMapInProof * Θ ^ 10 = Θ ^ (4 * (algebraMapInProof : ℝ) + 10) := by
    rw [hA, hPowEqRpowNatCast_2 10, ← Real.rpow_add hFrameIdentity_4]; norm_num
  have hu : Θ ^ (-10 : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg hFrameIdentity_4.le, hPowEqRpowNatCast_2 10]; norm_num
  have hu0 : 0 ≤ Θ ^ (-10 : ℝ) := Real.rpow_nonneg hFrameIdentity_4.le _
  have normLeRange_5 : ∀ s y r : ℝ, 0 ≤ s → s ≤ Θ ^ y → 0 ≤ r → s ^ r ≤ Θ ^ (y * r) := by
    intro s y r hs hsy hr
    rw [Real.rpow_mul hFrameIdentity_4.le]
    exact Real.rpow_le_rpow hs hsy hr
  have hSqrtEqBy_17 : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → Real.sqrt s ≤ Θ ^ (y * (1 / 2)) := by
    intro s y hs hsy
    rw [Real.sqrt_eq_rpow]
    exact normLeRange_5 s y _ hs hsy (by norm_num)
  have small : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * algebraMapInProof + 20) →
      Θ ^ (4 * (algebraMapInProof : ℝ) + 10) * s ≤ Θ ^ (-10 : ℝ) := by
    intro s y hs hsy hy
    calc Θ ^ (4 * (algebraMapInProof : ℝ) + 10) * s ≤ Θ ^ (4 * (algebraMapInProof : ℝ) + 10) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg hFrameIdentity_4.le _)
      _ = Θ ^ (4 * (algebraMapInProof : ℝ) + 10 + y) := (Real.rpow_add hFrameIdentity_4 _ _).symm
      _ ≤ Θ ^ (-10 : ℝ) := mono _ _ (by linarith)
  have normBoundInProof_5 : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * algebraMapInProof + c₁ + 10) →
      (Θ ^ 4) ^ algebraMapInProof * s ≤ Θ ^ (-c₁ - 10) := by
    intro s y hs hsy hy
    rw [hA]
    calc Θ ^ (4 * (algebraMapInProof : ℝ)) * s ≤ Θ ^ (4 * (algebraMapInProof : ℝ)) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg hFrameIdentity_4.le _)
      _ = Θ ^ (4 * (algebraMapInProof : ℝ) + y) := (Real.rpow_add hFrameIdentity_4 _ _).symm
      _ ≤ Θ ^ (-c₁ - 10) := mono _ _ (by linarith)
  have hSqrtNonnegIdentity_3 := hSqrtEqBy_17 ϖ _ hValueNeZero_16 hϖ
  have hSubalgebraEqMulNonneg := normLeRange_5 η (-c) (1 / 4) hValueNonneg_21.le hη (by norm_num)
  have hso := hSqrtEqBy_17 o _ hONonneg_2 ho
  have hTs : T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-(c / 300)) := by
    have h1 : Θ ^ (c / 300) ≤ T ^ (1 / 300 : ℝ) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hFrameIdentity_4.le c) hPowLeT (by norm_num : (0 : ℝ) ≤ 1 / 300)
      rwa [← Real.rpow_mul hFrameIdentity_4.le, mul_one_div] at this
    rw [Real.rpow_neg hT0Impl.le, Real.rpow_neg hFrameIdentity_4.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hFrameIdentity_4 _) h1
  have hPowEqRpowNonneg_8 : 0 ≤ T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  have b1Impl : (Θ ^ 4) ^ algebraMapInProof * Θ ^ 10 * Θ ^ (-c₁) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg hFrameIdentity_4.le _) le_rfl (by linarith)
  have b2Impl : (Θ ^ 4) ^ algebraMapInProof * Θ ^ 10 * Real.sqrt ϖ ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) hSqrtNonnegIdentity_3 (by linarith only [hc, hc₁, hAlgebraMapLeT])
  have b3Impl : (Θ ^ 4) ^ algebraMapInProof * Θ ^ 10 * η ^ (1 / 4 : ℝ) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg hValueNonneg_21.le _) hSubalgebraEqMulNonneg (by linarith only [hc, hc₁, hAlgebraMapLeT])
  have b4Impl : (Θ ^ 4) ^ algebraMapInProof * Θ ^ 10 * Real.sqrt o ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) hso (by linarith)
  have phiInProof_2 : (Θ ^ 4) ^ algebraMapInProof * Θ ^ 10 * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ hPowEqRpowNonneg_8 hTs (by linarith)
  have hAlgebraMapEqBy_70 : (Θ ^ 4) ^ algebraMapInProof * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hPowEqRpowNonneg_8) phiInProof_2
    exact le_mul_of_one_le_right hA0Impl (one_le_pow₀ hOneStrictBound_2)
  have pointSubmoduleLePow : (Θ ^ 4) ^ algebraMapInProof * t ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have e : Θ ^ (4 * algebraMapInProof + 10) = (Θ ^ 4) ^ algebraMapInProof * Θ ^ 10 := by ring
    have hADistinct_2 : (Θ ^ 4) ^ algebraMapInProof ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hNeDistinct_7)
    calc (Θ ^ 4) ^ algebraMapInProof * t ≤ (Θ ^ 4) ^ algebraMapInProof * (2 * h / Θ ^ (4 * algebraMapInProof + 10)) :=
          mul_le_mul_of_nonneg_left ht hA0Impl
      _ = 2 * h * Θ ^ (-10 : ℝ) := by
          rw [e, hu]; field_simp
  have hQ : ((Θ ^ 4) ^ algebraMapInProof) ^ 3 * Θ ^ 30 = Θ ^ (12 * (algebraMapInProof : ℝ) + 30) := by
    rw [show ((Θ ^ 4) ^ algebraMapInProof) ^ 3 * Θ ^ 30 = Θ ^ (12 * algebraMapInProof + 30) by ring, hPowEqRpowNatCast_2]; norm_num
  have hAevalEqZero_3 : Θ ^ (12 * (algebraMapInProof : ℝ) + 30) * ϖ ≤ Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ) := by
    rw [← Real.rpow_add hFrameIdentity_4]
    calc Θ ^ (12 * (algebraMapInProof : ℝ) + 30) * ϖ ≤ Θ ^ (12 * (algebraMapInProof : ℝ) + 30) * Θ ^ (-(c / 10)) :=
          mul_le_mul_of_nonneg_left hϖ (Real.rpow_nonneg hFrameIdentity_4.le _)
      _ = Θ ^ (12 * (algebraMapInProof : ℝ) + 30 + -(c / 10)) := (Real.rpow_add hFrameIdentity_4 _ _).symm
      _ ≤ Θ ^ (-10 + -10 : ℝ) := mono _ _ (by linarith)
  have phiInProof : (Θ ^ 4) ^ algebraMapInProof * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have h2u : 0 ≤ 2 * h * Θ ^ (-10 : ℝ) := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) listHeightLog.le) hu0
    have key : ((Θ ^ 4) ^ algebraMapInProof) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by
      have e1 : ((Θ ^ 4) ^ algebraMapInProof) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) =
          2 * h ^ 2 * (((Θ ^ 4) ^ algebraMapInProof) ^ 2 * Θ ^ 10 * k) * ϖ := by ring
      have e2 : ((Θ ^ 4) ^ algebraMapInProof) ^ 2 * Θ ^ 10 * k ≤ 2 * Θ ^ (12 * (algebraMapInProof : ℝ) + 30) := by
        rw [← hQ]
        calc ((Θ ^ 4) ^ algebraMapInProof) ^ 2 * Θ ^ 10 * k
            ≤ ((Θ ^ 4) ^ algebraMapInProof) ^ 2 * Θ ^ 10 * (2 * ((Θ ^ 4) ^ algebraMapInProof * Θ ^ 20)) :=
              mul_le_mul_of_nonneg_left hk (by positivity)
          _ = 2 * (((Θ ^ 4) ^ algebraMapInProof) ^ 3 * Θ ^ 30) := by ring
      rw [e1]
      calc 2 * h ^ 2 * (((Θ ^ 4) ^ algebraMapInProof) ^ 2 * Θ ^ 10 * k) * ϖ
          ≤ 2 * h ^ 2 * (2 * Θ ^ (12 * (algebraMapInProof : ℝ) + 30)) * ϖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity)) hValueNeZero_16
        _ = 4 * h ^ 2 * (Θ ^ (12 * (algebraMapInProof : ℝ) + 30) * ϖ) := by ring
        _ ≤ 4 * h ^ 2 * (Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ)) := mul_le_mul_of_nonneg_left hAevalEqZero_3 (by positivity)
        _ = (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by ring
    calc (Θ ^ 4) ^ algebraMapInProof * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ)
        = Real.sqrt (((Θ ^ 4) ^ algebraMapInProof) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA0Impl]
      _ ≤ Real.sqrt ((2 * h * Θ ^ (-10 : ℝ)) ^ 2) := Real.sqrt_le_sqrt key
      _ = 2 * h * Θ ^ (-10 : ℝ) := Real.sqrt_sq h2u
  have hAB : (Θ ^ 4) ^ algebraMapInProof * B ≤ 14 * (h * Θ ^ (-10 : ℝ)) := by
    have e : (Θ ^ 4) ^ algebraMapInProof * B = h / 2 * ((Θ ^ 4) ^ algebraMapInProof * Θ ^ 10 * Θ ^ (-c₁)) +
        2 * h * ((Θ ^ 4) ^ algebraMapInProof * Θ ^ 10 * Real.sqrt ϖ) + 2 * h * ((Θ ^ 4) ^ algebraMapInProof * Θ ^ 10 * η ^ (1 / 4 : ℝ)) +
        2 * h * ((Θ ^ 4) ^ algebraMapInProof * Θ ^ 10 * Real.sqrt o) + (Θ ^ 4) ^ algebraMapInProof * t +
        (Θ ^ 4) ^ algebraMapInProof * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) +
        2 * h * ((Θ ^ 4) ^ algebraMapInProof * Θ ^ 10 * T ^ (-(1 / 300 : ℝ))) + h * ((Θ ^ 4) ^ algebraMapInProof * T ^ (-(1 / 300 : ℝ))) := by
      rw [hB]; ring
    rw [e]
    have t1 := mul_le_mul_of_nonneg_left b1Impl listHeightLog.le
    have t2 := mul_le_mul_of_nonneg_left b2Impl listHeightLog.le
    have t3Impl := mul_le_mul_of_nonneg_left b3Impl listHeightLog.le
    have univPiFinset := mul_le_mul_of_nonneg_left b4Impl listHeightLog.le
    have submoduleIffSubalgebra := mul_le_mul_of_nonneg_left phiInProof_2 listHeightLog.le
    have t8 := mul_le_mul_of_nonneg_left hAlgebraMapEqBy_70 listHeightLog.le
    have t9 : 0 ≤ h * Θ ^ (-10 : ℝ) := mul_nonneg listHeightLog.le hu0
    linear_combination (1 / 2 : ℝ) * t1 + 2 * t2 + 2 * t3Impl + 2 * univPiFinset + pointSubmoduleLePow + phiInProof + 2 * submoduleIffSubalgebra + t8 + (1 / 2 : ℝ) * t9
  have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt listHeightLog.le
  have hAddNonneg : 0 < Real.sqrt h := Real.sqrt_pos.mpr listHeightLog
  have hLogLeS_3 : Real.log h ≤ 2 * Real.sqrt h := by
    have e := Real.log_sqrt listHeightLog.le
    have := Real.log_le_sub_one_of_pos hAddNonneg
    linarith
  have hLogEqLogLeLog : Real.log ((h * T) ^ 3) ≤ 12 * Real.sqrt h := by
    rw [Real.log_pow]
    have h1 : Real.log (h * T) ≤ Real.log (h * h) :=
      Real.log_le_log (mul_pos listHeightLog hT0Impl) (mul_le_mul_of_nonneg_left intermediateFieldInProof_131 listHeightLog.le)
    rw [Real.log_mul listHeightLog.ne' listHeightLog.ne'] at h1
    push_cast
    linarith
  have hLogNonneg : 0 ≤ Real.log ((h * T) ^ 3) :=
    Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof))
  have hPowLeH_2 : T ^ 15 ≤ Real.sqrt h := by
    calc T ^ 15 = Real.sqrt ((T ^ 15) ^ 2) := (Real.sqrt_sq (pow_nonneg hT0Impl.le 15)).symm
      _ ≤ Real.sqrt h := Real.sqrt_le_sqrt (by
          have e : (T ^ 15) ^ 2 = T ^ 30 := by ring
          rw [e]; exact hTLePow_2)
  have hX : X ≤ h / (10000 * Θ ^ 2) / 3 := by
    rw [hDerivativeIdentity_3, div_div, le_div_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos hFrameIdentity_4 2)) (by norm_num))]
    have hTBound_3 : Θ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hFrameIdentity_4.le hPowBound_3 2
    have hScEqLeTrans_2 : 0 ≤ (T ^ 2) ^ 6 := by positivity
    calc (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) * (10000 * Θ ^ 2 * 3)
        ≤ (T ^ 2) ^ 6 * (12 * Real.sqrt h) * (10000 * T ^ 2 * 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLogEqLogLeLog hScEqLeTrans_2) (by linarith only [hTBound_3]) (by positivity) (by positivity)
      _ = 360000 * T ^ 14 * Real.sqrt h := by ring
      _ ≤ T * T ^ 14 * Real.sqrt h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSqrt_9 (pow_nonneg hT0Impl.le _)) hAddNonneg.le
      _ = T ^ 15 * Real.sqrt h := by ring
      _ ≤ Real.sqrt h * Real.sqrt h := mul_le_mul_of_nonneg_right hPowLeH_2 hAddNonneg.le
      _ = h := hsq
  have hClosedBallMembership : 0 ≤ X := by rw [hDerivativeIdentity_3]; exact mul_nonneg (by positivity) hLogNonneg
  have hvImpl : Θ ^ (-10 : ℝ) ≤ 1 / (10000 * Θ ^ 2) := by
    rw [hu, one_div]
    apply inv_anti₀ (mul_pos (by norm_num) (pow_pos hFrameIdentity_4 2))
    have h8Impl : Θ ≤ Θ ^ 8 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
    calc 10000 * Θ ^ 2 ≤ Θ ^ 8 * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hPowEqPowPos_2, h8Impl]) (by positivity)
      _ = Θ ^ 10 := by ring
  have hPolynomialGtAlgebraMap : 0 ≤ h / (10000 * Θ ^ 2) := by positivity
  have hAlgebraMapEqBy_76 : (Θ ^ 4) ^ algebraMapInProof * B ≤ 14 * (h / (10000 * Θ ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hvImpl listHeightLog.le
    rw [mul_one_div] at this
    linarith only [this, hAB]
  have hB0 : 0 ≤ B := by
    rw [hB]
    have h2 : 0 ≤ 2 * h * Θ ^ 10 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) listHeightLog.le) (by positivity)
    have s1 : 0 ≤ Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o :=
      add_nonneg (add_nonneg (add_nonneg (div_nonneg (Real.rpow_nonneg hFrameIdentity_4.le _) (by norm_num))
        (Real.sqrt_nonneg _)) (Real.rpow_nonneg hValueNonneg_21.le _)) (Real.sqrt_nonneg _)
    have s2 := Real.sqrt_nonneg (k * (2 * h * Θ ^ 10) * h * ϖ)
    have hPowEqAddNonneg : 0 ≤ 2 * h * Θ ^ 10 + h := add_nonneg h2 listHeightLog.le
    have s3Impl : 0 ≤ (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)) := mul_nonneg hPowEqAddNonneg hPowEqRpowNonneg_8
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg h2 s1) ht0Impl) s2) s3Impl
  have hD0 : 0 ≤ M * (Θ ^ 4) ^ algebraMapInProof * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) :=
    add_nonneg (mul_nonneg (mul_nonneg hM0Impl hA0Impl) hB0) (mul_nonneg (by positivity) hLogNonneg)
  have hw0 : 0 ≤ Θ ^ (-c₁ - 10) := Real.rpow_nonneg hFrameIdentity_4.le _
  have g1 := normBoundInProof_5 _ _ (Real.sqrt_nonneg _) hSqrtNonnegIdentity_3 (by linarith)
  have g2 := normBoundInProof_5 _ _ (Real.rpow_nonneg hValueNonneg_21.le _) hSubalgebraEqMulNonneg (by linarith)
  have continuousLinearMapInProof := normBoundInProof_5 _ _ (Real.sqrt_nonneg _) hso (by linarith only [hc, hc₁, hAlgebraMapLeT])
  have subgroupInProof_2 : o ≤ Θ ^ (-c₁ - 10) := le_trans ho (mono _ _ (by linarith only [hc, hc₁, hAlgebraMapLeT]))
  have hC1Nonneg : Θ ^ (-c₁) = Θ ^ (-c₁ - 10) * Θ ^ 10 := by
    rw [hPowEqRpowNatCast_2 10, ← Real.rpow_add hFrameIdentity_4]; congr 1; push_cast; ring
  have hPowEqBy_203 : 1600 * Θ ≤ Θ ^ 10 := by
    calc 1600 * Θ ≤ Θ ^ 9 * Θ :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith only [hPowEqPowPos_2]) (le_self_pow₀ hOneStrictBound_2 (by norm_num))) hFrameIdentity_4.le
      _ = Θ ^ 10 := by ring
  have algebraMapInProof_183 : 1600 * (Θ * Θ ^ (-c₁ - 10)) ≤ Θ ^ 10 * Θ ^ (-c₁ - 10) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hPowEqBy_203 hw0
  have hw1 : Θ ^ (-c₁ - 10) ≤ Θ * Θ ^ (-c₁ - 10) := le_mul_of_one_le_left hw0 hOneStrictBound_2
  refine ⟨hD0, ?_, ?_, ?_⟩
  · have hR : h * M / (100 * Θ) = 100 * (Θ * M * (h / (10000 * Θ ^ 2))) := by
      field_simp <;> ring
    rw [hR]
    have t1 : N * (M * ((Θ ^ 4) ^ algebraMapInProof * B)) ≤ 2 * Θ * (M * (14 * (h / (10000 * Θ ^ 2)))) :=
      mul_le_mul hN (mul_le_mul_of_nonneg_left hAlgebraMapEqBy_76 hM0Impl) (mul_nonneg hM0Impl (mul_nonneg hA0Impl hB0)) (mul_nonneg (by norm_num) hFrameIdentity_4.le)
    have t2 : (200 * N + len + 2) * X ≤ 403 * Θ * (h / (10000 * Θ ^ 2) / 3) :=
      mul_le_mul (by linarith only [hN, hl, hPowEqPowPos_2]) hX hClosedBallMembership (mul_nonneg (by norm_num) hFrameIdentity_4.le)
    have t3Impl : 2 * (Θ * (h / (10000 * Θ ^ 2))) ≤ Θ * M * (h / (10000 * Θ ^ 2)) := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg hFrameIdentity_4.le hPolynomialGtAlgebraMap)
      linarith only [this]
    have e : N * (M * (Θ ^ 4) ^ algebraMapInProof * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X =
        N * (M * ((Θ ^ 4) ^ algebraMapInProof * B)) + (200 * N + len + 2) * X := by
      rw [hDerivativeIdentity_3]; ring
    rw [e]
    have univPiFinset := mul_nonneg hFrameIdentity_4.le hPolynomialGtAlgebraMap
    linarith only [t1, t2, t3Impl, univPiFinset]
  · rw [hC1Nonneg]
    have hI0 : 0 ≤ (Θ ^ 4) ^ algebraMapInProof * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o :=
      add_nonneg (mul_nonneg hA0Impl (by positivity)) (by linarith only [hONonneg_2])
    have hI : (Θ ^ 4) ^ algebraMapInProof * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o ≤ 7 * Θ ^ (-c₁ - 10) := by
      have e : (Θ ^ 4) ^ algebraMapInProof * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) =
          (Θ ^ 4) ^ algebraMapInProof * Real.sqrt ϖ + (Θ ^ 4) ^ algebraMapInProof * η ^ (1 / 4 : ℝ) + (Θ ^ 4) ^ algebraMapInProof * Real.sqrt o := by ring
      rw [e]; linarith only [g1, g2, continuousLinearMapInProof, subgroupInProof_2]
    have t1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
    have t2 := mul_le_mul (le_trans hl hN) subgroupInProof_2 hONonneg_2 (by linarith : (0 : ℝ) ≤ 2 * Θ)
    linarith only [t1, t2, algebraMapInProof_183]
  · rw [hC1Nonneg]; linarith only [subgroupInProof_2, hw1, algebraMapInProof_183, hw0]

theorem lamSqrtNonneg (algebraMapInProof : ℕ) (c₁ : ℝ) (hc₁ : (4 * algebraMapInProof + 20 : ℝ) ≤ c₁) (c : ℕ) (hc : 10 ^ 6 * (algebraMapInProof + ⌈c₁⌉₊ + 1) ≤ c)
    {Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {e e' : ℕ → ℕ} {G : ℕ} {L : List ℕ}
    (F : AlgebraMapLenLogEnvData algebraMapInProof c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    0 ≤ lamSqrt algebraMapInProof sc h η (Fintype.card (Λ × Fin (m + 1))) (matrixValuationSubring algebraMapInProof Θ) (Θ ^ 4) (algebraMapToNNReal h Θ) (Θ ^ (-c₁) / 4)
      (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (generalTypeAdjoin algebraMapInProof h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    (L.sum : ℝ) * lamSqrt algebraMapInProof sc h η (Fintype.card (Λ × Fin (m + 1))) (matrixValuationSubring algebraMapInProof Θ) (Θ ^ 4) (algebraMapToNNReal h Θ) (Θ ^ (-c₁) / 4)
      (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (generalTypeAdjoin algebraMapInProof h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      ((L.length : ℝ) + 2) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤
      h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ∧
    (L.sum : ℝ) * ((Θ ^ 4) ^ algebraMapInProof * (Real.sqrt (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) +
      4 * o₁ sc) + L.length * o₁ sc ≤ Θ ^ (-c₁) / 100 ∧
    o₁ sc ≤ Θ ^ (-c₁) / 100 := by
  have hcR : (1000000 : ℝ) * algebraMapInProof + 1000000 * c₁ + 1000000 ≤ c := by
    have h1 : ((10 ^ 6 * (algebraMapInProof + ⌈c₁⌉₊ + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    push_cast at h1
    have h2 := Nat.le_ceil c₁
    norm_num at h1
    linarith
  have hMaxEqLeTrans_5 : 30 ≤ c := by
    have h := hc
    norm_num at h
    omega
  have hT0Impl : 0 ≤ sc.T := le_trans (by positivity) F.tEqLeSelfPowLe
  have hONonneg_2 : 0 ≤ o₁ sc := by
    unfold o₁ ResidueFamilyEstimates.oneInProof
    exact Real.rpow_nonneg hT0Impl _
  have hPowLeT : Θ ^ (c : ℝ) ≤ sc.T := by
    rw [Real.rpow_natCast]; exact F.hPowBound_7 c le_rfl
  have hPowBound_3 : Θ ≤ sc.T := by simpa using F.hPowBound_7 1 (by omega)
  have intermediateFieldInProof_131 : sc.T ≤ h := by simpa using F.T_pow 1 (by omega)
  unfold lamSqrt algebraMapToNNReal
  exact algebraMapNonneg_6 algebraMapInProof (c : ℝ) c₁ Θ sc.T h η (Fintype.card (Λ × Fin (m + 1)) : ℝ) (L.sum : ℝ)
    (L.length : ℝ) (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (o₁ sc) (matrixValuationSubring algebraMapInProof Θ : ℝ) (generalTypeAdjoin algebraMapInProof h Θ : ℝ) hc₁ hcR F.leTransLe F.tEqLeSelfPowLe
    hPowLeT hPowBound_3 intermediateFieldInProof_131 (F.T_pow 30 hMaxEqLeTrans_5) F.hValuePos_2 F.hLe_3 hONonneg_2 F.hPowBound_68 F.hMBound_5 (Nat.cast_nonneg _) F.expBound_3
    (Nat.cast_nonneg _) F.finBound (Nat.cast_nonneg _) F.submoduleMatrixBound F.hValueNonneg_7 F.hMinSqrtLePow (NNReal.coe_nonneg _)
    F.wLeV _ rfl _ rfl

end ArtinLSeries.FilterExpCondition.NSideTheory_2

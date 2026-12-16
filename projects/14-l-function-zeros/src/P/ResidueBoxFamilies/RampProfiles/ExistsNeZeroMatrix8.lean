module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses2
public import P.ResidueBoxFamilies.RampProfiles.SubringIdentityIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

set_option maxHeartbeats 800000 in
theorem existsNeZeroMatrix_4 (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 : ℕ) (C : ℝ), ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    ∀ Y : NeZeroMatrixSubringBoxData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2))
      (fun α => matrixInProof_139 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5 neZeroSubring em,
    RationalPointInProof (famBox_8 q₁ Y.y) (10 * R + Θ ^ C) (10 * (D + sc.T ^ c)) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨0, 5, fun ce _ => ⟨1260, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em hy Y
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : sc.T ≠ 0 := ne_of_gt (by linarith)
  have hΘ : (100 : ℝ) ≤ Θ := hy.step.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hc1 : 1 ≤ c := by omega
  have hPowLeT : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ hOneStrictBound_2 hk).trans hy.step.pow_le
  have hPowBound_3 : Θ ≤ sc.T := by simpa using hPowLeT 1 hc1
  have hPowEqPowPos_2 : Θ ^ 4 ≤ sc.T := hPowLeT 4 (by omega)
  have isPreconnectedInProof_12 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ coefficientNormInProof hk
  have hh : sc.T ≤ h := by
    have := hy.isDedekindDomainNeIsIntegral.hPowLeH
    exact (by simpa using isPreconnectedInProof_12 1 hc1 : sc.T ≤ sc.T ^ c).trans this
  have hh1Impl : (1 : ℝ) ≤ h := by linarith
  have hhT : (100 : ℝ) ≤ h * sc.T := by nlinarith
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * sc.T := by linarith
  have coefficientNormInProof_3 : (100 : ℝ) ^ 5 ≤ sc.T := by
    refine le_trans ?_ (hPowLeT 5 (by omega))
    exact pow_le_pow_left₀ (by norm_num) hΘ 5
  have hExpBound_10 : (10 : ℝ) ^ 10 ≤ sc.T := by norm_num at coefficientNormInProof_3 ⊢; linarith
  have hTT : sc.T * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right hh (by linarith)
  set S : ℝ := (h * sc.T) ^ 9 with hS
  set S₁ : ℝ := 300 * sc.T with hS₁
  set δ' : ℝ := sc.T ^ (-(9 / 10 : ℝ)) / 300 with hLe_2
  have hTn : 0 < sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have powLePowIffRightOfLtOne : sc.T⁻¹ ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hPowEqRpowLeOneOfOneLeOfNonpos_3 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hPowEqLeSelfPow_2 : δ' ≤ 1 := by rw [hLe_2]; linarith
  have hValueNonneg : 0 ≤ δ' := by rw [hLe_2]; positivity
  have hMulIdentity_331 : 300 * sc.T ≤ h * sc.T := by nlinarith
  have hPowEqOneLePow_3 : (300 * sc.T) ^ 8 ≤ (h * sc.T) ^ 8 := pow_le_pow_left₀ (by linarith) hMulIdentity_331 8
  have hPowEqPowLePowRight_173 : (h * sc.T) ^ 8 ≤ (h * sc.T) ^ 9 := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by norm_num)
  have hExpIdentity_11 : (300 * sc.T) ^ 8 ≤ S := hPowEqOneLePow_3.trans hPowEqPowLePowRight_173
  have hAddLeFoldl : ElimBoundHRData S S₁ δ' := by
    refine ⟨?_, ?_, ?_, hExpIdentity_11, ?_, hPowEqLeSelfPow_2, ?_⟩
    · have : h * sc.T ≤ (h * sc.T) ^ 9 := le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe (by norm_num)
      linarith
    · rw [hS₁]; norm_num at hExpBound_10 ⊢; linarith
    · have h1 : (1 : ℝ) ≤ S₁ := by rw [hS₁]; linarith
      exact (le_self_pow₀ h1 (by norm_num)).trans hExpIdentity_11
    · rw [hS₁, hLe_2, one_div, mul_inv]
      have : (300 : ℝ)⁻¹ * sc.T⁻¹ ≤ (300 : ℝ)⁻¹ * sc.T ^ (-(9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left powLePowIffRightOfLtOne (by norm_num)
      linarith
    · refine ⟨sc.ω, ?_⟩
      rw [hS, ← pow_mul]
      exact (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)).trans hy.isDedekindDomainNeIsIntegral.hPowBound
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hOneLeIffNeZeroIdentity_6 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  have hPowEqOneLePow_91 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hLeTransIdentity_10 : (q₁ : ℝ) ≤ q := by nlinarith [hy.hPowLeQ]
  have hlq : Real.log q ≤ Θ := hy.hCardBound
  have hLqNonneg : 0 ≤ Real.log q := Real.log_nonneg hq1Impl
  have hLogEqLogLeLog_18 : Real.log q₁ ≤ Real.log q := Real.log_le_log (by linarith) hLeTransIdentity_10
  have hLogEqLogNatCastNonneg_10 : 0 ≤ Real.log q₁ := Real.log_nonneg hOneLeIffNeZeroIdentity_6
  have hM : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hy.step.names
  have prodMulDistribHprod : Real.log ((∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) * ∏ _α : σ₀ × Fin (r + 1), (q₁ : ℝ)) ≤
      (2 * Θ) ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
      mul_le_mul hM hlq hLqNonneg (by linarith)
    have h2 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ Θ * Θ :=
      mul_le_mul hM (hLogEqLogLeLog_18.trans hlq) hLogEqLogNatCastNonneg_10 (by linarith)
    nlinarith
  have hθ : (((1 / 10 : ℝ≥0)) : ℝ) = 1 / 10 := by norm_num
  have h10Impl : (((10 : ℝ≥0)) : ℝ) = 10 := by norm_num
  have differentiableOnEqExp : Real.log (2 * Θ / δ') ≤ 3 * Θ := by
    have hpos : 0 < 2 * Θ / δ' := by rw [hLe_2]; positivity
    have hle : 2 * Θ / δ' ≤ sc.T ^ 3 := by
      rw [hLe_2, div_le_iff₀ (by positivity)]
      have h1 : sc.T ^ 3 * (sc.T ^ (-(9 / 10 : ℝ)) / 300) ≥ sc.T ^ 3 * (sc.T⁻¹ / 300) := by
        have : sc.T⁻¹ / 300 ≤ sc.T ^ (-(9 / 10 : ℝ)) / 300 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : sc.T ^ 3 * (sc.T⁻¹ / 300) = sc.T * sc.T / 300 := by
        field_simp
      nlinarith
    calc Real.log (2 * Θ / δ') ≤ Real.log (sc.T ^ 3) := Real.log_le_log hpos hle
      _ = 3 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * Θ := by
        have hLogBound_37 : Real.log sc.T ≤ Θ := by
          refine le_trans ?_ hy.step.hT
          exact Real.log_le_log (by linarith) (by nlinarith)
        linarith
  have hK : 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤
      1300 * Θ ^ 2 := by
    rw [hθ]
    have h1 : 0 ≤ 420 * Θ := by linarith
    have h2 : 420 * Θ * (1 + Real.log (2 * Θ / δ')) ≤ 420 * Θ * (1 + 3 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    have h3 : 100 * ((1 : ℝ) / 10 + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) =
        420 * Θ * (1 + Real.log (2 * Θ / δ')) := by ring
    nlinarith
  have hTBound_3 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have hMulEqMulLeMulOfNonnegRight_2 : Θ ≤ Θ ^ 2 := by nlinarith
  have hPowEqPowLePowRight_97 : 10000 * Θ ^ 2 ≤ Θ ^ 4 := by
    have : Θ ^ 4 = Θ ^ 2 * Θ ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hTBound_3 (by positivity)
  have hPowEqLeTrans : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have hSqrtBound_4 : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 5 := by
    have : Θ ^ 5 = Θ ^ 2 * Θ ^ 3 := by ring
    rw [this, mul_comm]; exact mul_le_mul_of_nonneg_left hPowEqLeTrans (by positivity)
  have hR : R ≤ Θ := hy.iffKeySubringMembership
  have hRS : R ≤ S₁ := by rw [hS₁]; linarith
  have hRK : R + 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤ S₁ := by
    rw [hS₁]; linarith
  have hD0 : D ≤ h * sc.T := hy.hDLeMul
  have hT2Impl : (10 : ℝ) ^ 20 ≤ sc.T ^ 2 := by
    calc (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 := by norm_num
      _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) hExpBound_10 2
  have hX : (10 : ℝ) ^ 20 ≤ h * sc.T := by nlinarith
  have hLogBound_44 : Real.log S ≤ 9 * sc.T := by
    have : Real.log S ≤ 9 * Θ := by
      rw [hS, Real.log_pow]; push_cast; linarith [hy.step.hT]
    linarith
  have hS1 : (1 : ℝ) ≤ S := by rw [hS]; exact one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe
  have hA0Impl : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) (Real.log_nonneg hS1)
  have hA : S₁ ^ 6 * Real.log S ≤ 9 * 300 ^ 6 * sc.T ^ 7 := by
    have h6Impl : 0 ≤ S₁ ^ 6 := by positivity
    calc S₁ ^ 6 * Real.log S ≤ S₁ ^ 6 * (9 * sc.T) := mul_le_mul_of_nonneg_left hLogBound_44 h6Impl
      _ = 9 * 300 ^ 6 * sc.T ^ 7 := by rw [hS₁]; ring
  have hLe_56 : sc.T ^ 7 ≤ (h * sc.T) ^ 4 := by
    have e1 : sc.T ^ 7 ≤ sc.T ^ 8 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have e2 : sc.T ^ 8 = (sc.T * sc.T) ^ 4 := by ring
    have e3Impl : (sc.T * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) hTT 4
    linarith
  have hX1 : h * sc.T ≤ (h * sc.T) ^ 4 := le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe (by norm_num)
  have hMvPolynomialEqTotalDegreeX : (10 : ℝ) ^ 100 ≤ (h * sc.T) ^ 5 := by
    calc (10 : ℝ) ^ 100 = ((10 : ℝ) ^ 20) ^ 5 := by norm_num
      _ ≤ (h * sc.T) ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have hMulLeMulLeftIdentity : 0 ≤ (h * sc.T) ^ 4 := by positivity
  have hPowerSeries : S = (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by rw [hS]; ring
  have hbig : (10 : ℝ) ^ 100 * (h * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hMvPolynomialEqTotalDegreeX hMulLeMulLeftIdentity
  have hPowBound_73 : D + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hDS : D ≤ S / 10 ^ 9 := by linarith
  have rangeInProof_117 := FamilyOperations.rationalPointFamZMod (q := fun _ : σ₀ × Fin (r + 1) => q) hAddLeFoldl (1 / 10)
    (by rw [hθ, hS₁]; linarith) (fun _ => q₁) (σ := 2 * Θ) (by linarith) (by rw [hS₁]; linarith) prodMulDistribHprod hRS
    hRK hDS Y.rat
  have hsmImpl := FamilyOperations.rationalPointSmul hAddLeFoldl 10 (by rw [h10Impl, hS₁]; linarith) hRK hPowBound_73 rangeInProof_117
  unfold famBox_8
  refine rationalPoint hsmImpl ?_ ?_ ?_
  · have e5 : Θ ^ (5 : ℝ) = Θ ^ 5 := by exact_mod_cast Real.rpow_natCast Θ 5
    rw [h10Impl, e5]; linarith
  · have hPowIdentity_758 : sc.T ^ 9 ≤ sc.T ^ c := isPreconnectedInProof_12 9 (by omega)
    have hPowIdentity_423 : 0 ≤ sc.T ^ 7 := by positivity
    have intermediateFieldIndepConditionMap : sc.T ^ 9 = sc.T ^ 7 * sc.T ^ 2 := by ring
    have hPowEqBy_783 : (10 : ℝ) ^ 20 * sc.T ^ 7 ≤ sc.T ^ 7 * sc.T ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hT2Impl hPowIdentity_423
    rw [h10Impl]; linarith
  · rw [h10Impl, hθ, hLe_2]
    linarith

end ArtinLSeries.RampProfiles.PowLeNamesTheory_2

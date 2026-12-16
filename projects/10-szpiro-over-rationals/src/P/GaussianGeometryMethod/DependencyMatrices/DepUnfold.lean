import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial

theorem xLtPow_2 : ∀ x : ℕ, x < 2 ^ x
  | 0 => Nat.one_pos
  | x + 1 => by
    have h := xLtPow_2 x
    rw [pow_succ]
    linarith

theorem powLeLog_30 (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) Q).le 19

theorem logLePow_69 {Q : ℕ} (hQ : 16 ≤ Q) : 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h1 : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2 : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  have h3 : 2 * (19 * (Nat.log 2 Q + 1)) = (Nat.log 2 Q + 1) * 38 := by ring
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [h3, pow_mul]
    _ ≤ (2 * Q) ^ 38 * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left h1 38)
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := Nat.mul_le_mul_right _ h2
    _ = Q ^ 50 := by ring

theorem logLeMul_33 {Q : ℕ} (hQ : 1 ≤ Q) : 2 * (19 * (Nat.log 2 Q + 1)) ≤ 38 * Q := by
  have h : Nat.log 2 Q < Q := (xLtPow_2 _).trans_le (Nat.pow_log_le_self 2 (by omega))
  omega

theorem depUnfold : DepConditionCondition_4 := by
  intro varArithmetic arithmeticCondition liouvilleInProof_15 liouvilleInProof_11 liouvilleInProof_16 A d n ι _ _ K dep τ hN hS R q m hG
  unfold LamMatrixCondition_2
  intro y e separableInProof_20 he mainInProof_3
  have hML : LowMidMonoBotData K := arithmeticCondition K hN
  obtain ⟨psumInProof, -, -⟩ := liouvilleInProof_15 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := psumInProof
  obtain ⟨-, -, -, -, argumentInProof_49, -, -, argumentInProof_53, -⟩ := varArithmetic.cardBound
  have withTopInProof_4 : UnivFilterCondition.SubmoduleFinrankBoundCondition_2 K.S R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    have h := argumentInProof_53 K.S R.I R.F g⁻¹ y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) 1 mainInProof_3
      (liouvilleInProof_11 K dep τ hN hS R q m g hoff)
    rwa [inv_inv] at h
  have hk1Impl := powLeLog_30 K.Q
  have hk2Impl := logLePow_69 (le_trans (by norm_num) hN.hLe_4)
  have hk3 := logLeMul_33 (le_trans (by norm_num) hN.hLe_4)
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hk1Impl hk2Impl hk3
  have hk1' : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast hk1Impl
  have hMapMulIdentity_2 : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast hk2Impl
  have hAddEqHk : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast hk3
  have hNNRealEqBy : Real.sqrt 2 ^ (2 * k) = 2 ^ k := by
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hZInProof := hML.mv g y separableInProof_20.1
  have hMain_2 : K.SubmoduleSubmoduleConditionCondition (g • y) := hZInProof.2.2.2.2 separableInProof_20
  have hY : 0 ≤ radius y.shiftByNegFirstMoment := valueNonneg _
  have isLtInProof_6 : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.S.ratFuncSubmodule :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ ((le_mul_of_one_le_right (Nat.zero_le _) (by norm_num)).trans hk2Impl)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.S.ratFuncSubmodule := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.matrixZModEqPow
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.valuePos_12.le (one_le_mul_of_one_le_of_one_le (hN.oneLeLam 10) hρ)
  have hc : 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.lamBinEntropy.trans (div_le_self hN.valuePos_3.le (hN.oneLeLam 60))).trans hN.low.2.2.1).trans hX
  have hMaxBound_2 : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2) ≤ K.S.TrdegOverCondition :=
    calc (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + (K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((2 : ℝ) ^ (2 * k) * 2) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_right hMapMulIdentity_2 (by linarith [hN.valuePos_12])
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.TrdegOverCondition := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.S.lamBinEntropy_2 < K.S.W.card := by
    apply hN.xLtCard
    have e1 : (K.Q : ℝ) ^ 10 + 1 + 76 * K.Q ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.powLeF (i := 1) (j := 10) (by norm_num)
      have a2 := hN.powLeF (i := 10) (j := 60) (by norm_num)
      have a3 := hN.oneLeLam 10
      rw [pow_one] at a1
      linarith [hN.starPos]
    have e2 : 2 * ((2 * k : ℕ) : ℝ) * K.S.lamBinEntropy_2 ≤ 2 * (38 * K.Q) * K.μ :=
      mul_le_mul (by linarith) hN.lamBinEntropy_2.2.1 hN.lamBinEntropy_2.1 (by positivity)
    have e3Impl := mul_le_mul_of_nonneg_right e1 hN.valueNonneg_10
    linarith [hN.oneBound_22]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.powStrictBound_2 8).le hN.lamStrictBound.le) hN.valuePos_3.le
  have ha' : 0 ≤ K.erImpl 60 * K.J := mul_nonneg (hN.valuePos_4 60).le hN.valuePos_3.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.valuePos_3.le (hN.powStrictBound_2 60).le
  have main : -logInProof_2 d q (R.mvPolynomialEqAeval q m) (g • y) ≤
      ((K.Q : ℝ) ^ 8 * K.lam * K.J / Real.sqrt 2 ^ (2 * k) + 2 * (K.erImpl 60 * K.J)) * radius (g • y).shiftByNegFirstMoment +
        4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erImpl 60 * K.J)) * (e + K.S.algebraicIndependentEqZero) +
        K.J / (K.Q : ℝ) ^ 60 :=
    argumentInProof_49 K.S R.I _ _ _ _ (liouvilleInProof_16 K dep τ hN hS R q m hG) ha ha' hμ hN.lamBinEntropy_2.1 (2 * k) (g • y)
      (K.Q ^ 10 * K.ρ) _ e _ hMain_2.1 hMain_2.2.1 hMain_2.2.2 isLtInProof_6 hMaxBound_2 withTopInProof_4 he hcard
  rw [hNNRealEqBy, hZInProof.2.1] at main
  have hvol : (A.pl q).integralIdentity (R.mvPolynomialEqAeval q m) = 0 := ((A.pl q).integralIdentityIdentity ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have hIntegralIdentityIdentity_2 : (A.pl q).integralIdentity (g • R.mvPolynomialEqAeval q m) = 0 := (A.integralIdentityIdentity_3 q g _).1.trans hvol
  have coefficientNormInProof : logInProof_2 d q (g • R.mvPolynomialEqAeval q m) (g • y) = logInProof_2 d q (R.mvPolynomialEqAeval q m) y :=
    (varArithmetic.exact.t1 A d q g (R.mvPolynomialEqAeval q m)).2.2.1 y separableInProof_20.1
  have hT2Impl := (varArithmetic.exact.t2 A d q (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) hIntegralIdentityIdentity_2 hvol).2.1 (g • y)
  rw [hZInProof.2.1] at hT2Impl
  have differentiableOnEqExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hLogLeL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
  have hLe : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.erImpl 11 * K.J := by
    have h1 := RealDepData.LamLowDepData.mulEqAdd_2 (K := K) 0
    have h2 := hN.powIdentity_4 (a := 2) (i := 11) (j := 13) rfl
    rw [RealDepData.LamLowDepData.lamIdentity_3] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.erImpl 13) * K.J := by rw [h1]; ring
      _ = 2 * K.erImpl 11 * K.J := by rw [h2]
  have homogeneousComponentMemMove : Real.log (q : ℕ) * (radius y.shiftByNegFirstMoment * dist (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m)) ≤ 2 * K.erImpl 11 * K.J * radius y.shiftByNegFirstMoment :=
    calc Real.log (q : ℕ) * (radius y.shiftByNegFirstMoment * dist (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m))
        ≤ Real.log (q : ℕ) * (radius y.shiftByNegFirstMoment * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) differentiableOnEqExp
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.shiftByNegFirstMoment := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.shiftByNegFirstMoment :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLogLeL
            (mul_nonneg (by positivity) hN.lamStrictBound.le)) hY
      _ = 2 * K.erImpl 11 * K.J * radius y.shiftByNegFirstMoment := by rw [hLe]
  have s1 : -logInProof_2 d q (R.mvPolynomialEqAeval q m) y ≤ -logInProof_2 d q (R.mvPolynomialEqAeval q m) (g • y) + 2 * K.erImpl 11 * K.J * radius y.shiftByNegFirstMoment := by
    have := (abs_le.1 hT2Impl).1
    rw [coefficientNormInProof] at this
    linarith
  have hAevalGtElim : (K.Q : ℝ) ≠ 0 := hN.starPos.ne'
  have c0 : (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ K.erImpl 11 * K.J :=
    calc (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (hN.powStrictBound_2 19) hk1'
      _ = K.erImpl 11 * K.J := by
          rw [RealDepData.LamLowDepData.lamIdentity_4]
          field_simp
  have c1 : ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k + 2 * (K.erImpl 60 * K.J) + 2 * K.erImpl 11 * K.J) * radius y.shiftByNegFirstMoment ≤
      K.erImpl 10 * K.J * radius y.shiftByNegFirstMoment := by
    apply mul_le_mul_of_nonneg_right _ hY
    have a1 := hN.mulBoundInProof_6 (i := 11) (j := 60) (by norm_num)
    have a2 := hN.mulBoundInProof_6 (i := 10) (j := 11) (by norm_num)
    have a3 : K.erImpl 60 * K.J ≤ K.erImpl 11 * K.J := mul_le_mul_of_nonneg_right (hN.powLePowOfLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have a4Impl : 100 * (K.erImpl 11 * K.J) ≤ K.erImpl 10 * K.J := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a2 hN.valuePos_3.le
    have ackBound_2 := hN.valuePos_4 11
    nlinarith [hN.valuePos_3]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erImpl 60 * K.J)) ≤
      (K.Q : ℝ) ^ 11 * K.lam * K.J := by
    have hP : 0 < K.lam * K.J := mul_pos hN.lamStrictBound hN.valuePos_3
    have b1Impl : (K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erImpl 60 * K.J) ≤ 3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J) := by
      have f1 : K.erImpl 60 ≤ K.lam := (hN.powLePowOfLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
      have f2 : K.erImpl 60 * K.J ≤ K.lam * K.J := mul_le_mul_of_nonneg_right f1 hN.valuePos_3.le
      have f3Impl : K.lam * K.J ≤ (K.Q : ℝ) ^ 8 * (K.lam * K.J) := le_mul_of_one_le_left hP.le (hN.oneLeLam 8)
      linarith
    have b2Impl : 4 * ((2 * k : ℕ) : ℝ) ≤ 152 * K.Q := by linarith
    have b3Impl : 456 * (K.Q : ℝ) ^ 9 ≤ (K.Q : ℝ) ^ 11 := by
      have g1 := hN.powLeF (i := 9) (j := 10) (by norm_num)
      have g2 := hN.powLeF (i := 10) (j := 11) (by norm_num)
      have continuousLinearMapInProof := hN.powStrictBound_2 9
      linarith
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erImpl 60 * K.J))
        ≤ (152 * K.Q) * (3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J)) :=
          mul_le_mul b2Impl b1Impl (by positivity) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.lam * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.lam * K.J) := mul_le_mul_of_nonneg_right b3Impl hP.le
      _ = (K.Q : ℝ) ^ 11 * K.lam * K.J := by ring
  have hB0 : 0 ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erImpl 60 * K.J)) := by positivity
  have c2 := mul_le_mul_of_nonneg_right hB he
  have c3Impl : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erImpl 60 * K.J)) * K.S.algebraicIndependentEqZero ≤ K.erImpl 49 * K.J :=
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erImpl 60 * K.J)) * K.S.algebraicIndependentEqZero
        ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erImpl 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.tr.1 hB0
      _ ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.erImpl 49 * K.J := by
          rw [RealDepData.LamLowDepData.lamIdentity_4]
          field_simp
  have ofNatCond : K.erImpl 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.erImpl 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.erImpl 60 * K.J := by
      rw [RealDepData.LamLowDepData.lamIdentity_4, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.valuePos_3.le hN.lamBound_3) (hN.powStrictBound_2 60).le
    have f2 : K.erImpl 49 * K.J ≤ K.erImpl 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLePowOfLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f3Impl : K.erImpl 60 * K.J ≤ K.erImpl 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLePowOfLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f4 : 100 * (K.erImpl 41 * K.J) ≤ K.erImpl 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.mulBoundInProof_6 (by norm_num)) hN.valuePos_3.le
    have f5 : 0 ≤ K.erImpl 41 * K.J := mul_nonneg (hN.valuePos_4 41).le hN.valuePos_3.le
    linarith
  linarith [main, s1, c1, c2, c3Impl, ofNatCond]

end Arithmetic.E.RuleSystemTransfer

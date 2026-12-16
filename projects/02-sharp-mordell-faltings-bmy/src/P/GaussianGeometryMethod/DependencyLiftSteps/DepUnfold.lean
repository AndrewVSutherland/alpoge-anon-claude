import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

namespace DepPrimesCondition_3

theorem powBoundInProof_442 {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'

end DepPrimesCondition_3

open DepPrimesCondition_3 in
theorem depUnfold : DepConditionCondition_4 := by
  intro finishInProof_2 finishInProof_7 arithmeticCondition liouvilleInProof_15 liouvilleInProof_11 liouvilleInProof_16 A n ι _ _ K dep τ
    hN hS R q m hG
  unfold LamMatrixCondition_2
  intro y e separableInProof_20 he mainInProof_3
  have hML : LowMidMonoBotData K := arithmeticCondition K hN
  obtain ⟨psumInProof, -, -⟩ := liouvilleInProof_15 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := psumInProof
  have withTopInProof_4 : K.S.SubmoduleFinrankBoundCondition_3 R.I₀ R.I (g • y) (2 * (radius y.shiftByNegFirstMoment + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    finishInProof_2 K.S R.F R.I₀ R.I g y e (10 * K.π) _ 1 mainInProof_3
      (liouvilleInProof_11 K dep τ hN hS R q m g hoff)
  obtain ⟨hd1Impl, hd2Impl, hD3EqAdd⟩ := hN.depth
  have hFinrankEqFinrankPos : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast hd1Impl
  have hAevalNeRightNeZeroOfMul : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast hd2Impl
  have hNormEqMulLeMulOfNonnegRight : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hD3EqAdd
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := powBoundInProof_442 hN.starPos.le hFinrankEqFinrankPos
  have hs0 : 0 < √2 ^ K.j₀ := (hN.powStrictBound_2 21).trans_le hs
  have hZInProof := hML.mv g y separableInProof_20.1
  have hMain_2 : K.SubmoduleSubmoduleConditionCondition (g • y) := hZInProof.2.2.2.2 separableInProof_20
  have hY : 0 ≤ radius y.shiftByNegFirstMoment := valueNonneg _
  have hδ : 0 ≤ 2 * (radius y.shiftByNegFirstMoment + e) := by positivity
  have isLtInProof_6 : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.ratFuncSubmodule := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.hLe_4; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ (hd2Impl.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num))
      _ ≤ K.S.ratFuncSubmodule := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.matrixZModEqPow
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.valuePos_12.le (one_le_mul_of_one_le_of_one_le (hN.oneLeLam 10) hρ)
  have hmgImpl : K.S.lamBinEntropy ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.lamBinEntropy.trans (div_le_self hN.valuePos_3.le (hN.oneLeLam 60))).trans hN.low.2.2.1).trans hX
  have hLeTransIdentity_16 : 0 ≤ K.S.lamBinEntropy := by
    have := K.S.bGt.nonneg
    unfold SubReadSurjReadData.lamBinEntropy
    positivity
  have hMaxBound_2 : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.lamBinEntropy) ≤ K.S.TrdegOverCondition := by
    have hClosedBallMembership : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.valuePos_12.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.powStrictBound_2 42]) (hN.powLeF (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.lamBinEntropy)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul hAevalNeRightNeZeroOfMul (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 hClosedBallMembership
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.TrdegOverCondition := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.lamBinEntropy_2 < K.S.card := by
    apply hN.xLtCard
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.powLeF (i := 2) (j := 10) (by norm_num)
      have a2 := hN.powLeF (i := 10) (j := 60) (by norm_num)
      have a3 := hN.oneLeLam 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.lamBinEntropy_2 ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.leMulOfOneLeLeftMulLeMulOfNonnegLe hN.lamBinEntropy_2.1 (by positivity)
    have e3Impl := mul_le_mul_of_nonneg_right e1 hN.valueNonneg_10
    linarith [hN.oneBound_22]
  have ha0 : 0 ≤ K.erImpl 11 * K.J := mul_nonneg (hN.valuePos_4 11).le hN.valuePos_3.le
  have ha1Impl : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.powStrictBound_2 10).le hN.lamStrictBound.le) hN.valuePos_3.le
  have ha' : 0 ≤ K.erImpl 60 * K.J := mul_nonneg (hN.valuePos_4 60).le hN.valuePos_3.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.valuePos_3.le (hN.powStrictBound_2 60).le
  have main := finishInProof_7 K.S R.I₀ R.I _ _ _ _ _ _ R.side.1 (fun l => R.side.2.2 l)
    (liouvilleInProof_16 K dep τ hN hS R q m hG) ha0 ha1Impl ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (radius y.shiftByNegFirstMoment + e)) e _
    hMain_2 isLtInProof_6 hMaxBound_2 withTopInProof_4 hδ he hcard
  simp only [hZInProof.2.1] at main
  have hvol : (A.natDegreeNeEval_2 q).integralIdentity (R.mvPolynomialEqAeval q m) = 0 :=
    ((A.natDegreeNeEval_2 q).integralIdentityIdentity ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have hIntegralIdentityIdentity_2 : (A.natDegreeNeEval_2 q).integralIdentity (g • R.mvPolynomialEqAeval q m) = 0 := (A.integralIdentityIdentity_3 q g _).1.trans hvol
  have coefficientNormInProof : A.logInProof_2 q (g • R.mvPolynomialEqAeval q m) (g • y) = A.logInProof_2 q (R.mvPolynomialEqAeval q m) y :=
    (K.S.bGt.twist.inv q g (R.mvPolynomialEqAeval q m)).2 y separableInProof_20.1
  have hT2Impl := (K.S.bGt.twist.evalBoundInProof q (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) hIntegralIdentityIdentity_2 hvol).2.1 (g • y)
  rw [hZInProof.2.1, coefficientNormInProof] at hT2Impl
  have differentiableOnEqExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hLogLeL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
  have hLe : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.erImpl 11 * K.J := by
    have h1 := RealDepData.LamLowDepData.mulEqAdd_2 (K := K) 0
    have h2 := hN.powIdentity_4 (a := 2) (i := 11) (j := 13) rfl
    rw [RealDepData.LamLowDepData.lamIdentity_3] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.erImpl 13) * K.J := by rw [h1]; ring
      _ = 2 * K.erImpl 11 * K.J := by rw [h2]
  have homogeneousComponentMemMove : Real.log (q : ℕ) * (radius y.shiftByNegFirstMoment * dist (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m)) ≤
      2 * K.erImpl 11 * K.J * radius y.shiftByNegFirstMoment :=
    calc Real.log (q : ℕ) * (radius y.shiftByNegFirstMoment * dist (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m))
        ≤ Real.log (q : ℕ) * (radius y.shiftByNegFirstMoment * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) differentiableOnEqExp
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.shiftByNegFirstMoment := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.shiftByNegFirstMoment :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLogLeL
            (mul_nonneg (by positivity) hN.lamStrictBound.le)) hY
      _ = 2 * K.erImpl 11 * K.J * radius y.shiftByNegFirstMoment := by rw [hLe]
  have s1 : -A.logInProof_2 q (R.mvPolynomialEqAeval q m) y ≤
      -A.logInProof_2 q (R.mvPolynomialEqAeval q m) (g • y) + 2 * K.erImpl 11 * K.J * radius y.shiftByNegFirstMoment := by
    have := (abs_le.1 hT2Impl).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with hs_defImpl
  have hJY : 0 ≤ K.J * radius y.shiftByNegFirstMoment := mul_nonneg hN.valuePos_3.le hY
  have c0 : P / s ≤ K.erImpl 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left ha1Impl (hN.powStrictBound_2 21) hs
      _ = K.erImpl 11 * K.J := by
          rw [hP, RealDepData.LamLowDepData.lamIdentity_4]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.erImpl 60 * K.J) * radius y.shiftByNegFirstMoment ≤ K.erImpl 11 * K.J * radius y.shiftByNegFirstMoment := by
    have g1 : (K.j₀ : ℝ) * K.erImpl 60 ≤ K.erImpl 11 :=
      calc (K.j₀ : ℝ) * K.erImpl 60 ≤ (K.Q : ℝ) ^ 2 * K.erImpl 60 :=
            mul_le_mul_of_nonneg_right hNormEqMulLeMulOfNonnegRight (hN.valuePos_4 60).le
        _ = K.erImpl 58 := hN.powIdentity_4 rfl
        _ ≤ K.erImpl 11 := hN.powLePowOfLeOneInvPosLe (by norm_num)
    calc (K.j₀ : ℝ) * (K.erImpl 60 * K.J) * radius y.shiftByNegFirstMoment = ((K.j₀ : ℝ) * K.erImpl 60) * (K.J * radius y.shiftByNegFirstMoment) := by
          ring
      _ ≤ K.erImpl 11 * (K.J * radius y.shiftByNegFirstMoment) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.erImpl 11 * K.J * radius y.shiftByNegFirstMoment := by ring
  have c2 : P * (2 * (2 * (radius y.shiftByNegFirstMoment + e)) / s + 2 * (e + K.S.algebraicIndependentEqZero)) =
      4 * (P / s) * radius y.shiftByNegFirstMoment + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.algebraicIndependentEqZero) := by ring
  have c3Impl : 4 * (P / s) * radius y.shiftByNegFirstMoment ≤ 4 * (K.erImpl 11 * K.J) * radius y.shiftByNegFirstMoment :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have hMulEqBy_57 : K.erImpl 11 * K.J ≤ P := by
    rw [hP, RealDepData.LamLowDepData.lamIdentity_4, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.lamStrictBound.le hN.valuePos_3.le) (hN.oneLeLam 11)).trans
      (by nlinarith [hN.oneLeLam 10, mul_pos hN.lamStrictBound hN.valuePos_3])
  have ofNatCond : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have b1Impl := hN.powLeF (i := 10) (j := 11) (by norm_num)
    have b2Impl : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right b1Impl (mul_nonneg hN.lamStrictBound.le hN.valuePos_3.le)
      linarith
    linarith
  have ofNatCond_2 : P * K.S.algebraicIndependentEqZero ≤ K.erImpl 50 * K.J :=
    calc P * K.S.algebraicIndependentEqZero ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 ha1Impl
      _ = K.erImpl 50 * K.J := by
          rw [hP, RealDepData.LamLowDepData.lamIdentity_4]
          field_simp
  have dvdRflAlg : 8 * (K.erImpl 11 * K.J) * radius y.shiftByNegFirstMoment ≤ K.erImpl 10 * K.J * radius y.shiftByNegFirstMoment := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.mulBoundInProof_6 (i := 10) (j := 11) (by norm_num)) hN.valuePos_3.le
    linarith [ha0]
  have dvdRflMk : 2 * (K.erImpl 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.erImpl 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.erImpl 60 * K.J := by
      rw [RealDepData.LamLowDepData.lamIdentity_4, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.valuePos_3.le hN.lamBound_3)
        (hN.powStrictBound_2 60).le
    have f2 : K.erImpl 50 * K.J ≤ K.erImpl 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLePowOfLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f3Impl : K.erImpl 60 * K.J ≤ K.erImpl 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLePowOfLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f4 : 100 * (K.erImpl 41 * K.J) ≤ K.erImpl 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.mulBoundInProof_6 (by norm_num)) hN.valuePos_3.le
    have f5 : 0 ≤ K.erImpl 41 * K.J := mul_nonneg (hN.valuePos_4 41).le hN.valuePos_3.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg, dvdRflMk]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

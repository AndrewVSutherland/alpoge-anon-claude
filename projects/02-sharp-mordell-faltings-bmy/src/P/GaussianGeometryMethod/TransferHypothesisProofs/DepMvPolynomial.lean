import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

theorem depMvPolynomial : DepConditionCondition_13 := by
  intro finishInProof_2 liouvilleInProof liouvilleInProof_4 arithmeticCondition _ liouvilleInProof_5 liouvilleInProof_3 A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have hSphereMembership := a.mvPolynomialInProof_4 N s t y hN hst hrp
  have hmid : K.SubmoduleSubmoduleConditionCondition y := (arithmeticCondition K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have hLevelFrame := (finishInProof_2 K.S a.F).rep _ _ y _ _ _ hrp.2
  have hPowEqBy_143 : K.S.NatDegreeBoundedDegreeCondition_2 a.F y (N * K.erImpl 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at hLevelFrame
    exact hLevelFrame
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hJImpl := hK.valuePos_3
  have hlam := hK.lamBound_3
  have subNeZero := hK.valuePos_4 10
  have hSubmoduleZModIdentity_2 := hK.valuePos_4 40
  have hZeroLeIdentity_3 := hK.valuePos_4 50
  have he0 : 0 ≤ (N : ℝ) * K.erImpl 50 := mul_nonneg (Nat.cast_nonneg N) hZeroLeIdentity_3.le
  have htop := a.top y (N * K.erImpl 50) hmid he0 hPowEqBy_143
  unfold SubmoduleMaskElimMaskData.logInProof_2 at htop
  have hfam := ((liouvilleInProof_5 K hK).2 a.F a.wittVector_4 a.hElimGt (liouvilleInProof K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.powBoundInProof_13 (show 10 <        59 by norm_num)
  have sqrtLog_7 := (liouvilleInProof_3 K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) hfam hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : radius y.shiftByNegFirstMoment ≤ N * (9 / 10 * K.Q * K.lam) + N * K.erImpl 50 := by
    have hw := ((liouvilleInProof_4 K dep τ hK hS).depInProof_13 N s t hst).1
    have := (abs_le.1 sqrtLog_7).2
    linarith
  have hQe : (K.Q : ℝ) * K.erImpl 10 = K.erImpl 9 := hK.addIdentity_58 9
  have pointsInProof_15 : (K.Q : ℝ) ^ 11 * K.erImpl 50 = K.erImpl 39 := hK.powIdentity_4 (by norm_num)
  have hLamEqZeroLe : K.erImpl 50 ≤ K.lam := by
    have := hK.powLePowOfLeOneInvPosLe (show 0 ≤ 50 by norm_num)
    rwa [RealDepData.LamLowDepData.lamIdentity_3] at this
  have valuePosOneNeZero := hK.mulBoundInProof_6 (show 9 < 10 by norm_num)
  have hMulBoundIdentity_4 := hK.mulBoundInProof_6 (show 9 < 39 by norm_num)
  have hMulBoundIdentity_3 := hK.mulBoundInProof_6 (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hJImpl.le) (zero_le_one.trans hlam)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 hlam
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 hJImpl.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.erImpl 10 * K.J * radius y.shiftByNegFirstMoment ≤
      K.erImpl 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.erImpl 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg subNeZero.le hJImpl.le)
  have a2 : K.erImpl 10 * K.J * (N * K.erImpl 50) ≤ K.erImpl 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.erImpl 10 * K.J * (N * K.erImpl 50) = (K.erImpl 10 * K.J * N) * K.erImpl 50 := by ring
      _ ≤ (K.erImpl 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left hLamEqZeroLe (mul_nonneg (mul_nonneg subNeZero.le hJImpl.le) (Nat.cast_nonneg N))
      _ = K.erImpl 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.erImpl 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.erImpl 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have a4Impl : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.erImpl 50) =
      K.erImpl 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← pointsInProof_15]; ring
  have ackBound_2 : K.erImpl 40 * K.J ≤ K.erImpl 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 hSubmoduleZModIdentity_2.le
  have hMulEqMulLeMul_2 := mul_le_mul_of_nonneg_right valuePosOneNeZero hP0
  have hMulLeMulOfNonnegRightIdentity_23 := mul_le_mul_of_nonneg_right hMulBoundIdentity_4 hP0
  have hMulLeMulOfNonnegRightIdentity_25 := mul_le_mul_of_nonneg_right hMulBoundIdentity_3 hP0
  have reindexFromBlocks := mul_nonneg (hK.valuePos_4 9).le hP0
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

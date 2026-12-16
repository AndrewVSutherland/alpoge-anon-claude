import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

theorem varArithmeticDep_7 : DepConditionCondition_12 := by
  intro varArithmetic submoduleConditionFilter residueEqZero A d n ι _ _ K dep τ a hK _ w x b hx sqrtLog_7 hD
  have ExpSpanBoundCondition := submoduleConditionFilter K hK
  have matrixInProof_72 := residueEqZero K hK (matrixInProof_2 dep)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, primesCondition_5, hComp⟩ := varArithmetic.cardBound
  obtain ⟨hLe, hL2, hAbsPosIdentity, hLinearCombinationIdentity_3⟩ := hK.mulBoundInProof_13
  set L : ℕ := ⌈K.erImpl 4⌉₊
  have hx1 : K.SubmoduleCondition_8 1 x := hx.1
  obtain ⟨hfin, hlab, hDx⟩ := hx1
  obtain ⟨hrf, hrlImpl, hRangeIdentity_4, hrn, -, c, hc1, hc2Impl, hCutEqMin⟩ :=
    varArithmetic.exact.ltOfLeOfNeSubAddCancel A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.integralIdentity hfin hlab hAbsPosIdentity
  set r := Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr2Impl : K.SubmoduleCondition_8 2 r := by
    unfold RealDepData.SubmoduleCondition_8
    refine ⟨hrf, hrlImpl.mono (by omega), ?_⟩
    have h0 := hK.valuePos_12
    push_cast at hDx ⊢
    linarith
  have hMulLeQ_2 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (hK.hLe_4.trans (Nat.le_self_pow (by norm_num) _))
  have separableInProof_20 : K.SubmoduleSubmoduleConditionCondition r := ExpSpanBoundCondition.mid 2 r hr2Impl hMulLeQ_2
  have hMatrixIdentity_47 := matrixInProof_72.levelInProof a.F w x (K.erImpl 60) 100 1 hx
  have computableInProof_145 := hComp K.S a.F x (K.erImpl 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ) (AddMonoidAlgebraCondition.maxMin_9 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0))
    (AddMonoidAlgebraCondition.maxMin_8 _ _) (AddMonoidAlgebraCondition.lipschitzWithMaxMin _ _) hMatrixIdentity_47
  have hπ := hK.arithmeticOrder.1
  have hμ := hK.valueNonneg_10
  have hAevalNeZero_4 := hK.oneLeLam 10
  have hPowIdentity_198 : UnivFilterCondition.NatDegreeBoundedDegreeCondition_2 K.S a.F r (K.erImpl 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    primesCondition_5 K.S a.F r _ _ _ _ _ _ computableInProof_145 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.erImpl 60) separableInProof_20 (hK.valuePos_4 60).le hPowIdentity_198
  have hJImpl := hK.valuePos_3
  have hlam := hK.lamBound_3
  have hLamEqDivEqMulInv : 0 ≤ K.lam * K.J := by positivity
  have intermediateFieldIndepConditionMap : (K.Q : ℝ) * K.erImpl 10 = K.erImpl 9 := hK.addIdentity_58 9
  have hPowEqPowIdentity_3 : (K.Q : ℝ) ^ 11 * K.erImpl 60 = K.erImpl 49 := hK.powIdentity_4 (a := 11) (i := 49) (j := 60) rfl
  have e8 : K.erImpl 4 * K.erImpl 4 = K.erImpl 8 * K.lam := RealDepData.LamLowDepData.mulEqLam (K := K) 4 4
  have addLePow_15 := hK.mulBoundInProof_6 (i := 9) (j := 40) (by norm_num)
  have hMulBoundIdentity_5 := hK.mulBoundInProof_6 (i := 9) (j := 49) (by norm_num)
  have modelInProof_5 := hK.mulBoundInProof_6 (i := 8) (j := 9) (by norm_num)
  have primrecGtPair := hK.valuePos_4 4
  have hLowerIdentity := hK.valuePos_4 10
  have hValuePosIdentity_3 := hK.valuePos_4 40
  have t1 : K.erImpl 10 * K.J * radius r.shiftByNegFirstMoment ≤ K.erImpl 9 * (K.lam * K.J) := by
    calc K.erImpl 10 * K.J * radius r.shiftByNegFirstMoment ≤ K.erImpl 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans sqrtLog_7) (by positivity)
      _ = (K.Q * K.erImpl 10) * (K.lam * K.J) := by ring
      _ = K.erImpl 9 * (K.lam * K.J) := by rw [intermediateFieldIndepConditionMap]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.erImpl 60 = K.erImpl 49 * (K.lam * K.J) := by
    rw [← hPowEqPowIdentity_3]; ring
  have t3Impl : K.erImpl 40 * K.J ≤ K.erImpl 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left hlam (mul_nonneg hValuePosIdentity_3.le hJImpl.le)
    nlinarith
  have univPiFinset : K.erImpl 49 * (K.lam * K.J) + K.erImpl 40 * (K.lam * K.J) ≤ K.erImpl 9 * (K.lam * K.J) :=
    by nlinarith
  have ltOfLeOfNeSubAddCancel : 4 * (K.erImpl 9 * (K.lam * K.J)) ≤ K.erImpl 8 * (K.lam * K.J) := by nlinarith
  have hAddLePow : -logInProof_2 d a.q a.Λ r + logInProof_2 d a.q a.Λ x ≤ K.erImpl 8 * (K.lam * K.J) := by
    have hD' : logInProof_2 d a.q a.Λ x ≤ 2 * (K.erImpl 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast hc2Impl
    linarith [Int.floor_le b]
  · by_contra hlt
    push_neg at hlt
    have hHComp : (0 : ℝ) < L := by exact_mod_cast hAbsPosIdentity
    have h1 : (L : ℝ) * polynomialInProof_2 d a.q a.Λ (x.step c) < (L : ℝ) * (-(K.erImpl 4 * K.J)) := mul_lt_mul_of_pos_left hlt hHComp
    have h2 : (L : ℝ) * (-(K.erImpl 4 * K.J)) ≤ K.erImpl 4 * (-(K.erImpl 4 * K.J)) :=
      mul_le_mul_of_nonpos_right hLe (by nlinarith)
    have h3 : K.erImpl 4 * (-(K.erImpl 4 * K.J)) = -(K.erImpl 8 * (K.lam * K.J)) := by
      rw [show K.erImpl 4 * (-(K.erImpl 4 * K.J)) = -((K.erImpl 4 * K.erImpl 4) * K.J) by ring, e8]; ring
    linarith

end Arithmetic.E.RuleSystemTransfer

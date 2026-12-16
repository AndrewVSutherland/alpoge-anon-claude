import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage

namespace Arithmetic.E.InlCondition.filterInProof.SubmoduleMCondition
open ArithmeticProofFramework Arithmetic.E Arithmetic.E.InlCondition RadialMetricAction

theorem mHy_2 : SubmoduleMConditionCondition := by
  intro _ _ valuationSubringInProof_116 hNM
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' hy hy' hMulIdentity_27 mHy_5 hF hcard
  have h2 := (valuationSubringInProof_116 S Z a b y y' e e' p m m' m'' hy hy' hMulIdentity_27 mHy_5 hF hcard).2
  have hm0 : 0 ≤ m := by
    obtain ⟨B, hB, -⟩ := hy
    exact (Nat.cast_nonneg _).trans hB
  have hPderivIdentity : 0 ≤ m' := by
    obtain ⟨B, hB, -⟩ := hy'
    exact (Nat.cast_nonneg _).trans hB
  have hByIdentity_2 : 0 ≤ S.lamBinEntropy_2 := by
    have hD : 0 ≤ S.TrdegOverCondition := (d.valueNonneg_4 hMulIdentity_27.1).trans hMulIdentity_27.2.2
    unfold PrimesPminLogPminData.lamBinEntropy_2
    exact div_nonneg (mul_nonneg (by norm_num)
        (add_nonneg hD (mul_nonneg S.hA.nonneg (by positivity))))
      S.hValuePos_2.le
  have hymImpl := (hNM S Z a y e p m m'' hy hF (by linarith)).2.2
  have hMIdentity_2 := (hNM S Z b y' e' p m' m'' hy' hF (by linarith)).2.2
  have hprodImpl : |y.firstMoment * y'.firstMoment| ≤ e * e' := by
    rw [abs_mul]
    exact mul_le_mul hymImpl hMIdentity_2 (abs_nonneg _) ((abs_nonneg _).trans hymImpl)
  rw [L2Filtration.matrixIdentity_23 (show ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 from A.mass)]
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp hprodImpl
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end Arithmetic.E.InlCondition.filterInProof.SubmoduleMCondition

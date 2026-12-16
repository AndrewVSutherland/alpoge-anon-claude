import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import P.GaussianGeometryEstimates.PrimeResidueTransfer.BoxCondition
import P.ResidueGeometry.PrimeErrorTerms.PairwiseLeLog

open scoped NNReal BigOperators
namespace Arithmetic.E.InlCondition.filterInProof.HeightTransferImpl
open Arithmetic.E Arithmetic.E.InlCondition ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

theorem transfer : HeightTransferImpl := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨xEqZero, ly, algebraMapIdentity_8⟩ := hy
  obtain ⟨closeInProof, hHy_3, hHy_2⟩ := hy'
  set B : Finset Nat.Primes := S.W.filter fun P => S.η < A.scalarColumnImage P y y' with hB
  have hsum := ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition.scalarColumnImageLePow d S.hA S.one_le xEqZero closeInProof ly hHy_3 B
  have hD0 := d.valueNonneg_4 (xEqZero.box closeInProof)
  have hη := S.hValuePos_2
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.scalarColumnImage P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := ArithmeticProofFramework.Ultralimits.PrimesCardCondition_2.logBound_26 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP logHeightInProof_8 => ?_⟩
  · unfold PrimesPminLogPminData.lamBinEntropy_2
    rw [le_div_iff₀ hη]
    nlinarith
  · have hc : A.scalarColumnImage P y y' ≤ S.η := not_lt.1 fun h => logHeightInProof_8 (Finset.mem_filter.2 ⟨hP, h⟩)
    have my := supportMonomialIff.2 ly
    have hMeasurableIdentity := supportMonomialIff.2 hHy_3
    obtain ⟨h1, h2⟩ := d.distLeScalarColumnImage one_pos xEqZero closeInProof my hMeasurableIdentity P
    have c0 := ArithmeticGaussianGeometry.scalarColumnImageNonneg P y y'
    have hR0Impl : (0 : ℝ) ≤ S.ratFuncSubmodule := Nat.cast_nonneg _
    have hSumEqDivLeIff : 0 ≤ 8 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
    have htrImpl : S.algebraicIndependentEqZero ^ 2 = 8 * (S.ratFuncSubmodule : ℝ) * S.η := Real.sq_sqrt hSumEqDivLeIff
    have hTraceIntermediateField : 0 ≤ S.algebraicIndependentEqZero := Real.sqrt_nonneg _
    have key : 8 * (S.ratFuncSubmodule : ℝ) * A.scalarColumnImage P y y' ≤ 8 * (S.ratFuncSubmodule : ℝ) * S.η := by gcongr
    have h2' := h2
    simp only [RadialMetricAction.conePairing, ArithmeticGaussianGeometry.resIdentity_3] at h2'
    have d0 := dist_nonneg (x := A.reduceFiltration P y) (y := A.reduceFiltration P y')
    have d1 := dist_nonneg (x := y) (y := y')
    refine ⟨hc, ?_, ?_, ?_⟩
    · calc dist (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y')
          = √(dist (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') ^ 2) :=
              (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(8 * (S.ratFuncSubmodule : ℝ) * S.η) := Real.sqrt_le_sqrt (h1.trans key)
        _ = S.algebraicIndependentEqZero := rfl
    · have hsq : dist y y' ^ 2 ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P y') ^ 2 + S.algebraicIndependentEqZero ^ 2 := by nlinarith
      nlinarith [mul_nonneg d0 hTraceIntermediateField]
    · nlinarith

theorem transferInProof_3 : HeightTransferCondition_36 := fun _ _ => transfer

end Arithmetic.E.InlCondition.filterInProof.HeightTransferImpl

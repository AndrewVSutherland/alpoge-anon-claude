import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.LocalDegreesAtPrimes.LipschitzStepBounds.Submonoid
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0

theorem lawClose : TypConditionCondition_6 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu isOpenMemTarget close algebraMapPrimrecSucc
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have tendstoGtAtTop : 0 ≤ r := hr ▸ valueNonneg _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.natDegreeNeEval_2 q).b (t • x) n = t * (A.natDegreeNeEval_2 q).b x n := fun t x n => by
    rw [← (A.natDegreeNeEval_2 q).natAbsEqMul t 0, L2Filtration.natAbsEqX]
  have evalBoundInProof : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.natDegreeNeEval_2 q).b x ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) - (A.natDegreeNeEval_2 q).b x' ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y))| ≤ e * (m * r) := fun x x' e he => by
    have := ((A.natDegreeNeEval_2 q).integralIdentityIdentity x x').2.2.2.2 _ L2Point.o ((A.natDegreeNeEval_2 q).integralIdentityIdentity ((m : ℝ≥0) • y) x).2.1 (A.natDegreeNeEval_2 q).integralIdentityEqZero
    rw [(A.natDegreeNeEval_2 q).valueEqZero_16, (A.natDegreeNeEval_2 q).valueEqZero_16, sub_zero, sub_zero, (A.natDegreeNeEval_2 q).distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3, hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((L2Filtration.distBound_2 hm _ _).trans he) (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤ (A.natDegreeNeEval_2 q).b (u i) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) := fun i => by
    have norm : radius (g i • y).shiftByNegFirstMoment = r := by
      rw [← hr, ← (A.natDegreeNeEval_2 q).distIdentity_5, ← (A.natDegreeNeEval_2 q).distIdentity_5, show (A.natDegreeNeEval_2 q).isUnitIffEval (g i • y) = g i • (A.natDegreeNeEval_2 q).isUnitIffEval y from
        (A.placeEq q (g i) y y L2Point.o).1, ← _root_.dist_smul (g i) ((A.natDegreeNeEval_2 q).isUnitIffEval y), (A.integralIdentityIdentity_3 q (g i) L2Point.o).2]
    have own := ((A.natDegreeNeEval_2 q).matrixEqDist (g i • y) ((m : ℝ≥0) • g i • y)).1
    have existsMatrixFull := (abs_le.1 (E.ValuationSubringMvPolynomial.subLeDist_10 (A.natDegreeNeEval_2 q) (g i • y) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y))
      ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • g i • y)))).1
    rw [L2Filtration.eqOrNeFieldSimpEq, matrixIdentity_2, matrixEqPow, norm, NNReal.coe_natCast] at own
    rw [norm] at existsMatrixFull
    have low : m * (r ^ 2 - δ * r) ≤ (A.natDegreeNeEval_2 q).b (g i • y) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (isOpenMemTarget i) tendstoGtAtTop]
    have := (abs_le.1 (evalBoundInProof _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have onePointInfinite := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at onePointInfinite
  have fibre := (abs_le.1 (evalBoundInProof _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.natDegreeNeEval_2 q).b h ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) - ∑ i, (A.natDegreeNeEval_2 q).b (u i) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left algebraMapPrimrecSucc (∑ i, c i).coe_nonneg]
  simp only [SubmoduleMaskElimMaskData.logInProof_2, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

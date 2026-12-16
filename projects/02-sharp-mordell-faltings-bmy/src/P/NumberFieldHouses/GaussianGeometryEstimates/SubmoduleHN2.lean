import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesIntegralIdentityCondition
import P.LocalDegreesAtPrimes.LipschitzStepBounds.SubmoduleHN

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.E.ValuationSubringMvPolynomial

theorem submoduleHN_2 (evalIdentityEvalDistinct : ConvIndexTheory.PrimesIntegralIdentityCondition_2) : PrimesSupportMonomialCondition_2 := by
  intro A q w Θ R N m submoduleInProof_37 hMvPolynomialIdentity_24 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.natDegreeNeEval_2 q).integralIdentity ((A.natDegreeNeEval_2 q).isUnitIffEval (m • w)) = 0 := ((A.natDegreeNeEval_2 q).integralIdentityIdentity (m • w) (m • w)).2.1
  have toSubmoduleInProof_3 : StepLogCondition ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := supportMonomialIff.2 (by simpa using hw.smul N)
  have mΘ : StepLogCondition Θ 1 ((N * R : ℕ) : ℝ) :=
    (supportMonomialIff.2 hΘ).lowNegLeNeg (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := evalIdentityEvalDistinct A one_pos (submoduleInProof_37.smul _) hMvPolynomialIdentity_24 toSubmoduleInProof_3 mΘ q _ hvol
  have h1 := ((A.natDegreeNeEval_2 q).matrixEqDist ((N : ℝ≥0) • w) (m • w)).1
  rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, matrixIdentity_9, matrixEqPow] at h1
  have h2 := (abs_le.1 ((A.natDegreeNeEval_2 q).distBound_13 ((N : ℝ≥0) • w ⊞₂ Θ) ((A.natDegreeNeEval_2 q).isUnitIffEval (m • w)))).2
  rw [(A.natDegreeNeEval_2 q).distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3] at h2
  have h3 := (A.natDegreeNeEval_2 q).natAbsEqMul m 0 Θ ((A.natDegreeNeEval_2 q).isUnitIffEval (m • w))
  rw [L2Filtration.natAbsEqX] at h3
  have hsq := powEqMatrix ((N : ℝ≥0) • w.shiftByNegFirstMoment) Θ.shiftByNegFirstMoment
  rw [← L2Filtration.eqOrNeFieldSimpEq, negAddRevEq, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3, matrixIdentity_4] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hMatrixIdentity_28 := mulLePow_26 (W := radius w.shiftByNegFirstMoment) (B := radius ((N : ℝ≥0) • w ⊞₂ Θ).shiftByNegFirstMoment) (I := conePairing w.shiftByNegFirstMoment Θ.shiftByNegFirstMoment)
    (T := radius Θ.shiftByNegFirstMoment) hN' hsq
  unfold NumberFieldPrimesPlaceDegData.matrixSupportMonomial
  rw [h3, L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, matrixIdentity_9]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.natDegreeNeEval_2 q).b Θ ((A.natDegreeNeEval_2 q).isUnitIffEval (m • w)) ≤ A.B.scalarColumnImage q ((N : ℝ≥0) • w) Θ
      + m * radius w.shiftByNegFirstMoment * radius ((N : ℝ≥0) • w ⊞₂ Θ).shiftByNegFirstMoment - N * m * radius w.shiftByNegFirstMoment ^ 2 := by
    nlinarith
  have hm2Impl := mul_le_mul_of_nonneg_left hMatrixIdentity_28 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * radius Θ.shiftByNegFirstMoment ^ 2 / (2 * N)) = m * m * (radius Θ.shiftByNegFirstMoment ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates

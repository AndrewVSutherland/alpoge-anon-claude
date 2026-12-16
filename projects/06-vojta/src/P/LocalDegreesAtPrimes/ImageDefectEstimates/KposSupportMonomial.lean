import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesSupportMonomialCondition
import P.LocalDegreesAtPrimes.ImageDefectEstimates.FinCoeInjective
import P.GaussianGeometryEstimates.ShearFamilies.ArithmeticFilter3
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace KposCeilNatCastTheory

theorem powEqRange_2 (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {p : A.F × A.F} (hp : E.subalgebraMvPolynomial p) :
    radius (E.ringHomBound p).shiftByNegFirstMoment ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.sumR), FiniteMassSubmoduleSystem.rank (E.sections (e + 1)) -
        (2 * E.sumR + 1) * ∑ v, (E.z v).firstMoment - E.sumR * (E.sumR + 1) * A.M.mass - (∑ v, (E.z v).firstMoment) ^ 2 := by
  have a := BinaryForms.Data.rangeEqSum E.toData hp.1
  have b := BinaryForms.Data.sumIdentity_3 E.toData hp.1
  rw [BinaryForms.Data.stepIdentityUnusedVariablesEq E.toData hp] at a b
  have hm : totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  rw [L2Filtration.powIdentity_3 hm, b]
  linarith

theorem sqrtSqValueNonnegEq (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {p p' : A.F × A.F} (hp : E.subalgebraMvPolynomial p) (hp' : E.subalgebraMvPolynomial p') :
    radius (E.ringHomBound p).shiftByNegFirstMoment = radius (E.ringHomBound p').shiftByNegFirstMoment := by
  rw [← Real.sqrt_sq (valueNonneg (E.ringHomBound p).shiftByNegFirstMoment), ← Real.sqrt_sq (valueNonneg (E.ringHomBound p').shiftByNegFirstMoment),
    powEqRange_2 A E hp, powEqRange_2 A E hp']

end KposCeilNatCastTheory

open KposCeilNatCastTheory in
theorem kposSupportMonomial (hclosedInProof : PadicValIntENNRealTheory.PrimesLogCondition_4) (hOneIdentity_19 : PadicValIntENNRealTheory.PrimesSupportMonomialCondition_7) : PrimesLogCondition_5 := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hCardLeR : C.E.sumR = k * R := by simp [BinaryForms.Data.sumR, C.range]
  have hs0 : ∀ v, (0 : A.idealMvPowerSeries) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hAlgebraicClosureIdentity_2 : C.E.subalgebraMvPolynomial (0, 1) := by simpa using SubBigOperatorsTheory.SupportMonomialCondition_3.existsMvPolynomialAeval C hs0
  have powMemSubmodule_2 : A.RangeStepCondition (C.E.ringHomBound (0, 1)) := by simpa [SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound] using SubBigOperatorsTheory.SupportMonomialCondition_3.fin C hs0
  have isIntegralInProof_15 : BinaryForms.IsIntegerStepWithin (C.E.ringHomBound (0, 1)) (k * R) := by simpa [SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound] using SubBigOperatorsTheory.SupportMonomialCondition_3.mulGeValuation C hs0
  refine ⟨PadicValIntENNRealTheory.rangeToReal A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (hclosedInProof A C.E hAlgebraicClosureIdentity_2 s).trans ?_
    have hD := A.valueNonneg_4 powMemSubmodule_2
    have differentiableOnEqExp : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [logInProof_6, C.lab, hCardLeR, C.diteEqLeftConstEq]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) differentiableOnEqExp]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have vMemSubmodule_2 : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have hsuImpl : ∀ v, (((q : ℕ) ^ m : ℕ) : A.idealMvPowerSeries) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hKposInProof : C.E.subalgebraMvPolynomial ((u : A.F), 1) := by simpa [hu] using SubBigOperatorsTheory.SupportMonomialCondition_3.existsMvPolynomialAeval C hsuImpl
  have e0 : C.ringHomBound 0 = C.E.ringHomBound (0, 1) := by simp [SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound]
  have e1 : C.ringHomBound ((q : ℕ) ^ m) = C.E.ringHomBound ((u : A.F), 1) := by simp [SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound, hu]
  obtain ⟨z', subringInProof_8, isIntegralInProof, -, totalDegreeEqElim⟩ := A.supportMonomialLeDist powMemSubmodule_2 (BinaryForms.IsIntegerStepWithin.existsComputableEffectiveCase isIntegralInProof_15) ((k : ℝ≥0)⁻¹)
  have hSupportMonomialEqBy : BinaryForms.IsIntegerStepWithin z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at isIntegralInProof
  have G := hOneIdentity_19 A C.E q hAlgebraicClosureIdentity_2 vMemSubmodule_2.ne' hKposInProof subringInProof_8 hSupportMonomialEqBy
  rw [hvu] at G
  push_cast at G
  have addBound_2 := BinaryForms.addBound_2 A.eNNRealLeMetric C.E.toData hk 1 (by simp) (by simpa using hAlgebraicClosureIdentity_2) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) hSupportMonomialEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at addBound_2
  have hm : totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have short := L2Filtration.distBound_2 hm z' ((k : ℝ≥0)⁻¹ • C.E.ringHomBound (0, 1))
  rw [L2Filtration.eqOrNeFieldSimpEq] at short
  have ContainsSpecialLinearPtsCondition : 0 ≤ radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment := valueNonneg _
  have hQ : radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment ^ 2 / k - 2 * radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment ≤
      (C.E.h A.eNNRealLeMetric).matrixLimUnder 1 z' (R + 1) - z'.firstMoment * ∑ v, (C.E.z v).firstMoment := by
    nlinarith [addBound_2, mul_le_mul_of_nonneg_right (short.trans totalDegreeEqElim) ContainsSpecialLinearPtsCondition]
  have hb : ((m : ℝ≥0) : ℝ) * ((radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k) ^ 2 - 2 * (radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k)) -
      2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k ≤
      (A.natDegreeNeEval_2 q).b ((k : ℝ≥0)⁻¹ • C.E.ringHomBound ((u : A.F), 1)) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • z')) := by
    have h := (A.natDegreeNeEval_2 q).natAbsEqMul (k : ℝ≥0)⁻¹ 0 (C.E.ringHomBound ((u : A.F), 1)) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • z'))
    rw [L2Filtration.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hClosedBallMembership : radius ((k : ℝ≥0)⁻¹ • C.E.ringHomBound (0, 1)).shiftByNegFirstMoment = radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k := by
    rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : radius ((k : ℝ≥0)⁻¹ • C.E.ringHomBound ((u : A.F), 1)).shiftByNegFirstMoment = radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k := by
    rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, sqrtSqValueNonnegEq A C.E hKposInProof hAlgebraicClosureIdentity_2, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := CastRingHomSeparableCondition.rBound_7 hm (Nat.cast_nonneg _) (supportMonomialIff.2 isIntegralInProof_15)
    push_cast at h
    linarith
  have step := Arithmetic.E.PminBigOperatorsTheory.filterInProof.SubmodulePrimesCondition.aMemIntermediateField (A.natDegreeNeEval_2 q) _ _ z' (m : ℝ≥0) _ _ hClosedBallMembership hX1 totalDegreeEqElim hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hinImpl : (m : ℝ) ^ 2 * (8 * (radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k) + 4) ≤ (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k) =
        4 * m * (R + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt hinImpl]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates

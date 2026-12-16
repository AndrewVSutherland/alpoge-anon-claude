import P.LocalDegreesAtPrimes.ImageDefectBasics.RangeMatrixCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace SupportMonomialCondition_3
variable {A : SubmoduleMaskElimMaskData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem existsMvPolynomialAeval (C : A.MvPolynomialPolynomialConstBallData k R H N z) {s : A.idealMvPowerSeries} (hs : ∀ v, s ≠ N v) : C.E.subalgebraMvPolynomial ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.natDegreeNeEval v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [BinaryForms.Data.natDegreeNeEval, C.E.cast v, C.existsIsUnitFactorial v, intMatrixCast, PrimesMassTheory.existsIdealMvPolynomial, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem fin (C : A.MvPolynomialPolynomialConstBallData k R H N z) {s : A.idealMvPowerSeries} (hs : ∀ v, s ≠ N v) : A.RangeStepCondition (C.ringHomBound s) := by
  have hp := existsMvPolynomialAeval C hs
  rw [SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound, ← C.E.stepIdentityUnusedVariablesEq hp]
  refine ⟨(C.E.rangeGtIsSaturated.image (·.fiber ((s : A.F), 1))).subset
    (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [BinaryForms.Data.stepIdentity_4, C.E.isSaturatedIdentity _ hp.1]
  exact SubmoduleSystem.GeneratedBy.map _ (C.E.submoduleSystem_2 (fun v => (C.E.fin v).2) _ _).1

theorem mulGeValuation (C : A.MvPolynomialPolynomialConstBallData k R H N z) {s : A.idealMvPowerSeries} (hs : ∀ v, s ≠ N v) :
    BinaryForms.IsIntegerStepWithin (C.ringHomBound s) (k * R) := by
  have hp := existsMvPolynomialAeval C hs
  have hR : C.E.sumR = k * R := by simp [BinaryForms.Data.sumR, C.range]
  rw [SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound, ← C.E.stepIdentityUnusedVariablesEq hp, ← hR]
  exact C.E.onePointInfty hp.1

end SupportMonomialCondition_3

theorem finInProof_10 : SupportMonomialCondition_3 := fun _ _ _ _ _ _ C _ hs =>
    ⟨SupportMonomialCondition_3.fin C hs, SupportMonomialCondition_3.mulGeValuation C hs⟩

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory

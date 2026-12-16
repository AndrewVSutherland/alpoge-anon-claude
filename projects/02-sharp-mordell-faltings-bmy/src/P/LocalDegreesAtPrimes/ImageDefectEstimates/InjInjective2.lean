import P.LocalDegreesAtPrimes.ImageDefectEstimates.DataResCondition
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace DataResCondition_2

theorem pairIdentity_8 {A : SubmoduleMaskElimMaskData} (π : A.PrImpl) (s : A.idealMvPowerSeries) : homogeneousCoords (onePointSubfield_2 (π.2 s)) = (Pair.finrankBound π s, 1) := by
  simp [onePointSubfield_2, homogeneousCoords, Pair.finrankBound, WittVector.constantCoeff_apply]

end DataResCondition_2

open DataResCondition_2 in
theorem injInjective_2 : DataResCondition_2 := by
  intro A k R H N z C π E' s hred hinj hoff
  have inj : Function.Injective (fun v => onePointAlgebraicClosure (N v : ZMod π.1)) :=
    Ultralimits.PrimesMassTheory.injectiveGtZMod.comp hinj
  unfold evalIdentity_7
  rw [ResidueGeometry.singleLeSumZeroLeEq π.1 _ _ _ E' (fun v => onePointAlgebraicClosure (N v : ZMod π.1)) (fun v => by simp) (fun v => ?_)
    (fun v => ?_), pairIdentity_8, E'.stepIdentityUnusedVariablesEq hoff]
  · simp [BinaryForms.Data.natDegreeNeEval, hred.1 v, C.existsIsUnitFactorial v, intMatrixCast, onePointAlgebraicClosure, homogeneousCoords]
  · rw [inj.extend_apply, hred.2.1 v, C.lab v]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory

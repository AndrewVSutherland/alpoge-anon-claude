import P.NumberFieldHouses.GaussianGeometryEstimates.SupportMonomialDerivationCondition
import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesSupportMonomialCondition
import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesSubCondition
import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesStepCondition

namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem boxSums (sumsImpl : LogPrimesLogCondition) (triangleInProof : SubBelowCondition) (step : SupportMonomialStepCondition) (extension : SupportMonomialDerivationCondition)
    (invariant : PrimesSubgroupEquivCondition_3) (lipschitz : PrimesIntegralIdentityCondition_5) (indicator : PrimesSubCondition_6) (triangleInProof_4 : PrimesIntegralIdentityCondition_4)
    (fromColsBound : PrimesSubCondition_3) (logPos : PrimesIntegralIdentityCondition_3) (mvPolynomialEqLam : PrimesMatrixCondition_6) (cross : PrimesSupportMonomialCondition_2)
    (triangleInProof_3 : PrimesSubCondition_4) (triangle : PrimesSubCondition_12) (index : PrimesSubCondition_5)
    (cardInProof_4 : InjectiveSupportMonomialCondition) (height : LogFinrankLogCondition) (reduction : PrimesBelowCondition) (mvPolynomialInProof_4 : LogCondition_7)
    (triangleInProof_2 : PrimesLogCondition_5) (level : PrimesStepCondition) : ModelConditionCondition_3 := fun A =>
  { nonneg := by norm_num
    box := ⟨sumsImpl A, triangleInProof A, step A, extension A⟩
    twist := ⟨invariant A, lipschitz A, indicator A, triangleInProof_4 A, fromColsBound A, logPos A, mvPolynomialEqLam A, cross A⟩
    len := ⟨triangleInProof_3 A, triangle A, index A⟩
    aevalEqAlgebraMap := ⟨cardInProof_4 A, @height A, @reduction A, @mvPolynomialInProof_4 A, @triangleInProof_2 A, @level A⟩ }

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates

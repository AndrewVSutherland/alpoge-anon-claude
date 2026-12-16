import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

def MatrixIntermediateFieldCondition_3 : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → arithmeticConstantTuple_4 l M ≤ arithmeticConstantTuple_4 l' M') ∧
  ∀ l M, arithmeticConstantTuple_4 l M ≤ (8 * M + 8) ^ (3 ^ l)

end Arithmetic.ConstantTuple

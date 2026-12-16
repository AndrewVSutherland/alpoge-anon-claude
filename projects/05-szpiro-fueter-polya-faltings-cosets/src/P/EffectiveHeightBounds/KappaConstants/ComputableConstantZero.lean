import P.AbcPolynomialMethod.AbcNullCertificates.ConstantZero
import P.NumberFieldHouses.IdealNormBounds.AbcStatementComputableRelativeAbc
import P.AbcPolynomialMethod.RankDimensionComparison.ComputablePrimrec

namespace Arithmetic.Roth

theorem computableConstantZero : Computable E.constantZero :=
  E.PosMatrixSubData.arithmeticInProof_105.2 E.ConstantFamily.comparisonConstantDiagonal E.auxiliaryConstant E.ConstantFamily.ncardCard_2 E.PosMatrixSubData.arithmeticInProof_105.1

end Arithmetic.Roth

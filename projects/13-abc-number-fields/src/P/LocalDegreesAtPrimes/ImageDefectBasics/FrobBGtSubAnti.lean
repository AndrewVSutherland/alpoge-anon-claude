import P.NumberFieldAbc.NumberFieldGaussianGeometry.BasisFinrankCharPrime
import P.LocalDegreesAtPrimes.ImageDefectBasics.Matrix
import P.LocalDegreesAtPrimes.ImageDefectBasics.MemIocHs
import P.LocalDegreesAtPrimes.ImageDefectBasics.IsEmptyOrNonemptyIsEmptyElim
import P.LocalDegreesAtPrimes.ImageDefectBasics.CardCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.LogInsert
import P.LocalDegreesAtPrimes.ImageDefectBasics.Primes
import P.LocalDegreesAtPrimes.ImageDefectBasics.LogLogNonneg

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

theorem frobBGtSubAnti : NumberFieldCondition_14 :=
  frobBGt basisFinrankCharPrime (cardCondition_21 degLogStep logLogNonneg
    (logMulNonneg matrixMatrix_7 matrixCondition_33) (logInsert matrixMatrix_7) finInProof_8
    (subNeZeroLog subAnti relGrpOver_8 subStep isEmptyOrNonemptyIsEmptyElim_2 mulOneStep finInProof_8)
        valueNonnegUnit_2)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

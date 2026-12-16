import P.LocalDegreesAtPrimes.ImageDefectSums.ArithmeticAllDegreesFormCondition
import P.LocalDegreesAtPrimes.ImageDefectSums.RelRelNonneg

namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open Arithmetic.AllDegreesForm.GaussianGeometryEstimates

theorem constantFamilyComparisonConstant_4 : PrimesSubCondition_4 :=
  assembleInProof relRelNonneg grpOverMono logIdeal_2

theorem assembleSupFinSummable : PrimesSubCondition_5 :=
  assembleSup supInf matrixMapOne finSummable hUInsert hUUnfoldMap hUScalar hUMatrix
      logIdeal_2

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

import P.NumberFieldHouses.GaussianGeometryEstimates.ArithmeticAllDegreesFormCondition

namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open Arithmetic.AllDegreesForm.GaussianGeometryEstimates

theorem assembleInProof (assemble : ArithmeticAllDegreesFormCondition_54) (le : PrimesSubCondition_15) (errCondition : NumberFieldPrimesCondition_4) : PrimesSubCondition_4 :=
  assemble le errCondition

theorem assembleSup (assemble : ArithmeticAllDegreesFormCondition_68) (matrixMapOne : PrimesSubCondition_11) (summable : SubSummableCondition)
    (hMap_306 : SubSummableCondition → PrimesSubCondition_16) (sup : SubSummableCondition → PrimesSubCondition_13)
    (inf : PrimesSubCondition_11 → SubSummableCondition → PrimesSubCondition_14) (lower : SubSummableCondition → PrimesSubCondition_18) (errCondition : NumberFieldPrimesCondition_4) :
    PrimesSubCondition_5 :=
  assemble (sup summable) (inf matrixMapOne summable) (lower summable) errCondition (hMap_306 summable)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

import P.NumberFieldHouses.IntegralPointsAllDegrees.Model2
import P.NumberFieldHouses.IntegralPointsAllDegrees.ExistsNontrivialNotNontrivialIff
import P.NumberFieldHouses.EffectiveCurveHeights.LamCondition
import P.NumberFieldHouses.IntegralPointsAllDegrees.Factorial
import P.NumberFieldHouses.IntegralPointsAllDegrees.LamNotLe
import P.NumberFieldHouses.IntegralPointsAllDegrees.LamLamNonneg
import P.NumberFieldHouses.IntegralPointsAllDegrees.SupportCoeff2
import P.NumberFieldHouses.IntegralPointsAllDegrees.PlaneModelValue
import P.NumberFieldHouses.IntegralPointsAllDegrees.HmonoRange
import P.NumberFieldHouses.EffectiveCurveHeights.ComputableCondition
import P.AbcRelativeForms.TowerExponentBounds.ValueNonnegUnfold
import P.NumberFieldHouses.IntegralPointsAllDegrees.FinrankLog

namespace Arithmetic.AllDegreesForm
open Arithmetic.D

theorem modelSubmoduleMono {B : ℕ → ℕ} (hB : HouseConditionCondition B) : ArithmeticAllDegreesFormCondition_66 (allDegreesFormRange B) :=
  lamNotLe _ _ _ _ _ valueNonnegUnfold_2 modelInProof_15 existsNontrivialNotNontrivialIff lamCondition_6 factorialInProof_125 submoduleMono_2 hB

theorem factorialGt_12 {B : ℕ → ℕ} (hB : HouseConditionCondition B) :
    ArithmeticCondition_5 fun a N _ => 9 * allDegreesFormRange B a N * (allDegreesFormRange B a N).factorial :=
  lamLamNonneg _ finrankLog (modelSubmoduleMono hB)

theorem rangeInProof_85 {B : ℕ → ℕ} (hB : HouseConditionCondition B) (hU : PlaneModel.NumberFieldFinitePlaceCondition_2)
    (hG : PlaneModel.NumberFieldModelCondition_2) (hC : PlaneModel.NumberFieldModelCondition) (hD : PlaneModel.AlgebraicNumbersGenusCondition)
    (hO : PlaneModel.NumberFieldAlgebraicNumbersCondition_5) : NumberFieldPlaneModelCondition (rangeInProof_9 (allDegreesFormRange B)) :=
  hmonoRange _ valueNonnegUnfold_2 (planeModelValue supportCoeff_15 hU hG hC hD hO)
    (modelSubmoduleMono hB)

end Arithmetic.AllDegreesForm

import P.DiophantineApplications.CrossRatioHeights.RangeCoeffRange
import P.DiophantineApplications.CrossRatioHeights.LeTrans
import P.DiophantineApplications.CrossRatioHeights.LeTrans2
import P.DiophantineApplications.CrossRatioHeights.HTcardExistsNatLeMulHeight
import P.DiophantineApplications.CrossRatioHeights.PrimrecCondition
import P.DiophantineApplications.CrossRatioHeights.PrimrecRange
import P.DiophantineApplications.CrossRatioHeights.ComputableRange2

namespace Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl

open Arithmetic.PreperiodicPoints

theorem leTransInProof_12 : NumberFieldFinrankCondition_199 :=
  leTransInProof_9 arithmeticCondition_93 finrankImageMatrixUnits liftConditionUnivFilter formCoeffCMul keyLift_2 arithmeticInProof_180

theorem leTransInProof_11 : NumberFieldSizeConditionCondition_2 := leTransInProof_5 arithmeticCondition_93 finrankImageMatrixUnits

theorem basisFinrank_9 : NumberFieldFinrankCondition_186 arithmeticExplicitInequalities_9 :=
  hTcardExistsNatLeMulHeight finrankIntermediateField_2 charZeroCharZeroOfInjectiveAlgebra_9 basisFinrank_4 finrankEquivFinOfCardEq

theorem primrecInProof_63 : Primrec arithmeticExplicitInequalities_9 := primrecCondition

theorem primrecRange_2 {B : ℕ → ℕ → ℕ} (hB : Primrec₂ B) : Primrec₂ (rangeInProof_13 B) :=
  primrecRange B hB

theorem computableRange_9 {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) : Computable₂ (rangeInProof_13 B) :=
  computableRange_6 B hB

end Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl

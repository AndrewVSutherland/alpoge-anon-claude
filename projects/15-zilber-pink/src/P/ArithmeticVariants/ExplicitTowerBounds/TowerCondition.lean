import P.ArithmeticVariants.SharpInequalityAssembly.QuotMonotoneConditionGradientData
import P.ArithmeticVariants.ExplicitTowerBounds.FinrankMinpolySubmodule
import P.ArithmeticVariants.GrowthSteps.HstepHsizeInlUniv
import P.ArithmeticVariants.GrowthSteps.HstepHcoordHcoordHspan2
import P.ArithmeticVariants.ExplicitTowerBounds.CutCardLeOfEmbedding
import P.ArithmeticVariants.ExplicitTowerBounds.MatrixCard
import P.ArithmeticVariants.ExplicitTowerBounds.HzeroIsEmpty
import P.ArithmeticVariants.ExplicitTowerBounds.LogPowBound
import P.ArithmeticVariants.ExplicitTowerBounds.LogInit
import P.ArithmeticVariants.ExplicitTowerBounds.Matrix
import P.ArithmeticVariants.ExplicitTowerBounds.HzeroEquivFin
import P.ArithmeticVariants.ExplicitTowerBounds.LogHcard
import P.ArithmeticVariants.ExplicitTowerBounds.HcardHv
import P.ArithmeticVariants.ExplicitTowerBounds.BGtQuot
import P.ArithmeticVariants.ExplicitTowerBounds.GluePointsHqHpq
import P.ArithmeticVariants.ExplicitTowerBounds.HcalcTopNonneg
import P.ArithmeticVariants.ExplicitTowerBounds.HcountHstep
import P.ArithmeticVariants.ExplicitTowerBounds.UnfoldLeSelfPow

namespace Arithmetic.PointsImpl

theorem towerCondition : TowerCondition :=
  rankFrames
    ⟨finrankMinpolySubmodule, hstepHsizeInlUniv, hstepHcoordHcoordHspan, cutCardLeOfEmbedding, hstepHcard_2, hzeroIsEmpty, logPowBound_3,
      logInit, finitePlaceLog_5, hzeroEquivFin, logHcard⟩

theorem towerCondition_8 : TowerCondition_7 :=
  towerCondition_3
    ⟨hcardHv, bGtQuot, gluePointsHqHpq, hcalcTopNonneg, hcountHstep, unfoldLeSelfPow⟩ towerCondition

end Arithmetic.PointsImpl

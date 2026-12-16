import P.ArithmeticVariants.GrowthSteps.QuotOfSizeElim
import P.ArithmeticVariants.GrowthSteps.HcoordHspan
import P.ArithmeticVariants.GrowthSteps.HstepHcoord
import P.ArithmeticVariants.GrowthSteps.HstepHadmissible
import P.ArithmeticVariants.GrowthSteps.AlgebraMapUniv
import P.ArithmeticVariants.GrowthSteps.PowBoundOneBound
import P.ArithmeticVariants.GrowthSteps.EvalEqUniv

namespace Arithmetic.PointsImpl
open Arithmetic.Variants.PointsImpl.HeightTransferCondition_4

theorem hstepHcoordHcoordHspan : HeightTransferCondition_4 :=
  evalEqUniv_2 (hstepHcoord quotOfSizeElim_2 hcoordHspan) hstepHadmissible_2 algebraMapUniv powBoundOneBound_4

end Arithmetic.PointsImpl

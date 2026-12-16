import P.EffectiveAbelianVarieties.AnalyticCones.PowIdentity
import P.EffectiveAbelianVarieties.AnalyticCones.IsAlgebraicValuationCondition

namespace AllData.AlgebraicNumbersCondition

open NumberField AlgebraicNumberSetting
variable {K : snocLast} [NumberField K] {w : MatrixSubmoduleArithmeticAction K}

theorem zIdentity_15 (E : RankMatrixCondition w) {N : ℕ} (hw : ¬ Dv w N) {g : DualCondition K} (hg : E.IsAlgebraicValuationCondition g) {z : AlgebraicNumbers}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using powIdentity_254 E hw hg hz

end AllData.AlgebraicNumbersCondition

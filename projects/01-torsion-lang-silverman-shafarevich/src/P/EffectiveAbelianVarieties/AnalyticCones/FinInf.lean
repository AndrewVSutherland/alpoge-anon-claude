import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.ComplexTori.AllData
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.SumIdentity

namespace ChartsAndUniformization

open NumberField AlgebraicNumberSetting AllData
variable {K : snocLast} [NumberField K]

theorem finInf : SurjectiveNsmulAddMonoidHomCondition := by
  exact toAlgebraExp dimImp allData

end ChartsAndUniformization

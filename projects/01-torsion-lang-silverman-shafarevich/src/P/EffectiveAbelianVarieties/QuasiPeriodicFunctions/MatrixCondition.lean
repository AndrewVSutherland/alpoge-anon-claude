import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

namespace subgroupInProof_3

open AlgebraicNumberSetting ChartsAndUniformization ThetaCharacteristics.K Matrix
open AllData NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def MatrixCondition_7 (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : ZmultiplesCarrier n → ZmultiplesCarrier n') : Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, mapsToIdentity Ω' (existsEncArr (φ a)) = N *ᵥ mapsToIdentity Ω (existsEncArr a)

end

end subgroupInProof_3

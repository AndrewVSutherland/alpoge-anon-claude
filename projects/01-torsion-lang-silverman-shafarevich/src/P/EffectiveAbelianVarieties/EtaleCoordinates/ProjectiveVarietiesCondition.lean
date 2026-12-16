import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas3
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbersMatrixIntermediate
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubmoduleCondition

namespace subgroupInProof_3

open AlgebraicNumberSetting ComplexTori ChartsAndUniformization ThetaCharacteristics.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def ProjectiveVarietiesCondition_3 (Ω : Matrix n n ℂ) (φ : ZmultiplesCarrier n → ZmultiplesCarrier n) : Prop :=
  ∃ N : Matrix n n ℂ, ∀ a, mapsToIdentity Ω (existsEncArr (φ a)) = N *ᵥ mapsToIdentity Ω (existsEncArr a)

end subgroupInProof_3

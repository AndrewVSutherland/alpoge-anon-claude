import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.EtaleCoordinates.EtaleCoordinates
import P.EffectiveAbelianVarieties.ComplexUniformization.OpensScheme

namespace AllData

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain AlgebraicNumberSetting
variable {K F : snocLast}

def inlIdentity {I : Type} (y : I → K) : I → AlgebraicNumbers := fun i => y i

end AllData

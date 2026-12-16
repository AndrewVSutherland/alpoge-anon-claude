import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition
import Mathlib

namespace AlgebraicNumberSetting

open Height
section primeAlgebraicNumbers
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

variable {k}

def PadicAlgClCondition_4 (z : k) : Prop := ∀ ι : k →+* PadicAlgCl p, ‖ι z‖ = 1

end primeAlgebraicNumbers

end AlgebraicNumberSetting

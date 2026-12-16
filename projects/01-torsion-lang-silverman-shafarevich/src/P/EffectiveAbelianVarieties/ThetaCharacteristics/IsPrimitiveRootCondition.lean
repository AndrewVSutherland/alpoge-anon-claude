import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsRat

namespace ChartsAndUniformization

open Matrix MvPolynomial ThetaCharacteristics.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def IsPrimitiveRootCondition (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end ChartsAndUniformization

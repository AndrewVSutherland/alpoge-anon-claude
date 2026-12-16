import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.FinrankBound
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable

namespace ComplexTori

open AlgebraicNumberSetting Height ChartsAndUniformization ThetaCharacteristics.K Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def SubmoduleCondition_5 {k : Type} [Field k] (E : ℚ → k) (θ : ZmultiplesCarrier n → k) (g : k → k) (N : ℕ)
    (U : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n) : Prop :=
  (∀ l ∈ submoduleInProof_19 n, U l ∈ submoduleInProof_19 n) ∧ ∀ a, N • a ∈ submoduleInProof_19 n → g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ submoduleInProof_19 n → g (E (subIsSymm a b)) = E (subIsSymm (U a) (U b))

end

end ComplexTori

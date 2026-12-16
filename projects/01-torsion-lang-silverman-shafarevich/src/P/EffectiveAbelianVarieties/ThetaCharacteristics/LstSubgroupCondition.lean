import P.EffectiveAbelianVarieties.ComplexUniformization.DepCondition
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev ClosedAppSubAppData (L : snocLast) (n : Type) := DualCondition L →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)

def LstSubgroupCondition {L : snocLast} (E : ℚ → AlgebraicNumbers) (θ : ZmultiplesCarrier n → AlgebraicNumbers) (Φ : ClosedAppSubAppData L n) : Prop :=
  ∀ τ (a a' : ZmultiplesCarrier n), Φ τ a = a' → ∃ c : AlgebraicNumbers, c ≠ 0 ∧ (fun b => τ.1 (subIffIdeal 4 E θ a b)) = c • subIffIdeal 4 E θ a'

end ThetaConstants.K

end

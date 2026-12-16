import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.XIdentity
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SymIsRat

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K

theorem algebraicNumbersIdentity_2 (e : AlgebraicNumbers →+* ℂ) : ∃ E : ℚ → AlgebraicNumbers, ∀ t, e (E t) = ex t := by
  choose E hE using fun t : ℚ => xIdentity_89 e (SpanBoundArithmeticActionCondition.isAlgebraicInProof_12 t)
  exact ⟨E, hE⟩

end ThetaConstants.K

end

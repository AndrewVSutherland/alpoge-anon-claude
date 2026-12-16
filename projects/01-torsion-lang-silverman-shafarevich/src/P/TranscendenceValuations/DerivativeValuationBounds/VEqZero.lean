import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.DerivativeValuationBounds.LinearMapIff
set_option autoImplicit false

namespace UniformBounds.UnreachableTacticUnusedTacticTheory

theorem vEqZero : UniformBounds.MatrixIsHomogeneousCondition := by
  intro k K _ _ _ _ fg σ _ _ z tb
  obtain ⟨D, du⟩ := derivationIdentity_6 tb
  exact ⟨⟨D, ⟨fg, tb, du⟩, fun D' h => funext fun a => existsDerivation_4 tb fun b => (h.dual a b).trans (du a b).symm⟩,
    fun z' E h => ⟨valueNeZero_11 tb h.dual, fun D' h' u => evalIdentity_119 tb h'.dual E u⟩⟩

end UniformBounds.UnreachableTacticUnusedTacticTheory

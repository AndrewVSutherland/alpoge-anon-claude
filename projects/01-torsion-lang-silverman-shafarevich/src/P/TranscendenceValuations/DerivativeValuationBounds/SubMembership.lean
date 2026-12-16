import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.DerivativeValuationBounds.PolynomialIdentity
set_option autoImplicit false

namespace UniformBounds.UnreachableTacticUnusedTacticTheory

theorem subMembership : UniformBounds.SubringSubCondition := by
  intro k K _ _ _ _ ι κ _ _ z x a
  refine valuationSubringLePow (ht z) (fun O => le_max_left _ _) (fun O s m => ?_) a
  obtain ⟨b, rfl⟩ := m
  exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ b))

end UniformBounds.UnreachableTacticUnusedTacticTheory

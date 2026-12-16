import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.DerivativeValuationBounds.VarsMkFintype
set_option autoImplicit false

namespace UniformBounds.UnreachableTacticUnusedTacticTheory

theorem uniformBounds_20 (uniformBounds : UniformBounds.UpdateSubringCondition) : UniformBounds.IsTranscendenceBasisOverCondition := by
  intro k Ω R _ _ _ _ _ _ _ _ fg τ κ _ _ _ _ t u O i tt natDegreeBound
  have := (uniformBounds k R fg (τ ⊕ κ) O u i natDegreeBound).1.1
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨s, hs⟩ := not_forall.1 n
  exact valuationBound_74 O tt natDegreeBound.1 natDegreeBound.2.1 natDegreeBound.2.2 s hs _ rfl

end UniformBounds.UnreachableTacticUnusedTacticTheory

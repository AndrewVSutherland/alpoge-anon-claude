import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.DerivativeValuationBounds.SMemEval
set_option autoImplicit false

theorem UniformBounds.LtAleph0OfFiniteLtAleph0IffFiniteTheory.valuationIff : UniformBounds.RelativeInequalityAtValuation := by
  intro k K _ _ _ _ _ σ _ _ z D isHomogeneousIdentity O h
  have := h.1
  exact (UniformBounds.LtAleph0OfFiniteLtAleph0IffFiniteTheory.sMemEval z D isHomogeneousIdentity.tb isHomogeneousIdentity.dual O h.2).imp_left fun q a => (q a).imp fun u e => ⟨e.1, by rw [one_mul, pow_one]; exact e.2⟩

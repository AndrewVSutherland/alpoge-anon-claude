import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.DerivativeValuationBounds.ValuationCoeffPderiv

set_option autoImplicit false
namespace UniformPoints.InvLeOneAdjoinSpanTheory
theorem uniformPoints_11 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformPoints.OverEvalCondition_2 := by
  intro k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity O y pMemIdeal ⟨yo, D', f, mvPolynomialIff⟩
  obtain ⟨n, ch⟩ := (vEqZero k K fg σ y f.tb).2 z D isHomogeneousIdentity
  exact ⟨n, comapIdentity_2 yo mvPolynomialIff (ch D' f), fun π un p p0 => valuationIdentity pMemIdeal f.dual mvPolynomialIff un _ p p0 le_rfl⟩
end UniformPoints.InvLeOneAdjoinSpanTheory

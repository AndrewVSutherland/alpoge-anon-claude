import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.ValuationIntegrality.TopIsIntegrallyClosedIn

set_option autoImplicit false
namespace UniformPoints.CeilDivLeIffLeMulIsDiscreteTheory

theorem ht1Impl : UniformPoints.AdjoinRangeCondition_3 := fun _ _ _ _ _ _ _ _ _ _ _ _ f _ _ ξ top _ hΔ _ ⟨O, pMemIdeal, hξ, v, sumLeMul⟩ => rangeEqIdeal f.tb ξ top hΔ O pMemIdeal hξ v sumLeMul
end UniformPoints.CeilDivLeIffLeMulIsDiscreteTheory

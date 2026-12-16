module
public import P.DiophantineApplications.CurveFunctionFields.CharZeroTranscendentalCondition
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields

namespace ValuationSubringRangeCondition

theorem isIntegralInProof_5 {k K : Type} [Field k] [Field K] [Algebra k K] {x : K}
    (hx : ∀ O : ValuationSubring K, AlgebraMapCondition_8 k K O → x ∈ O) : IsIntegral k x := by
  by_contra hxR
  have hx' : x ∉ (integralClosure k K).toSubring := hxR
  obtain ⟨V, hVarsSubsetV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx'
  exact hxV (hx V fun c => hVarsSubsetV (isIntegral_algebraMap (x := c)))

end ValuationSubringRangeCondition

theorem closedIsIntegral : ValuationSubringRangeCondition := by
  intro k K _ _ _ hK x hx
  exact hK.closed x (ValuationSubringRangeCondition.isIntegralInProof_5 hx).isAlgebraic

end Arithmetic.CurveFunctionFields

import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.ValuationIntegrality.PowLePowRightMt

set_option autoImplicit false
namespace UniformPoints.MtCardLtOfInjectiveOfNotMemTheory.W
open UniformPoints.W
theorem logLeFinrank (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) : UniformPoints.W.BinaryPolynomialTopCondition := by
  refine ⟨fun s => s * (s * (s + 1)) ^ s, fun s => Bd.mono (j := 4) (.mul .subInProof_2 (.pow (.mul .subInProof_2 (.succImpl .subInProof_2)) .subInProof_2)), fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity hs ι _ x l u b J existsAnalyticAtMulPos y _ j j0Impl t mt t' mt'
  have p := UniformBounds.IsLowerSetToDegLexTheory.valuationEqOne_2.1 existsAnalyticAtMulPos.2.2.1
  have f := fun m => (uniformBounds_3 k K fg σ z D isHomogeneousIdentity m).1
  by_cases b0Impl : x b = 0
  · exact sMemEval f hs existsAnalyticAtMulPos.2.2.2 (mul_ne_zero existsAnalyticAtMulPos.2.1 one_ne_zero) (p none) (fun i => by simp [y, b0Impl]) j0Impl mt mt'
  · refine sMemEval f hs existsAnalyticAtMulPos.2.2.2 (mul_ne_zero existsAnalyticAtMulPos.2.1 b0Impl) (p (some b)) (fun i => ?_) j0Impl mt mt'
    rw [mul_assoc, mul_div_cancel₀ _ b0Impl]
    exact p (some (J i))
end UniformPoints.MtCardLtOfInjectiveOfNotMemTheory.W

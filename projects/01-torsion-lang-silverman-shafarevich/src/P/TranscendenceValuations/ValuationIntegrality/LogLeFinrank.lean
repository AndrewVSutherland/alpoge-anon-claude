import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.ValuationIntegrality.PowLePowRightMt

set_option autoImplicit false
namespace UniformPoints.MtCardLtOfInjectiveOfNotMemTheory
theorem logLeFinrank (matrixInProof_23 : SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) : UniformPoints.BinaryPolynomialTopCondition := by
  refine ⟨fun s => s * (s * (s + 1)) ^ s, ((matrixInProof_23 id _).2 Computable.id ((matrixInProof_23 _ id).2 ((matrixInProof_23 id _).2 Computable.id Computable.succ).2.1 Computable.id).2.2.1).2.1, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity hs ι _ x l u b J existsAnalyticAtMulPos y _ j j0Impl t mt t' mt'
  have p := UniformBounds.IsLowerSetToDegLexTheory.valuationEqOne_2.1 existsAnalyticAtMulPos.2.2.1
  have f := fun m => (uniformBounds_3 k K fg σ z D isHomogeneousIdentity m).1
  by_cases b0Impl : x b = 0
  · exact sMemEval f hs existsAnalyticAtMulPos.2.2.2 (mul_ne_zero existsAnalyticAtMulPos.2.1 one_ne_zero) (p none) (fun i => by simp [y, b0Impl]) j0Impl mt mt'
  · refine sMemEval f hs existsAnalyticAtMulPos.2.2.2 (mul_ne_zero existsAnalyticAtMulPos.2.1 b0Impl) (p (some b)) (fun i => ?_) j0Impl mt mt'
    rw [mul_assoc, mul_div_cancel₀ _ b0Impl]
    exact p (some (J i))
end UniformPoints.MtCardLtOfInjectiveOfNotMemTheory

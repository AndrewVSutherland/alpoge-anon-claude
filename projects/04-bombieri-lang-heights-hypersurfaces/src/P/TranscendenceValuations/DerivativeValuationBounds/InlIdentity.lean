import P.TranscendenceValuations.DerivativeValuationBounds.MemMaxGenEigenspaceEnd
import P.TranscendenceValuations.DerivativeValuationBounds.AdjoinNeTop

set_option autoImplicit false
namespace UniformBounds.DerivativeMonomialSuccGenTheory

theorem inlIdentity (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (rat : UniformBounds.MvPolynomialAnalyticOnNhdCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) : UniformBounds.MatrixDerivationCondition_2 := by
  intro F K _ _ _ _ r ψ B μ δ gt aMemIntermediateField li top hδ
  obtain ⟨L, _, _, _, _, j, fr⟩ := evalEqSum.2 F K gt.1 (AlgebraicClosure F)
  obtain ⟨d, hd⟩ := existsSubringIsIntegralElem j fr.1 δ
  exact submoduleMemSubring j fr.1 ((evalEqSum.1 F (AlgebraicClosure F) L K j gt.1 aMemIntermediateField fr).2.1 _ ψ li) top hδ hd fun ⟨K₀, t, tr, evalEqSuccAbove⟩ => adjoinNeTop j sub rat gt fr.1 K₀ t tr evalEqSuccAbove

end UniformBounds.DerivativeMonomialSuccGenTheory

import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.CenterInvariant
set_option autoImplicit false

namespace UniformPoints.InvLeOneAdjoinSpanTheory.C
theorem valuationBound_15 (uniformPoints : UniformPoints.C.TrdegAdjoinCondition) (valueNeZero_48 : UniformPoints.C.ValuationSubringInsertCondition) (hcnImpl : UniformPoints.C.AlgebraMapMatrixCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (natDegreeBound : UniformBounds.UpdateSubringCondition) : UniformPoints.C.ValuationSubringMvPolynomial_2 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E isHomogeneousIdentity evalEqSuccAbove submoduleZMod μ c m0 al
  obtain ⟨𝒱, I, valuationSubringInProof_2, un, hU⟩ := valueNeZero_48 k K M σ z D y E isHomogeneousIdentity evalEqSuccAbove submoduleZMod μ
  have rr := (uniformPoints_9 k K isHomogeneousIdentity.fg σ z D isHomogeneousIdentity).1 μ
  have := (valuationSubringInProof_2 I (.inl rfl)).1.1
  obtain ⟨m, l, p, q, r⟩ := sMemEval (R := UniformPoints.C.submoduleInProof_30 D μ) isHomogeneousIdentity submoduleZMod vEqZero natDegreeBound (fun O h => (valuationSubringInProof_2 O (.inr h)).2)
    (fun a g => ⟨fun h => ((hU a _).1 (Submodule.subset_span ⟨a, le_rfl, g, h, rfl⟩)).1, fun h => (valuationBound_14 un _).elim fun n w => zMemRange (idealSpan_4 isHomogeneousIdentity submoduleZMod) ((hU n _).2 ⟨h, w⟩)⟩)
    (fun w h g a => (hcnImpl k K M σ z D y E isHomogeneousIdentity evalEqSuccAbove submoduleZMod w h).1 g ((rr w).2.2.1 m0 g a)) (uniformPoints k M submoduleZMod.fg _) al
  exact ⟨m, l, (rr m).2.2.2 p q r⟩
end UniformPoints.InvLeOneAdjoinSpanTheory.C

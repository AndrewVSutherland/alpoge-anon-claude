import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.CurvePlaces.MinpolyOver

set_option autoImplicit false
namespace UniformPoints.TopEtaTheory.W
open IntermediateField Set

theorem finSuccEquivGtScalarColumnImage (eta : UniformBounds.ValuationSubringPolynomialCondition) (uniformPoints_15 : UniformPoints.AlgebraicIndependentAdjoinCondition) : UniformPoints.W.MvPolynomialTotalDegreeCondition_26 := by
  classical
  rintro k K _ _ _ _ n s z θ T ⟨-, hz, top, hs, hT, powerSeries, h⟩
  have top' : adjoin (adjoin k (range z)) {θ} = ⊤ := restrictScalars_injective k (by
    rw [adjoin_adjoin_left, union_singleton, top]
    rfl)
  have : FiniteDimensional (adjoin k (range z)) K := by
    have := adjoin.finiteDimensional (hz.isAlgebraic_field.isAlgebraic θ).isIntegral
    rw [top'] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  refine rangeEqIdeal uniformPoints_15 hz.1 hs eta top' T hT powerSeries fun τ m => ?_
  obtain ⟨φ, toOverBaseChange, q⟩ := h τ (by simpa only [Finset.mem_insert] using m)
  refine ⟨φ, toOverBaseChange, fun O o => (le_mul_of_one_le_right' (UniformBounds.oneBound_2 _ O)).trans (q O o), fun O o => le_trans ?_ (q O o)⟩
  rw [map_mul]
  exact mul_le_mul' le_rfl (UniformBounds.heightBound ![τ] O 0)
end UniformPoints.TopEtaTheory.W

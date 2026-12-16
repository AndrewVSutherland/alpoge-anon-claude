module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateFieldAlgebraicClosure

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem algebraMapCoeff_3 : TopFormModelSmulCondition_2 := by
  intro g L K _ _ _ m c hc
  change ((algebraMap L m.ring c * m.coeff : m.ring) : K) • _ = algebraMap L K c • m.natDegreeIdentity
  rw [TopFormModel.natDegreeIdentity, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, mul_smul]
  rfl

end Arithmetic.AbelianHeights

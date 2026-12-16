import P.FaltingsHeightBounds.SiegelReductionConstants.DvdTransPolynomialIdentity
import P.SiegelModularVarieties.ThetaCharacteristicMaps.FactorialRange
import P.SiegelModularVarieties.ThetaCharacteristicMaps.MemNthRootsMultiset

set_option autoImplicit false

namespace SiegelModularVarieties.N

theorem nontrivialTensorProduct : ArithmeticActionPolynomialIdentity ∧ BaseUnivFilterCondition ∧ FromBlocksCondition_2 ∧ SubMembershipSubIffCondition (factorialBound_15 PosDefIsUnitTheory.size) (factorialRange_4 PosDefIsUnitTheory.size) (rangeFactorial_8 PosDefIsUnitTheory.size) ∧ SubMembershipMatrixCondition_2 dualRel rel :=
  ⟨polynomialIdentity_11, haveINeZero_4, dvdTransPolynomialIdentity, factorialBoundSize, dualRelRel⟩

end SiegelModularVarieties.N

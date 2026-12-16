import P.SiegelModularVarieties.TangentSpaceHeights.SubringPadicAlgCl
import P.MumfordTateHeights.EffectiveLieBounds.AlgebraicIndependentAlgebraMap
import P.SiegelModularVarieties.LieNormalizers.ValuationBound

set_option autoImplicit false

namespace SiegelModularVarieties.hPowIdentity_8
open SiegelModularVarieties.GaloisOrbitLemmas
theorem all : (MatrixSubmoduleCondition_2 → PrimeOddCondition) ∧ (F.SubfieldCountableCondition → NumberFieldValuationSubringCondition) ∧ (F.SubfieldCountableCondition → NumberFieldPrimeCondition) ∧ NumberFieldFinrankCondition_2 ∧ (F.SubfieldCountableCondition → NumberFieldIsAlgebraicCondition) ∧ (IntegralClosureBounds.H3Impl → IntegralClosureBounds.colIdentityMemValuationSubring → FiniteDimensionalFinrankCondition_2) ∧
    (IntegralClosureBounds.CharZeroIsAlgClosedCondition_15 → SubalgebraIsTranscendenceBasis) ∧ (CharZeroIsAlgClosedCondition_23 → BinaryPolynomialIsAlgClosedCondition → IntegralClosureBounds.CharZeroIsAlgClosedCondition_15 → MatrixSubmoduleCondition_2 → SubringCharZeroCondition_8) ∧ IntermediateFieldIsAlgClosed :=
  ⟨adjoinIffSubmodule, valuationIdentity_10, hasDerivAtEqEta, factorialBound, fixElim, valInProof, fMembershipLeftNeZeroOfMul, existsIntermediateFieldSubmodule, valuationBound_5⟩
end SiegelModularVarieties.hPowIdentity_8

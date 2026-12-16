import P.PureShimuraBounds.CanonicalModels.LieTop
import P.PureShimuraBounds.CanonicalModels.Filter
import P.PureShimuraBounds.CanonicalModels.ToSubmoduleColIdentity

set_option autoImplicit false
namespace PureShimuraBounds.CanonicalModels.ForAllDataInProof
variable (H : subalgebraValuationSubring) {F : ℕ → ℕ} (g : submoduleCompletion F)
include H g
theorem analyticAtLeTrans : SubringMatrixCondition F :=
  IsHomogeneousMaxSizeTheory.analyticAtLeTrans ⟨H.lv, H.addBound_3, H.mulVecLinArithmeticAction, H.lieClosure, H.boundedDegreePolynomial, H.it, H.ho, H.colIdentity, H.ja, H.pr, H.id, normBoundInProof_27 H, idealMvPowerSeries.mulVecMulVecMulNonsingInv (elimDistinct H) H.h2⟩ (containsSpecialLinearLeTrans_2 H) g
theorem toSubmoduleColIdentity : CasesZeroCondition_2 F := ContinuousIdMapMatrixApplyTheory.toSubmoduleColIdentity H.boundedDegreePolynomial H.colIdentity H.pr (memInProof_2 H) g (analyticAtLeTrans H g)
theorem all : SubalgebraAddSubgroupCondition F → ValCondition_5 F → SubMembershipSubgroupEquivCondition F → FiniteDimensionalSubringCondition F → MatrixSubalgebraCondition_2 F → SubmoduleIsHomogeneousCondition F → ModelSpecCondition_3 (casesZero^[9] F) := szpiroColIdentity H (fun _ => toSubmoduleColIdentity H) g
theorem cardIdentity : SubalgebraAddSubgroupCondition F → ValCondition_5 F → SubMembershipSubgroupEquivCondition F → FiniteDimensionalSubringCondition F → MatrixSubalgebraCondition_2 F → SubmoduleIsHomogeneousCondition F → GeneralTypeCardCondition (casesZero^[9] (casesZero^[9] F)) := cardEqAdjoin H (fun _ => toSubmoduleColIdentity H) g
end PureShimuraBounds.CanonicalModels.ForAllDataInProof

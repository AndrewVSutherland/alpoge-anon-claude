import P.MixedShimuraVarieties.JacobiForms.ForAllDataCondition

set_option autoImplicit false
namespace IndTheory
open OptimalSubvarieties

def ForAllDataSubgroupConditionCondition_2 : Prop := NumberFieldMvPolynomialCondition_34 ForAllDataInProof
def KeepCondition : Prop := SubgroupCondition_4 ∧ SubgroupAevalIdentityCondition
theorem adjoinEqTop_3 (s : AddSubgroupRowCondition) (overComap : ClsCondition) (ind : BallAlgebraicIndependentCondition) (pairIdentitySubmoduleMatrix_2 : ForAllDataSubgroupConditionCondition) (pairIdentitySubmoduleMatrix : JacobiForms.ForAllDataCondition_2) (a : ForAllDataSubgroupConditionCondition_2) : KeepCondition :=
  have z := overComap _ s (ind _ s a)
  ⟨pairIdentitySubmoduleMatrix_2 z, pairIdentitySubmoduleMatrix z⟩
end IndTheory

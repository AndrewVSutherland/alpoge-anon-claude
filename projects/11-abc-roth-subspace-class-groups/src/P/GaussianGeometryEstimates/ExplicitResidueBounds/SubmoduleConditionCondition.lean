import P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleCondition2
import P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleSubringCondition
import P.GaussianGeometryEstimates.ExplicitResidueBounds.PrimeNeZeroCondition
import P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleLogCondition
import P.GaussianGeometryEstimates.ExplicitResidueBounds.LocCondition
import P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmodulePrimesCondition
import P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleCondition

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.TranslationMassTheory

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ExplicitBounds.SubalgebraDifferentiableOnCondition

def SubmoduleConditionLocCondition : Prop :=
  PrimeNeZeroCondition_83 ∧ SubmoduleLogCondition ∧ SubmoduleInjectiveCondition_2 ∧ SubmoduleCondition_77 ∧ SubmoduleSubringCondition_7 ∧
    SubmoduleSubringCondition_6 ∧ LocCondition_4 ∧ SubmodulePrimesCondition_6 ∧ ExplicitBoundsCondition_29

theorem dsimpZMod_3 : SubmoduleConditionLocCondition :=
  ⟨dsimpZMod_2, elimNodeEval, keySubgroupEquiv_2, submoduleCondition_14, submoduleConditionSupportMonomial,
    hsSubring, locCondition, kposAdm, rangeIdentityMulSub⟩

def SubmoduleConditionCondition_52 : Prop :=
  SubmoduleCondition_68

theorem castNonneg : SubmoduleConditionCondition_52 :=
  castNonneg_5

end ExplicitBounds.TranslationMassTheory

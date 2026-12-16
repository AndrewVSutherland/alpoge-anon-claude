import P.SpecialClosureComplexity.HilbertFunctionBounds.CanonicalHeightsSubgroupZMod
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.SpecialClosureComplexity.HilbertFunctionBounds.EvalLePow
import P.SpecialClosureComplexity.AuxiliaryModularForms.SubgroupEvalAlgHom
import P.InvariantKernelsAndNorms.RootOfUnityAverages.NhdsCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NumberFieldFullCondition.C
open PureShimura ValInvImpTheory
open InvariantKernel (PlaceValuationIdentityCondition)
variable (S : EvenAevalIdentityValuationData) (D : Dt) (n : ℕ)
def cardCondition_48 := valuationLePow fun h : AuxiliaryModularForms.UltrafilterDerivationCondition_2 => h n
def cardConditionAlg_2 := valuationLePow fun h : AuxiliaryModularForms.CoeffLogCondition => h n
def cardConditionAlg_4 := valuationLePow fun h : AuxiliaryModularForms.ValuationSubringCondition_2 S => h n
def cardConditionAlg_5 := valuationLePow fun h : AuxiliaryModularForms.SubringPderivGtCondition S => h n
def cardConditionAlg := valuationLePow fun h : AuxiliaryModularForms.NumberFieldPolynomialCondition_2 S => h n
def cardConditionAlg_3 := valuationLePow fun h : IsAlgebraicSubringCondition_2.CardCondition_4 => h n
def algMatrixCondition := valuationLePow fun h : InvariantKernel.PrimrecPrimrecRelCondition_2 => h n
def algInProof_6 := valuationLePow fun h : InvariantKernel.ValuationSubringOverCondition_3 => h n
def algInProof_5 := valuationLePow fun h : InvariantKernel.matrixCondition_8 => h n
def algInProof_4 := valuationLePow fun h : SpecialClosureComplexity.CardConditionLogCondition S ∧ PlaceValuationIdentityCondition D => h.1 D h.2
def algInProof_9 := valuationLePow fun h : IsAlgebraicSubringCondition_2.SubringSubalgebraCondition_6 S ∧ PlaceValuationIdentityCondition D => h.1 D h.2
def algInProof_3 := valuationLePow fun h : AuxiliaryModularForms.AlgEtaleCoordinatesCondition S ∧ PlaceValuationIdentityCondition D ∧ IsAlgebraicSubringCondition_2.AlgImpl (S.C D) => h.1 D h.2.1 h.2.2 n
def valueInProof_3 := valuationLePow fun h : SpecialClosureComplexity.SubmoduleCoprimeCondition S ∧ PlaceValuationIdentityCondition D => h.1 D h.2 n
end PureShimuraBounds.NumberFieldFullCondition.C

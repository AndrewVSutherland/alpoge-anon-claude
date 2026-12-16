import P.PureShimuraBounds.ModelsAndOptimalHeights.SingleMembershipForAllData
import P.PureShimuraBounds.ModelsAndOptimalHeights.QuotientGroupOutEq
import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexBack
import P.PureShimuraBounds.ModelsAndOptimalHeights.UpHomogeneousComponent

set_option autoImplicit false
namespace PureShimuraBounds.RelIndexSepTheory.ForAllDataInProof
open PureShimuraProof
theorem rootInProof_6 (o : AllData) (F : ℕ → ℕ) (ok : ContainsSpecialLinearAckMinpolyData F) (al : CanonicalModels.ModelSpecCondition_3 F) (lv : CoeffCondition) : AnyModelBoundsWithEqns := singleMembershipForAllData o (OfNatLeRelIndexTheory.starIdentity (subringLie o))
  (EquivFinOfCardPosMaxSizeTheory.mulMemSubmodule_3 (subringInProof_46 o) (subringInProof_52 o) (canonicalHeights_7 o))
  (EquivFinOfCardPosMaxSizeTheory.dNeCoeff (subringInProof_46 o) (ballEval o) (allDataLieTheor o) SepSmulRightInjectiveTheory.InvInvZpowNegOneTheory.sym SepSmulRightInjectiveTheory.MvPolynomialContainsSpecialLinear.aevalEqPolynomial SepSmulRightInjectiveTheory.IsClosedDiagonalContinuousAtTheory.valueEqZero_11)
  (EvalSubmoduleCondition.fin (canonicalHeights_7 o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_69 o) (SubgroupEqDivIffTheory.evalEqOne o) (submoduleMatrix_29 o)) F ok al lv
end PureShimuraBounds.RelIndexSepTheory.ForAllDataInProof

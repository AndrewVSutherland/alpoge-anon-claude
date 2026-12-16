import P.PureShimuraBounds.CanonicalModels.ComapIdentity
import P.PureShimuraBounds.CanonicalModels.LeOfAddLeRightLeOfAddLeLeft
import P.PureShimuraBounds.CanonicalModels.TopEqAlg
import P.PureShimuraBounds.CanonicalModels.SubmoduleMemSubring
import P.PureShimuraBounds.CanonicalModels.SingleMembership

set_option autoImplicit false
namespace PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear
open PureShimura
theorem valuationColIdentity (lv : F.CanonicalHeightsImpl) (boundedDegreePolynomial : SubringBaseCondition) (it : mvPolynomialInProof_2.MvPolynomialTopCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (hc : Lie.PtsBijOnCondition) (kroneckerMapEqTrace : InvariantKernel.ModelClosedConditionCondition) (tr : InvariantKernel.FlipClosedCondition) (gp : InvariantKernel.IsHomogeneousAevalCondition) (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition)
    (totalDegreeIffEval : AlgebraicCoordinates.IdealMvPolynomialCondition_14) (f1 : FixedLocusForms.SubringMatrixCondition_4) (hilImpl : EvalMvPolynomialCondition_2) (containsSpecialLinearLeTrans_2 : SubgroupEquivSubalgebraCondition (A 20)) {F : ℕ → ℕ} (g : submoduleCompletion F) : ColIdentityCardCondition F :=
  valuationInProof_5 colIdentity gp MaxSizeSynthInstanceTheory.topEqAlg (MaxSizeSynthInstanceTheory.submoduleMemSubring lv boundedDegreePolynomial it ho) (comapIdentity_2 boundedDegreePolynomial totalDegreeIffEval colIdentity f1) (colIdentityDetMatrix colIdentity hilImpl) (TransLeTransEqTheory.singleMembership_3 kroneckerMapEqTrace tr)
    (colIdentityComapIdentity colIdentity gp (comapIdentity_2 boundedDegreePolynomial totalDegreeIffEval colIdentity f1) (TransLeTransEqTheory.singleMembership_4 hc)) containsSpecialLinearLeTrans_2 F g
end PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear

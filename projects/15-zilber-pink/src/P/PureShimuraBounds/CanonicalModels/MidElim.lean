import P.MixedShimuraVarieties.MixedShimuraBounds.FacGood
import P.PureShimuraBounds.ComplexityPropagation.UseExit
import P.PureShimuraVarieties.PolydiscPointCounting.Mid
import P.PureShimuraVarieties.ChebotarevInputs.EvalMemMul
import P.PureShimuraBounds.CanonicalModels.ColIdentityDetMatrix
import P.PureShimuraBounds.CanonicalModels.ComapIdentity
import P.PureShimuraBounds.CanonicalModels.IsWeightedHomogeneousXSome

set_option autoImplicit false
namespace MixedShimuraBounds.J
open PureShimura PureShimuraBoundsProof
theorem idealInclusionComapIdentity (o : AllData) : PureShimuraBounds.CanonicalModels.SubringNumberFieldCondition :=
  PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear.idealInclusion
theorem comapIdentity_60 (o : AllData) : PureShimuraBounds.CanonicalModels.IsHomogeneousCondition_7 :=
  PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear.comapIdentity_2
theorem comapIdentity_39 (o : AllData) : PureShimuraBounds.CanonicalModels.MatrixIsCompactCondition :=
  (comapIdentity_60 o) (subringSubgroupZMod o) (lieTheorAllData o) (allDataLieTheor o) (subringCondition_12 o)
theorem allData_13 (o : AllData) : PureShimuraBounds.CanonicalModels.SubsemiringDepSubringCondition_2 :=
  PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear.colIdentityDetMatrix
theorem allDataAllData_3 (o : AllData) : PureShimuraBounds.CanonicalModels.EvalMvPolynomialCondition_2 :=
  PureShimuraBounds.CanonicalModels.BiUnionNeUnivOfTopNotMemFinsetSumTheory.hilImpl
theorem allDataAllData_2 (o : AllData) : PureShimuraBounds.CanonicalModels.ContainsSpecialLinearCardCondition_13 :=
  (allData_13 o) (allDataLieTheor o) (allDataAllData_3 o)
theorem frameGt_16 (o : AllData) (S : EvenAevalIdentityValuationData) (n : PureShimuraBounds.J.GaussianRealDistCondition S) : FrameExplicitInequalitiesFacData S :=
  ⟨n.2, PureShimuraProof.topSubgroupTop (hselfUnfoldMvPolynomial_6 o) S, analyticAtGtPolynomial (up PureShimuraBounds.J.submoduleCompletionSubring 16 900) (analyticAtGtPolynomial (up (PureShimuraBounds.J.localResolutionDataNeZero n) 16 900) (analyticAtGtPolynomial (up (frameGt_10 o) 16 900) (up (frameGt_4 o S n) 16 900))),
    up (frameGt_21 o) 16 900, up (frameGt_15 o) 16 900, up (frameGt_13 o S n) 16 900, up (frameGt_19 o) 16 900,
    up (frameGt_17 o) 16 900, up (frameGt_12 o S n) 16 900, up (frameGt_14 o S n) 16 900, up (frameGt_8 o) 16 900,
    up (frameGtSubalgebraCondition o S n) 16 900, PureShimuraBounds.PolydiscPointCounting.ForAllDataInProof.injectivePolynomialMid (hselfUnfoldMvPolynomial_6 o), relativeInequalityAtVarAtlas o, idealInclusionComapIdentity o, comapIdentity_39 o, allDataAllData_2 o,
    framePowBound_3 o, submoduleFieldDerivationCondition o, coefficientNormSubIff_2 o, haveIFinrankSubringCount o, forAllData_6 o⟩
theorem rootInProof_2 (h : DedekindZetaIsArithFrobAtTheory.KeepCondition) : EffectiveBound := (PureShimuraBounds.existsExplicitInequalitiesSubfield (subfieldInProof_47 ⟨h⟩)).elim fun S n => mid (frameGt_16 ⟨h⟩ S n)
end MixedShimuraBounds.J

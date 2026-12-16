module
public import P.ThetaIntegralModels.JacobianMinorPatches.Split
public import P.ThetaIntegralModels.JacobianMinorPatches.HsplitHframe2
public import P.ThetaIntegralModels.UniformCechExactness.KeyCardHspanDiff
public import P.ThetaIntegralModels.JacobianMinorPatches.RatFuncFinZeroElim
public import P.ThetaIntegralModels.JacobianMinorPatches.HNInjectiveIdealIdentity
public import P.ThetaIntegralModels.JacobianMinorPatches.InjectiveTensorProduct
public import P.ThetaIntegralModels.JacobianMinorPatches.ToAlgebraChart
public import P.ThetaIntegralModels.JacobianMinorPatches.ToAlgebraAlgebraMap
public import P.ThetaIntegralModels.JacobianMinorPatches.ChartMembershipChart
public import P.ThetaIntegralModels.JacobianMinorPatches.SubmoduleMemSup
public import P.ThetaIntegralModels.JacobianMinorPatches.ToIdealHomogeneousCoreEqSelfMv
public import P.ThetaIntegralModels.JacobianMinorPatches.TensorProductAlgHom
public import P.ThetaIntegralModels.JacobianMinorPatches.InjectiveIffMapEqZeroHomogeneous
public import P.ThetaIntegralModels.JacobianMinorPatches.SubalgebraAdjoinRangeEqRangeAeval
public import P.ThetaIntegralModels.JacobianMinorPatches.AlgebraMapMapNeZeroIff
public import P.ThetaIntegralModels.JacobianMinorPatches.IsPushoutChart
public import P.ThetaIntegralModels.JacobianMinorPatches.SmoothOfEquiv
public import P.ThetaIntegralModels.JacobianMinorPatches.DerivDerivation
public import P.ThetaIntegralModels.JacobianMinorPatches.MvPolynomialAeval
public import P.ThetaIntegralModels.JacobianMinorPatches.IsLocalizedModuleIsBaseChange
public import P.ThetaIntegralModels.JacobianMinorPatches.IsDomainAlgebraMap
public import P.ThetaIntegralModels.JacobianMinorPatches.FormallyEtaleOfIsLocalization
public import P.ThetaIntegralModels.JacobianMinorPatches.FieldDeriv
public import P.ThetaIntegralModels.JacobianMinorPatches.InjectiveSubtype
public import P.ThetaIntegralModels.JacobianMinorPatches.UnivImage
public import P.ThetaIntegralModels.JacobianMinorPatches.HrangeMvPolynomial
public import P.ThetaIntegralModels.JacobianMinorPatches.ISupSubmodule
public import P.ThetaIntegralModels.JacobianMinorPatches.InjectiveAlgebraMap
public import P.ThetaIntegralModels.JacobianMinorPatches.InjectiveDvdOfMulRightDvd
public import P.ThetaIntegralModels.JacobianMinorPatches.HmonoInjective
public import P.ThetaIntegralModels.JacobianMinorPatches.InjectiveDen
public import P.ThetaIntegralModels.JacobianMinorPatches.HspanIdeal
public import P.ThetaIntegralModels.JacobianMinorPatches.HgoodHcoord
public import P.ThetaIntegralModels.JacobianMinorPatches.LeAddRightOrder
public import P.ThetaIntegralModels.JacobianMinorPatches.HgoodHchart
public import P.ThetaIntegralModels.JacobianMinorPatches.IteratedPreimageCoord
public import P.ThetaIntegralModels.JacobianMinorPatches.HformHgood
public import P.ThetaIntegralModels.JacobianMinorPatches.HformHgood2
public import P.ThetaIntegralModels.JacobianMinorPatches.HsHfield
public import P.ThetaIntegralModels.JacobianMinorPatches.HgoodHs
public import P.ThetaIntegralModels.JacobianMinorPatches.ExistsEqAddOneOfNeZeroNe
public import P.ThetaIntegralModels.JacobianMinorPatches.ScaleMapMatrix
public import P.ThetaIntegralModels.JacobianMinorPatches.ScaleCoord
public import P.ThetaIntegralModels.JacobianMinorPatches.TwistTensorProduct
public import P.ThetaIntegralModels.JacobianMinorPatches.HgoodMinpolyIdentity

@[expose] public section

namespace Arithmetic.AbelianHeights.MinorPatches

open PDerivationLifts

theorem arithmeticAbelianHeights_203 : SubmonoidIsLocalizationCondition := smoothOfEquiv isPushoutChart

theorem derivDerivation_3 : OpenDenCondition_2 :=
  injectiveDvdOfMulRightDvd algebraMapMapNeZeroIff arithmeticAbelianHeights_203 derivDerivation_2
    mvPolynomialAeval_41 isLocalizedModuleIsBaseChange isDomainAlgebraMap formallyEtaleOfIsLocalization
    hNInjectiveIdealIdentity_2

theorem idealQuotient_16 : LinearOrderChartCondition :=
  arithmeticAbelianHeights_150 injectiveTensorProduct_3 toAlgebraChart toAlgebraAlgebraMap_2
    (tensorProductAlgHom_2 chartMembershipChart submoduleMemSup_2 toIdealHomogeneousCoreEqSelfMv)
    injectiveIffMapEqZeroHomogeneous subalgebraAdjoinRangeEqRangeAeval_2 mvPolynomialIsHomogeneous_32 idealQuotient_11

theorem fieldDeriv_2 : IteratedPreimageCoordCondition_2 :=
  iteratedPreimageCoord_2 fieldDeriv

theorem derivDerivationHmonoInjective : OpenRedCondition :=
  injectiveIsLocalization algebraMapMapNeZeroIff derivDerivation_3
    (hmonoInjective algebraMapMapNeZeroIff arithmeticAbelianHeights_203) idealQuotient_16
    (hgoodHcoord injectiveSubtype_2 univImage_13 hrangeMvPolynomial
      hsplitHframe_2)
    leAddRightOrder (hformHgood_3 fieldDeriv_2)

theorem arithmeticAbelianHeights_126 : Arithmetic.AbelianHeights.IsNoetherianRingCharZeroCondition_2 :=
  redDenMinor_2 algebraMapMapNeZeroIff derivDerivationHmonoInjective
    (hsHfield fieldDeriv algebraMapToAlgebra_5 injectiveSubtype_2)
    (hgoodHs fieldDeriv)
    (existsEqAddOneOfNeZeroNe fieldDeriv) injectiveAlgebraMap_4
    (twistTensorProduct scaleMapMatrix algebraMapToAlgebra_5)
    (hgoodMinpolyIdentity scaleMapMatrix) (injectiveDen algebraMapMapNeZeroIff)
    (hspanIdeal (injectiveDen algebraMapMapNeZeroIff))
    (hgoodHchart fieldDeriv)
    (hformHgood fieldDeriv_2 toAlgebraAlgebraMap_2)
    (coordOrigin scaleCoord iSupSubmodule injectiveSubtype_2) scaleMapMatrix

theorem ratFunc_64 : RatFuncOpenCondition := ratFuncFinZeroElim UniformCechExactness.keyCardHspanDiff

theorem existsRatFuncFractionRing (k : Type) [Field k] :
    ∃ (F : OpenFrameMemberRedData ℤ (RatFunc ℚ) 0) (ρ : F.NumberFieldFinrankCondition k),
      Nonempty (RedAlgebraAlgebraMapEqData ρ 1 (FractionRing ρ.Red)) := by
  obtain ⟨F, i, E, h, hρ⟩ := ratFunc_64
  obtain ⟨ρ⟩ := hρ k
  exact ⟨F, ρ, derivDerivationHmonoInjective _ _ _ F k ρ i E 1 _ (AlgHom.id _ _) Function.injective_id
    (h ▸ dvd_rfl) (by simp)⟩

end Arithmetic.AbelianHeights.MinorPatches

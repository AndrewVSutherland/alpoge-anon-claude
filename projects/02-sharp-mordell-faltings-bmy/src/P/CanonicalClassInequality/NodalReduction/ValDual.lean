import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

namespace Arithmetic.Parshin.NodalReduction

theorem valDual
    (algebraMapPush : IdealConditionCondition_7) (unfoldAevalIdentity : IdealConditionCondition_4) (submoduleMembershipAlgebraMap : IdealConditionCondition_5) (algebraMapPos_2 : ArithmeticCondition_110) (submoduleMembership_67 : IdealConditionEndConditionCondition_2)
    (twoIdeal : IdealConditionEndConditionCondition) (valuationIdentityPlace : EndConditionCardConditionCondition) (invApply : EndConditionCardConditionCondition_3) (placeValuationIdentity_2 : EndConditionCondition)
    (linearMapKer_3 : CardConditionEndConditionCondition) (submonoidMatrixConnect : EndConditionCardConditionCondition_2) (regularCondition_3 : RegularCondition_2) (unfoldVAddScale : IdealConditionCondition_6) (unfoldVAddScale_2 : CardConditionSchemeSettingCondition_2)
    (submoduleMembershipTop : ArithmeticCondition_289) (meanFinite : ArithmeticConditionCondition_20) (discrDivisibility_4 : ArithmeticConditionCondition_52) (meanDegree : ArithmeticConditionCondition_64)
    (linearIndepOnSubmodule : CardConditionDistConditionCondition) (closedSubMembership : ArithmeticConditionCondition_42) (matrixDet_17 : ArithmeticConditionCondition_29) (meanHspan_2 : ReadConditionCondition_4) (algebraMapInl : ReadConditionCondition_5)
    (algebraMapDerivation_2 : ReadConditionCondition_2) (meanBoth : ReadConditionCondition_3) (familyHflat : ArithmeticCondition_15) (closedMean_2 : ReadConditionCondition) :
    SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData := fun k =>
  have hIntermediate_15 : BGtIsAdmissibleSubData := algebraMapPush k
  have hIntermediate_23 : ValuationSubringAlgebraMapCondition_15 := unfoldAevalIdentity k
  have hRingsIdentity : CharZeroDerivationCondition := submoduleMembershipAlgebraMap k
  have existsOfLeOne : AlgebraMapCondition_3 := algebraMapPos_2 k hIntermediate_15 hIntermediate_23 hRingsIdentity
  have hSubmoduleMembershipIdentity : OverValuationIdentityCondition_2 := submoduleMembership_67 k hRingsIdentity
  have hTwoIdealIdentity : IdealCondition_4 := twoIdeal k hRingsIdentity hSubmoduleMembershipIdentity
  have hIntermediate_26 : ArithmeticCondition_204 := valuationIdentityPlace k hRingsIdentity hSubmoduleMembershipIdentity
  have hInvApplyIdentity : GenRangeBoundCondition := invApply k hRingsIdentity hSubmoduleMembershipIdentity
  have hEndConditionIdentity : EndCondition := placeValuationIdentity_2 k hRingsIdentity hSubmoduleMembershipIdentity
  have hCardConditionIdentity : CardCondition_21 := linearMapKer_3
  have hIntermediate_18 : ArithmeticCondition_451 := submonoidMatrixConnect k hIntermediate_26 hEndConditionIdentity hCardConditionIdentity
  have regularCondition_11 : ValuationSubringFintyCondition := regularCondition_3 k hRingsIdentity hSubmoduleMembershipIdentity hTwoIdealIdentity hIntermediate_26
  have hIntermediate_21 : TopPlaceCondition := unfoldVAddScale k hRingsIdentity hSubmoduleMembershipIdentity regularCondition_11
  have interInProof : ExpSymSubmoduleValuationSubringData := unfoldVAddScale_2 k hRingsIdentity hSubmoduleMembershipIdentity hTwoIdealIdentity regularCondition_11
  have hIntermediate_9 : ProjectiveVarietiesCondition_9 := submoduleMembershipTop k hRingsIdentity hSubmoduleMembershipIdentity interInProof
  have hBijectiveKerIdentity : ValuationSubringSubalgebraCondition := meanFinite k
  have hDiscrDivisibilityIdentity_2 : MaxSupCondition := discrDivisibility_4 k
  have hMeanDegreeIdentity : SubmoduleMaxCondition_2 := meanDegree k hDiscrDivisibilityIdentity_2
  have skelInProof_5 : UnivFilterCondition := linearIndepOnSubmodule
  have hIntermediate_17 : GenusTrdegCondition_2 := closedSubMembership k
  have hMatrixDetIdentity_10 : AlgebraMapLinearIndependentCondition := matrixDet_17 k
  have hRootInProof_11 : LocGeneralPositionCondition := meanHspan_2 k hMatrixDetIdentity_10
  have hIntermediate_24 : ArithmeticCondition_543 := algebraMapInl k hRingsIdentity
  have hIntermediate_14 : EtaleCoordinatesCondition_19 := algebraMapDerivation_2 k hIntermediate_24
  have hMeanBothIdentity : FrameEtaleCoordinatesCondition_2 := meanBoth k hMatrixDetIdentity_10 hIntermediate_24
  have hFamilyHflatIdentity : NumberFieldEqnConditionCondition := familyHflat k hIntermediate_17 hIntermediate_14 hMeanBothIdentity
  have lcmPos_3 : ReadCondition := closedMean_2 k hIntermediate_15 hBijectiveKerIdentity hDiscrDivisibilityIdentity_2
  ⟨hIntermediate_15, hRingsIdentity, existsOfLeOne, hSubmoduleMembershipIdentity, hTwoIdealIdentity, hIntermediate_26, hInvApplyIdentity, hEndConditionIdentity, hIntermediate_18, regularCondition_11, hIntermediate_21, interInProof,
  hIntermediate_9, hBijectiveKerIdentity, hDiscrDivisibilityIdentity_2, hMeanDegreeIdentity, skelInProof_5, hIntermediate_17, hMatrixDetIdentity_10, hRootInProof_11, hIntermediate_24, hIntermediate_14, hMeanBothIdentity,
  hFamilyHflatIdentity, lcmPos_3⟩

end Arithmetic.Parshin.NodalReduction

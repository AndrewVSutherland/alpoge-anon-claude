import P.CanonicalClassInequality.NodalReduction.Sub

namespace Arithmetic.Parshin.Inter

theorem valDual
    (simInProof : IsOpenAnalyticOnNhdCondition_2) (ringsNeIff : FamCondition_5) (subgroupPowBound : FamCondition_3) (derivationIdentityHM : FamCondition_4) (meanDerivationIdentity : ValuationConditionCondition_7)
    (hfAckBound : FamQuantitativeCondition_8) (hGRangeBound : FamQuantitativeCondition_6) (hsDerivationIdentity : FamQuantitativeCondition_7) (hsMean : FamQuantitativeCondition_3) (mvPolynomialEval_19 : FamQuantitativeCondition)
    (derivationIdentityAtlas : CharZeroIdealCondition) (infiniteInProof_3 : FamQuantitativeCondition_9) (keyElimCondition : FamQuantitativeCondition_2) (inductionOnEmpty_2 : FamIndepCondition_4) (meanInProof_2 : FamIndepCondition_3)
    (isLocalRingExistsFactorValuation_2 : FamIndepCondition_5) (letIToRingHom : FamIndepCondition) (finFinrankPos : FamIndepCondition_2) (liftMemUnionLeft : FamIndepCondition_6) (closedAppIdentity : IndepFamCondition_2)
    (keyFlip : IndepFamCondition) (algebraMapNeIff : FamQuantitativeCondition_4) (insertSupport : FamQuantitativeCondition_5) (liftInProof_15 : FamCondition) :
    SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → ArithmeticConditionCondition_7 := by
  intro k l
  have finInfLeD : FamImpl := simInProof k
  have hInter_30 : ElimConditionEpsilonRangeCondition := ringsNeIff k l finInfLeD
  have hInter_5 : ElimConditionUnivSupCondition := subgroupPowBound k l hInter_30
  have hInter_44 : ArithmeticInterCondition_3 := derivationIdentityHM k l finInfLeD hInter_30 hInter_5
  have arithmeticAbelianHeights_38 : NumberFieldAbelianVarietyCondition := meanDerivationIdentity k l hInter_30 hInter_5 hInter_44
  have hInter_41 : PermEquivPermData := hfAckBound k
  have hInter_21 : ArithmeticInterCondition := hGRangeBound k l hInter_41
  have hInter_9 : SumAevalIffCondition := hsDerivationIdentity k l finInfLeD hInter_30 hInter_5 hInter_21
  have hSupportHouseLeDegree : QuantitativeImpl := hsMean k finInfLeD arithmeticAbelianHeights_38 hInter_9
  have interInProof_4 : IdealBirationalCondition := mvPolynomialEval_19
  have dualInProof_83 : CharZeroIntermediateFieldCondition := derivationIdentityAtlas k l finInfLeD hInter_30
  have hCompInProof_13 : MatrixIsSymmHermiteHermiteData := infiniteInProof_3 k finInfLeD interInProof_4 dualInProof_83
  have dualInProof_84 : Indep := keyElimCondition k finInfLeD hInter_44 arithmeticAbelianHeights_38 hSupportHouseLeDegree interInProof_4 dualInProof_83
  have hInter_6 : PlaceIntegralIdentityCondition := inductionOnEmpty_2 k finInfLeD hInter_44 arithmeticAbelianHeights_38
  have hMeanIdentity_5 : ElimConditionValuationCondition := meanInProof_2 k finInfLeD hInter_44 arithmeticAbelianHeights_38 dualInProof_83 hCompInProof_13 dualInProof_84 hInter_6
  have hInter_34 : ValuationSubringCondition_13 := isLocalRingExistsFactorValuation_2
  have searchInProof_14 : SpaceAnalyticAtCondition := letIToRingHom k finInfLeD hInter_34
  have hInter : SubTranscendentalCondition := finFinrankPos k
  have hInter_49 : ArithmeticInterCondition_2 := liftMemUnionLeft finInfLeD interInProof_4 dualInProof_83 dualInProof_84 searchInProof_14 hInter
  have hInter_25 : EffectiveFormOverCondition := closedAppIdentity
  have hKeyFlipIdentity : ArithmeticInterCondition_4 := keyFlip interInProof_4 dualInProof_83 dualInProof_84 hInter
  have hInter_4 : SubFinrankCondition_2 := algebraMapNeIff k l finInfLeD interInProof_4 dualInProof_83
  have hInsertSupportIdentity : SubAffineHeightCondition := insertSupport k l finInfLeD hSupportHouseLeDegree interInProof_4 dualInProof_83 hInter_34 searchInProof_14 hInter hInter_25 hKeyFlipIdentity hInter_4
  have argumentInProof_21 : PrimeAlgebraicNumbersPadicAlgClMul := liftInProof_15 k finInfLeD arithmeticAbelianHeights_38 interInProof_4 dualInProof_83 hMeanIdentity_5 hInter hKeyFlipIdentity hInter_4 hInsertSupportIdentity
  intro L Ω K _ _ _ _ _ t x ht hx
  choose r hr using hInter_49 L Ω K t x ht hx
  refine ⟨Finsupp.linearCombination ℚ fun T' => Finsupp.linearCombination ℚ (r T'), argumentInProof_21 L Ω K t x ht hx _ ?_⟩
  intro T' T
  simpa using hr T' T

end Arithmetic.Parshin.Inter

import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeights3
import P.FaltingsHeightBounds.HeightBaseChange.HcoordHcoeff
import P.FaltingsHeightBounds.ThetaAffineCharts.ConeDifferentiableRingHom
import P.FaltingsHeightBounds.RelativeFaltingsHeight.AlgebraMapSmul
import P.FaltingsHeightBounds.ThetaAffineCharts.HprimeLtHpropHcongLt
import P.FaltingsHeightBounds.ThetaAffineCharts.MatrixSiegelCondition
import P.FaltingsHeightBounds.HeightBaseChange.HcoordHcoeff2
import P.FaltingsHeightBounds.RelativeFaltingsHeight.HmDimHmHcoord
import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition3
import P.FaltingsHeightBounds.ThetaMapInjectivity.DivSelf
import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition4
import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeights
import P.FaltingsHeightBounds.ThetaAffineCharts.ExistsMaxImageUniv
import P.FaltingsHeightBounds.ThetaAffineCharts.DvdMulOfDvdLeftDvdMulR
import P.FaltingsHeightBounds.ThetaAffineCharts.MulPosDvdTrans
import P.FaltingsHeightBounds.ThetaAffineCharts.SumIdentity
import P.FaltingsHeightBounds.ThetaAffineCharts.DifferentiableOnUnivDifferentiable
import P.FaltingsHeightBounds.ThetaAffineCharts.LamLamBound
import P.FaltingsHeightBounds.ThetaAffineCharts.MulPosDvd2
import P.FaltingsHeightBounds.ThetaAffineCharts.SubtypeDivEqZeroIff
import P.FaltingsHeightBounds.ThetaAffineCharts.EvalNeEq
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap
import P.FaltingsHeightBounds.ThetaAffineCharts.HcoverHspan2
import P.FaltingsHeightBounds.ThetaAffineCharts.HspanDivNeZero
import P.FaltingsHeightBounds.ThetaAffineCharts.HcoverHspan
import P.FaltingsHeightBounds.ThetaAffineCharts.ValuationSubringAlgebraMap
import P.FaltingsHeightBounds.ThetaAffineCharts.MulPosHnorm
import P.FaltingsHeightBounds.ThetaAffineCharts.MulPosDvdMulRight
import P.FaltingsHeightBounds.ThetaAffineCharts.HboundUnion
import P.FaltingsHeightBounds.ThetaMapInjectivity.InlInrNe
import P.EffectiveAbelianVarieties.HermiteReduction.ValuePos
import P.EffectiveAbelianVarieties.QExpansionSystems.AddSubgroupDifferentiableDataComp
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Dense

namespace Arithmetic.AbelianHeights

open ExplicitAbelianVarieties

theorem valuePosLt_2 : ArithmeticAbelianHeightsCondition_38 ∧
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → MatrixSiegelCondition_23 g M hM :=
  hprimeLtHpropHcongLt ExplicitAbelianVarieties.evenSizePowIdentity.1 arithmeticAbelianHeights_105
    ExplicitAbelianVarieties.evenSizePowIdentity.2.1 HomBindEvenIffTwoDvdTheory.hpropInlIdentity HomBindEvenIffTwoDvdTheory.twoTwoNeZero
    HomBindEvenIffTwoDvdTheory.zIdentityNeIff HomBindEvenIffTwoDvdTheory.differentiableDifferentiableOnUniv
    HomBindEvenIffTwoDvdTheory.factorialMulPos valuePos_72
    isRightElim_2

theorem arithmeticAbelianHeights_125 : ArithmeticAbelianHeightsCondition_22 :=
  mulPosDvd_4 valuePos_126

theorem unfoldNe : MatrixSiegelCondition_180 := fun g N hN h2 =>
  ⟨ExplicitAbelianVarieties.denseInProof g N, by unfold ExplicitAbelianVarieties.denseInProof; positivity,
    fun _ h _ _ => ExplicitAbelianVarieties.existsPiCongrRightUnitsEquivAut h hN.ne' (even_iff_two_dvd.mpr h2)⟩

theorem twoPosUnfoldNe : MatrixSiegelCondition_15 :=
  twoPos_2 unfoldNe

theorem specDefaultEmbPush : AbelianVarietyToOverCondition_5 :=
  arithmeticAbelianHeights_145 ExplicitAbelianVarieties.castNeZeroNe
    abelianVariety_3
    (hfNonemptyPreirreducibleInter ExplicitAbelianVarieties.castNeZeroNe)
    (abelianVariety_2 (specDefault
      (toAlgebraSectionsAlgebra_2 toAlgebraSectionsAlgebra
        (toAlgebraSectionsAlgebra_3 toAlgebraSectionsAlgebra
          dimAbelianVariety)
        (dimLinearMap hasStrictFDerivAtOfHasFDerivAtOf
          embPush))))

theorem isPrimeInProof_7 : IntermediateFieldAlgebraicClosure_4 :=
  hprimeHaveI lamBoundCexp isPrimeInProof
    topFormModel_2 specDefaultEmbPush ExplicitAbelianVarieties.kerAlgebraicNumbers
    arithmeticAbelianHeights_165 toOverSpec

theorem arithmeticAbelianHeights_144 : IntermediateFieldAlgebraicClosure_5 :=
  leAntisymmIdeal lamBoundCexp topFormModel
    specDefaultEmbPush ExplicitAbelianVarieties.kerAlgebraicNumbers toOverSpec

theorem factorialKer_2 : IntermediateFieldAlgebraicClosure_3 := ExplicitAbelianVarieties.factorialKer

theorem hquotCIdentity_9 : MatrixSiegelCondition_119 :=
  arithmeticAbelianHeights_207 arithmeticAbelianHeights_125 lamBoundAlgebraMap hformDifferentiable
    hagreeEqOn intermediateFieldDifferentiable
    hquotCIdentity charZeroIntermediateField
    valuationMembershipValuation algebraicClosureIntermediateField
    (hrankHcase valuationUniformSpace charZeroCharZeroOfInjectiveAlgebra_5
      algebraMapInProof_23 nonnegativeGtIsIntegral
      leAntisymmInProof arithmeticAbelianHeights_22
      intermediateFieldInclusion primeCharZero
      unfoldIntermediateField charZeroCharZeroOfInjectiveAlgebra_3 hrankIntermediateField
      hrankDerivationIdentity)
    lKInProof topFormModelSmulAssoc hformHw
    unfoldTopFormModel isFractionRingEqOrNe mvPolynomialAlgebraMap
    detNormIdentity

theorem valuePos_105 (hLoc : MatrixSiegelCondition_30) (finrankLog_3 : MatrixSiegelCondition_35) :
    MatrixSiegelCondition_57 := by
  have existsMemOfMeasureNeZeroOfAe := evalNeEq lamLamBound arithmeticAbelianHeights_11
  have schemeInProof_21 := differentiableOnUnivDifferentiable lamLamBound existsMemOfMeasureNeZeroOfAe
  have reflInProof_13 : MatrixSiegelCondition_27 := arithmeticAbelianHeights_131 HomBindEvenIffTwoDvdTheory.differentiableDifferentiableOnUniv
  have overIndep_2 : MatrixSiegelCondition_31 := twoPos HomBindEvenIffTwoDvdTheory.differentiableDifferentiableOnUniv
    inlInrNe valuePos_72
  have iSupConstZero : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      MatrixSiegelCondition_33 g M hM := fun g =>
    ⟨2, two_pos, fun M hM hd => ExplicitAbelianVarieties.kerNormNeZeroIff hM (even_iff_two_dvd.mpr hd)⟩
  have reflInProof_16 := mulPosHnorm hquotCIdentity_3 iSupConstZero
    lamLamBound existsMemOfMeasureNeZeroOfAe reflInProof_13 schemeInProof_21
  exact dvdDvd
    (arithmeticAbelianHeights_99 lamBoundAlgebraMap subtypeDivEqZeroIff
      existsMaxImageUniv_3
      (arithmeticAbelianHeights_68 lamBoundAlgebraMap lamLamBound
        arithmeticAbelianHeights_11 reflInProof_13 twoPosUnfoldNe overIndep_2 hLoc reflInProof_16
        evalNeEq differentiableOnUnivDifferentiable mulPosDvd
        mulPosDvdMulRight_2 mulPosDvdTrans_3
        dvdMulOfDvdLeftDvdMulR sumIdentity_186)
      hspanDivNeZero hcoverHspan
      (fun g => hcoverHspan_2 (g := g))
      (fun g => TopFormModel.valuationSubringAlgebraMap_3 (g := g)))
    finrankLog_3 (fun g => hboundUnion (g := g))

theorem valuePos_267 (hLoc : MatrixSiegelCondition_30) (finrankLog_3 : MatrixSiegelCondition_35)
    (evenIffTwoDvd_2 : MatrixSiegelCondition_40) : MatrixSiegelCondition_38 :=
  dvdDvd_2 valuePosLt_2.2 valuePosLt_2.1 arithmeticAbelianHeights_125
    twoPosUnfoldNe (valuePos_105 hLoc finrankLog_3) evenIffTwoDvd_2

theorem valuePos_226 (hLoc : MatrixSiegelCondition_30) (finrankLog_3 : MatrixSiegelCondition_35)
    (evenIffTwoDvd_2 : MatrixSiegelCondition_40) (flatAlgebraMap : NumberFieldTopFormModelCondition_7) : IntermediateFieldAlgebraicClosure_7 :=
  dimPositiviDvdDvd valuePosLt_2.2 valuePosLt_2.1 arithmeticAbelianHeights_125
    twoPosUnfoldNe (valuePos_105 hLoc finrankLog_3) evenIffTwoDvd_2 flatAlgebraMap factorialKer_2
    isPrimeInProof_7 arithmeticAbelianHeights_144

theorem valuePos_205 (hLoc : MatrixSiegelCondition_30) (finrankLog_3 : MatrixSiegelCondition_35)
    (evenIffTwoDvd_2 : MatrixSiegelCondition_40) (flatAlgebraMap : NumberFieldTopFormModelCondition_7) : IntermediateFieldAlgebraicClosure_6 :=
  hmDimHmHcoord valuePosLt_2.2 valuePosLt_2.1 arithmeticAbelianHeights_125
    twoPosUnfoldNe (valuePos_105 hLoc finrankLog_3) evenIffTwoDvd_2 flatAlgebraMap factorialKer_2
    isPrimeInProof_7 arithmeticAbelianHeights_144

theorem hquotCIdentity_6 : MatrixSiegelCondition_134 := by
  intro g
  obtain ⟨M₀, hOneBound_23, h⟩ := topFormModelDistinct arithmeticAbelianHeights_125 lamBoundAlgebraMap
    hformDifferentiable
    (hquotCIdentity hagreeEqOn
      intermediateFieldDifferentiable)
    charZeroIntermediateField valuationMembershipValuation algebraicClosureIntermediateField
    (hrankHcase valuationUniformSpace charZeroCharZeroOfInjectiveAlgebra_5
      algebraMapInProof_23 nonnegativeGtIsIntegral
      leAntisymmInProof arithmeticAbelianHeights_22
      intermediateFieldInclusion primeCharZero
      unfoldIntermediateField charZeroCharZeroOfInjectiveAlgebra_3 hrankIntermediateField
      hrankDerivationIdentity)
    lKInProof topFormModelSmulAssoc hformHw
    unfoldTopFormModel isFractionRingEqOrNe mvPolynomialAlgebraMap
    detNormIdentity g
  refine ⟨M₀, hOneBound_23, fun M hM hd => ?_⟩
  obtain ⟨N, b, N₁, hN, -, hSpaceHchart_2, hloc⟩ := h M hM hd
  refine ⟨N, N₁, hN, hSpaceHchart_2, fun τ hτ L _ _ i y hy hζ hdefImpl F _ _ ρ hρ hnorm m hm => ?_⟩
  obtain ⟨-, a, ha, hfin, -⟩ := hloc τ hτ L i y hy hζ hdefImpl F ρ hρ hnorm m hm
  exact ⟨a, ha, hfin⟩

theorem valuePosLt_3 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    MatrixSiegelCondition_14 g M hM := fun g =>
  ⟨factorialInProof_23 g, valuePos_51 g, fun M hM hd =>
    coneDifferentiableRingHom g M hM (arithmeticAbelianHeights_21 hM hd)⟩

theorem valuePos_117 (hD : MatrixSiegelCondition_90) (hT : MatrixSiegelCondition_85)
    (hG : MatrixSiegelCondition_91) (hJImpl : MatrixSiegelCondition_84) (hK : MatrixSiegelCondition_79)
    (hO : MatrixSiegelCondition_78) : MatrixSiegelCondition_30 :=
  mulPosDvd_2 hD hT hG hJImpl hK hO lamLamBound
    (twoPos HomBindEvenIffTwoDvdTheory.differentiableDifferentiableOnUniv inlInrNe
      valuePos_72)
    (arithmeticAbelianHeights_131 HomBindEvenIffTwoDvdTheory.differentiableDifferentiableOnUniv)

theorem valuePosHquotCIdentity (hD : MatrixSiegelCondition_90) (hT : MatrixSiegelCondition_85)
    (hG : MatrixSiegelCondition_91) (hJImpl : MatrixSiegelCondition_84) (hK : MatrixSiegelCondition_79)
    (hO : MatrixSiegelCondition_78) (evenIffTwoDvd_2 : ArithmeticAbelianHeightsCondition_50)
    (evenIffTwoDvd : ArithmeticAbelianHeightsCondition_40) : MatrixSiegelCondition_38 :=
  valuePos_267 (valuePos_117 hD hT hG hJImpl hK hO)
    (hcoordHcoeff_5 evenIffTwoDvd_2 evenIffTwoDvd hquotCIdentity_6 valuePosLt_3).2
    (hcoordHcoeff_5 evenIffTwoDvd_2 evenIffTwoDvd hquotCIdentity_6 valuePosLt_3).1

theorem valuePosHquotCIdentity_3 (hD : MatrixSiegelCondition_90) (hT : MatrixSiegelCondition_85)
    (hG : MatrixSiegelCondition_91) (hJImpl : MatrixSiegelCondition_84) (hK : MatrixSiegelCondition_79)
    (hO : MatrixSiegelCondition_78) (evenIffTwoDvd_2 : ArithmeticAbelianHeightsCondition_50)
    (evenIffTwoDvd : ArithmeticAbelianHeightsCondition_40) (hS : ArithmeticAbelianHeightsCondition_72) : IntermediateFieldAlgebraicClosure_7 :=
  valuePos_226 (valuePos_117 hD hT hG hJImpl hK hO)
    (hcoordHcoeff_5 evenIffTwoDvd_2 evenIffTwoDvd hquotCIdentity_6 valuePosLt_3).2
    (hcoordHcoeff_5 evenIffTwoDvd_2 evenIffTwoDvd hquotCIdentity_6 valuePosLt_3).1
    (hS algebraMapSmul)

theorem valuePosHquotCIdentity_2 (hD : MatrixSiegelCondition_90) (hT : MatrixSiegelCondition_85)
    (hG : MatrixSiegelCondition_91) (hJImpl : MatrixSiegelCondition_84) (hK : MatrixSiegelCondition_79)
    (hO : MatrixSiegelCondition_78) (evenIffTwoDvd_2 : ArithmeticAbelianHeightsCondition_50)
    (evenIffTwoDvd : ArithmeticAbelianHeightsCondition_40) (hS : ArithmeticAbelianHeightsCondition_72) : IntermediateFieldAlgebraicClosure_6 :=
  valuePos_205 (valuePos_117 hD hT hG hJImpl hK hO)
    (hcoordHcoeff_5 evenIffTwoDvd_2 evenIffTwoDvd hquotCIdentity_6 valuePosLt_3).2
    (hcoordHcoeff_5 evenIffTwoDvd_2 evenIffTwoDvd hquotCIdentity_6 valuePosLt_3).1
    (hS algebraMapSmul)

end Arithmetic.AbelianHeights

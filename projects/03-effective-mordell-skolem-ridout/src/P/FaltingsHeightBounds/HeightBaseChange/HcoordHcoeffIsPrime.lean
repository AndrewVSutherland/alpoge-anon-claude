module
public import P.FaltingsHeightBounds.HeightBaseChange.HstrictHdropHyp
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ExistsMatrixSiegel
public import P.PointedCurveHeights.RootDifferenceHeights.HmUnderHspanUnder
public import P.FaltingsHeightBounds.HeightBaseChange.AlgebraMapToAlgebra
public import P.FaltingsHeightBounds.HeightBaseChange.SumFiberwiseUniv
public import P.FaltingsHeightBounds.HeightBaseChange.HcoordHcoeff4
public import P.FaltingsHeightBounds.HeightBaseChange.HcoordHcoeff3
public import P.FaltingsHeightBounds.HeightBaseChange.HfHeightOneSpectrum
public import P.FaltingsHeightBounds.GaussValuationResidues.ToOverSpec
public import P.FaltingsHeightBounds.HeightBaseChange.DimAbelianVariety
public import P.FaltingsHeightBounds.HeightBaseChange.HasStrictFDerivAtOfHasFDerivAtOf
public import P.FaltingsHeightBounds.ThetaUniformization.AbelianVariety2
public import P.FaltingsHeightBounds.ThetaUniformization.AbelianVariety
public import P.FaltingsHeightBounds.ThetaUniformization.HfNonemptyPreirreducibleInter
public import P.FaltingsHeightBounds.HeightBaseChange.EmbPush
public import P.FaltingsHeightBounds.HeightBaseChange.HprimeHaveI
public import P.FaltingsHeightBounds.HeightBaseChange.LeAntisymmIdeal
public import P.FaltingsHeightBounds.HeightBaseChange.LogFactorial
public import P.FaltingsHeightBounds.HeightBaseChange.ToAlgebraSectionsAlgebra
public import P.FaltingsHeightBounds.HeightBaseChange.ToAlgebraSectionsAlgebra2
public import P.FaltingsHeightBounds.HeightBaseChange.ToAlgebraSectionsAlgebra3
public import P.FaltingsHeightBounds.ThetaUniformization.SpecDefault
public import P.FaltingsHeightBounds.HeightBaseChange.DimLinearMap

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem hcoordHcoeff_18 (hθ : MatrixSiegelCondition_54) (h₁ : IntermediateFieldAlgebraicClosure_3) (hb : IntermediateFieldAlgebraicClosure_9)
    (hgen : IntermediateFieldAlgebraicClosure_8) (hD : AbelianVarietyToOverCondition) (hT : NumberFieldIsGaloisCondition_9)
    (hL : MatrixSiegelCondition_22) (hP : MatrixSiegelCondition_62) (hN : MatrixSiegelCondition_34)
    (hH : MatrixSiegelCondition_29) : IntermediateFieldAlgebraicClosure_11 :=
  hstrictHdropHyp hθ h₁ hb hgen hD hT hL hP hN hH abelianVariety_3
    hfNonemptyPreirreducibleInter toAlgebraSectionsAlgebra dimAbelianVariety
    toAlgebraSectionsAlgebra_3 hasStrictFDerivAtOfHasFDerivAtOf embPush
    dimLinearMap toAlgebraSectionsAlgebra_2 specDefault
    abelianVariety_2 hprimeHaveI algebraMapToAlgebra
    sumFiberwiseUniv hcoordHcoeff hfHeightOneSpectrum
    hcoordHcoeff_3 logFactorial_6 toOverSpec
    leAntisymmIdeal

theorem hcoordHcoeffIsPrime (hθ : MatrixSiegelCondition_54) (h₁ : IntermediateFieldAlgebraicClosure_3) (hb : IntermediateFieldAlgebraicClosure_9)
    (hgen : IntermediateFieldAlgebraicClosure_8) (hD : AbelianVarietyToOverCondition) : IntermediateFieldAlgebraicClosure_11 :=
  hcoordHcoeff_18 hθ h₁ hb hgen hD hmUnderHspanUnder lamBoundCexp
    isPrimeInProof topFormModel_2 topFormModel

end Arithmetic.AbelianHeights

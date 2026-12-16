module
public import P.EffectiveHeightBounds.WittVectorHeights.HcompGHPdef
public import P.EffectiveHeightBounds.WittVectorHeights.MaxLeMaxRight
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.HCdefFinrank
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.CardNeIff
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.CardLog
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.CardLog3
public import P.EffectiveHeightBounds.WittVectorHeights.LogMax
public import P.EffectiveHeightBounds.WittMinpolySplitting.SubsingletonOrNontrivial
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.MvPolynomialSupport
public import P.EffectiveHeightBounds.WittMinpolySplitting.FinrankCastNonneg
public import P.EffectiveHeightBounds.WittVectorHeights.MaxHgood
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.CardLog2
public import P.EffectiveHeightBounds.WittVectorHeights.LogHgood
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.ConeCondition
public import P.EffectiveHeightBounds.EffectiveElimination.TotalDegreeMax
public import P.EffectiveHeightBounds.PrimrecPolynomials.MaxSuccPos
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.IntegralLog
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.FactorialPowPos
public import P.EffectiveHeightBounds.WittMinpolySplitting.HrootsHunit
public import P.EffectiveHeightBounds.WittMinpolySplitting.Coeff
public import P.EffectiveHeightBounds.WittVectorHeights.DepthCondition
public import P.EffectiveHeightBounds.WittVectorHeights.Unfold
public import P.EffectiveHeightBounds.WittVectorHeights.SubalgebraLog
public import P.EffectiveHeightBounds.WittVectorHeights.Choos
public import P.EffectiveHeightBounds.WittVectorHeights.IntermediateFieldSubalgebra
public import P.EffectiveHeightBounds.WittVectorHeights.CardMax
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.FinrankFinrankPos
public import P.EffectiveHeightBounds.WittMinpolySplitting.FinrankIdentityIntermediateField
public import P.EffectiveHeightBounds.WittMinpolySplitting.CharPCharPOfInjectiveAlgebraMap
public import P.EffectiveHeightBounds.WittMinpolySplitting.DependentEqn
public import P.EffectiveHeightBounds.WittMinpolySplitting.IdealQuotient
public import P.EffectiveHeightBounds.WittMinpolySplitting.HsplitHR
public import P.EffectiveHeightBounds.WittMinpolySplitting.HunitHsplit
public import P.EffectiveHeightBounds.WittMinpolySplitting.HsplitHnorm
public import P.EffectiveHeightBounds.WittMinpolySplitting.IdealSpan
public import P.EffectiveHeightBounds.PrimrecPolynomials.DegreeBoundCard
public import P.EffectiveHeightBounds.WittMinpolySplitting.ValueIntegral
public import P.EffectiveHeightBounds.WittVectorHeights.HPdimTMax
public import P.EffectiveHeightBounds.WittVectorHeights.HgoodDen
public import P.EffectiveHeightBounds.WittMinpolySplitting.ExistsWellFoundedGT
public import P.EffectiveHeightBounds.WittMinpolySplitting.IdealMvPolynomial
public import P.EffectiveHeightBounds.WittMinpolySplitting.ArithmeticAbelianHeights

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem dependentEqnIdealQuotient : PrimeCharPCondition_116 :=
  dependentEqn_5 idealQuotient_6 idealMvPolynomial_45
    existsWellFoundedGT

theorem arithmeticAbelianHeights_279 : PrimeSubfieldCondition_36 :=
  totalDegreeMax dependentEqnIdealQuotient

theorem arithmeticAbelianHeights_355 (hC : Arithmetic.WittVectorMethod.Core.CardCondition_11) : EvalEqnCondition :=
  maxSuccPos hC arithmeticAbelianHeights_279 degreeBoundCard

theorem hrootsHunit : ConePrimeCondition := hrootsHunit_2 coeffInProof_24

theorem arithmeticAbelianHeights_306 : ConePrimeCondition_11 := depthCondition charPCharPOfInjectiveAlgebraMap_6

theorem hrootsHunit_3 : ConePrimeCondition_8 :=
  hsplitHR charPCharPOfInjectiveAlgebraMap_6 hrootsHunit

theorem cardLogLogMax : ConeNumberFieldCondition_8 :=
  hPdimTMax mvPolynomialSupport_4
    (hcompGHPdef hCdefFinrank cardNeIff
      cardLog_6 integralLog cardLog_4)
    (maxLeMaxRight_3 logMax_4 finrankCastNonneg)
    (intermediateFieldSubalgebra finrankCastNonneg)
    (choos factorialPowPos finrankFinrankPos_31
      cardLog_5 integralLog cardLog_4)
    (cardMax_2 logMax_4 finrankCastNonneg)
    (maxHgood finrankCastNonneg) unfoldInProof_8
    (subalgebraLog finrankCastNonneg) logHgood hgoodDen

theorem coneCondition_17 (hC : Arithmetic.WittVectorMethod.Core.CardCondition_11) : ConeCondition_10 :=
  hsplitHnorm (arithmeticAbelianHeights_355 hC) idealSpan_26 hrootsHunit
    arithmeticAbelianHeights_306 hrootsHunit_3 hunitHsplit_2
    subsingletonOrNontrivial_5 cardLogLogMax coneCondition_2
    mvPolynomialSupport_4

theorem coneCondition_13 (hC : Arithmetic.WittVectorMethod.Core.CardCondition_11) (hθ : ConeCondition_3) :
    ArithmeticAbelianHeightsCondition_202 :=
  arithmeticAbelianHeights_234 hθ (coneCondition_17 hC) valueIntegral
    finrankIdentityIntermediateField

end Arithmetic.AbelianHeights

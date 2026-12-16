module
public import P.ThetaNullHeights.PDerivationLifts.MatrixDetApply
public import P.ThetaNullHeights.PDerivationLifts.LinearMapKer
public import P.ThetaNullHeights.PDerivationLifts.DepIdentityAeval
public import P.ThetaNullHeights.PDerivationLifts.EvalCastRingHom2
public import P.ThetaNullHeights.PDerivationLifts.ChartOrigin
public import P.ThetaNullHeights.PDerivationLifts.SubEqZeroMvPolynomial
public import P.ThetaNullHeights.PDerivationLifts.DerivationMk
public import P.ThetaNullHeights.PDerivationLifts.EvalCastRingHom
public import P.ThetaNullHeights.PDerivationLifts.ArithmeticAbelianHeights
public import P.ThetaNullHeights.PDerivationLifts.NontrivialLoc
public import P.ThetaNullHeights.PDerivationLifts.GenGen
public import P.ThetaNullHeights.PDerivationLifts.HtransEvalIdentity
public import P.ThetaNullHeights.PDerivationLifts.DirectSumSumSupportDecompose
public import P.ThetaNullHeights.PDerivationLifts.MvPolynomialBase
public import P.ThetaNullHeights.PDerivationLifts.RedToAlgebra
public import P.ThetaNullHeights.PDerivationLifts.RedMapAlgebraMap
public import P.ThetaNullHeights.PDerivationLifts.OutPrime
public import P.ThetaNullHeights.PDerivationLifts.OriginRed
public import P.ThetaNullHeights.PDerivationLifts.ToFunMapOne
public import P.ThetaNullHeights.PDerivationLifts.HringSecond
public import P.ThetaNullHeights.PDerivationLifts.ChartCharP
public import P.ThetaNullHeights.PDerivationLifts.KeyMatrix
public import P.ThetaNullHeights.PDerivationLifts.MatrixForms
public import P.ThetaNullHeights.PDerivationLifts.MatrixLinearIndependent
public import P.ThetaNullHeights.PDerivationLifts.EquivFinMatrix
public import P.ThetaNullHeights.PDerivationLifts.HdiffHexact
public import P.ThetaNullHeights.PDerivationLifts.CharPCharPOfInjectiveAlgebraMap
public import P.ThetaNullHeights.PDerivationLifts.CharPCharPOfInjectiveAlgebraMap2
public import P.ThetaNullHeights.PDerivationLifts.HFSubsingletonOrNontrivial
public import P.ThetaNullHeights.PDerivationLifts.PrimeOut
public import P.ThetaNullHeights.PDerivationLifts.InjectiveAlgebraMap
public import P.ThetaNullHeights.PDerivationLifts.EvalRed2
public import P.ThetaNullHeights.PDerivationLifts.KeyMvPolynomial
public import P.ThetaNullHeights.PDerivationLifts.HliftHform
public import P.ThetaNullHeights.PDerivationLifts.CoframeExpand
public import P.ThetaNullHeights.PDerivationLifts.FrobeniusCompHom

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

theorem arithmeticAbelianHeights_210 : AdjoinRootCarrier := toFunMapOne_2 evalCastRingHom_4

theorem hringSecond_2 : PrimeCharPCondition_72 := hringSecond arithmeticAbelianHeights_210

theorem coframeExpand_2 : PrimeCharPCondition_155 := coframeExpand frobeniusCompHom

theorem originRedHringSecond : PrimeCharPCondition_21 :=
  arithmeticAbelianHeights_163 (originRed (chartCharP hringSecond_2) coframeExpand_2)
    (redMapAlgebraMap depIdentityAeval coframeExpand_2)

theorem injectiveIdentity_2 : MatrixCondition_5 := hliftHform coframeExpand_2

theorem chartOrigin_2 : PrimeCharPCondition_186 :=
  chartOrigin derivationMk evalCastRingHom_7 redToAlgebra

theorem outPrime_11 : PrimeCharPCondition_49 := outPrime_13 frobeniusCompHom

theorem keyMatrix_6 : SubmoduleSpanCondition_44 := keyMatrix_5 equivFinMatrix_3

theorem outPrimeInjectiveIdentity : PrimeCharPCondition_17 :=
  mvPolynomialBase_4 outPrime_11 injectiveIdentity_2 matrixForms keyMatrix_6

theorem outPrimeInjectiveIdentity_2 : PrimeCharPCondition_88 :=
  hFSubsingletonOrNontrivial outPrime_11 injectiveIdentity_2 matrixForms keyMatrix_6

theorem outPrime_40 : PrimeCharPCondition_136 :=
  charPCharPOfInjectiveAlgebraMap_7 outPrime_11 originRedHringSecond outPrimeInjectiveIdentity subEqZeroMvPolynomial

theorem algebraicIndependentGtIdeal : PrimeCharPCondition :=
  genGen (charPCharPOfInjectiveAlgebraMap_4 hringSecond_2 outPrime_11 originRedHringSecond) outPrime_40
    outPrimeInjectiveIdentity

theorem primeOutOutPrime : PrimeCharPCondition_125 :=
  injectiveAlgebraMap_15 (primeOut_8 arithmeticAbelianHeights_210 depIdentityAeval) outPrimeInjectiveIdentity
    outPrime_40

theorem hringSecondNontrivialLoc : PrimeCharPCondition_75 :=
  arithmeticAbelianHeights_183 algebraicIndependentGtIdeal
    (htransEvalIdentity matrixDetApply_6 directSumSumSupportDecompose
      (keyMvPolynomial_8 subEqZeroMvPolynomial) primeOutOutPrime)
    (arithmeticAbelianHeights_217 hringSecond_2 outPrimeInjectiveIdentity_2)
    (nontrivialLoc (hdiffHexact chartOrigin_2 matrixLinearIndependent))

theorem evalRed_2 : PrimeCharPCondition_83 :=
  evalRed linearMapKer_4 hringSecondNontrivialLoc

end Arithmetic.AbelianHeights.PDerivationLifts

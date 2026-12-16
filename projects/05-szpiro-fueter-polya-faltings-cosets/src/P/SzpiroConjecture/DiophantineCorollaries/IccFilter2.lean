module
public import P.SzpiroConjecture.ExplicitConstants.LogConditionCorollaries
public import P.SzpiroConjecture.DiophantineCorollaries.DenCondition2
public import P.SzpiroConjecture.DiophantineCorollaries.MaxCondition
public import P.SzpiroConjecture.DiophantineCorollaries.RangePosRangeCondition
public import P.SzpiroConjecture.DiophantineCorollaries.CorollariesCondition3
public import P.SzpiroConjecture.DiophantineCorollaries.OneDivPosValuePos
public import P.SzpiroConjecture.DiophantineCorollaries.HeightOneSpectrumPreimage
public import P.SzpiroConjecture.DiophantineCorollaries.OneDivPosLog
public import P.SzpiroConjecture.DiophantineCorollaries.HdiscDen
public import P.SzpiroConjecture.DiophantineCorollaries.PushNot
public import P.SzpiroConjecture.DiophantineCorollaries.ComputableCondition3
public import P.SzpiroConjecture.DiophantineCorollaries.InlInrHcount
public import P.SzpiroConjecture.DiophantineCorollaries.EqZeroOrPosInlInr
public import P.SzpiroConjecture.DiophantineCorollaries.MaxLeMaxRight
public import P.SzpiroConjecture.DiophantineCorollaries.ComputableMax
public import P.SzpiroConjecture.DiophantineCorollaries.MaxCondition2
public import P.SzpiroConjecture.DiophantineCorollaries.LeRfl
public import P.SzpiroConjecture.DiophantineCorollaries.LogHeightIcc
public import P.SzpiroConjecture.DiophantineCorollaries.ComputableCondition2
public import P.SzpiroConjecture.DiophantineCorollaries.RangeHMdef
public import P.SzpiroConjecture.DiophantineCorollaries.CastNonneg
public import P.SzpiroConjecture.DiophantineCorollaries.IntermediateFieldAdjoin
public import P.SzpiroConjecture.DiophantineCorollaries.IntermediateFieldAdjoin2
public import P.SzpiroConjecture.DiophantineCorollaries.Computable
public import P.SzpiroConjecture.DiophantineCorollaries.UnfoldNatDegree
public import P.SzpiroConjecture.DiophantineCorollaries.IccFilter

@[expose] public section

namespace Corollaries

open AbcStatement

theorem eraseImageHcountHMdef : MaxConditionCorollariesCondition :=
  corollariesInProof_190 unfoldLogCondition hstepNaiveHeight
    castNonnegLogNonneg corollariesInProof_82 corollariesInProof_101
    rangeFactorialAddBound eraseImage hcountHMdef
    rangeFactorialOneDivPos oneDivPosValuePos

theorem eraseImageHcountHMdef_2 : CorollariesCondition_225 :=
  corollariesInProof_232 unfoldLogCondition hstepNaiveHeight
    castNonnegLogNonneg corollariesInProof_82 corollariesInProof_101
    rangeFactorialAddBound eraseImage hcountHMdef
    rangeFactorialOneDivPos
    heightOneSpectrumPreimage oneDivPosLog_2

theorem denConditionEraseImage : CorollariesCondition_211 :=
  denCondition_2 unfoldLogCondition hstepNaiveHeight
    castNonnegLogNonneg corollariesInProof_82 corollariesInProof_101
    rangeFactorialAddBound eraseImage hcountHMdef
    rangeFactorialOneDivPos
    hdiscDen pushNotInProof_27

theorem corollariesInProof_506 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : MaxCondition_3 c) :
    IntegralMultipleBound (integralMultipleIndexBound (maxSzpiroIndex_2 K 1) c) :=
  eraseImageHcountHMdef _ c (maxMaxBound _ (corollariesInProof_93 K hK)) hc

theorem corollariesInProof_426 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : NumberFieldFinrankCondition_109 1 3 {2} c) :
    SIntegralMultipleBound (sIntegralMultipleConstant (maxSzpiroIndex_2 K 1) c) :=
  eraseImageHcountHMdef_2 _ c (maxMaxBound _ (corollariesInProof_93 K hK)) hc

theorem corollariesInProof_392 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) (E : ℕ) (hE : CastRingHomSeparableCondition_43 E) :
    EllipticPrimitiveDivisorBound (primitiveDivisorThreshold (maxSzpiroIndex_2 K 1) E) :=
  denConditionEraseImage _ E
    (maxMaxBound _ (corollariesInProof_93 K hK)) hE

theorem hcardDigits_6 : RangeRangeFactorialCondition_2 :=
  hcardDigits_3 inlInrHcount_2

theorem hcardDigits_7 : CoprimeConditionMaxRangeCondition :=
  hcardDigits_2 inlInrHcount_2 eqZeroOrPosInlInr

theorem hcardDigits_5 : LogMaxCondition_4 :=
  hcardDigits_4 inlInrHcount_2
    maxLeMaxRight_2

theorem maxCondition_16 : MaxCondition_21 :=
  maxCondition_9 maxCondition_2
    leRfl_25

theorem rangeCondition_8 : RangeCondition_12 :=
  rangeCondition_3 logHeightIcc rangeHMdef

theorem rangeHMdefCastNonneg : RelativeInequalityAtRangeCondition_2 :=
  rangePosRangeCondition_2 logHeightIcc rangeHMdef
    castNonneg_6 intermediateFieldAdjoin_25

theorem rangeHMdefCastNonneg_2 : RelativeInequalityAtRangeCondition :=
  rangePosRangeCondition logHeightIcc rangeHMdef
    castNonneg_6 intermediateFieldAdjoin_29

theorem iccFilter_3 : CorollariesCondition_306 :=
  corollariesInProof_268 unfoldNatDegree
    iccFilter_6

end Corollaries

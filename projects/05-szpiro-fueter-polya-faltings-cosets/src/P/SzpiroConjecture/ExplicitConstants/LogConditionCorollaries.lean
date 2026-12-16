module
public import P.SzpiroConjecture.CanonicalHeightBounds.Corollaries2
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesLogHcond
public import P.SzpiroConjecture.ExplicitConstants.UnfoldLogCondition
public import P.SzpiroConjecture.ExplicitConstants.HstepNaiveHeight
public import P.SzpiroConjecture.ExplicitConstants.CastNonnegLogNonneg
public import P.SzpiroConjecture.ExplicitConstants.Corollaries
public import P.SzpiroConjecture.ExplicitConstants.Corollaries2
public import P.SzpiroConjecture.ExplicitConstants.RangeFactorialAddBound
public import P.SzpiroConjecture.ExplicitConstants.EraseImage
public import P.SzpiroConjecture.ExplicitConstants.HcountHMdef
public import P.SzpiroConjecture.ExplicitConstants.RangeFactorialOneDivPos
public import P.SzpiroConjecture.ExplicitConstants.MaxFactorialLeMaxRight
public import P.SzpiroConjecture.ExplicitConstants.HDPowIdentity
public import P.SzpiroConjecture.ExplicitConstants.RangeFilter
public import P.SzpiroConjecture.ExplicitConstants.MaxCondition
public import P.SzpiroConjecture.ExplicitConstants.LogMulLeMulOfNonnegLeft
public import P.SzpiroConjecture.ExplicitConstants.LogCondition2
public import P.SzpiroConjecture.ExplicitConstants.HaffineDivPos
public import P.SzpiroConjecture.ExplicitConstants.PrimrecToComp
public import P.SzpiroConjecture.ExplicitConstants.MaxMaxBound

@[expose] public section

namespace Corollaries

open AbcStatement

theorem corollariesInProof_485 : CorollariesCondition_223 :=
  corollariesInProof_118 unfoldLogCondition hstepNaiveHeight

theorem eraseImageHcountHMdef_3 : CorollariesCondition_40 :=
  hpropHdetPrimeCondition unfoldLogCondition hstepNaiveHeight
    castNonnegLogNonneg corollariesInProof_82 corollariesInProof_101
    rangeFactorialAddBound eraseImage hcountHMdef
    rangeFactorialOneDivPos

theorem corollariesInProof_526 : CorollariesCondition_197 :=
  fun K hK ↦ logMulLeMulOfNonnegLeft _ (eraseImageHcountHMdef_3 K hK)

theorem eraseImage_2 : MaxFactorialCondition_2 :=
  pushNotCorollaries unfoldLogCondition hstepNaiveHeight
    castNonnegLogNonneg corollariesInProof_82 corollariesInProof_101
    eraseImage maxFactorialLeMaxRight hDPowIdentity

theorem rangeFilterEraseImage : MaxFactorialCondition :=
  fun K hK ↦ rangeFilter_24 _ oneNeZeroXRep (eraseImage_2 K hK)

theorem maxConditionMaxFactorial : MaxConditionCondition_7 := fun K c hK hc ↦
  maxCondition_5 c (maxRangeFactorial K) (maxFactorial_2 K) hc (eraseImageHcountHMdef_3 K hK)
    corollariesInProof_485 powIdentityAddIdentity.2.2.1 powIdentityAddIdentity.2.1
    (rangeFilterEraseImage K hK)

theorem logCondition_23 : CorollariesCondition_260 := fun K hK ↦
  haffineDivPos _ (eraseImageHcountHMdef_3 K hK)
    (logCondition_10 cRelationKey addEquivOfBijective_2)
    powIdentityAddIdentity totalWeightLog

theorem corollariesInProof_510 (K : ℕ → ℕ) (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    PrimeConditionIsOfFinAddOrder_2 (jumpVojtaConst (maxSzpiroIndex_2 K 1)) :=
  eraseImageHcountHMdef_3 _ (maxMaxBound _ (corollariesInProof_93 K hK))

theorem corollariesInProof_463 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    PrimeConditionIsOfFinAddOrder_3 (corollariesInProof_114 (maxSzpiroIndex_2 K 1)) :=
  corollariesInProof_526 _ (maxMaxBound _ (corollariesInProof_93 K hK))

theorem maxFactorial_7 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    IsOfFinAddOrderAddOrderOfCondition (maxFactorial_3 (maxSzpiroIndex_2 K 1)) :=
  eraseImage_2 _ (maxMaxBound _ (corollariesInProof_93 K hK))

theorem maxFactorial_8 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    IsOfFinAddOrderCardCondition (maxFactorial_2 (maxSzpiroIndex_2 K 1)) :=
  rangeFilterEraseImage _ (maxMaxBound _ (corollariesInProof_93 K hK))

theorem corollariesInProof_394 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : MaxCondition_3 c) :
    PrimeConditionAddSubgroupCondition (maxMaxFactorial (maxSzpiroIndex_2 K 1) c) :=
  maxConditionMaxFactorial _ c (maxMaxBound _ (corollariesInProof_93 K hK)) hc

theorem logConditionCorollaries (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    WeierstrassCurveIsGloballyMinimal_14 (corollariesInProof_145 (maxSzpiroIndex_2 K 1)) :=
  logCondition_23 _ (maxMaxBound _ (corollariesInProof_93 K hK))

end Corollaries

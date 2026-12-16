import P.SzpiroConjecture.ExplicitConstants.IntegerConstant
import P.SzpiroConjecture.MinimalDiscriminants.GcdGcdPosOfNeZeroLeft
import P.SzpiroConjecture.MinimalDiscriminants.SubNeZeroOneLeIffNeZero
import P.DiophantineApplications.SuperellipticHeights.Range3
import P.SzpiroConjecture.CanonicalHeightBounds.Corollaries2
import P.SzpiroConjecture.ExplicitConstants.HcountHMdef
import P.SzpiroConjecture.ExplicitConstants.HstepNaiveHeight
import P.SzpiroConjecture.ExplicitConstants.UnfoldLogCondition
import P.SzpiroConjecture.ExplicitConstants.Corollaries
import P.SzpiroConjecture.ExplicitConstants.CastNonnegLogNonneg
import P.SzpiroConjecture.ExplicitConstants.MaxCondition
import P.SzpiroConjecture.ExplicitConstants.PrimrecToComp
import P.SzpiroConjecture.ExplicitConstants.LogMulLeMulOfNonnegLeft
import P.SzpiroConjecture.ExplicitConstants.RangeFactorialAddBound
import P.SzpiroConjecture.ExplicitConstants.HaffineDivPos
import P.SzpiroConjecture.ExplicitConstants.RangeFactorialOneDivPos
import P.SzpiroConjecture.ExplicitConstants.Corollaries2
import P.SzpiroConjecture.ExplicitConstants.EraseImage
import P.SzpiroConjecture.ExplicitConstants.LogCondition2
import P.SzpiroConjecture.ExplicitConstants.RangeFilter
import P.SzpiroConjecture.ExplicitConstants.HDPowIdentity
import P.SzpiroConjecture.ExplicitConstants.MaxFactorialLeMaxRight

namespace Arithmetic.AckermannBounds.EqZeroOrPosOnePosTheory

open AbcStatement Corollaries

theorem eqZeroOrPosOnePos {K : ℕ} (hK : NaturalInequalityAt (1 / (((49 : ℕ) : ℝ) + 1)) K) : PrimeConditionMaxCondition (1 / 50) K := by
  have honeImpl : (1 : ℝ) ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · have := hK 1 1 2 one_pos one_pos (by simp) rfl
      norm_num at this
    · exact_mod_cast h
  rw [show (1 : ℝ) / (((49 : ℕ) : ℝ) + 1) = 1 / 50 by norm_num] at hK
  exact subNeZeroOneLeIffNeZero _ _ (by norm_num) (by norm_num) honeImpl (gcdGcdPosOfNeZeroLeft _ _ hK)

theorem explicitConstantsFormInteger : PrimeConditionMaxCondition (1 / 50) (ExplicitConstantsForm.integerConstant 49) :=
  eqZeroOrPosOnePos (ExplicitConstantsForm.naturalInequalityAtIntegerConstant 49)

theorem rangeFactorialExplicitConstants :
    PrimeConditionIsOfFinAddOrder_8 (1 / (rangeFactorial_9 : ℝ)) (corollariesInProof_61 (ExplicitConstantsForm.integerConstant 49)) :=
  rangeFactorialAddBound _ powIdentityAddIdentity.2.1
    (hpropHdet_2 unfoldLogCondition castNonnegLogNonneg corollariesInProof_82)
    primeCondition_14.2.1 primeCondition_14.2.2 (corollariesInProof_101 _ explicitConstantsFormInteger)

theorem explicitConstantsFormInteger_11 : PrimeConditionIsOfFinAddOrder_2 (jumpVojtaConst (ExplicitConstantsForm.integerConstant 49)) :=
  hpropHdetPrimeCondition unfoldLogCondition hstepNaiveHeight castNonnegLogNonneg
    corollariesInProof_82 corollariesInProof_101 rangeFactorialAddBound eraseImage
    hcountHMdef rangeFactorialOneDivPos _ explicitConstantsFormInteger

theorem explicitConstantsFormInteger_2 : PrimeConditionIsOfFinAddOrder_3 (corollariesInProof_114 (ExplicitConstantsForm.integerConstant 49)) :=
  logMulLeMulOfNonnegLeft _ explicitConstantsFormInteger_11

theorem explicitConstantsFormInteger_6 : WeierstrassCurveIsGloballyMinimal_14 (corollariesInProof_145 (ExplicitConstantsForm.integerConstant 49)) :=
  haffineDivPos _ explicitConstantsFormInteger_11
    (logCondition_10 cRelationKey addEquivOfBijective_2) powIdentityAddIdentity
    totalWeightLog

theorem maxFactorialExplicitConstantsForm : IsOfFinAddOrderAddOrderOfCondition (maxFactorial_3 (ExplicitConstantsForm.integerConstant 49)) :=
  pushNotCorollaries unfoldLogCondition hstepNaiveHeight castNonnegLogNonneg
    corollariesInProof_82 corollariesInProof_101 eraseImage
    maxFactorialLeMaxRight hDPowIdentity _ explicitConstantsFormInteger

theorem maxFactorialExplicitConstantsForm_2 : IsOfFinAddOrderCardCondition (maxFactorial_2 (ExplicitConstantsForm.integerConstant 49)) :=
  corollariesInProof_237 unfoldLogCondition hstepNaiveHeight castNonnegLogNonneg
    corollariesInProof_82 corollariesInProof_101 eraseImage
    maxFactorialLeMaxRight hDPowIdentity rangeFilter_24 _ explicitConstantsFormInteger

theorem explicitConstantsFormInteger_9 :
    PrimeConditionAddSubgroupCondition (maxMaxFactorial (ExplicitConstantsForm.integerConstant 49) (NatMulToCompTheory.rangeInProof_25 ExplicitConstantsForm.lamIdentity_11)) :=
  maxFactorialCorollaries unfoldLogCondition hstepNaiveHeight castNonnegLogNonneg
    corollariesInProof_82 corollariesInProof_101 rangeFactorialAddBound eraseImage
    hcountHMdef rangeFactorialOneDivPos maxFactorialLeMaxRight
    hDPowIdentity rangeFilter_24 maxCondition_5 _ _ explicitConstantsFormInteger
    (NatMulToCompTheory.rangeInProof_41 ExplicitConstantsForm.relativeInequalityAtLamIdentity)

end Arithmetic.AckermannBounds.EqZeroOrPosOnePosTheory

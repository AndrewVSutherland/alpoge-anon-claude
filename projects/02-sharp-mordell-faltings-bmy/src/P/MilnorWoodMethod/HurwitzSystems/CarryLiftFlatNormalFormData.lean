import P.MilnorWoodMethod.BoundedCocycles.Closed

namespace Arithmetic.MilnorWood.TranspositionSystems
open Order

def ArithmeticCondition_554 : Prop := MvPolynomialHouseExpHouseData → ForAllDataGenCondition

def ArithmeticCondition_151 : Prop := ForAllDataGenCondition → PrimeDepCondition_2

def ArithmeticCondition_568 : Prop := MvPolynomialHouseExpHouseData → AnalyticOnNhdSubfieldCondition → MulAutDualNumberCondition → ForAllDataGenCondition → ForAllDataCondition_3

def ArithmeticCondition_487 : Prop := MvPolynomialHouseExpHouseData → AnalyticOnNhdSubfieldCondition → SwapToEmbeddingCondition → ForAllDataGenCondition → ForAllDataCondition_3 → ForAllDataNullConditionCondition

def ArithmeticCondition_594 : Prop := SwapToEmbeddingCondition → PermSwapCondition → ForAllDataGenCondition → PrimeDepCondition_2 → ForAllDataNullConditionCondition → ForAllDataIsDiagCondition_2

def ArithmeticCondition_134 : Prop := MvPolynomialHouseExpHouseData → AnalyticOnNhdSubfieldCondition → ForAllDataGenCondition → ProjectiveVarietiesCondition_8

def ArithmeticSmoothCurveCondition : Prop := MvPolynomialHouseExpHouseData → AnalyticOnNhdSubfieldCondition → EpsilonUnivCondition → ForAllDataGenCondition → ProjectiveVarietiesCondition_8 → MvPolynomialReflMoveIntegerCases

def ArithmeticCondition_548 : Prop := EpsilonUnivCondition → ForAllDataGenCondition → MvPolynomialReflMoveIntegerCases → IsAlgClosedLamCondition_3

def ArithmeticCondition_418 : Prop := MvPolynomialHouseExpHouseData → AnalyticOnNhdSubfieldCondition → ForAllDataGenCondition → ProjectiveVarietiesCondition_8 → ForAllDataIccCondition

def ArithmeticCondition_351 : Prop := MvPolynomialHouseExpHouseData → AnalyticOnNhdSubfieldCondition → ForAllDataGenCondition → MvPolynomialReflMoveIntegerCases → ForAllDataIccCondition → IsDiagCardCondition

def ArithmeticCondition_430 : Prop := ForAllDataGenCondition → PrimeDepCondition_2 → MvPolynomialReflMoveIntegerCases → ForAllDataColCondition

def SubmoduleMatrixCondition_22 : Prop := MvPolynomialHouseExpHouseData → AnalyticOnNhdSubfieldCondition → ForAllDataGenCondition → MvPolynomialReflMoveIntegerCases → ForAllDataIccCondition → submoduleMatrix_2

def ArithmeticCondition_504 : Prop := ForAllDataGenCondition → MvPolynomialReflMoveIntegerCases → ForAllDataIsDiagCondition_3

def ArithmeticCondition_426 : Prop := MvPolynomialHouseExpHouseData → AnalyticOnNhdSubfieldCondition → EpsilonUnivCondition → ForAllDataGenCondition → MvPolynomialReflMoveIntegerCases → ColMulAutCondition

def FinrankConditionCutOutInWeight_2 : Prop := EpsilonUnivCondition → ForAllDataGenCondition → IsAlgClosedLamCondition_3 → ForAllDataIsDiagCondition_3 → ColMulAutCondition → CharZeroInjectiveCondition

def ArithmeticCondition_338 : Prop := LinearOrderStrictMonoCondition → EpsilonUnivCondition → ForAllDataGenCondition → PrimeDepCondition_2 → MvPolynomialReflMoveIntegerCases → UnivCardCondition

def ArithmeticCondition_450 : Prop := MvPolynomialHouseExpHouseData → ForAllDataGenCondition → PrimeDepCondition_2 → ForAllDataSubgroupCondition

def ArithmeticCondition_552 : Prop := EpsilonUnivCondition → ForAllDataGenCondition → PrimeDepCondition_2 → MvPolynomialReflMoveIntegerCases → ForAllDataIsDiagCondition_3 → UnivCardCondition → ForAllDataSubgroupCondition → ClosedUnivCondition_2

structure BirationalData : Prop where
  arithmeticCondition_4 : ArithmeticCondition_554
  arithmeticCondition_13 : ArithmeticCondition_151
  arithmeticCondition_48 : ArithmeticCondition_568
  arithmeticCondition_26 : ArithmeticCondition_487
  arithmeticCondition_139 : ArithmeticCondition_594
  least : ArithmeticCondition_134
  chain : ArithmeticSmoothCurveCondition
  arithmeticCondition_23 : ArithmeticCondition_548
  heightOneSpectrumValuation_2 : ArithmeticCondition_418
  arithmeticCondition_12 : ArithmeticCondition_351
  arithmeticCondition_145 : ArithmeticCondition_430
  fix : SubmoduleMatrixCondition_22
  arithmeticCondition_70 : ArithmeticCondition_504
  arithmeticCondition_20 : ArithmeticCondition_426
  twist : FinrankConditionCutOutInWeight_2
  arithmeticCondition_116 : ArithmeticCondition_338
  arithmeticCondition_22 : ArithmeticCondition_450
  arithmeticCondition_146 : ArithmeticCondition_552

structure CarryLiftFlatNormalFormData : Prop where
  cardEqPos : ForAllDataGenCondition
  carry : PrimeDepCondition_2
  lift : ForAllDataIsDiagCondition_2
  arithmeticCondition_12 : IsDiagCardCondition
  flat : ForAllDataColCondition
  fix : submoduleMatrix_2
  twist : CharZeroInjectiveCondition
  group : ClosedUnivCondition_2

theorem normalFormBranch_2 (o : Order.BirationalData) (h : BirationalData) : CarryLiftFlatNormalFormData := by
  have normalForm := o.normalForm
  have branch := o.branch normalForm
  have normalFormInProof_3 := o.normalFormInProof_3 normalForm branch (o.algebraMapMembership_9 normalForm branch)
  have normalFormInProof_9 := o.normalFormInProof_9 normalForm branch
  have normalFormInProof := o.normalFormInProof
  have normalFormInProof_2 := o.normalFormInProof_2
  have normalFormInProof_4 := o.normalFormInProof_4 o.starCondition
  have arithmeticCondition_4 : ForAllDataGenCondition := h.arithmeticCondition_4 normalForm
  have arithmeticCondition_13 : PrimeDepCondition_2 := h.arithmeticCondition_13 arithmeticCondition_4
  have arithmeticCondition_48 : ForAllDataCondition_3 := h.arithmeticCondition_48 normalForm branch normalFormInProof_9 arithmeticCondition_4
  have arithmeticCondition_26 : ForAllDataNullConditionCondition := h.arithmeticCondition_26 normalForm branch normalFormInProof arithmeticCondition_4 arithmeticCondition_48
  have arithmeticCondition_139 : ForAllDataIsDiagCondition_2 := h.arithmeticCondition_139 normalFormInProof normalFormInProof_2 arithmeticCondition_4 arithmeticCondition_13 arithmeticCondition_26
  have least : ProjectiveVarietiesCondition_8 := h.least normalForm branch arithmeticCondition_4
  have chain : MvPolynomialReflMoveIntegerCases := h.chain normalForm branch normalFormInProof_3 arithmeticCondition_4 least
  have arithmeticCondition_23 : IsAlgClosedLamCondition_3 := h.arithmeticCondition_23 normalFormInProof_3 arithmeticCondition_4 chain
  have heightOneSpectrumValuation_2 : ForAllDataIccCondition := h.heightOneSpectrumValuation_2 normalForm branch arithmeticCondition_4 least
  have arithmeticCondition_12 : IsDiagCardCondition := h.arithmeticCondition_12 normalForm branch arithmeticCondition_4 chain heightOneSpectrumValuation_2
  have arithmeticCondition_145 : ForAllDataColCondition := h.arithmeticCondition_145 arithmeticCondition_4 arithmeticCondition_13 chain
  have fix : submoduleMatrix_2 := h.fix normalForm branch arithmeticCondition_4 chain heightOneSpectrumValuation_2
  have arithmeticCondition_70 : ForAllDataIsDiagCondition_3 := h.arithmeticCondition_70 arithmeticCondition_4 chain
  have arithmeticCondition_20 : ColMulAutCondition := h.arithmeticCondition_20 normalForm branch normalFormInProof_3 arithmeticCondition_4 chain
  have twist : CharZeroInjectiveCondition := h.twist normalFormInProof_3 arithmeticCondition_4 arithmeticCondition_23 arithmeticCondition_70 arithmeticCondition_20
  have arithmeticCondition_116 : UnivCardCondition := h.arithmeticCondition_116 normalFormInProof_4 normalFormInProof_3 arithmeticCondition_4 arithmeticCondition_13 chain
  have arithmeticCondition_22 : ForAllDataSubgroupCondition := h.arithmeticCondition_22 normalForm arithmeticCondition_4 arithmeticCondition_13
  have arithmeticCondition_146 : ClosedUnivCondition_2 := h.arithmeticCondition_146 normalFormInProof_3 arithmeticCondition_4 arithmeticCondition_13 chain arithmeticCondition_70 arithmeticCondition_116 arithmeticCondition_22
  exact ⟨arithmeticCondition_4, arithmeticCondition_13, arithmeticCondition_139, arithmeticCondition_12, arithmeticCondition_145, fix, twist, arithmeticCondition_146⟩

end Arithmetic.MilnorWood.TranspositionSystems

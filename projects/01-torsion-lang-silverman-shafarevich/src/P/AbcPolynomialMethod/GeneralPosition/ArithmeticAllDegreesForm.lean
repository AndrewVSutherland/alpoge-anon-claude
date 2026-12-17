import P.AbcPolynomialMethod.GeneralPosition.ArithmeticAllDegreesFormCondition

namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory

theorem arithmeticAllDegreesForm_50 (h₁ : ConstantFamilyComparisonConstant) (h₂ : ArithmeticAllDegreesFormCondition_82) (h₃ : ArithmeticAllDegreesFormCondition_80) (h₄ : ArithmeticAllDegreesFormCondition_81)
    (h₅ : DepPrimeCondition) (h₆ : DepPrimeCondition_3) (h₇ : DepPrimeCondition_5) (h₈ : DepPrimeCondition_7) (h₉ : DepPrimeCondition_4)
    (h₁₀ : DepPrimeCondition_2) (h₁₁ : DepPrimeCondition_6) : ArithmeticCondition_53 :=
  fun hC hM hF hB hS => h₁ (h₂ hF (h₃ (h₄ hC hM hF hB h₈ h₉ h₁₀ h₁₁) h₅ h₆ h₇ hS))

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory

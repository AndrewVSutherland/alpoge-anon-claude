import P.AbcPolynomialMethod.AtomRules.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.TowerConstants.CardCondition2

namespace Arithmetic.AllDegreesForm.KeepKeepData
open ArithmeticProofFramework NumberField

def NumberFieldOrderReductionCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : FinDecDepRulesData) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData)
    (m : ℕ) (J : ℝ),
  E.AtomRulesTheory.OrderReductionHypotheses T s m → RulesCondition T → existsLogCard (maxConstantFamily T.n) (constantFamilyComparisonConstant T.n m) F ≤ J →
    NormFinrankPrimeCondition F T s m (constantFamilyComparisonConstant T.n m) J

end Arithmetic.AllDegreesForm.KeepKeepData

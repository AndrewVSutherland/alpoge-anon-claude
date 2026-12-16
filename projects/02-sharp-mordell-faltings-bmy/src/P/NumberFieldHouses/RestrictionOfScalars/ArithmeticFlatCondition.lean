import P.AbcPolynomialMethod.NullSpaceVanishing.CommSemiringFlat
import P.AbcPolynomialMethod.TowerConstants.CardCondition3

namespace Arithmetic.Flat
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.KeepKeepData

def arithmeticFlat_3 (n a : ℕ) : ℕ → ℕ := towerConstantsMax n (constantFamilyComparisonConstant_3 n) a

def ArithmeticFlatCondition_2 : Prop := ∀ n a : ℕ, 0 < n → n ≤ a → NumberFieldCardCondition_8 (maxConstantFamily n) n a (arithmeticFlat_3 n a)

theorem constantTupleOver (flat : ArithmeticAllDegreesFormCondition_7) (slope : NumberFieldOrderReductionCondition) : ArithmeticFlatCondition_2 := fun _ _ hn hna =>
  ConstantTuple.RuleSystem.Over.flatInProof_9 flat hn hna (cardCondition_16 slope
    (hna.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by norm_num)))))

end Arithmetic.Flat

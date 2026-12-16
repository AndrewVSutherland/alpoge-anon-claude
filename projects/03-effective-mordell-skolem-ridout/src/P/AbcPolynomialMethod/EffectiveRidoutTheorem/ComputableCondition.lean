import P.AbcPolynomialMethod.EffectiveRidoutTheorem.KeyUnfoldConstantZero
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.Factorial
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.SqrtCondition
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.InlRangeCondition
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.RangeCondition
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.HmainOut
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.ArithmeticRoth2
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.HprodProdPos
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.IccSubNonneg

namespace Arithmetic.Roth

theorem factorialSqrtCondition : ArithmeticRothCondition_23 :=
  ltOrGeHA iccSubNonneg factorialInProof_132 sqrtCondition sqrtCondition_5
    (rangeCondition_5 (hmainOut arithmeticRoth_87 hprodProdPos)) unfoldInProof_9 mvPolynomialFinSuccEquiv_3 inlKey haveICharP_5 subfieldUnfold
    depSingleLeSum mvPolynomialPowAdd depSubfield_4 lamSubmodule_4 mvPolynomialMapX (hpreimageSubSubmodule depSubfield_4) haveICharP_6

theorem admGtConstantTuple : MvPolynomialCondition_27 ∧ MvPolynomialCondition_32 ∧ MvPolynomialCondition_33 ∧ RidoutBoundCondition ∧ ArithmeticRothCondition_19 :=
  admGt_2 cardIdentityDepHne ConstantTuple.constantSizeCInProof_3 factorialSqrtCondition keyUnfold_3 maxIdentityHF admCondition admCondition_2 arithmeticRoth_70
    (hcposInProof mvPolynomialInProof_383) inlRangeCondition

theorem factorialRidoutWith {B : ℕ → ℕ} (hB : CardCondition_5 B) :
    MvPolynomialCondition_17 (factorialInProof_72 B) ∧ MvPolynomialCondition_15 (factorialInProof_72 B) ∧ MvPolynomialCondition_14 (factorialInProof_72 B) ∧ RidoutWith (logInProof_48 (factorialInProof_72 B)) ∧
      ArithmeticRothCondition_17 (arithmeticRoth_52 (factorialInProof_72 B)) :=
  ridoutWith hB factorialSqrtCondition keyUnfold_3 maxIdentityHF admCondition admCondition_2 arithmeticRoth_70
    (hcposInProof mvPolynomialInProof_383) inlRangeCondition

theorem computableCondition_117 {B : ℕ → ℕ} (hB : CardCondition_5 B) (cBImpl : Computable B) : ComputableCondition_88 ∧ ComputableCondition_66 ∧ ComputableRidoutWithCondition :=
  ridoutWith_2 hB cBImpl computableCondition_18 factorialSqrtCondition keyUnfold_3 maxIdentityHF admCondition admCondition_2 arithmeticRoth_70
    (hcposInProof mvPolynomialInProof_383) inlRangeCondition

theorem factorialConstantZero :
    MvPolynomialCondition_17 (factorialInProof_72 E.constantZero) ∧ MvPolynomialCondition_15 (factorialInProof_72 E.constantZero) ∧ MvPolynomialCondition_14 (factorialInProof_72 E.constantZero) ∧ RidoutWith (logInProof_48 (factorialInProof_72 E.constantZero)) ∧
      ArithmeticRothCondition_17 (arithmeticRoth_52 (factorialInProof_72 E.constantZero)) :=
  factorialRidoutWith constantZeroInProof

theorem computableCondition_131 : ComputableCondition_88 ∧ ComputableCondition_66 ∧ ComputableRidoutWithCondition := computableCondition_117 constantZeroInProof computableConstantZero

end Arithmetic.Roth

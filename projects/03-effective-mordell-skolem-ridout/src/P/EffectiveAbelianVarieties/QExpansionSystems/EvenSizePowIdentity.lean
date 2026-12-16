import P.EffectiveAbelianVarieties.QExpansionSystems.EvenSizeImp
import P.EffectiveAbelianVarieties.QExpansionSystems.FinrankLeOfRankLeRankLe
import P.EffectiveAbelianVarieties.QExpansionSystems.HpropInlIdentity
import P.EffectiveAbelianVarieties.QExpansionSystems.PowIdentity
import P.EffectiveAbelianVarieties.QExpansionSystems.TwoTwoNeZero

namespace ExplicitAbelianVarieties

open Arithmetic.AbelianHeights

theorem evenSizePowIdentity : MatrixSiegelCondition_49 ∧ MvPolynomialIsWeightedHomogeneous_2 ∧ MvPolynomialIsWeightedHomogeneous ∧ MatrixSiegelCondition_25 ∧
    MatrixSiegelCondition_13 ∧ MatrixSiegelCondition_9 ∧ ArithmeticAbelianHeightsCondition_31 ∧ ArithmeticAbelianHeightsCondition_17 :=
  ⟨unfoldTwoNeZero_2, evenSizeImp, evenSize, finrankLeOfRankLeRankLe, twoTwoNeZero,
    hpropInlIdentity, powIdentity_268, factorialUnfold⟩

end ExplicitAbelianVarieties

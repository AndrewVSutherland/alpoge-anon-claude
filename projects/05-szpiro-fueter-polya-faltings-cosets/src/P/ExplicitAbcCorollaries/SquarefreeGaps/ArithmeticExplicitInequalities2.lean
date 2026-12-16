module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.ComputableCondition
public import P.ExplicitAbcCorollaries.SquarefreeGaps.SquarefreeGapMomentRate

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

theorem arithmeticExplicitInequalities_47 {c : ℕ → ℕ → ℕ} (hc : NaturalRadicalIocCondition c)
    (argumentInProof_19 : CardConditionCondition_21) (argumentInProof_94 : SquarefreePrimeCondition) (hSqImpl : SquarefreeNaturalRadicalCondition)
    (argumentInProof_124 : CardFilterCondition_2) (argumentInProof_2 : CardCondition_38) (argumentInProof_9 : SquarefreeConditionCondition_2)
    (hCompInProof_8 : SquarefreeCondition_3) (argumentInProof_98 : PrimeInjectiveCondition_3) (hInv : ArithmeticCondition_93)
    (argumentInProof_115 : ArithmeticExplicitInequalities_14) (hRootInProof_6 : NcardCondition_2)
    (factorialCondition_16 : FactorialCondition_7) (dvdTrans_3 : SquarefreeConditionCondition) (argumentInProof_4 : SquarefreeCondition_2)
    (cardCondition_62 : PrimeNcardCondition) (argumentInProof_92 : NcardConditionFactorialCondition) (logHeightInProof_16 : SquarefreeConditionCondition_5)
    (hEqImpl : RangeCountIccCondition) (hRootInProof_3 : ArithmeticExplicitInequalities_9) (argumentInProof_95 : SquarefreeConditionCondition_6)
    (argumentInProof_122 : ArithmeticExplicitInequalities_15) (arithmeticCondition_174 : TendstoAtTopCondition_5) :
    SquarefreeGapMomentRate c := by
  have hIntermediate_25 := logHeightInProof_16 hCompInProof_8
  have hIntermediate_13 := argumentInProof_115 c (argumentInProof_9 c (argumentInProof_19 c hc argumentInProof_94 hSqImpl argumentInProof_124 argumentInProof_2) hCompInProof_8 argumentInProof_98 hInv)
  have hIntermediate_22 := argumentInProof_122 c (hRootInProof_3 hEqImpl hIntermediate_25) (argumentInProof_95 c hIntermediate_13 argumentInProof_4 hIntermediate_25 hInv)
    (argumentInProof_92 hRootInProof_6 factorialCondition_16 (dvdTrans_3 argumentInProof_4 cardCondition_62))
  intro a A hA hAa
  exact arithmeticCondition_174 (squarefreeGapMoment A) (squarefreeGapRate c a) fun j N N' h₁ h₂ => hIntermediate_22 a A hA hAa j N N' h₁ h₂

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

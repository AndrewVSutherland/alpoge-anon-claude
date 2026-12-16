module
public import P.SzpiroConjecture.DiophantineCorollaries.LogMaxCondition
public import P.SzpiroConjecture.DiophantineCorollaries.BuchiDefinesSquaring
public import P.SzpiroConjecture.DiophantineCorollaries.HcardDigits

@[expose] public section

namespace Corollaries

theorem hcardDigits_3 (h : RangeRangeFactorialCondition) : RangeRangeFactorialCondition_2 :=
  fun κ C hN ↦ h κ C hN hcardDigits

theorem hcardDigits_2 (h : RangeRangeFactorialCondition)
    (hP : CoprimeConditionMaxCondition) : CoprimeConditionMaxRangeCondition :=
  fun κ C hN ↦ hP _ _ (hcardDigits_3 h κ C hN)

theorem hcardDigits_4 (h : RangeRangeFactorialCondition)
    (hP : LogMaxCondition_5) : LogMaxCondition_4 :=
  fun κ C hN ↦ hP _ _ (hcardDigits_3 h κ C hN)

theorem maxCondition_9 (h : MaxCondition_30)
    (hM : CorollariesCondition_102) : MaxCondition_21 :=
  fun M₁ hB ↦ hM _ (h M₁ hB)

end Corollaries

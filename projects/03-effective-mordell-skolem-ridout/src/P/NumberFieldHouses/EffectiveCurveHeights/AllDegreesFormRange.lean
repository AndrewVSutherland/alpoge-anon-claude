import P.NumberFieldHouses.EffectiveCurveHeights.ComputableCondition
import P.NumberFieldHouses.IdealNormBounds.Arithmetic2
import P.NumberFieldHouses.EffectiveCurveHeights.ComputableGtComputable
import P.NumberFieldHouses.EffectiveCurveHeights.LeRflSubringMonic

namespace Arithmetic.D

def allDegreesFormRange : ℕ → ℕ → ℕ → ℕ := constantZeroBlockSize_3 arithmeticInProof_37

theorem arithmeticCondition_38 : ArithmeticCondition_5 allDegreesFormRange := constantZeroBlockSize_4 rangeConstFinrank

theorem rangeInProof_3 : ArithmeticCondition_12 := arithmeticCondition_143 rangeConstFinrank

private theorem computableGt_184 :
    Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_37 q.1 q.2.1 q.2.2 := by
  unfold arithmeticInProof_37
  exact coeffMemW (computableGtC 100) (computableGtPow (coeffIdentity (coeffIdentity (coeffMemW Computable.fst (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)) (computableGtC 2)) (computableGtC 3))

theorem computableCondition_12 : ComputableCondition_14 :=
  computableCondition_67 rangeConstFinrank computableGtComputable_5 computableGt_184

theorem computableCondition_106 : AdjoinRootSupportTheory.ComputableCondition_72 := computableCondition_60 rangeConstFinrank

theorem computableCondition_134 : AdjoinRootSupportTheory.ComputableCondition_83 :=
  computableCondition_51 rangeConstFinrank computableGtComputable_5 computableGt_184

end Arithmetic.D

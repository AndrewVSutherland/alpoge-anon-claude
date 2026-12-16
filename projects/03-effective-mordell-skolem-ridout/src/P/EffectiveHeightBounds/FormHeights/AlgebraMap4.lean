import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth4
import P.EffectiveHeightBounds.FormHeights.AlgebraMap
import P.EffectiveHeightBounds.FormHeights.HaveIInfiniteNorm
import P.EffectiveHeightBounds.FormHeights.HaveIFiniteNorm
import P.EffectiveHeightBounds.FormHeights.UnivFilter
import P.EffectiveHeightBounds.FormHeights.AlgebraMapFinrank
import P.EffectiveHeightBounds.FormHeights.HAEqZeroOrPos

namespace Arithmetic.Roth.Subspace

noncomputable abbrev algebraMapInProof_61 :=
  rangeSupAlgebraMap arithmeticRoth_72 (algebraMapInProof_16 (kappa40 arithmeticRoth_72) arithmeticRoth_27) arithmeticRoth_27

theorem computableConditionAlgebraMap_3 : ComputableCondition_9 algebraMapInProof_61 :=
  algebraMapInProof_33 computableCondition_16 computableConditionAlgebraMap_2 finrankCastPos_3
    haveIInfiniteNorm univFilter_36 algebraMapFinrank_2 hAEqZeroOrPos
theorem computableCondition_133 : ComputableCondition_48 :=
  algebraMapInProof_37 computableCondition_16 haveIInfiniteNorm univFilter_36
    algebraMapFinrank_2 hAEqZeroOrPos
theorem algebraMapUnivFilter : ComputableComputableCondition_5 :=
  algebraMapInProof_56 computableGtComputableCondition haveIInfiniteNorm univFilter_36
    algebraMapFinrank_2 hAEqZeroOrPos

theorem computableConditionAlgebraMap_4 : ComputableCondition_53 algebraMapInProof_61 :=
  algebraMapInProof_44 computableCondition_16 computableConditionAlgebraMap_2 finrankCastPos_3
    haveIFiniteNorm univFilter_36 algebraMapFinrank_2 hAEqZeroOrPos
theorem computableCondition_123 : ComputableCondition_90 :=
  algebraMapInProof_46 computableCondition_16 haveIFiniteNorm univFilter_36
    algebraMapFinrank_2 hAEqZeroOrPos
theorem algebraMapUnivFilter_2 : ComputableComputableCondition_12 :=
  algebraMapInProof_52 computableGtComputableCondition haveIFiniteNorm
    univFilter_36 algebraMapFinrank_2 hAEqZeroOrPos

end Arithmetic.Roth.Subspace

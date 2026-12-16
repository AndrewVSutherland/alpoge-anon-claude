import P.FaltingsHeightBounds.ThetaAffineCharts.ConeCondition
import P.EffectiveVojtaInequality.RestrictionOfScalars.AbcStatementComputableRelativeAbc

namespace Arithmetic.AbelianHeights

theorem arithmeticSubmoduleMatrix_69 : Arithmetic.WittVectorMethod.Core.CardCondition_11 :=
  fun ι κ φ _ _ _ n s k h₁ h₂ h₃ h₄ h₅ h₆ =>
    ⟨Arithmetic.E.constantZero k, Arithmetic.E.constantZero k, Arithmetic.constantZeroInProof ι κ φ n s k h₁ h₂ h₃ h₄ h₅ h₆⟩

theorem coneCondition_11 : MatrixSiegelCondition_4 :=
  coneCondition_6 arithmeticSubmoduleMatrix_69

end Arithmetic.AbelianHeights

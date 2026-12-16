import Statements.FourTermMixedExponents
import P.DiophantineApplications.PlaneOcticHeights.MixedExponentBounds

namespace FourTermMixedExponentsProof

theorem isNondegenerateZeroSum_agree :
    @FourTermMixedExponents.IsNondegenerateZeroSum = @Arithmetic.LevelSeven.IsNondegenerateZeroSum := rfl

theorem theoremProved : FourTermMixedExponents.Statement := by
  unfold FourTermMixedExponents.Statement
  rw [isNondegenerateZeroSum_agree]
  exact @Arithmetic.SubIffFamCondition.fourTermMixedExponents_natAbs_le

end FourTermMixedExponentsProof

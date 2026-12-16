import Statements.SerreUniformityAndFreyMazur
import P.EllipticGaloisImages.SerreUniformityAndFreyMazur.RationalTheorems

namespace SerreUniformityAndFreyMazurProof

theorem serreUniformityRatAbove_agree :
    @SerreUniformityAndFreyMazur.SerreUniformityRatAbove = @_root_.SerreUniformityRatAbove := rfl

theorem freyMazurRatAbove_agree :
    @SerreUniformityAndFreyMazur.FreyMazurRatAbove = @_root_.FreyMazurRatAbove := rfl

theorem theoremProved : SerreUniformityAndFreyMazur.Statement := by
  intro k l hk hl
  rw [serreUniformityRatAbove_agree, freyMazurRatAbove_agree]
  exact Arithmetic.SubTranscendentalCondition.ToBlocksCondition.serreAndFreyMazurRatAbove hk hl

end SerreUniformityAndFreyMazurProof

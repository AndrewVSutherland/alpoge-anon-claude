import Statements.SIntegralPointsCount
import P.DiophantineApplications.CurveFunctionFields.JumpBaseBound

namespace SIntegralPointsCountProof

theorem sIntegralPointsBound_agree :
    SIntegralPointsCount.SIntegralPointsBound = Corollaries.Integral.SIntegralPointsBound := rfl

theorem ackBound14_agree :
    SIntegralPointsCount.ackBound14 = Arithmetic.ComputableAckLeAckTheory.ackBound14 := rfl

theorem theoremProved : SIntegralPointsCount.Statement := by
  unfold SIntegralPointsCount.Statement
  rw [sIntegralPointsBound_agree, ackBound14_agree]
  exact Arithmetic.ComputableAckLeAckTheory.sIntegralPoints_card_le

end SIntegralPointsCountProof

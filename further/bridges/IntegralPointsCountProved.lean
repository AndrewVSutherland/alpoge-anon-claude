import Statements.IntegralPointsCount
import P.DiophantineApplications.CurveFunctionFields.JumpBaseBound

namespace IntegralPointsCountProof

theorem integralPointsBound_agree :
    IntegralPointsCount.IntegralPointsBound = Corollaries.EncardCoprimeTwoLeftTheory.IntegralPointsBound := rfl

theorem ackBound14_agree :
    IntegralPointsCount.ackBound14 = Arithmetic.ComputableAckLeAckTheory.ackBound14 := rfl

theorem theoremProved : IntegralPointsCount.Statement := by
  unfold IntegralPointsCount.Statement
  rw [integralPointsBound_agree, ackBound14_agree]
  exact Arithmetic.ComputableAckLeAckTheory.integralPoints_card_le

end IntegralPointsCountProof

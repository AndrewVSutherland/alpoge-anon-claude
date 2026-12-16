import Statements.RamanujanSystemTranscendence
import P.EllipticTranscendence.UnlikelyIntersections.RamanujanTrdegSum

namespace RamanujanSystemTranscendenceProof

theorem setTrdeg_agree : @RamanujanSystemTranscendence.setTrdeg = @UnlikelyIntersections.setTrdeg := rfl

theorem jInvariant_agree : @RamanujanSystemTranscendence.jInvariant = @UnlikelyIntersections.jInvariant := rfl

theorem RamanujanTrdegSum_agree :
    RamanujanSystemTranscendence.RamanujanTrdegSum = UnlikelyIntersections.RamanujanTrdegSum := rfl

theorem theoremProved : RamanujanSystemTranscendence.Statement :=
  UnlikelyIntersections.ArithmeticCondition_6.ramanujanTrdegSum

end RamanujanSystemTranscendenceProof

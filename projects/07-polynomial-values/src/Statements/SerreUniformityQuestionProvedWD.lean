import Statements.SerreUniformityQuestion
import P.EllipticGaloisImages.SerreUniformityAndFreyMazur.RationalTheorems

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem definitionsAgreeSerreUniformity.definitions_agree : @SerreUniformityQuestion.SerreUniformityRatAbove = @_root_.SerreUniformityRatAbove := rfl

theorem definitionsAgreeSerreUniformity.statement_eq_proof_type : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) = (type_of% @serreUniformityRatAbove) :=
  congrFun definitionsAgreeSerreUniformity.definitions_agree (2 ^ 2 ^ 161)

theorem definitionsAgreeSerreUniformity.theoremProved : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) := definitionsAgreeSerreUniformity.statement_eq_proof_type.mpr @serreUniformityRatAbove

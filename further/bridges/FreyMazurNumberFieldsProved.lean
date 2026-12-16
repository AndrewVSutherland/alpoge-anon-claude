import Statements.FreyMazurNumberFields
import P.EllipticGaloisImages.SerreUniformityAndFreyMazur.NumberFieldTheorem

namespace FreyMazurNumberFieldsProof

theorem freyMazurOverNumberFields_agree :
    FreyMazurNumberFields.FreyMazurOverNumberFields = _root_.FreyMazurOverNumberFields := rfl

theorem theoremProved : FreyMazurNumberFields.Statement :=
  freyMazurOverNumberFields_agree.mpr freyMazurOverNumberFields

end FreyMazurNumberFieldsProof

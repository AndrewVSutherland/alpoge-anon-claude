import Statements.FreyMazurRationals
import P.EllipticGaloisImages.SerreUniformityAndFreyMazur.RationalTheorems

theorem FreyMazurRationalsProof.definitions_agree : @FreyMazurRationals.FreyMazurRatAbove = @_root_.FreyMazurRatAbove := rfl

theorem FreyMazurRationalsProof.theoremProved : FreyMazurRationals.Statement :=
  (congrFun FreyMazurRationalsProof.definitions_agree (2 ^ 2 ^ 161)).mpr @freyMazurRatAbove

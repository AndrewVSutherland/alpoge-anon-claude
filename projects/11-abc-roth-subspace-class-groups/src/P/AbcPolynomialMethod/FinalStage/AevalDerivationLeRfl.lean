import P.AbcPolynomialMethod.TangentProximityBounds.OneGateBGt
import P.AbcPolynomialMethod.FinalStage.FinrankBoundPowLePowRight
import P.AbcPolynomialMethod.FinalStage.CardCardSum
import P.AbcPolynomialMethod.NumberFieldPlaces.ExistsEtaleChart
import P.AbcPolynomialMethod.FinalStage.BGtHc
import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAllDegrees
import P.AbcPolynomialMethod.FinalStage.PowNonnegAevalUnique
import P.AbcPolynomialMethod.FinalStage.AevalDerivation
import P.AbcPolynomialMethod.FinalStage.ArithmeticSubmoduleMatrix4
import P.AbcPolynomialMethod.FinalStage.HcoefOneLePow

namespace ExplicitBounds.NumberFieldAbc.FinalStage
open NumberFieldAbc.GrowthSteps

theorem modelInProof_12 (model : ArithmeticRelativeFormCondition) : MatrixSectionsModelGateData :=
  ⟨aEqEmpty, sumIdentityEvalIdentity, valuationIdentityArch, cardCardSum, model, bGtHc⟩

theorem aevalDerivationLeRfl : SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2 SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2.arithmeticSubmoduleMatrix_3 :=
    fun _ _ _ _ _ _ S hd hX hdb hrel =>
  SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2.leAddLeftLeAddRight SharpInequalityReduction.powLePowRightTotalDegreeNeg SharpInequalityReduction.finrankBoundFinrankNonneg
      SharpInequalityReduction.arithmeticSubmoduleMatrix_10 SharpInequalityReduction.hcoefOneLePow SharpInequalityReduction.natDegreeInProof
    (SharpInequalityReduction.arithmeticSubmoduleMatrix_28 SharpInequalityReduction.finrankBoundFinrankNonneg (SharpInequalityReduction.aevalDerivation
        SharpInequalityReduction.arithmeticSubmoduleMatrix_10)) (fun _ => le_rfl) S hd hX hdb hrel

end ExplicitBounds.NumberFieldAbc.FinalStage

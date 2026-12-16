import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition3
import P.NumberFieldHouses.IdealNormBounds.AbcStatementRelativeInequalityAt
import P.EffectiveVojtaInequality.RestrictionOfScalars.KeyTower
import P.EffectiveVojtaInequality.RestrictionOfScalars.CoeffIdentityComputable

namespace Arithmetic.E.PosMatrixSubData
open Arithmetic Arithmetic.E Arithmetic.modularFormCard

theorem arithmeticInProof_69 (hH : CoprimeAbcStatementCondition) (hV : HeightOneSpectrumIdealCondition) (hI : InjectiveHeightOneSpectrumCondition) (hN : ArithmeticCondition_185) (hQ : AbcStatementRelativeInequalityAt_6) : AbcStatementTowerCondition_2 :=
  fun n A h => hQ hH (hN hV hI) _ A (by positivity) h

theorem abcStatementComputableRelativeAbc_3 (hD : DepCardCondition_2 ConstantFamily.comparisonConstantDiagonal) (hP : ConstantMCondition auxiliaryConstant) (h₁ : ConstantMConditionConstantMCondition) (h₂ : ConstantCConstantHCondition) (h₃ : ConstantHAbcStatementCondition)
    (hO : BlockSizeCardCondition blockSize) (hF : NumberFieldLmulCharpolyCondition F.arithmeticInProof_18) (hA : CardPrimeCondition) (hc : MonicConditionSubmoduleCondition)
    (subfieldInProof_10 : ConstantFamilyCondition) (xC : ArithmeticCondition_324) (cm : Computable MonicCondition.inlInProof_6) (matrixInProof_23 : Computable MonicCondition.inlInProof_18)
    (hH : CoprimeAbcStatementCondition) (hV : HeightOneSpectrumIdealCondition) (hI : InjectiveHeightOneSpectrumCondition) (hN : ArithmeticCondition_185) (hQ : AbcStatementRelativeInequalityAt_6) :
    AbcStatement.ComputableRelativeAbc ∧ AbcStatement.ComputableNaturalAbc ∧ AbcStatement.ComputableRelativeAbcFixedExponent :=
  have h := abcStatementComputableRelativeAbc_5 hD hP h₁ h₂ h₃ hO hF hA hc subfieldInProof_10 xC (coeffIdentityComputable primrecUnpaired coeffIdentityPrimrec)
    (coeffIdentityComputable_4 primrecUnpaired coeffIdentityPrimrec) cm matrixInProof_23 (arithmeticInProof_69 hH hV hI hN hQ)
  ⟨h.1, h.2, abcStatementComputableRelativeAbc h.1⟩

end Arithmetic.E.PosMatrixSubData

import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import P.NumberFieldHouses.IdealNormBounds.BlockSize
import P.NumberFieldHouses.IdealNormBounds.BoundedDegree
import P.NumberFieldHouses.EffectiveCurveHeights.ComparisonConstant
import P.AbcPolynomialMethod.AbcNullCertificates.PolynomialAlgebraLemmas

namespace Arithmetic.E
open modularFormCard

def constantZero : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant
def A0Impl : ℕ → ℕ → ℕ := matrixBlockSize constantZero blockSize F.arithmeticInProof_18 MonicCondition.submoduleInProof_50 MonicCondition.inlInProof_6 MonicCondition.inlInProof_18
def submoduleMatrix_5 : ℕ → ℕ := arithmeticInProof_246 A0Impl

def MonicConditionSubmoduleCondition : Prop := MvPolynomialMonicCondition MonicCondition.submoduleInProof_50 MonicCondition.inlInProof_6 MonicCondition.inlInProof_18

section
variable (hD : DepCardCondition_2 ConstantFamily.comparisonConstantDiagonal) (hP : ConstantMCondition auxiliaryConstant) (h₁ : ConstantMConditionConstantMCondition) (h₂ : ConstantCConstantHCondition) (h₃ : ConstantHAbcStatementCondition) (hO : BlockSizeCardCondition blockSize)
  (hF : NumberFieldLmulCharpolyCondition F.arithmeticInProof_18) (hA : CardPrimeCondition) (hc : MonicConditionSubmoduleCondition)
include hD hP h₁ h₂ h₃ hO hF hA hc

theorem abcStatementRelativeInequalityAt_7 (d n : ℕ) : AbcStatement.RelativeInequalityAt d (1 / (n + 1)) (A0Impl d n) :=
  abcStatementRelativeInequalityAt_3 (derivativeConstantInProof hD hP h₁ h₂ h₃) hO hF hA hc d n

theorem abcStatementNaturalInequalityAt_7 (hN : AbcStatementTowerCondition_2) (n : ℕ) : AbcStatement.NaturalInequalityAt (1 / (n + 1)) (submoduleMatrix_5 n) :=
  hN n _ (abcStatementRelativeInequalityAt_7 hD hP h₁ h₂ h₃ hO hF hA hc 1 n)

theorem abcStatementComputableRelativeAbc_5 (continuousGtFderiv : Computable ConstantFamily.comparisonConstantDiagonal) (cBImpl : ComputableAuxiliaryConstantCondition) (isAdicCompleteSpan : Computable blockSize) (cF : Computable₂ F.arithmeticInProof_18)
    (cm : Computable MonicCondition.inlInProof_6) (matrixInProof_23 : Computable MonicCondition.inlInProof_18) (hN : AbcStatementTowerCondition_2) : AbcStatement.ComputableRelativeAbc ∧ AbcStatement.ComputableNaturalAbc :=
  have isAdicCompleteIdeal_2 : Computable₂ A0Impl := computableBlockSize_2 _ (cBImpl.2 _ _ continuousGtFderiv cBImpl.1) isAdicCompleteSpan cF cm matrixInProof_23
  ⟨⟨A0Impl, isAdicCompleteIdeal_2, abcStatementRelativeInequalityAt_7 hD hP h₁ h₂ h₃ hO hF hA hc⟩, submoduleMatrix_5, computableInProof_25 isAdicCompleteIdeal_2, abcStatementNaturalInequalityAt_7 hD hP h₁ h₂ h₃ hO hF hA hc hN⟩
end

end Arithmetic.E

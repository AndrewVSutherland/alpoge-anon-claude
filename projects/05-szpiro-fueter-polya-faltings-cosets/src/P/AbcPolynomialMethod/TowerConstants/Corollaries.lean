import P.AbcPolynomialMethod.AbcNullCertificates.ComputableFactorial
import P.NumberFieldHouses.CandidateOrderBounds.BlockSize
import P.EffectiveVojtaInequality.RestrictionOfScalars.AbcStatementComputableRelativeAbc
import P.EffectiveVojtaInequality.RestrictionOfScalars.BlockSize2
import P.ExplicitAbcCorollaries.SquarefreeValueDensities.Corollaries

namespace Arithmetic.BinaryForms.MonicCondition

theorem constantZeroBlockSize_2 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    NumberFieldFinrankCondition_23 d q (1 / (t + 1))
      (blockSizeBoundSize arithmeticInProof_8 E.constantZero blockSize (arithmeticMonicCondition q) (sizeDepthFactorial q) (factorialInProof_7 q) d q t) :=
  blockSizeInProof_10 constantZeroInProof blockSizeInProof (factorialInProof_40 q) hq d t

theorem castNonneg_7 : PolynomialAbcCorollaries.ArithmeticCondition_252 := fun _ t hq =>
  ⟨_, Nat.cast_nonneg _, constantZeroBlockSize_2 hq 1 t⟩

theorem corollariesInProof_456 : Corollaries.AlgebraMapCondition_6.CastRingHomSeparableCondition_13 := PolynomialAbcCorollaries.explicitInequalitiesArithmetic castNonneg_7

theorem corollariesInProof_484 : Corollaries.CastRingHomSeparableCondition_2 := PolynomialAbcCorollaries.mulNeZeroIdeal castNonneg_7

theorem corollariesInProof_387 : Corollaries.AlgebraMapCondition_6.CastRingHomSeparableCondition_38 :=
  PolynomialAbcCorollaries.corollariesInProof_314 castNonneg_7

theorem corollariesInProof_477 : Corollaries.AlgebraMapCondition_6.CastRingHomSeparableCondition_46 :=
  PolynomialAbcCorollaries.corollariesInProof_313 castNonneg_7

end Arithmetic.BinaryForms.MonicCondition

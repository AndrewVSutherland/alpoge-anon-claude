import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition
import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg
import P.GaussianGeometryExistence.Diophantine.BinaryGaussianModel
import P.AbcPolynomialMethod.GeneralPosition.DepDepIdentity
import P.AbcPolynomialMethod.GeneralPosition.DepEx
import P.AbcPolynomialMethod.GeneralPosition.TightDep
import P.RationalPointApproximation.Ultralimits.DepFrames
import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.NullSpaceVanishing.CoeffIdentity
import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.HkOneLeCast
import P.AbcPolynomialMethod.NullSpaceVanishing.MvPolynomialCastRingHom
import P.AbcPolynomialMethod.NullSpaceVanishing.Bottom
import P.AbcPolynomialMethod.NullSpaceVanishing.DepHJ
import P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector
import P.NumberFieldHouses.IdealNormBounds.BlockSize
import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import P.EffectiveVojtaInequality.RestrictionOfScalars.CharpolyHouse
import P.EffectiveVojtaInequality.RestrictionOfScalars.HouseFinal
import P.NumberFieldHouses.IdealNormBounds.BoundedDegree
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding
import P.NumberFieldHouses.IdealNormBounds.FinrankBoundFinrankNonneg
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos
import P.NumberFieldHouses.IdealNormBounds.Ideal
import P.NumberFieldHouses.IdealNormBounds.Split
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.Arithmetic
import P.AbcPolynomialMethod.AbcNullCertificates.PrimeSubfieldCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import P.AbcPolynomialMethod.AllDegreesAbcConstants.SigDiff
import P.AbcPolynomialMethod.AbcNullCertificates.AlgebraMapIdentity
import P.AbcPolynomialMethod.AbcNullCertificates.SubmoduleSpan
import P.AbcPolynomialMethod.AllDegreesAbcConstants.MvPolynomial
import P.AbcPolynomialMethod.AbcNullCertificates.SubfieldGrpOver
import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticConditionAuxiliary
import P.ResidueGeometry.PrimeErrorTerms.LogTpos2
import P.ResidueGeometry.PrimeErrorTerms.HzErr2
import P.ResidueGeometry.PrimeErrorTerms.LogPowBound2
import P.ResidueGeometry.PrimeErrorTerms.PowBoundLog2
import P.ResidueGeometry.PrimeErrorTerms.CastNonnegLog2
import P.ResidueGeometry.PrimeErrorTerms.LogPowBound
import P.ResidueGeometry.PrimeErrorTerms.LeTransLtOfLtOfLe
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmetic
import P.AbcPolynomialMethod.AbcNullCertificates.PolynomialAlgebraLemmas
import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTuple

namespace Arithmetic.ConstantTuple.SizedImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section powers
variable {a k s : ℕ}

theorem powLeMax (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 +
      (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) := by ring
  omega

theorem powBoundInProof_94 (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := powLeMax k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem powBoundInProof_136 (hk : 1 ≤ k) (hs : s ≤ a) : arithmeticConstantTuple k s s ≤
    ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) + (4 * a + 11)) := by
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * eCImpl k) = 4 * (k : ℝ) ^ 4 := by unfold eCImpl; field_simp; ring
  have hc : mvPolynomialBound k s 1 * eCImpl k = 20 * (k : ℝ) ^ 2 * intermediateFieldInProof_2 k s := by unfold intermediateFieldInProof_2; field_simp
  have q := powLeMax k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
          (powBoundInProof_94 hk hs)
  unfold arithmeticConstantTuple
  rw [he, hc, intermediateFieldEqPow k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end Arithmetic.ConstantTuple.SizedImpl

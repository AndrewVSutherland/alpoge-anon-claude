import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import P.AbcPolynomialMethod.AbcStatements.Tower
import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg
import P.GaussianGeometryExistence.Diophantine.BinaryGaussianModel
import P.AbcPolynomialMethod.GeneralPosition.DepDepIdentity
import P.AbcPolynomialMethod.GeneralPosition.DepEx
import P.AbcPolynomialMethod.GeneralPosition.TightDep
import P.RationalPointApproximation.Ultralimits.DepFrames
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition
import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.NullSpaceVanishing.CoeffIdentity
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTuple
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
import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition
import P.NumberFieldHouses.EffectiveCurveHeights.WeightInr
import P.AbcPolynomialMethod.AllDegreesAbc.ToFunSupportMonomial
import P.AbcPolynomialMethod.AllDegreesAbc.InductionLinearWeight
import P.AbcPolynomialMethod.AllDegreesAbc.DetNeZMod
import P.AbcPolynomialMethod.AllDegreesAbc.TransLeCeilLe
import P.AbcPolynomialMethod.NullSpaceVanishing.IteratedPreimage
import P.AbcPolynomialMethod.TowerConstants.SizeMax
import P.AbcPolynomialMethod.TowerConstants.Below

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.TowerConstantsImpl
open E ArithmeticProofFramework MvPolynomial
open E.ConstantHAbcStatementCondition

theorem cardBound_51 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n)
    (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (ArithmeticCarrier ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (ArithmeticCarrier_3 κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ traceEqMul k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have pointsInProof_14 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have haaImpl : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have hPowEqPowLePowLeft_31 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have hCardEqMulLeMulLeft : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have hKBound_2 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [traceEqMul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end Arithmetic.TowerConstantsImpl

end

end

namespace Arithmetic.TowerConstantsImpl
open E modularFormCard E.LamIdentityAbcStatementCondition

theorem belowInProof_3 {y c a b j : ℕ} (ha : BelowInProof 0 y c a) (hb : b ≤ 2 ^ j) :
    BelowInProof 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

end Arithmetic.TowerConstantsImpl

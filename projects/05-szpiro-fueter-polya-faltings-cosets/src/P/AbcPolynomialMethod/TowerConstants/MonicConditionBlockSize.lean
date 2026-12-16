import P.AbcPolynomialMethod.TowerConstants.MonicCondition
import P.AbcPolynomialMethod.TowerConstants.SizeMax
import P.AbcPolynomialMethod.TowerConstants.AbcStatementTowerCondition2

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms

def maxMaxCandidateOrder_2 (d q t : ℕ) : ℕ := (maxCandidateOrder q t ^ 2 + 10) * (d + 1) + monicConditionMonicCondition q t + 1

def monicConditionBlockSize (B : ℕ → ℕ → ℕ) (d q t : ℕ) : ℕ :=
  sizeMvPolynomial arithmeticInProof_8 (MonicCondition.arithmeticMonicCondition q) (monicConditionMonicCondition q t) d q t (B (maxMaxCandidateOrder_2 d q t) (blockSize (arithmeticAllDegreesForm_5 d q t)))
    ((B (maxMaxCandidateOrder_2 d q t) (blockSize (arithmeticAllDegreesForm_5 d q t)) + 1) * blockSize (arithmeticAllDegreesForm_5 d q t))

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition

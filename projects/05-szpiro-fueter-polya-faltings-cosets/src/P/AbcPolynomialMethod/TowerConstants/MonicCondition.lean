import P.NumberFieldHouses.CandidateOrderBounds.BlockSizeBoundSize
import P.AbcPolynomialMethod.DerivativeIdealElimination.Factorial
import P.NumberFieldHouses.CandidateOrderBounds.BetaZeta
import P.NumberFieldHouses.IdealNormBounds.BlockSize
import P.AbcPolynomialMethod.TowerConstants.Below

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms

def monicCondition_2 (q t : ℕ) : ℕ := cardMaxCandidateOrder (MonicCondition.arithmeticMonicCondition q) q t

def monicConditionMonicCondition (q t : ℕ) : ℕ := MonicCondition.sizeDepthFactorial q (monicCondition_2 q t)

def monicConditionFactorial (q t : ℕ) : ℕ := MonicCondition.factorialInProof_7 q (monicCondition_2 q t)

def arithmeticAllDegreesForm_5 (d q t : ℕ) : ℕ := boundSize (MonicCondition.arithmeticMonicCondition q) (MonicCondition.sizeDepthFactorial q) (MonicCondition.factorialInProof_7 q) d q t

def constantZeroBlockSize (d q t : ℕ) : ℕ :=
  blockSizeBoundSize arithmeticInProof_8 E.constantZero blockSize (MonicCondition.arithmeticMonicCondition q) (MonicCondition.sizeDepthFactorial q) (MonicCondition.factorialInProof_7 q) d q t

def monicCondition (d q t : ℕ) : ℕ := d + q + monicCondition_2 q t

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition

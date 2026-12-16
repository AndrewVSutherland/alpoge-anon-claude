import P.AbcPolynomialMethod.TowerConstants.FactorialBoundPowLePowRight
import P.AbcPolynomialMethod.TowerConstants.ConstantH2
import P.AbcPolynomialMethod.TowerConstants.CardLeSelfPow
import P.AbcPolynomialMethod.TowerConstants.SizeHeight2
import P.AbcPolynomialMethod.TowerConstants.Arithmetic
import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim
import P.AbcPolynomialMethod.AuxiliaryBinaryForms.DetRemMap
import P.ResidueGeometry.DenseGeometryEstimates.DependsOnHbaseOrder
import P.AbcPolynomialMethod.TowerConstants.CoprimeLogbCondition

namespace Arithmetic.RationalAbc

theorem cardConditionArithmetic : UniformCriterionBudget IntegerPrimeVanishingCriterion towerConstantsSize :=
  constantHInProof _ (letILarge WittCoordinateVanishing.arithmeticInProof_46 _ (cardLeSelfPow (SubIffFamCondition_2.arithmeticInProof_12 Variants.AbsoluteValueCastCondition.dependsOnHbaseOrder_2)))

theorem abcStatement_3 (idealMembership : ∀ j, 2 ≤ j → LogRadicalBoundAbove j (logRadicalCutoff towerConstantsSize j)) (size : SizeDepthCondition) (nat : NaturalInequalityAtOfLogRadicalBound)
    (h : AbcStatementTowerCondition_3) : AbcStatement.NaturalInequalityAtTowerCondition_2 ∧ AbcStatement.CoprimeLogbCondition_2 :=
  ⟨abcStatementNaturalInequalityAt idealMembership (sizeHeight size) nat, fun a b c ha hb hab e hc hl => by
    simpa using towerIdealMembership idealMembership (sizeHeight size) h a b c ha hb hab e hc (by simpa using hl)⟩

end Arithmetic.RationalAbc

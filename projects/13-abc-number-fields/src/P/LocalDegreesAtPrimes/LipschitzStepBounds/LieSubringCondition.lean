import P.LocalDegreesAtPrimes.LipschitzStepBounds.SublatticeSubCondition2

section

noncomputable section

namespace Arithmetic.E.BoundCondition

def LieSubringCondition_2 : Prop :=
  E1Impl ∧ AlgebraicNumbersCondition ∧ SubDegCondition ∧ uniformPointsIffValuationSubring ∧ lieInProof ∧ PrimesLogCondition ∧ AlgebraicNumbersIsCMCondition ∧ R1Impl ∧ R2Impl ∧ NumberFieldMvPolynomialCondition_2 ∧ cardOnePoint ∧ GaussianRealDistCondition ∧ subringInProof_45

end Arithmetic.E.BoundCondition

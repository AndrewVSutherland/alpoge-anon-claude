import P.LocalDegreesAtPrimes.LipschitzStepBounds.Subring

section

noncomputable section

namespace Arithmetic.E.BoundCondition

def LieSubringCondition_4 : Prop :=
  E1Impl ∧ AlgebraicNumbersCondition ∧ SubDegCondition ∧ uniformPointsIffValuationSubring ∧ lieInProof ∧ PrimesLogCondition ∧ AlgebraicNumbersIsCMCondition ∧ R1Impl ∧ R2Impl ∧ subringInProof_28 ∧ NumberFieldMvPolynomialCondition_2 ∧ cardOnePoint ∧ GaussianRealDistCondition ∧ subringInProof_45

theorem resInProof_14 : SubringSublatticeSubCondition_2 := fun h A P y w v e r b hvImpl hr hl hd =>
    h _ (A.reduceFiltration P y) w v e r b hvImpl hr hl hd

theorem expPeriodRes (e1 : E1Impl) (e2 : AlgebraicNumbersCondition) (i1Impl : SubDegCondition) (w1Impl : StabSubringCondition) (mk : lieInProof) (isHomogeneousEqSum : PrimesLogCondition) (prodEqMul : LieSubringCondition)
    (r1 : R1Impl)
    (r2 : CoefficientNormFamCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (normedFieldEqNorm : cardOnePoint) (evalEqOne : SubringSublatticeSubCondition) : LieSubringCondition_4 :=
  have w := w1Impl i1Impl
  have n := evalEqOne oneLtValuation normedFieldEqNorm
  have m := prodEqMul mk i1Impl w
  have r := r2 r1
  ⟨e1, e2, i1Impl, w, mk, isHomogeneousEqSum, m, r1, r, expPeriod r m, oneLtValuation, normedFieldEqNorm, n, resInProof_14 n⟩

end Arithmetic.E.BoundCondition

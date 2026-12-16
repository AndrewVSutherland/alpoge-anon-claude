module

public import P.LocalDegreesAtPrimes.LipschitzStepBounds.SublatticeSubCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.E.BoundCondition

def LieSubringCondition_2 : Prop :=
  E1Impl ∧ AlgebraicNumbersCondition ∧ SubDegCondition ∧ uniformPointsIffValuationSubring ∧ lieInProof ∧ PrimesLogCondition ∧ AlgebraicNumbersIsCMCondition ∧ R1Impl ∧ R2Impl ∧ NumberFieldMvPolynomialCondition_2 ∧ cardOnePoint ∧ GaussianRealDistCondition ∧ subringInProof_45

theorem resInProof_10 : SubringSublatticeSubCondition_2 := fun h A P y w v e r b hvImpl hr hl hd => h _ (A.reduceFiltration P y) w v e r b hvImpl hr hl hd

theorem resInProof_16 (e1 : E1Impl) (e2 : AlgebraicNumbersCondition) (i1Impl : SubDegCondition) (w1Impl : StabSubringCondition) (mk : lieInProof) (isHomogeneousEqSum : PrimesLogCondition) (prodEqMul : LieSubringCondition) (r1 : R1Impl)
    (r2 : CoefficientNormFamCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (normedFieldEqNorm : cardOnePoint) (evalEqOne : SubringSublatticeSubCondition) : LieSubringCondition_2 :=
  have w := w1Impl i1Impl
  have n := evalEqOne oneLtValuation normedFieldEqNorm
  ⟨e1, e2, i1Impl, w, mk, isHomogeneousEqSum, prodEqMul mk i1Impl w, r1, r2 r1, oneLtValuation, normedFieldEqNorm, n, resInProof_10 n⟩

end Arithmetic.E.BoundCondition

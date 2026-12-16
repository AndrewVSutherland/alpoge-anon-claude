module

public import P.LocalDegreesAtPrimes.LipschitzStepBounds.Subring

@[expose] public section

noncomputable section

namespace Arithmetic.E.BoundCondition

def LieSubringCondition_4 : Prop :=
  E1Impl ∧ AlgebraicNumbersCondition ∧ SubDegCondition ∧ uniformPointsIffValuationSubring ∧ lieInProof ∧ PrimesLogCondition ∧ AlgebraicNumbersIsCMCondition ∧ R1Impl ∧ R2Impl ∧ subringInProof_28 ∧ NumberFieldMvPolynomialCondition_2 ∧ cardOnePoint ∧ GaussianRealDistCondition ∧ subringInProof_45

def SublatticeSubCondition_2 : Prop := E3 ∧ SubLogCondition ∧ SubPairwiseCondition ∧ sublatticeSub ∧ RangeStepCondition_2 ∧ RangeStepCondition_4 ∧ ArithmeticBoundConditionCondition ∧ SupportMonomialCondition_2 ∧ SupportMonomialDegCondition

theorem resInProof_14 : SubringSublatticeSubCondition_2 := fun h A P y w v e r b hvImpl hr hl hd => h _ (A.reduceFiltration P y) w v e r b hvImpl hr hl hd

theorem expPeriodRes (e1 : E1Impl) (e2 : AlgebraicNumbersCondition) (i1Impl : SubDegCondition) (w1Impl : StabSubringCondition) (mk : lieInProof) (isHomogeneousEqSum : PrimesLogCondition) (prodEqMul : LieSubringCondition) (r1 : R1Impl)
    (r2 : CoefficientNormFamCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (normedFieldEqNorm : cardOnePoint) (evalEqOne : SubringSublatticeSubCondition) : LieSubringCondition_4 :=
  have w := w1Impl i1Impl
  have n := evalEqOne oneLtValuation normedFieldEqNorm
  have m := prodEqMul mk i1Impl w
  have r := r2 r1
  ⟨e1, e2, i1Impl, w, mk, isHomogeneousEqSum, m, r1, r, expPeriod r m, oneLtValuation, normedFieldEqNorm, n, resInProof_14 n⟩

theorem e3InProof (e3Impl : E3) (e3' : SubLogCondition) (e4 : SubPairwiseCondition) (cs : sublatticeSub) (cg : RangeStepCondition_2) (cc : SublatticeSubCondition) (wf : ArithmeticBoundConditionCondition) (wd : SupportMonomialCondition_2) (wbImpl : SupportMonomialDegCondition) : SublatticeSubCondition_2 :=
  ⟨e3Impl, e3', e4, cs, cg, cc cs cg, wf, wd, wbImpl⟩

end Arithmetic.E.BoundCondition

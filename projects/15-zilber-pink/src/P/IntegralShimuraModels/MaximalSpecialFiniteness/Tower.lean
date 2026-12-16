import P.PureShimuraBounds.CongruenceSpans.MaxLeRange
import P.IntegralShimuraModels.MaximalSpecialFiniteness.SubmoduleMatrix

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IntegralExpansions.P


theorem towerImpl (grImpl : FinrankValuationConditionCondition) (normedFieldEqNorm : cardOnePoint) (ge : SubfieldSubringCondition) (ja : CharZeroMvPolynomialCondition_3) (le : SubringSubCondition) (pb : PrimeCharPCondition_38) (finrankEqProd : PtsTailGtCondition) :
    ValuationSubringAevalCondition ∧ IntermediateFieldGeneralType ∧ SubmoduleCompletionExplicitCondition_2 ∧ IsOfFinAddOrderLinearIndependent ∧ submoduleSubmodule_2 ∧ ProConditionValuationSubring ∧ SpanAdjoinCondition ∧ PolynomialDifferentiableCondition ∧ ProConditionFamCondition_3 ∧ RangeAlgebraMapCondition :=
  have a := inj ge
  have b := isIntegralAdjoin grImpl normedFieldEqNorm ge ja le
  have c := canSubtype ja pb
  have d := pNeNatDegree c pb (aevalDistinct_2 c finrankEqProd)
  ⟨a, aevalIdentity_5 a, b, idealMemAdjoin normedFieldEqNorm le, valuationBound_13 normedFieldEqNorm le b (idealMemAdjoin normedFieldEqNorm le), c, aevalDistinct_2 c finrankEqProd, d, canSupIdentity a (aevalIdentity_5 a) c, maxLeRange a (aevalIdentity_5 a) (canSupIdentity a (aevalIdentity_5 a) c) d⟩

end PureShimura.IntegralExpansions.P

import P.PureShimuraBounds.ComplexityPropagation.HomTop
import P.PureShimuraBounds.ComplexityPropagation.PairIdentityContainsSpecialLinear2
import P.PureShimuraBounds.ComplexityPropagation.MatrixIdentityContainsSpecial
import P.PureShimuraBounds.ComplexityPropagation.TocAnd
import P.PureShimuraBounds.ComplexityPropagation.IncOfRealHom

set_option autoImplicit false
namespace PureShimuraBounds.Q
open PureShimura PureShimuraBounds.J PureShimuraBounds.K

theorem towerConditionAckCondition (lv : PureShimura.F.CanonicalHeightsImpl) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) (nu : mvPolynomialInProof_2.PrimrecPrimrecRelCondition_2) (psImpl : mvPolynomialInProof_2.SubMembershipClosedCondition)
    (isHomogeneousIdentity : mvPolynomialInProof_2.MatrixIsHomogeneousCondition) (subringInProof_18 : CharZeroFamCondition_2) (evalEqOne : B.GaussianRealDistCondition) (n1 : SiegelModularVarieties.F.submoduleMatrix) (smImpl : PureShimuraBounds.F.IntermediateFieldAdjoinCondition_6) (fa : PureShimuraBounds.F.SequenceOfBlowupsSubmoduleCondition) (F : ℕ → ℕ) (g : SubmoduleCompletionPairIdentityData F)
    (re : SubmoduleIsHomogeneousCondition (casesZero (casesZero (casesZero F)))) (ok : ContainsSpecialLinearAckMinpolyData (casesZero (casesZero (casesZero (casesZero F))))) : AckCondition :=
  have g1 := submoduleCompletion_2 g.tosubmoduleCompletion
  have g2 := submoduleCompletion_2 g1
  have continuousLinearMapInProof : SubmoduleCompletionPairIdentityData (casesZero (casesZero (casesZero F))) := ⟨submoduleCompletion_2 g2, fun R => (g.pairIdentity R).trans ((sBound_6 g.tosubmoduleCompletion R).trans ((sBound_6 g1 R).trans (sBound_6 g2 R)))⟩
  PureShimuraBounds.F.T2Impl.matrixIdentityContainsSpecial smImpl fa (aevalIdentity_5 lv isHomogeneousIdentity evalEqOne n1) _ ok (PureShimuraBounds.F.pairIdentityContainsSpecialLinear lv fr ho ch nu psImpl ForAllDataInProof.denIsIntegral ForAllDataInProof.detIdentity_2 (ForAllDataInProof.mNePolynomial ℂ) ForAllDataInProof.colLeSpan _ continuousLinearMapInProof)
    (aevalNeEval lv isHomogeneousIdentity evalEqOne subringInProof_18 psImpl _ continuousLinearMapInProof re (natDegreeEqQ addBound_3 sp _ g2 (ComplexityBounds.MapBindKerTheory.ssImpl ⟨g1, fun _ => le_rfl⟩)
      (ComplexityBounds.MulVecSingleOneCastInjectiveTheory.valuationLeCard_2 (ComplexityBounds.natDegreeNeEval g1.le) ⟨g1, fun _ => le_rfl⟩ (ComplexityBounds.MapBindKerTheory.ssImpl ⟨g.tosubmoduleCompletion, fun _ => le_rfl⟩))))

end PureShimuraBounds.Q

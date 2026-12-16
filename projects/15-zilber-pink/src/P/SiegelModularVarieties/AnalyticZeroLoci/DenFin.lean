import P.SiegelModularVarieties.AnalyticZeroLoci.CramerGeneratesSolutionsGlobalData
import P.SiegelModularVarieties.AnalyticZeroLoci.PreEvalMem
import P.SiegelModularVarieties.AnalyticZeroLoci.RThreePos
import P.PureShimuraBounds.ZariskiClosureBounds.AbsApplyDotProductNeg
import P.SiegelModularVarieties.AnalyticZeroLoci.PIdentityContainsSpecialLinear
import P.PureShimuraBounds.ZariskiClosureBounds.Small
import P.PureShimuraBounds.CongruenceSpans.CheckSynthOrderLtAckRight

set_option autoImplicit false
namespace PureShimuraBounds.Z.ForAllDataInProof
open PureShimura PureShimura.Z
theorem logHeightLeFinrank_2 (o : CramerGeneratesSolutionsGlobalData) : NumberFieldSubalgebraCondition := have i := (PureShimuraBounds.K.IsComplToBilinCondition.colLeSpan K.ForAllDataInProof.wIdentity_2 K.ForAllDataInProof.detIdentity_2 K.ForAllDataInProof.algebraicIndependentAlgebraic_2 K.ForAllDataInProof.intermediateFieldInProof_11 K.ForAllDataInProof.intermediateFieldInProof_10)
  valuationLePow_7 o i (fun y => TransLeTransEqTheory.pIdentityContainsSpecialLinear y i K.ForAllDataInProof.wIdentity_2 K.ForAllDataInProof.intermediateFieldInProof_11) (MulDivRightCommIsAlgClosedTheory.conclusionInProof_5 o.h0 o.f1 o.p1 o.p3Impl) AndMaxSizeTheory.colOfRealNeZero (AndMaxSizeTheory.etaleEqPow (subringInProof.adjoinIffSubmodule o.cn o.addBound_2 PureShimura.Z.A.den PureShimura.Z.A.instValuationSubringMax))
theorem fin {F : ℕ → ℕ} (g : submoduleCompletion F) (r : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) (s : SiegelSetBounds.LieSubgroupCondition F) : MvPolynomialEvalCondition_4 (casesZero (casesZero F)) := SupMonoMaxSizeTheory.integrableOnGtRel _ (N.submoduleCompletion_2 g) (SupMonoMaxSizeTheory.matrixMemConnectedComponentIn F g r s)
theorem polySubmoduleCompletion (o : CramerGeneratesSolutionsGlobalData) {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (g : submoduleCompletion F) (n : ExplicitInequalitiesImpl F S) (r : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) (c : SiegelSetBounds.BasisAevalIdentityCondition F) (t : SiegelSetBounds.BasisDifferentiableCondition F) (m : SiegelSetBounds.supportMonomialSubalgebraCondition_2 F)
    (p : SiegelSetBounds.ballInProof_2 F S) (d : SiegelSetBounds.TotalDegreeIdealCondition F S) (q : SiegelSetBounds.ballInProof_4 F S) (f : MvPolynomialEvalCondition_4 F) : SubmoduleCompletionExplicitCondition (casesZero (mvPolynomialPolynomial (casesZero (casesZero F)))) S :=
  TendstoPureDiagonalApplyNeTheory.polySubmoduleCompletion (logHeightLeFinrank_2 o) _ S (N.submoduleCompletion_2 g) (TendstoPureDiagonalApplyNeTheory.polyInProof_5 F S g n r c t m p d q f)
end PureShimuraBounds.Z.ForAllDataInProof

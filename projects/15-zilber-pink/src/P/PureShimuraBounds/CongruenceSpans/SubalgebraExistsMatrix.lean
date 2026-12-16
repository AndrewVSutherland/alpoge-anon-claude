import P.PureShimuraBounds.CongruenceSpans.MvPolynomialSubgroupCondition
import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.PureShimuraBounds.CongruenceSpans.ExistsMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.CharZeroSubmoduleCondition

theorem subalgebraExistsMatrix {F : ℕ → ℕ} (g : PureShimuraBounds.submoduleCompletion F) (o : PureShimura.IntegralLieConnections.SubringMatrixConditionCondition) : PureShimuraBounds.M.SubringMatrixConditionCondition (PureShimuraBounds.casesZero F) := fun D R s =>
  PureShimuraBounds.subalgebraInProof_2.existsMatrix_26 o D s.1 s.2.1.1 ((g.iterateAttributeLe (R := R) (j := 1)).trans (g.valuationBound (R := R) 1))

end PureShimura.IntegralLieConnections.CharZeroSubmoduleCondition

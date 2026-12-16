import P.PureShimuraBounds.EffectiveWitnesses.SubringConditionMvPolynomial
import P.PureShimuraBounds.PolydiscPointCounting.MulIdentity
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
set_option autoImplicit false
namespace PureShimuraBounds.EffectiveWitnesses
open PureShimura PureShimuraBounds.ValInvImpTheory

theorem hbnImpl (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (sl : AdelicGaloisAction.SL) (factorialBoundIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (fn : YUCondition) (cr : PowerSeriesExpansions.ColIdentityCardCondition) (finrankEqProd : PowerSeriesExpansions.MvPolynomialTotalDegreeCondition_11) : SubringConditionMvPolynomial_2 := fun S D R a b i => by
  obtain ⟨-, -, ⟨c, l, h⟩, n⟩ := i.valuationInProof_5 (cr D a b)
  have B := i.abs.1
  exact ⟨2 * (R * R) + 2 + c, up (ad B (j := 3) (ad B (evalGtIdentity B (coeffEqSupport B (by omega)) (evalGtIdentity B (j := 0) le_rfl le_rfl)) (coeffEqSupport B (by omega))) (powIdentity_2 l)),
    fun p _ v j q => PowerSeriesExpansions.adjoinFiniteDimensional.baseThreePos_6 aut cn sl factorialBoundIdentity fn finrankEqProd h i.mvPolynomialInProof_7 n p v j (by omega)⟩

end PureShimuraBounds.EffectiveWitnesses

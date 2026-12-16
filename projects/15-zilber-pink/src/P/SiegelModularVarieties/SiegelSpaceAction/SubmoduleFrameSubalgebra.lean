import P.SiegelModularVarieties.SiegelSpaceAction.Submodule
import P.SiegelModularVarieties.SiegelSpaceAction.PolynomialNeEval

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.OfAssociativeAlgebraOfAssociativeTheory_2
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem valuationIffAevalIdentity (c0 : SiegelModularVarieties.SequenceOfBlowupsCondition.addSubgroupToAffine) (K : Subfield ℂ) : submoduleInProof_152 K := by
  intro κ _ N x j hind halg
  exact OptimalSubvarieties.BinaryPolynomialImpl.ProjectiveVarietiesImpl.evalEqZero_82 (a := fun i => x (j i)) c0 x j (fun _ => rfl) hind
    (OptimalSubvarieties.BinaryPolynomialImpl.ProjectiveVarietiesImpl.polynomialNeEval_2 hind x fun k h => (hind.option_iff_transcendental (x k)).1 h (halg k))

theorem submoduleFrameSubalgebra_2 : DomIntegralIdentityFinFaceData → submoduleFrame → ConjData → MvPolynomialSubringCondition_2 → subalgebraInProof_13 → OptimalSubvarieties.ValuationConditionSubfieldCondition → OptimalSubvarieties.ValuationConditionAnalyticOnNhd :=
  fun G L K B _ _ => algebraicNumbersAlgebraicClosure (valuationIffAevalIdentity G.c0 _) L K B

end OptimalSubvarieties.OfAssociativeAlgebraOfAssociativeTheory_2

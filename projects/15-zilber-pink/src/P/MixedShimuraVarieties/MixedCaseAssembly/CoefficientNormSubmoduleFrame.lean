import P.MixedShimuraVarieties.MixedCaseAssembly.MonoSubfield
import P.MixedShimuraVarieties.MixedCaseAssembly.HaveINeZero
import P.MixedShimuraVarieties.MixedCaseAssembly.FinrankIdentity
import P.MixedShimuraVarieties.MixedCaseAssembly.MonoDepGt5

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem submoduleFrameSubalgebra_4 (h5 : LieIntegralBoundCondition) (h9Impl : LieSubmoduleSubmoduleCondition_4) : LieSubCondition := haInProof h5 h9Impl
theorem idealIdentityCoefficientNorm (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (a : subalgebraInProof_13) (p : ValuationConditionSubfieldCondition) (s : ValuationConditionAnalyticOnNhd) : IntermediateFieldDisjointCondition :=
  monoDepGt_6 G l k b a.clsCondition p (idealIdentity_6 G l k b s)
theorem coefficientNormSubmoduleFrame_6 : (LieIntegralBoundCondition → LieSubmoduleSubmoduleCondition_4 → LieSubCondition) ∧ (coefficientNormImpl → SubringSubalgebraCondition → MorGtIsSymmCondition → LieIntegralBoundCondition → MatrixPullCondition → SL → AddSubgroupRowCondition) ∧
    ∀ (_ : DomIntegralIdentityFinFaceData) (_ : submoduleFrame) (_ : ConjData) (_ : MvPolynomialSubringCondition_2), ValuationConditionSubfieldCondition ∧ IsAlgClosedAlgCondition ∧ ClsCondition ∧ (subalgebraInProof_13 → ValuationConditionAnalyticOnNhd → IntermediateFieldDisjointCondition ∧ (NumberFieldSubmoduleCondition → BallAlgebraicIndependentCondition)) :=
  ⟨haInProof, haveINeZero, fun G l k b => ⟨hpHT G k b, monoSubfield G l k b, clsCondition_2 G l b (hpHT G k b) (monoSubfield G l k b),
    fun a s => ⟨idealIdentityCoefficientNorm G l k b a (hpHT G k b) s, algebraicIndependentGt G l k b (hpHT G k b) (idealIdentityCoefficientNorm G l k b a (hpHT G k b) s)⟩⟩⟩
end OptimalSubvarieties

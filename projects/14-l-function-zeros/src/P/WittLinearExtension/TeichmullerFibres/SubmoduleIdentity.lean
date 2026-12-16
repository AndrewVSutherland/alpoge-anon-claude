module
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.UnfoldMatrixIdentityEq

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinLSeries.SubalgebraAbsoluteValueCondition
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}

theorem submoduleIdentity_45 (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) {ξ : MonotoneCharZeroCondition p M}
    (hξ : ξ.MatrixSubmonoidEndCondition) :
    ∃ η : MonotoneCharZeroCondition p M, η.MatrixSubmonoidEndCondition ∧ (∀ s, η.ringHomBound s = ξ.ringHomBound (onePointSubfield_5 f g s)) ∧ η.ringHomEqSupport ≤ maxNatDegree f g * ξ.ringHomEqSupport ∧
      (∀ (s : OnePoint (PrimeFieldClosure p)) (z : M.F),
        (vAddElimVAdd f g s : ℝ) * submonoidEnd.isIntegralToSubring (onePointSubfield_5 f g s) z ξ ≤ submonoidEnd.isIntegralToSubring s ((vAddElimVAdd f g s : ℝ≥0) • z) η) ∧
      (∀ u : M.F, conePairing (submonoidEnd.coeffEqSupport _ u) η = conePairing (submonoidEnd.coeffEqSupport _ u) ξ) ∧ radius η = radius ξ :=
  ⟨monotoneSubmonoidEnd f g hfg hδ ξ, neTopOfLeNeTopENNReal f g hfg hδ hξ, submonoidEndStepIdentityEq f g hfg hδ ξ, mulBoundInProof_245 f g hfg hδ hξ,
    submonoidEndBound_14 f g hfg hδ hξ, matrixIdentity_761 f g hfg hδ ξ, unfoldMatrixIdentityEq_2 f g hfg hδ ξ⟩

end ArtinLSeries.SubalgebraAbsoluteValueCondition

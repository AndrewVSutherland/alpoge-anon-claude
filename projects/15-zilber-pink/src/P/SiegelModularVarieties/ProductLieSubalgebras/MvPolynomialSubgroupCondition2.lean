import P.SiegelModularVarieties.ProductLieSubalgebras.NormalizerCondition
import P.SiegelModularVarieties.ProductLieSubalgebras.MvPolynomialSubgroupCondition
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def MvPolynomialSubgroupCondition_26 : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule (g + r) d e))
  (Γ : Subgroup (submoduleAddSubmonoid (g + r))) (C : ℝ), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S → (∀ p ∈ S, sym p.2.1 ∈ detEqUniv g r) →
  (∀ γ ∈ Γ, baseVarInProof γ) → (∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖eval p.1 h‖ →
    ∀ i i', |(ssImpl (sym p.2.1 : Pt (g + r)) i i').im| ≤ C * R) →
  ∃ 𝔩 : Lie (g + r), (∀ p ∈ S, ∀ q ∈ S, grImpl (sym p.2.1 : Pt (g + r)) - grImpl (sym q.2.1 : Pt (g + r)) ∈ OptimalSubvarieties.integralBound 𝔩) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → submoduleAddSubmonoid (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, LowLieCondition Y →
      A * Y - Y * A = ∑ i, c i • (derivationInProof (γ i).1 * Y * derivationInProof (γ i)⁻¹.1 - Y)
end OptimalSubvarieties.ThetaGaloisOrbits

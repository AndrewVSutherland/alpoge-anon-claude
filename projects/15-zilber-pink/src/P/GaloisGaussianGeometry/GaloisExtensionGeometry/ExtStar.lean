module
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.IsAlgebraic
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.SubmoduleSystem
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.SingleIdentityEqCard
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.MatrixEqCard2
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.MatrixEqCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem star (I J : Finset MixedAlphabetIndex) (hIJ : Disjoint I J) (S T : h.W.M.Sub Unit)
    (hS : SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F I) Unit S) (hT : SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F J) Unit T) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, FiniteMassSubmoduleSystem.rank (S ⊓ h.overSpec σ Unit T) = Fintype.card h.D * FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T := by
  have hd : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact_mod_cast Fintype.card_pos
  have h1 := FinsumEqSumOfFintypeExtTheory.singleIdentityEqCard h S T
  have h2 := IndependentRanksMultiply.pEqZero h.A.prod hIJ (h.e Unit S) (FinsumEqSumOfFintypeExtTheory.submoduleSystem_11 h I S hS) (h.e Unit T)
    (FinsumEqSumOfFintypeExtTheory.submoduleSystem_11 h J T hT)
  rw [h2, h.hCardIdentity, h.hCardIdentity] at h1
  have h3 : (Fintype.card h.D : ℝ) * ∑ᶠ σ : L ≃ₐ[ℚ] L, FiniteMassSubmoduleSystem.rank (S ⊓ h.overSpec σ Unit T) =
      Fintype.card h.D * (Fintype.card h.D * FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T) := by
    rw [← h1]; ring
  exact mul_left_cancel₀ hd.ne' h3

theorem matrixEqCard_9 (I J : Finset MixedAlphabetIndex) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.RangeStepCondition y) (hu : h.RangeStepCondition u)
    (hyI : ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F I) Unit (y.step a))
    (huJ : ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, conePairing y (h.isAlgebraicInProof_6 σ u) = Fintype.card h.D * y.firstMoment * u.firstMoment := by
  exact FinsumEqSumOfFintypeExtTheory.matrixEqCard_6 h (fun I J hIJ S T hS hT => h.star I J hIJ S T hS hT) I J hIJ y u hy hu hyI huJ

theorem matrixEqCard_4 (p : h.W.M.F) (hp : IsRenamingInvariant p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, conePairing y (h.isAlgebraicInProof_6 σ p) = Fintype.card h.D * y.firstMoment * p.firstMoment := by
  exact FinsumEqSumOfFintypeExtTheory.matrixEqCard_7 h (fun I J hIJ y u hy hu hyI huJ => h.matrixEqCard_9 I J hIJ y u hy hu hyI huJ) p hp y

end Ext

end ZeroFreeHalfPlane.Field

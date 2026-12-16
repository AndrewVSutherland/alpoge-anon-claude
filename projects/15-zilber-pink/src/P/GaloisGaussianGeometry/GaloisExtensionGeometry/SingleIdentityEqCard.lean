module
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.IsAlgebraic
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.SingleIdentityLeSubmoduleSystem
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.SubmoduleSystemLeSingleIdentity
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.FinsumEqSumOfFintypeExtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem singleIdentityEqCard (S T : h.W.M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank ((h.e Unit S).rectProd (h.e Unit T)) =
      Fintype.card h.D * ∑ᶠ σ : L ≃ₐ[ℚ] L, FiniteMassSubmoduleSystem.rank (S ⊓ h.overSpec σ Unit T) := by
  classical
  have hmapImpl : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
      (A : h.A.M.Sub ι), (A.map t).map s = A.map (s * t) := by
    intro ι κ μ _ _ _ s t A
    apply Subtype.ext
    simp only [SubmoduleSystem.Sub.map, arithmeticActionIdentity_12, Submodule.map_comp]
  have honeImpl : ∀ {ι : Type} [Fintype ι] {_ : DecidableEq ι} (A : h.A.M.Sub ι),
      A.map (1 : Matrix ι ι ℚ) = A := by
    intro ι _ _ A
    apply Subtype.ext
    simp [SubmoduleSystem.Sub.map]
  have hmono : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A B : h.A.M.Sub ι}, A ≤ B →
      A.map t ≤ B.map t := fun _ _ _ hAB => Submodule.map_mono hAB
  have heq : ((h.e Unit S).rectProd (h.e Unit T)).map (CoeFinsetSumEMapTheory.aevalIdentity_4 h.b) =
      SubmoduleSystem.Sub.pi fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.overSpec σ Unit T) := by
    refine le_antisymm (CoeFinsetSumEMapTheory.singleIdentityLeSubmoduleSystem h S T) ?_
    calc (SubmoduleSystem.Sub.pi fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.overSpec σ Unit T))
        = ((SubmoduleSystem.Sub.pi fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.overSpec σ Unit T)).map
            (CoeFinsetSumEMapTheory.matrixInProof_314 h.b)).map (CoeFinsetSumEMapTheory.aevalIdentity_4 h.b) := by
          rw [hmapImpl, CoeFinsetSumEMapTheory.aevalIdentityEqOne_3, honeImpl]
      _ ≤ _ := hmono _ (CoeFinsetSumEMapTheory.submoduleSystemLeSingleIdentity h S T)
  rw [← BasisTensorProductTheory.subIdentity_72 (CoeFinsetSumEMapTheory.matrixEqOne_48 h.b) ((h.e Unit S).rectProd (h.e Unit T)), heq,
    FiniteMassSubmoduleSystem.submoduleSystemEqSum, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => h.hCardIdentity _

end ZeroFreeHalfPlane.Field.FinsumEqSumOfFintypeExtTheory

module
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.IsAlgebraic

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.FinsumEqSumOfFintypeExtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem submoduleSystem_11 (I : Finset MixedAlphabetIndex) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ)
    (hS : SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F I) κ S) :
    SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.A.F I) (κ × h.D) (h.e κ S) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hxI, rfl⟩ := hU
    rw [h.hStepIdentity x a hx, h.zEqW]
    exact SubmoduleSystem.GeneratedBy.productSubmodules fun _ => SubmoduleSystem.GeneratedBy.gen ⟨x, a, hx, hxI, rfl⟩
  | bot ι => rw [map_bot]; exact SubmoduleSystem.GeneratedBy.bot _
  | inf _ _ hIhy ihBImpl => rw [map_inf]; exact SubmoduleSystem.GeneratedBy.inf hIhy ihBImpl
  | sup _ _ hIhy ihBImpl => rw [map_sup]; exact SubmoduleSystem.GeneratedBy.sup hIhy ihBImpl
  | map t _ ih => rw [h.e_map]; exact SubmoduleSystem.GeneratedBy.map _ ih
  | comap t _ ih => rw [h.matrixSub]; exact SubmoduleSystem.GeneratedBy.comap _ ih

end ZeroFreeHalfPlane.Field.FinsumEqSumOfFintypeExtTheory

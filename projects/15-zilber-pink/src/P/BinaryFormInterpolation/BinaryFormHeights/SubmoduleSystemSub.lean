module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
public import P.BinaryFormInterpolation.BinaryFormHeights.LogLeToF
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DWord
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace SubIsGaloisTheory
open IsGaloisSubTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

theorem directSumSubmodules_2 {κ κ' : Type} [Fintype κ] [Fintype κ'] {S : h.W.M.Sub κ} {S' : h.W.M.Sub κ'}
    (hS : h.W.IsStepGenerated S) (hS' : h.W.IsStepGenerated S') : h.W.IsStepGenerated (S.directSum S') := by
  exact SubmoduleSystem.GeneratedBy.directSumSubmodules hS hS'

theorem supportMonomial_9 {κ : Type} [Fintype κ] {U : κ → h.W.M.Sub Unit} (hU : ∀ j, h.W.IsStepGenerated (U j)) :
    h.W.IsStepGenerated (BinaryForms.piSubspace U) := by
  exact BinaryForms.KroneckerWordTheory.submoduleSystem hU

theorem submoduleSystemSub_13 {κ : Type} [Fintype κ] {U : h.W.M.Sub Unit} (hU : h.W.IsStepGenerated U) :
    h.W.IsStepGenerated (SubmoduleSystem.Sub.pow κ U) := by
  rw [← BinaryForms.ValCastSuccValSuccTheory.univSub]
  exact BinaryForms.KroneckerWordTheory.submoduleSystem fun _ => hU

end SubIsGaloisTheory
end ZeroFreeHalfPlane.Field

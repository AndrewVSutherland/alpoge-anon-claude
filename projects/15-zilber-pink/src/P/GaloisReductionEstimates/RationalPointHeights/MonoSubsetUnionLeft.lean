module
public import P.GaloisGeometryBaseChange.BaseChangeData.Ext
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MoveAct

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem Ext.RangeStepCondition.monoSubsetUnionLeft {y : h.W.M.F} (hy : h.RangeStepCondition y) : SubmoduleMatrixSubmoduleSize_2 y := by
  obtain ⟨hfin, hw⟩ := hy
  have hex : ∀ U ∈ Set.range y.step, ∃ I : Finset MixedAlphabetIndex, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F I) Unit U := by
    rintro _ ⟨a, rfl⟩
    exact existsSubmoduleSystem (hw a)
  choose! f hf using hex
  refine ⟨hfin.toFinset.biUnion f, moveIdentity_3 fun t => ?_⟩
  have hm : y.step t ∈ Set.range y.step := ⟨t, rfl⟩
  exact FiniteMassSubmoduleSystem.impMonoSubset (moveSubset (Finset.subset_biUnion_of_mem f (hfin.mem_toFinset.2 hm)))
    (FiniteMassSubmoduleSystem.sMembership_3 (hf _ hm))

end ZeroFreeHalfPlane.Field

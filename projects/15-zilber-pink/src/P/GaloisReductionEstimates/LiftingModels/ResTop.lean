module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.ResEqMatrix
public import P.GaloisReductionEstimates.RationalPointHeights.AevalIffEvalIff

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L) (p : valuationSubringInProof L)

theorem resEqMatrix {u u' y : h.W.M.F} (hu : QuantitativeCondition h u) (hu' : QuantitativeCondition h u')
    (ihInProof_2 : L2Filtration.IsOpposite u u') (h0 : u ⊞₂ u' = 0) (hk : L2Filtration.PairingsCancelOnSteps u u' y)
    (hr : L2Filtration.IsOpposite (h.resInProof p u) (h.resInProof p u')) :
    L2Filtration.PairingsCancelOnSteps (h.resInProof p u) (h.resInProof p u') (h.resInProof p y) ∧ conePairing (h.resInProof p y) (h.resInProof p u) = conePairing y u ∧
      h.resInProof p (y ⊞₂ u) = h.resInProof p y ⊞₂ h.resInProof p u :=
  ResToFinsetConsTheory.resEqMatrix h p hu hu' ihInProof_2 h0 hk hr

theorem resGtTop {ι : Type} (s : Finset ι) (g : mixedRenamingGroup) (I : ι → Finset MixedAlphabetIndex)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    L2Filtration.IsOpposite (h.resInProof p (boxSum s fun i => c i • (FamElimInrDepNilData.mk g (I i)).top h.W))
      (h.resInProof p (boxSum s fun i => c i • (FamElimInrDepNilData.mk g (I i)).existsCharZeroIsAlgClosed h.W)) :=
  ResToFinsetConsTheory.resGtTop h p s g I hI c

theorem resIdentity_4 {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) : h.resInProof p (entropyFiltration h.W Z) = entropyFiltration (h.A.res p.1.P) Z := by
  unfold entropyFiltration
  exact SubmoduleMaskElimMaskData.resIdentity_8 h p _ (setoidKer hZImpl)

theorem resEqTop (B : FamElimInrDepNilData) : h.resInProof p (B.top h.W) = B.top (h.A.res p.1.P) := by
  rw [FamElimInrDepNilData.topEqSubmoduleSize (W := h.W), FamElimInrDepNilData.topEqSubmoduleSize (W := h.A.res p.1.P), GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix,
    SubmoduleMaskElimMaskData.resIdentity_5, resIdentity_4 h p (ExportDependsOnTheory.locSubmoduleSize _)]

theorem resIdentity_13 (B : FamElimInrDepNilData) : h.resInProof p (B.existsCharZeroIsAlgClosed h.W) = B.existsCharZeroIsAlgClosed (h.A.res p.1.P) := by
  unfold FamElimInrDepNilData.existsCharZeroIsAlgClosed negCoordinateFiltration
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix, SubmoduleMaskElimMaskData.resIdentity_5, SubmoduleMaskElimMaskData.resIdentity_8 h p _ (submoduleCondition _)]

theorem resTop (B : FamElimInrDepNilData) (c : ℝ≥0) :
    L2Filtration.IsOpposite (h.resInProof p (c • B.top h.W)) (h.resInProof p (c • B.existsCharZeroIsAlgClosed h.W)) := by
  rw [SubmoduleMaskElimMaskData.resInProof, SubmoduleMaskElimMaskData.resInProof, DepSubalgebraEndDegreeDepData.resIdentity, DepSubalgebraEndDegreeDepData.resIdentity, ← SubmoduleMaskElimMaskData.resInProof, ← SubmoduleMaskElimMaskData.resInProof, resEqTop, resIdentity_13]
  exact (FamElimInrDepNilData.topInProof (W := h.A.res p.1.P) B).smul c

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

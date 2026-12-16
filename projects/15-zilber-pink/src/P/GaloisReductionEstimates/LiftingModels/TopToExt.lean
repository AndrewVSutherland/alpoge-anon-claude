module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaloisReductionEstimates.LiftingModels.Height

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem topInProof_6 (B : FamElimInrDepNilData) : L2Filtration.IsOpposite (B.top h.W) (B.existsCharZeroIsAlgClosed h.W) :=
  FamElimInrDepNilData.topInProof (W := h.W) B

theorem topInProof_7 (B : FamElimInrDepNilData) {y : h.W.M.F} (hy : B.subringInProof_3 y) : L2Filtration.PairingsCancelOnSteps (B.top h.W) (B.existsCharZeroIsAlgClosed h.W) y := by
  haveI := h.toExt.isDense
  exact ((topInProof_6 h B).iffStepAddComm).2 (LevelLift.topInProof_4 (W := h.W) hy)

theorem topEqMatrix (B : FamElimInrDepNilData) {y : h.W.M.F} (hy : IsPolarToInvariants y) (hoff : B.subalgebraMvPolynomial h.W y) :
    L2Filtration.PairingsCancelOnSteps (B.top h.W) (B.existsCharZeroIsAlgClosed h.W) y ∧ conePairing (B.top h.W) y = 0 ∧ conePairing (B.existsCharZeroIsAlgClosed h.W) y = 0 := by
  haveI := h.toExt.isDense
  exact matrixIdentity_58 (topInProof_6 h B) ⟨(FamElimInrDepNilData.topInProof_2 (W := h.W) B).1, (FamElimInrDepNilData.subringTop (W := h.W) B).1⟩
    ⟨(FamElimInrDepNilData.topInProof_2 (W := h.W) B).2, (FamElimInrDepNilData.subringTop (W := h.W) B).2⟩ hoff

theorem topInProof_10 (B : FamElimInrDepNilData) {y y' : h.W.M.F} (hy : L2Filtration.PairingsCancelOnSteps (B.top h.W) (B.existsCharZeroIsAlgClosed h.W) y)
    (hy' : L2Filtration.PairingsCancelOnSteps (B.top h.W) (B.existsCharZeroIsAlgClosed h.W) y') : L2Filtration.PairingsCancelOnSteps (B.top h.W) (B.existsCharZeroIsAlgClosed h.W) (y ⊞₂ y') :=
  (topInProof_6 h B).stepInProof hy hy'

theorem topInProof_25 (B : FamElimInrDepNilData) {c : ℝ≥0} (hc : c ≠ 0) {y : h.W.M.F}
    (hy : L2Filtration.PairingsCancelOnSteps (B.top h.W) (B.existsCharZeroIsAlgClosed h.W) y) :
    L2Filtration.IsOpposite (c • B.top h.W) (c • B.existsCharZeroIsAlgClosed h.W) ∧ L2Filtration.PairingsCancelOnSteps (c • B.top h.W) (c • B.existsCharZeroIsAlgClosed h.W) y :=
  ⟨(topInProof_6 h B).smul c, (topInProof_6 h B).smulStepCondition hy c⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

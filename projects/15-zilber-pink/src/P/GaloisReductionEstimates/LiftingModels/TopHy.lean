module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem topInProof_15 {K : Type} [Field K] (W : GaussianGeometry K) (B : FamElimInrDepNilData) : L2Filtration.IsOpposite (B.top W) (B.existsCharZeroIsAlgClosed W) := by
  show B.top W ⊞₂ B.existsCharZeroIsAlgClosed W = 0
  rw [boxMidIdentityEq]
  exact LevelLift.topEqZero B

theorem topInProof_24 {K : Type} [Field K] (W : GaussianGeometry K) (B : FamElimInrDepNilData) {y y' : W.M.F}
    (hy : L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y) (hy' : L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y') :
    L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) (y ⊞₂ y') :=
  (topInProof_15 W B).stepInProof hy hy'

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

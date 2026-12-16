module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData
public import P.GaloisPrimeEstimates.WitnessPrimePowers.LogIdealIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.KerIsPrimeIsPrimeTheory
open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem oneBound_67 (p : valuationSubringInProof L) : 1 ≤ logIdealRingHom p := by
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  exact (logIdealIdentity (RingHom.ker p.1.ι) (ringHomMembership p.1.ι)).1

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.KerIsPrimeIsPrimeTheory

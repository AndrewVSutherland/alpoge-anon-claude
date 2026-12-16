module

public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework

def PrimesSubCondition_10 (A : ArithmeticGaussianGeometry) : Prop :=
  ∀ (P : Nat.Primes) {ι : Type} [Fintype ι] (S S' : A.M.Sub ι),
    (A.pl P).T.localRank ((A.pl P).T.subInProof 1 (A.realize P S) ⊓ (A.pl P).T.subInProof 1 (A.realize P S')) =
      FiniteMassSubmoduleSystem.rank (M := (A.res P).M) (A.red P S ⊓ A.red P S')

end ZeroFreeHalfPlane

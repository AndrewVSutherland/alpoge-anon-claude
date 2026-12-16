module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

def submoduleZMod_21 {q : ℕ} (Ω v : ℕ) (X : MixedSampleSpace → ZMod q) : MixedSampleSpace → ZMod v := fun ω => (((X ω).val / Ω : ℕ) : ZMod v)

end ZeroFreeHalfPlane

module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem logBound_163 {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) (d : ℕ) :
    H (fun ω => (X ω).val / d) ≤ Real.log q := by
  have hL : Loc X := hX.1
  have h1 : H (fun ω => (X ω).val / d) ≤ H X := logIdentityCardBoundLe hL (by intro ω ω' h; simp only [h])
  have h2 : H X ≤ Real.log (Fintype.card (ZMod q)) := logBound_3 hL
  rw [ZMod.card] at h2
  exact h1.trans h2

end ZeroFreeHalfPlane

module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

theorem locIdentity_20 {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : MixedSampleSpace → ZMod q₀} {Y : MixedSampleSpace → ZMod q'}
    (h : IsUniformLocal (pairVariables X Y)) (v : ℤ) :
    ∃ g : mixedRenamingGroup, moveVar g X = mvPolynomialPolynomial_2 X (fun o => -v * lieLeNorm Y o) ∧ moveVar g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := indepIff.1 h
  obtain ⟨g, hg, hMulMemDep⟩ := locIdentity_5 hX hXY fun y => Equiv.addRight (((-v * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₀))
  refine ⟨g, ?_, hMulMemDep⟩
  rw [hg]
  funext o
  simp [mvPolynomialPolynomial_2, lieLeNorm]

end ZeroFreeHalfPlane

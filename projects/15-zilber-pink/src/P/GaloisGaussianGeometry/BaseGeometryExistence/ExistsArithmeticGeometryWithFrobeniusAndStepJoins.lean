module

public import P.GaussianGeometryExistence.Analytic.BinaryGaussianModel
public import P.GaloisGaussianGeometry.BaseGeometryExistence.Pair
import P.GaloisGaussianGeometry.BaseGeometryExistence.PrimesEqRed

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework

theorem exists_arithmeticGeometry_with_frobenius_and_stepJoins : ∃ A : ArithmeticGaussianGeometry, PreservesStepJoinsAtPrimes A ∧ Field.IsFrobeniusRankInvariant A := by
  obtain ⟨m⟩ := nonempty_binaryGaussianModel
  obtain ⟨m'⟩ := m.toSeedModel.nonempty_mixedAlphabetSeed_of_binary
  obtain ⟨P⟩ := m'.nonempty_representedGaussianModel_of_seed
  obtain ⟨Z⟩ := P.nonempty_powerInvariantGaussianModel
  obtain ⟨A, h1, h2⟩ := Z.primesEqRed
  exact ⟨A, h1, fun P _ _ _ _ t S => h2 P t S⟩

end ZeroFreeHalfPlane

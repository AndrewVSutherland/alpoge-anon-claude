module

public import P.GaloisGaussianGeometry.BaseGeometryExistence.SectionsConesFramesSeparatesData
import P.Framework.TensorValuations.DyadicCycleApproximation.DyadicCycleLowerBound
import P.GaloisGaussianGeometry.BaseGeometryExistence.FoundationsLemmas
import P.Framework.GaussianModels.StepRankIntegrals.SurjectiveIffValuation
import P.GaloisGaussianGeometry.BaseGeometryExistence.PrimesEqGrpOver
import P.LocalDegreesAtPrimes.PadicLogBounds.FilterLocalBox
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.NonemptyArakelovDegree

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework

theorem nonempty_binaryGaussianModel : ArithmeticProofFramework.HasBinaryGaussianModel :=
  let ⟨c⟩ := ArithmeticProofFramework.DyadicCycleBound.dyadicCycleLowerBound.nonempty_liouvilleFlatCertificate
  ArithmeticProofFramework.FlatRealization.nonempty_binaryGaussianModel_of_liouvilleFlat c

theorem cMemAsIdeal : ∃ A : ArithmeticGaussianGeometry, PreservesStepJoinsAtPrimes A := by
  obtain ⟨m⟩ := nonempty_binaryGaussianModel
  obtain ⟨m'⟩ := m.toSeedModel.nonempty_mixedAlphabetSeed_of_binary
  obtain ⟨P⟩ := m'.nonempty_representedGaussianModel_of_seed
  obtain ⟨Z⟩ := P.nonempty_powerInvariantGaussianModel
  exact Z.primesEqGrpOver

theorem iooCondition : IooCondition :=
  ⟨fun _ => rfl, fun _ _ _ => ⟨fun h => ⟨h.seven_le, h.eta_pos, h.eta_lt, h.one_le_lo, h.hip⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩⟩

theorem bGtIooCondition (bGt : ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A), d.NumberFieldAlgebraMapCondition 2000) : SectionsConesFramesSeparatesData :=
  ⟨cMemAsIdeal, ArithmeticProofFramework.nonempty_arakelovDegree, bGt, iooCondition⟩

theorem existsLift : SectionsConesFramesSeparatesData := bGtIooCondition ZeroFreeHalfPlane.ModelCondition.filterLocalBox

end ZeroFreeHalfPlane

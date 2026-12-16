module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

theorem indepFunGt {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q₂ Q elimInProof_9 : ℕ} [NeZero Q₂] [NeZero Q] [NeZero elimInProof_9]
    (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9)
    (hU : IsUniformLocal fun o => (B' o, Z o)) :
    ∃ A : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂, IsUniformLocal fun o => (A o, (B' o, Z o)) := by
  obtain ⟨E, hE, hI⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂) hU.1
  exact ⟨E, indepIff.2 ⟨hE, hU, hI⟩⟩

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2

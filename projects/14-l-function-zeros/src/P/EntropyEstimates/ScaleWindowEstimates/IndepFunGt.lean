module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ProdAssocNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem indepFunGt {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (D : MixedSampleSpace → (matrixInProof_2 κ m → ZMod N₁))
    (h : IsUniformLocal (fun o => (X₀ o, D o))) :
    ∃ B' : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q, IsUniformLocal (fun o => (X₀ o, D o, B' o)) := by
  obtain ⟨E, hE, hind⟩ := isRatLeSqrt (AffineHeightSubfieldCondition (κ := κ) Q) h.1
  have hP : IsUniformLocal (pairVariables (fun o => (X₀ o, D o)) E) := indepIff.mpr ⟨h, hE, hind.symm⟩
  exact ⟨E, submoduleIndep hP (Equiv.prodAssoc _ _ _)⟩

end ArtinLSeries.Filter.ProdAssocNeZeroTheory

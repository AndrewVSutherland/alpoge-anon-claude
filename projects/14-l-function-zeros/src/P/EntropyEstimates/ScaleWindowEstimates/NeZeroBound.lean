module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.MatrixZMod
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroBound2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem neZeroLeLast : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (qInProof : ℝ),
      (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) →
      (κ : ℝ) * (m + 1) * (1 + Real.log qInProof) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * qInProof * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.AtTopMeasureCondition sc (Q i) (Cone.coneInProof_2 n' (𝒥.indicator 1))) (v : SpecAlgebraicClosureCarrier),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (zMod_19 (𝓔 := 𝓔) (N := N) b) (famInProof_7 (κ := κ) J v) (famInProof m v (matrixInProof_47 𝓔 N)) (ResidueFamilyEstimates.oneInProof sc 5) := by
  exact CardOfBijectiveMainTheory.neZeroLeLast_2

theorem neZeroBound_2 : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N ϖ R) (FamImpl.filterLocal (5 * m : ℝ≥0))
        (ResidueFamilyEstimates.oneInProof sc 6) := by
  exact MeasureTheoryRpowLeRpowTheory.neZeroBound_3

end ArtinLSeries.Filter

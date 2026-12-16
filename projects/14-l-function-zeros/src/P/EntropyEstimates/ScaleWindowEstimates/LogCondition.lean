module

public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroIco

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

def LogCondition_11 : Prop :=
  ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ (ε Θ : ℝ) (r κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → r ≤ sc.n → (r : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
      ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl hMap : ℕ), kl ≤ i₀ → i₀ + hMap ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → hMap = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
    ∃ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (matrixInProof_47 𝓔 N) ∧
      (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        FamilyOperations.CondSuccCondition (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R) (FamilyOperations.distDistBound (5 * m : ℝ≥0) id (mulNotMemNonunits 𝓔 N ϖ R))
            (ResidueFamilyEstimates.oneInProof sc 6) ∧
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
          (∀ (α : matrixInProof_2 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
            Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AtTopMeasureCondition sc Q (icoIndicator_2 g i₀ kl hMap α))) →
          ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_2 g i₀ kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
            Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
              (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) (C * r ^ 2 * √(ε * κ))

end ArtinLSeries.Filter

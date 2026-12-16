module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataNeZero2
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataNeZero5
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem swap (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r₁ F → E.SubmoduleLenCondition m r₂ F' → E.LogCondition_4 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) Q →
      E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IntegralIdentityLogCondition E.w E.sc m (q z)) → E.LocalResolutionDataCondition X →
      E.matrixPolynomialIdentity F F' t q X ≤
        E.matrixPolynomialIdentity F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := localResolutionDataNeZero_8 hH κ k
  obtain ⟨c₂, h₂⟩ := localResolutionDataNeZero_11 hH κ k
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X hcard hm1 realInProof_34 hmn hr hF hF' sumCondition_5 hxy htx intermediateFieldAdjoin_54 hle hQ hS1 hS2 mvPolynomialInProof_11
    evalDerivative_2 hqz hAdm hJImpl
  have hi : i < r₁ := by
    have h := (hle x).1
    rw [htx] at h
    exact h
  have hj : j < r₂ := by
    have h := (hle x).2
    rw [htx] at h
    exact h
  obtain ⟨τ, j₁, hj₁, hstepImpl⟩ := hF.2.1 i hi
  obtain ⟨τ', j₂, hj₂, hstep'⟩ := hF'.2.1 j hj
  by_cases hk : RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
  · exact h₁ E (SubringLamCondition.mono (le_max_left _ _) hE) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF
      hF' sumCondition_5 hxy htx intermediateFieldAdjoin_54 hle hQ hS1 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hstepImpl hstep' hk
  · exact h₂ E (SubringLamCondition.mono (le_max_right _ _) hE) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF
      hF' sumCondition_5 hxy htx intermediateFieldAdjoin_54 hle hQ hS1 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hstepImpl hstep' hk

end ArtinLSeries.LocalResolutionData

end

module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.CoeffIdentityDvd

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataSubmodule_6 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : MeasurableBddAboveCarrier L) (b : ι → MeasurableBddAboveCarrier L)
      (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
      (H H' : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.MatrixPosCardBitsData m s₀ (E.P ^ e) → E.MatrixPosCardBitsData m s₀ (E.P ^ e * E.Υ ^ 2) → E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.MatrixPosCardBitsData m (b z) (E.P ^ e)) →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₀ → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (b z)) →
      E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4) →
      IsUniformLocal (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity X Y) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T))
          (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, primeCondition_23⟩ := LocalResolutionData.finrankBoundBound (L := L) (κ + 1) k
  refine ⟨k', c, fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hcard _ hreImpl _ hF0 _ hF1Impl hFibIdentity_2 modelInProof_49 hR0Impl hR1 hRb hS hS'
    hU => ?_⟩
  have hPolynomialDistinct_6 : E.MatrixPosCardBitsData m s₀ (E.P ^ e * E.Υ ^ 4) := ⟨hF0.1, hF0.2.1, hF0.2.2.1, hF0.2.2.2.1, hFibIdentity_2.2.2.2.2⟩
  have hS2 : E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 2) := AndTruePowDvdPowTheory.oneLeIffNeZeroNeZero_2 E hS hS'
  have hJ1 := AndTruePowDvdPowTheory.coeffIdentityDvd_2 E hreImpl X Y H H' T hU
  have hJ2 := AndTruePowDvdPowTheory.coeffIdentityDvd E hreImpl X Y H H' T hU
  have hLeRflIdentity_7 : ∀ i, E.MatrixPosCardBitsData m (AndTruePowDvdPowTheory.afImpl s₁ s₀ b i)
      (AndTruePowDvdPowTheory.matrixInProof_17 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact hF1Impl
    · exact hPolynomialDistinct_6
    · exact modelInProof_49 z
  have hHS : ∀ i, E.MatrixPosCardBitsData m (AndTruePowDvdPowTheory.afImpl s₁ s₀ b i)
      (AndTruePowDvdPowTheory.matrixInProof_17 (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact hFibIdentity_2
    · exact hPolynomialDistinct_6
    · exact modelInProof_49 z
  rw [AndTruePowDvdPowTheory.matrixIdentity_402 E m s₁ s₀ b _ _ _ _ _ T hLeRflIdentity_7 hJ1, AndTruePowDvdPowTheory.matrixIdentity_402 E m s₁ s₀ b _ _ _ _ _ T hHS hJ2]
  refine primeCondition_23 E hE m r _ _ _ _ _ (AndTruePowDvdPowTheory.finrankLeNcard E hcard) hLeRflIdentity_7 hHS ?_ ?_ ?_ hJ1 hJ2 ?_
  · rintro (_ | _ | z)
    · exact hR1
    · exact hR0Impl
    · exact hRb z
  · rintro (_ | _ | z)
    · exact hS2
    · exact hS'
    · exact hS
  · rintro (_ | _ | z)
    · exact hS'
    · exact hS'
    · exact hS
  · intro i
    have h0 : (fun o => E.finrankBound r (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e) (E.coeffIdentity X Y)
        (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o ≠
        E.finrankBound r (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e) (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o) = fun _ => False := by
      funext o
      simp only [AndTruePowDvdPowTheory.finrankBound_48 E hreImpl X Y H H' T i o, ne_eq, not_true_eq_false]
    rw [h0]
    have hτ : 0 < E.sc.τ := E.sc.valuePos_2
    simp only [eventProbability, Set.ofPred_false, measureReal_empty]
    linarith

end ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory

end

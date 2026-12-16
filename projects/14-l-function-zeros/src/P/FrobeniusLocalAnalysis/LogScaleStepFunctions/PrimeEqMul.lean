module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.OneIdentity
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.IicPrimeLeSqrt
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.OneLeSqrt

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisBigOperatorsTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem primeEqMul_2 (hC : IicPrimeCardCondition (frobeniusWeight L)) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∃ q₀ : ℕ, q₀.Prime ∧ frobeniusWeight L 1 q₀ = 1 ∧ X ≤ q₀ ∧ (q₀ : ℝ) ≤ 2 * X := by
  obtain ⟨C, hC'⟩ := hC 0
  obtain ⟨X₀, hValuationIdentity_3⟩ := oneLeSqrt_3 (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) C
    (by exact_mod_cast Fintype.card_pos)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX1, hlt⟩ := hValuationIdentity_3 X hX
  by_contra hNeInProof
  push_neg at hNeInProof
  have H : ∀ p : ℕ, p.Prime → X ≤ p → (p : ℝ) ≤ 2 * X → frobeniusWeight L 1 p = 0 := by
    intro p hp hUnderIdentity hp2
    by_contra h0
    have hpos : 0 < frobeniusWeight L 1 p := lt_of_le_of_ne (primeDiscrNonneg 1 p) (Ne.symm h0)
    have h1 := oneIdentity_135 hpos
    have h2 := hNeInProof p hp h1 hUnderIdentity
    linarith
  have hupImpl := iicPrimeLeSqrt (frobeniusWeight L) (fun c p => primeDiscrNonneg c p)
    (fun c p => primeDiscrLeOne c p) hX1 H
  have h2 := hC' 1 (2 * X) (by linarith)
  have h1 := hC' 1 X hX1
  rw [abs_le] at h2 h1
  have e : 2 * X / (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = 2 * (X / Fintype.card (L ≃ₐ[ℚ] L)) := by ring
  linarith [h2.1, h1.2]

end ArtinLSeries.IsGaloisBigOperatorsTheory

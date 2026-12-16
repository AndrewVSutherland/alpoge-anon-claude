import P.ExplicitAbelianVarieties.ThetaHeightBounds.Tangent

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open NumberField Height Matrix Module Real

def NumberFieldDimCondition_6 (g M d D A : ℕ) : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (X : OverSpecGrpData K) (S : Finset (heightOneSpectrum_2 K))
    (σ : K →+* ℂ) (U : _) (t : Fin (topologicalKrullDimUnbotD X) → _)
    (u : _ →+ AdditiveOverSpecCarrier X σ), finrank ℚ K ≤ d → topologicalKrullDimUnbotD X = g →
      (∀ w ∉ S, RangePointsCondition X w) → IntermediateFieldOpensSurjSpecData (U := U) t u →
    ∃ (L : intermediateFieldInProof_5) (_ : NumberField L) (z : MatrixRootIntermediateFieldData (8 * g) M L)
      (N : Matrix _ (Fin (topologicalKrullDimUnbotD X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def ComputableCondition_5 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  NumberFieldLogHeightCondition_4 (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) →
    NumberFieldDimCondition_6 g M d (D (g + M + d)) (D (g + M + d) * A)

def NumberFieldDimCondition_3 (g M d k D A : ℕ) : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (X : OverSpecGrpData K) (S : Finset (heightOneSpectrum_2 K))
    (σ : K →+* ℂ) (U : _) (t : Fin (topologicalKrullDimUnbotD X) → _)
    (u : _ →+ AdditiveOverSpecCarrier X σ) (Ω N : Matrix (Fin (topologicalKrullDimUnbotD X)) (Fin (topologicalKrullDimUnbotD X)) ℂ),
      finrank ℚ K ≤ d → topologicalKrullDimUnbotD X = g →
    (∀ w ∉ S, RangePointsCondition X w) → IntermediateFieldOpensSurjSpecData (U := U) t u → IsSymmPosDefCondition Ω →
      N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (topologicalKrullDimUnbotD X) → ℤ, v = fromCols Ω 1 *ᵥ fun j =>
      (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (topologicalKrullDimUnbotD X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : intermediateFieldInProof_5) (_ : NumberField L) (z : MatrixRootIntermediateFieldData (topologicalKrullDimUnbotD X) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def ComputableCondition_13 : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  NumberFieldLogHeightCondition_4 g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    NumberFieldDimCondition_3 g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def DimCondition_3 : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, NumberFieldDimCondition_6 g M d D A

end ExplicitAbelianVarieties

end

namespace ExplicitAbelianVarieties

variable {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem leSupMemRangeSuccIff (p : ComputableCondition_5) (h : ComputableCondition_2 M C) : DimCondition_3 := fun g =>
  have ⟨_, _, p⟩ := p
  have ⟨a, b, c⟩ := h (8 * g)
  ⟨_, a, b, fun d => ⟨_, _, p g _ d _ _ a b c fun _ l =>
    Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩

end ExplicitAbelianVarieties

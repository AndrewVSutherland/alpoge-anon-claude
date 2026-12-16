module
public import P.FaltingsHeightBounds.HeightConjectureDefs.TopFormModel

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain Height Module

def NumberFieldTopFormModelCondition_13 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : TopFormModel L K g) (ι : Type) [Fintype ι] (y : ι → L) (a : L) (N : ℕ) (b : ℝ),
    y ≠ 0 → a ≠ 0 → 0 < N → 0 < b →
    (∀ w : HeightOneSpectrum (𝓞 L),
      ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
        Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.eReal_2 w) →
    (∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
      ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s)) →
    m.eReal ≤
      ((2 * logHeight y + finrank ℚ L * (Real.log N - Real.log b) : ℝ) : EReal)

def NumberFieldTopFormModelCondition_8 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) (ℓ : ℝ),
    (∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K'] [Algebra L K']
      [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
      (w' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
        (IsScalarTower.toAlgHom L L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → IsAbovePlace w w' →
      ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
        (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
        ∀ t ∈ m.inLogLatticeAlgebraMap w w' O, ℓ ≤ t) →
    (ℓ : EReal) ≤ m.eReal_2 w

def NumberFieldTopFormModelCondition_3 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : TopFormModel L K g) (w : HeightOneSpectrum (𝓞 L)) (ℓ : ℝ)
    (L' L'' : Type) [Field L'] [NumberField L'] [Field L''] [NumberField L''] [Algebra L L']
    [Algebra L L''] [Algebra L' L''] [IsScalarTower L L' L'']
    (K' K'' : Type) [Field K'] [Field K''] [Algebra L' K'] [Algebra K K'] [Algebra L'' K'']
    [Algebra K K''] [Algebra K' K''] [Algebra L' K''] [IsScalarTower L' L'' K'']
    [IsScalarTower L' K' K''] [IsScalarTower K K' K'']
    (w' : HeightOneSpectrum (𝓞 L')) (w'' : HeightOneSpectrum (𝓞 L'')) (valuationSubringK : ValuationSubring K''),
    IsAbovePlace w' w'' →
    (∀ c : L'', algebraMap L'' K'' c ∈ valuationSubringK ↔ w''.valuation L'' c ≤ 1) →
    (∀ t ∈ m.inLogLatticeAlgebraMap w w'' valuationSubringK, ℓ ≤ t) →
    (∀ c : L', algebraMap L' K' c ∈ valuationSubringK.comap (algebraMap K' K'') ↔ w'.valuation L' c ≤ 1) ∧
      (∀ t ∈ m.inLogLatticeAlgebraMap w w' (valuationSubringK.comap (algebraMap K' K'')), ℓ ≤ t)

end Arithmetic.AbelianHeights

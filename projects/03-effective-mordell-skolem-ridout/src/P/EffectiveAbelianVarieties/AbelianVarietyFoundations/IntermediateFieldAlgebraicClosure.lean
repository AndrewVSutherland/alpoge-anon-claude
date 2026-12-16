module
public import P.FaltingsHeightBounds.SmoothModels.SmoothModel

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open AlgebraicGeometry NumberField IsDedekindDomain Module Neron

def IntermediateFieldAlgebraicClosure_21 (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
    TopFormModel K A.functionField A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) →
    ∀ m : TopFormModel K A.functionField A.dim, m.Regular → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))

def EventuallyFunctionFieldCondition_2 (C : ℕ → ℕ → ℕ → ℕ) : Prop := IntermediateFieldAlgebraicClosure_21 C fun K _ _ A m H =>
  Eventually K A.functionField fun L' K' _ _ _ _ _ =>
    DegreeBelowInProof m (smoothMultipliers L' (𝓞 L') (m.algebraMapCoeff L' K')) H

def StableNeronHeightWith (C : ℕ → ℕ → ℕ → ℕ) : Prop := IntermediateFieldAlgebraicClosure_21 C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : AbelianVariety L') [Algebra A.functionField A'.functionField],
    IsCompositum (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.functionField A'.functionField) →
      ∀ 𝒩 : SmoothModel A' (𝓞 L'), 𝒩.IsNeronInProof ∨ IsProper 𝒩.hom →
        DegreeBelowInProof m (𝒩.multipliersInProof (m.algebraMapCoeff L' A'.functionField)) H

def ERealFinrankCondition (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  IntermediateFieldAlgebraicClosure_21 C fun K _ _ _ m H => m.eReal ≤ ((finrank ℚ K * H : ℝ) : EReal)

def AllVarietiesOccurInFamilies : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
    (∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) ∧
    ∃ m : TopFormModel K A.functionField A.dim, m.Regular ∧ ∀ m' : TopFormModel K A.functionField A.dim,
      m'.Regular ↔ ∃ a : K, m'.algebraMapCoeff K A.functionField = algebraMap K A.functionField a • m.algebraMapCoeff K A.functionField

end Arithmetic.AbelianHeights.Dual

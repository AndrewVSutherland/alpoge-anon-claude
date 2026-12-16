import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare

namespace DeductionImpl

open NumberField IsDedekindDomain

noncomputable section

def NumberFieldIsGaloisCondition_27 (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ (σ : Gal(L/K)) (x : ℝ), 2 ≤ x →
    |(idealAbsNorm_3 (heightOneSpectrum_4 σ) x : ℝ) - isConjNcard σ * StarIdentityConstantCoeffCondition x| ≤
      C * isConjNcard σ * √x * (cfInProof_3 L + Module.finrank ℚ L * Real.log x)

def NumberFieldIsGaloisCondition_47 (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ σ : Gal(L/K), 1 < Module.finrank ℚ L →
    ∃ v ∈ heightOneSpectrum_4 σ, (Ideal.absNorm v.asIdeal).Prime ∧
      ¬ ((Ideal.absNorm v.asIdeal : ℤ) ∣ discr L) ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤ C * cfInProof_3 L ^ 2

end

end DeductionImpl

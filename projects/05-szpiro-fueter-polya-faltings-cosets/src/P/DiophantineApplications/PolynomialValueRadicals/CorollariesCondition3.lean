module
public import P.DiophantineApplications.PolynomialValueRadicals.CorollariesCondition4
public import P.DiophantineApplications.SuperellipticHeights.Superelliptic

@[expose] public section

noncomputable section

namespace Corollaries

open Real Polynomial AbcStatement

def CastRingHomSeparableCondition_63 : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree ≤ n → n ≤ f.natDegree + 1 → ∀ rangeInProof_4 : ℝ, 2 ≤ rangeInProof_4 → (∀ i, |(f.coeff i : ℝ)| ≤ rangeInProof_4) →
      ∀ a b : ℤ, IsCoprime a b → rangeCoeff n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ rangeInProof_4 ^ A * |((rangeCoeff n f a b : ℤ) : ℝ)|

def CorollariesCondition_667 : Prop := AlgebraMapCondition_6.CastRingHomSeparableCondition_13 → CastRingHomSeparableCondition_63

end Corollaries

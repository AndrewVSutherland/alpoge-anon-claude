module
public import P.DiophantineApplications.PolynomialValueRadicals.CorollariesCondition
public import P.DiophantineApplications.PolynomialValueRadicals.CastRingHomSeparableCondition
public import P.AbcPolynomialMethod.AbcStatements.SzpiroIndex

@[expose] public section

namespace Corollaries

open Real Polynomial AbcStatement NumberField

def CastRingHomSeparableCondition_8 (M : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, 2 ≤ H → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * rangeNatDegree f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (H : ℝ) ^ M f.natDegree n * (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ)

end Corollaries

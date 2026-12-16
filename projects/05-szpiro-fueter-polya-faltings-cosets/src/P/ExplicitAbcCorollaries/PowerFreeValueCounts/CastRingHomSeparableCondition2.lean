module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.RootCountMod

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

def CastRingHomSeparableCondition_33 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < powerFreeDensity f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl

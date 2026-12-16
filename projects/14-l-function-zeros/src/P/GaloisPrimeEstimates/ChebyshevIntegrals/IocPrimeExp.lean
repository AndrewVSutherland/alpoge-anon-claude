module

public import Mathlib

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter

noncomputable def iocPrime (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊X⌋₊ with p.Prime, log p * log (X / p)

def AtTopIocPrimeCondition (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x,
    ∫ X in x..x', (iocPrime X - X) / X ^ 2 ≤ C * x ^ (-δ)

noncomputable def iocPrimeExp (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (iocPrime (exp u) * exp (-u) - 1)

end ZeroFreeHalfPlane

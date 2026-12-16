module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MinDiscrCondition

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

namespace NatDegreeCoeffCondition_9

theorem sylvesterLeB (f g : ℤ[X]) (m n B : ℕ) (hf : ∀ i, |f.coeff i| ≤ (B : ℤ))
    (hg : ∀ i, |g.coeff i| ≤ (B : ℤ)) (i j : Fin (m + n)) : |f.sylvester g m n i j| ≤ (B : ℤ) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

end NatDegreeCoeffCondition_9

theorem matrixDetLe : NatDegreeCoeffCondition_9 := by
  intro f g m n B _ _ hf hg
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (NatDegreeCoeffCondition_9.sylvesterLeB f g m n B hf hg)
  rw [Fintype.card_fin, nsmul_eq_mul] at h
  rw [Polynomial.resultant]
  push_cast
  simpa using h

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl

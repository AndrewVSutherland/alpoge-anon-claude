module
public import P.SzpiroConjecture.DiophantineCorollaries.CorollariesCondition5
public import P.EffectiveHeightBounds.WittVectorHeights.ToAlgebra

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Height Module

private theorem heightEqFinrank_3 (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have periodPair : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← periodPair, Arithmetic.Roth.Subspace.heightIdentity, Real.log_pow]

theorem finiteDimensionalOfRestrictScalars_3 : NumberFieldAlgebraMapCondition_6 := by
  intro K F _ _ _ _ _ z
  have _ : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hk : (0 : ℝ) < finrank K F := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, heightEqFinrank_3, ← Module.finrank_mul_finrank ℚ K F]
  push_cast
  rw [mul_comm (finrank ℚ K : ℝ)]
  exact mul_div_mul_left _ _ hk.ne'

end Corollaries

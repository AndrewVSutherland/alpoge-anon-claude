module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.PowerSavingExponent

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

namespace SubalgebraEndNatDegreeCondition

theorem shiftEqNatDegree (f : ℤ[X]) (s : ℤ) : (f.comp (X + C s)).natDegree = f.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem addNeZero_38 {f : ℤ[X]} (hf : f ≠ 0) (s : ℤ) : f.comp (X + C s) ≠ 0 := by
  intro h
  have hl := leadingCoeff_comp (p := f) (q := X + C s) (by rw [natDegree_X_add_C]; exact one_ne_zero)
  rw [h, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at hl
  exact hf (leadingCoeff_eq_zero.mp hl.symm)

end SubalgebraEndNatDegreeCondition

open SubalgebraEndNatDegreeCondition in
theorem unfoldSubalgebraEnd : SubalgebraEndNatDegreeCondition := by
  intro f S
  unfold subalgebraEnd_4
  by_cases hf : f = 0
  · subst hf
    simp only [zero_comp, Finset.prod_const, natDegree_zero, mul_zero]
    exact Nat.le_zero.mp ((natDegree_pow_le).trans (by simp))
  · rw [natDegree_prod _ _ (fun s _ => addNeZero_38 hf s)]
    simp only [shiftEqNatDegree, Finset.sum_const, smul_eq_mul]

end Arithmetic.PolynomialAbcCorollaries

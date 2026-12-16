import P.AbcPolynomialMethod.FieldCountingCorollaries.SzpiroCount

section

namespace ExplicitBounds.CountingFieldsBounds
open CountingFields ExplicitBounds.CountingFieldsBounds.ArithmeticCondition_3

def AllCountsWith (C : ℕ → ℕ) : Prop :=
    UnramifiedOutsideWith C ∧ DiscriminantMultiplicityWith C ∧ NearlyLinearWith C ∧
  MalleUpperWith C ∧ ClassGroupTorsionWith C

theorem powBoundInProof_156 {a b : ℕ} (h : a ≤ b) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : a * x ^ t ≤ b * x ^ t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.rpow_nonneg hx t)

end ExplicitBounds.CountingFieldsBounds

end

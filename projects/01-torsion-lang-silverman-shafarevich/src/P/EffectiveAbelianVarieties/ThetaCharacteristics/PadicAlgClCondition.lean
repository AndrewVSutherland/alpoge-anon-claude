import Mathlib

namespace AlgebraicNumberSetting

open Height
section primeAlgebraicNumbers
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def PadicAlgClCondition_2 : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

variable {k}
end primeAlgebraicNumbers

end AlgebraicNumberSetting

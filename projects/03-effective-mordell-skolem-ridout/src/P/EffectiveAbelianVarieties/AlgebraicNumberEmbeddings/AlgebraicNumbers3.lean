import Mathlib

namespace AlgebraicNumberSetting

open Height
section Jacobian
variable {Ω : Type} [Field Ω]

def submoduleMatrix_2 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

abbrev snocLast := IntermediateField ℚ AlgebraicNumbers

noncomputable abbrev DualCondition (k : snocLast) := submoduleMatrix_2 (k : Set AlgebraicNumbers)

def SubalgebraMatrixCondition {p : ℕ} [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) (q : ℕ) (g : RingAut AlgebraicNumbers) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def PrimeAlgebraicNumbersCondition_5 (m : ℕ) (g : RingAut AlgebraicNumbers) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicNumbers →+* PadicAlgCl p), m < p ∧ SubalgebraMatrixCondition e 1 g

def AlgebraicNumbersCondition_5 {k : snocLast} (N : Subgroup (DualCondition k)) : Prop :=
  ∃ S : Finset AlgebraicNumbers, ∀ g : DualCondition k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end AlgebraicNumberSetting

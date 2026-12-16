import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.MatrixCondition2
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.IsForm
import P.EffectiveAbelianVarieties.RiemannForms.Factorial7

namespace ExplicitAbelianVarieties

variable {β D S : ℕ → ℕ}

theorem addGt_79 (h : ∀ n, NumberFieldAlgebraicNumbersCondition_2 (β n) n fun F => MatrixTraceCondition_2 F.complex (D n).factorial) :
    ComplexFactorialCondition β fun n k => factorialInProof_112 (D n + k + 2 * β n) := by
  intro n k K _ A e g F hb hg hK good B F' χ E E' _ hE hEImpl inv inv' iso
  have d : k.factorial ∣ (D n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (le_add_right le_add_self)
  exact iso.existsMatrixIsUnit_2 F F' (le_add_left (Nat.mul_le_mul_left 2 hg)) ((h n K A e g F hb hg hK good).actionInProof
    (Nat.factorial_dvd_factorial (le_add_right le_self_add))) (hE.actionInProof d) (hEImpl.actionInProof d) inv inv'

theorem existsComputable_3 (hβ : Computable β) (b : ComputableComplexCondition β) : ∃ H, Computable₂ H ∧ ComplexFactorialCondition β H := by
  obtain ⟨D, hD, b⟩ := b
  exact ⟨fun n k => factorialInProof_112 (D n + k + 2 * β n), computableFactorial_13.comp (by fun_prop),
    addGt_79 fun n K _ A e g F hb hg hK good => (b n K A e g F hb hg hK good).1⟩

namespace AckCondition

def factorialInProof_86 (b S k : ℕ) : ℕ := factorialInProof_112 (factorialInProof_30 (S + 16 * b) + k + 2 * b)

theorem factorialGt (s : ∀ n, MatrixCondition_6 (β n) n (S n)) : ComplexFactorialCondition β fun n k => factorialInProof_86 (β n) (S n) k :=
  addGt_79 (D := fun n => factorialInProof_30 (S n + 16 * β n)) fun n K _ A e g F hb hg hK good =>
    ((s n).complexGt le_rfl K A e g F hb hg hK good).1

end AckCondition

end ExplicitAbelianVarieties

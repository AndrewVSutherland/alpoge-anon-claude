module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
namespace MemOfPredEqEtaTheory
open MvPolynomial

def distBound_4 (A B C' D E G : ℚ) : BinaryPolynomial :=
  C A * X 0 ^ 2 + C B * (X 0 * X 1) + C C' * X 1 ^ 2 + C D * X 0 + C E * X 1 + C G

theorem iffFinsuppForallFinTwo (m n : Fin 2 →₀ ℕ) : m = n ↔ m 0 = n 0 ∧ m 1 = n 1 :=
  ⟨by rintro rfl; simp, fun h => Finsupp.ext (Fin.forall_fin_two.2 h)⟩

theorem fEqDistBound (f : BinaryPolynomial) (h : f.totalDegree ≤ 2) :
    ∃ A B C' D E G : ℚ, f = distBound_4 A B C' D E G := by
  refine ⟨f.coeff (Finsupp.single 0 2), f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1),
    f.coeff (Finsupp.single 1 2), f.coeff (Finsupp.single 0 1), f.coeff (Finsupp.single 1 1),
    f.coeff 0, ?_⟩
  have hXY : (X 0 * X 1 : BinaryPolynomial) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X]
  ext m
  obtain ⟨p, q, rfl⟩ : ∃ p q : ℕ, m = Finsupp.single 0 p + Finsupp.single 1 q :=
    ⟨m 0, m 1, by rw [iffFinsuppForallFinTwo]; simp⟩
  simp only [distBound_4, AddMonoidAlgebra.coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, hXY,
    coeff_monomial, iffFinsuppForallFinTwo, Finsupp.single_apply, Finsupp.add_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  simp only [show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide, ite_true, ite_false,
    add_zero, zero_add]
  by_cases hpq : p + q ≤ 2
  · have hp : p ≤ 2 := by omega
    have hq : q ≤ 2 := by omega
    interval_cases p <;> interval_cases q <;> simp_all
  · rw [coeff_eq_zero_of_totalDegree_lt]
    · simp (disch := omega) only [ite_eq_right, mul_zero, add_zero]
    · change _ < Finsupp.degree _
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      simp
      omega

end MemOfPredEqEtaTheory
end Arithmetic.Deduction.BinaryValues

module

public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.ArithmeticLogDiscrCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial NumberField

namespace LogMaxCondition_3

def eeInProof (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem matrixZModEqRange_2 (g : ℤ[X]) :
    matrixZMod_5 g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (eeInProof g.natDegree i) ((g.coeff i : ℤ) : 𝓞 ℚ) := by
  unfold matrixZMod_5
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mul_one]
  congr 1
  · congr 1
    ext j
    fin_cases j
    · simp [eeInProof]
    · simp [eeInProof]
      omega
  · exact mul_one _

theorem coeffIdentity_5 (g : ℤ[X]) (c : Fin 2 →₀ ℕ) :
    (matrixZMod_5 g).coeff c = ((0 : ℤ) : 𝓞 ℚ) ∨ (matrixZMod_5 g).coeff c = ((g.coeff (c 0) : ℤ) : 𝓞 ℚ) := by
  rw [matrixZModEqRange_2, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (c 0)]
  · by_cases h : eeInProof g.natDegree (c 0) = c
    · simp [h]
    · simp [h]
  · intro b _ hb
    split_ifs with h
    · exfalso
      apply hb
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simpa [eeInProof] using this
    · rfl
  · intro h
    have : g.natDegree < c 0 := by simpa using h
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt this]

theorem arithmeticEqLog (z : ℤ) : Arithmetic.modularFormCard.varLocalHeight ((z : 𝓞 ℚ)) = Real.log (max 1 |(z : ℝ)|) := by
  unfold Arithmetic.modularFormCard.varLocalHeight
  have : (((z : 𝓞 ℚ)) : ℚ) = (z : ℚ) := rfl
  rw [this, house_intCast, Int.cast_abs]

end LogMaxCondition_3

open LogMaxCondition_3 in
theorem leTransLogNonneg_2 : LogMaxCondition_3 := by
  intro g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases coeffIdentity_5 g c with h | h <;> rw [h, arithmeticEqLog]
  · simpa using h0
  · exact hB _

end Arithmetic.PolynomialAbcCorollaries

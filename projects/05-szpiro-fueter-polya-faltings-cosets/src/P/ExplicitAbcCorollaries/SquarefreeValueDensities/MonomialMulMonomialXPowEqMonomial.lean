module

public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.NatDegreeCastRingHomCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial NumberField

namespace NumberFieldArithmeticCondition_2

variable {F : Type} [Field F]

def eeInProof (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem rangeIdentity_303 (g : (𝓞 F)[X]) :
    mvPolynomialInProof_186 g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (eeInProof g.natDegree i) (g.coeff i) := by
  unfold mvPolynomialInProof_186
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

theorem coeffIdentity_5 (g : (𝓞 F)[X]) (c : Fin 2 →₀ ℕ) :
    (mvPolynomialInProof_186 g).coeff c = 0 ∨ (mvPolynomialInProof_186 g).coeff c = g.coeff (c 0) := by
  rw [rangeIdentity_303, MvPolynomial.coeff_sum]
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

theorem valueEqZero_33 [NumberField F] : Arithmetic.modularFormCard.varLocalHeight (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [Arithmetic.modularFormCard.varLocalHeight, h]

end NumberFieldArithmeticCondition_2

open NumberFieldArithmeticCondition_2 in
theorem leTransLogNonneg_4 : NumberFieldArithmeticCondition_2 := by
  intro F _ _ g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases coeffIdentity_5 g c with h | h <;> rw [h]
  · rw [valueEqZero_33]
    exact h0
  · exact hB _

end Arithmetic.PolynomialAbcCorollaries

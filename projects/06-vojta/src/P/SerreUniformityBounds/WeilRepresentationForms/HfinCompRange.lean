module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open MvPolynomial UpperHalfPlane

namespace ArithmeticVariantsCondition_94

theorem mulEqEval_6 {d : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsWeightedHomogeneous ![4, 6] d)
    (a : Fin 2 → ℂ) (μ : ℂ) :
    eval (fun i => μ ^ (![4, 6] : Fin 2 → ℕ) i * a i) P = μ ^ d * eval a P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, (![4, 6] : Fin 2 → ℕ) i * m i = d := by
    rw [← hP (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul, mul_comm]
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem aevalModularForm (P : MvPolynomial (Fin 2) ℂ) (x : ℍ × ℂ) :
    aeval ![polynomialMvPolynomial_14 4 ModularForm.E₄, polynomialMvPolynomial_14 6 ModularForm.E₆] P x =
      eval (fun i => (![polynomialMvPolynomial_14 4 ModularForm.E₄, polynomialMvPolynomial_14 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) P := by
  change Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) x (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval, ← coe_aeval_eq_eval]
  rfl

theorem aevalIdentity_715 {w : ℕ} {f : ℍ → ℂ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsWeightedHomogeneous ![4, 6] w)
    (hf : ∀ τ, f τ = eval ![ModularForm.E₄ τ, ModularForm.E₆ τ] P) :
    polynomialMvPolynomial_14 w f = aeval ![polynomialMvPolynomial_14 4 ModularForm.E₄, polynomialMvPolynomial_14 6 ModularForm.E₆] P := by
  funext x
  have hvImpl : (fun i => (![polynomialMvPolynomial_14 4 ModularForm.E₄, polynomialMvPolynomial_14 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) =
      fun i => x.2 ^ (![4, 6] : Fin 2 → ℕ) i * ![ModularForm.E₄ x.1, ModularForm.E₆ x.1] i := by
    funext i
    fin_cases i <;> rfl
  rw [aevalModularForm, hvImpl, mulEqEval_6 hP, polynomialMvPolynomial_14, hf]

end ArithmeticVariantsCondition_94

open ArithmeticVariantsCondition_94 in
theorem hfinCompRange : ArithmeticVariantsCondition_94 := by
  intro hLP hfinComp N ι _ k g hN F hF hinv
  obtain ⟨W, f, hFf⟩ := hfinComp N ι k g hN F hF hinv
  have hFeqImpl : F = ∑ w ∈ Finset.range (W + 1), polynomialMvPolynomial_14 w (f w) := by
    funext x
    rw [hFf x, Finset.sum_apply]
    rfl
  rw [hFeqImpl, ← Matrix.range_cons_cons_empty (polynomialMvPolynomial_14 4 ModularForm.E₄) (polynomialMvPolynomial_14 6 ModularForm.E₆) ![],
    Algebra.adjoin_range_eq_range_aeval]
  refine Subalgebra.sum_mem _ fun w _ => ?_
  obtain ⟨P, hP, hPf⟩ := hLP w (f w)
  exact ⟨P, (aevalIdentity_715 hP hPf).symm⟩

end Arithmetic.Variants.ModularFormHeights

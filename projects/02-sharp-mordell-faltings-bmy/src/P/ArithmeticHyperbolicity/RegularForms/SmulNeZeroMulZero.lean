import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace smulNeZeroMulZero

theorem mvPolynomialIdentity_14 {L : Type} [Field L] {ι : Type} [Fintype ι] (G : MvPolynomial ι L) (e : ℕ)
    (hG : G.IsHomogeneous e) (c : L) (y : ι → L) :
    MvPolynomial.aeval (c • y) G = c ^ e * MvPolynomial.aeval y G := by
  change MvPolynomial.eval (c • y) G = c ^ e * MvPolynomial.eval y G
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hG (MvPolynomial.mem_support_iff.mp hd)
  have hdegImpl : ∑ i, d i = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

end smulNeZeroMulZero

theorem smulNeZeroMulZero : UltrafilterTendstoAtTopRepData := by
  intro L K _ _ _ X y c hc
  refine ⟨fun ⟨hy, h⟩ => ⟨smul_ne_zero hc hy, fun G e hG hX => ?_⟩,
    fun r v ⟨G, H, e, hG, hH, polynomialEval_20, hr, hvImpl⟩ => ?_⟩
  · rw [smulNeZeroMulZero.mvPolynomialIdentity_14 G e hG, h G e hG hX, mul_zero]
  · refine ⟨G, H, e, hG, hH, ?_, hr, ?_⟩
    · rw [smulNeZeroMulZero.mvPolynomialIdentity_14 H e hH]
      exact mul_ne_zero (pow_ne_zero _ hc) polynomialEval_20
    · rw [smulNeZeroMulZero.mvPolynomialIdentity_14 G e hG, smulNeZeroMulZero.mvPolynomialIdentity_14 H e hH, hvImpl,
        mul_div_mul_left _ _ (pow_ne_zero _ hc)]

end Arithmetic.RegularForms

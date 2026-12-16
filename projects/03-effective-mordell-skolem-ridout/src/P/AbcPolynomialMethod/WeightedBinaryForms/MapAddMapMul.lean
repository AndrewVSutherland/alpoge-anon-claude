module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem mvPolynomialIdentity_340 {R : Type*} [CommRing R] (a b δ : ℕ) (f : MvPolynomial (Fin 2) R)
    (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ) :
    (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 f + (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 f =
      (δ : MvPolynomial (Fin 2) R) * f := by
  have key : ∀ m ∈ f.support,
      (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 (monomial m (f.coeff m)) +
        (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 (monomial m (f.coeff m)) =
      (δ : MvPolynomial (Fin 2) R) * monomial m (f.coeff m) := by
    intro m hm
    have hw : Finsupp.weight (Arithmetic.Roth.wt a b) m = δ := hf (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [Arithmetic.Roth.wt, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hw
    rw [mul_assoc, mul_assoc, X_mul_pderiv_monomial, X_mul_pderiv_monomial, nsmul_eq_mul, nsmul_eq_mul, ← hw]
    push_cast
    ring
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl key

theorem mvPolynomialIdentity_47 (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (hΨ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Ψ δ) :
    (a : intermediateFieldFrame p) * X 0 ^ p * pderiv 0 (castRingHomInProof p Ψ) ^ p + (b : intermediateFieldFrame p) * X 1 ^ p * pderiv 1 (castRingHomInProof p Ψ) ^ p =
      (δ : intermediateFieldFrame p) * castRingHomInProof p Ψ ^ p := by
  haveI : CharP (intermediateFieldAlgebraicClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)).injective p
  haveI : CharP (intermediateFieldFrame p) p := charP_of_injective_algebraMap (algebraMap (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p)).injective p
  have hn : ∀ n : ℕ, (n : intermediateFieldFrame p) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hf : (castRingHomInProof p Ψ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ := by
    intro d hd
    apply hΨ
    intro h0
    apply hd
    rw [castRingHomInProof, coeff_map, h0, map_zero]
  calc (a : intermediateFieldFrame p) * X 0 ^ p * pderiv 0 (castRingHomInProof p Ψ) ^ p + (b : intermediateFieldFrame p) * X 1 ^ p * pderiv 1 (castRingHomInProof p Ψ) ^ p
      = ((a : intermediateFieldFrame p) * X 0 * pderiv 0 (castRingHomInProof p Ψ) + (b : intermediateFieldFrame p) * X 1 * pderiv 1 (castRingHomInProof p Ψ)) ^ p := by
        rw [add_pow_char, mul_pow, mul_pow, mul_pow, mul_pow, hn, hn]
    _ = ((δ : intermediateFieldFrame p) * castRingHomInProof p Ψ) ^ p := by rw [mvPolynomialIdentity_340 a b δ _ hf]
    _ = (δ : intermediateFieldFrame p) * castRingHomInProof p Ψ ^ p := by rw [mul_pow, hn]

theorem arithmeticRothEq (p : ℕ) [Fact p.Prime] (i : Fin 2) : lo p (X i) = X (comapIffValuation i 0) := by
  simp [lo]

theorem mapAddMapMul (isWeightedHomogeneous_37 : PrimeMvPolynomialCondition_7) (xMulPderivMonomial : PrimeMvPolynomialCondition_27) : PrimeMvPolynomialCondition_26 := by
  intro p _ a b δ Ψ hΨ
  have hE := congrArg (lo p) (mvPolynomialIdentity_47 p a b δ Ψ hΨ)
  simp only [map_add, map_mul, map_pow, map_natCast, arithmeticRothEq] at hE
  rw [xMulPderivMonomial p Ψ, isWeightedHomogeneous_37 p Ψ]
  simp only [supIdentity, polynomialPderiv, polynomialPderiv_2, arithmeticRoth, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_neg, Polynomial.eval₂_pow, Polynomial.eval₂_natCast, Polynomial.eval₂_C, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_mul, map_pow, map_natCast, arithmeticRothEq]
  constructor
  · linear_combination (-(X (comapIffValuation 1 1) : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent)) * hE
  · linear_combination (-(X (comapIffValuation 0 1) : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent)) * hE

end Arithmetic.Roth.WittDerivationOperator

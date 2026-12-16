import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField IsDedekindDomain

namespace NumberFieldMvPolynomialCondition_19

theorem rangeCoeffIdentity_11 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (c x y : R) : rangeCoeff G (c * x) (c * y) = c ^ q * rangeCoeff G x y := by
  have hptImpl : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    ext i; fin_cases i <;> rfl
  unfold rangeCoeff
  rw [hptImpl, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = q := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem intValuationIff {F : Type} [Field F] [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) {a b a₁ μ : 𝓞 F} (hb : b ≠ 0) (hμ : μ ≠ 0) (h : a₁ * b = μ * a)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.intValuation (rangeCoeff G a₁ μ) < max (v.intValuation a₁) (v.intValuation μ) ^ q ↔
      v.intValuation (rangeCoeff G a b) < max (v.intValuation a) (v.intValuation b) ^ q := by
  have hvalImpl : b ^ q * rangeCoeff G a₁ μ = μ ^ q * rangeCoeff G a b := by
    rw [← rangeCoeffIdentity_11 hG, ← rangeCoeffIdentity_11 hG, mul_comm b a₁, h, mul_comm b μ]
  have e1 : v.intValuation b ^ q * v.intValuation (rangeCoeff G a₁ μ) =
      v.intValuation μ ^ q * v.intValuation (rangeCoeff G a b) := by
    simpa only [map_mul, map_pow] using congrArg v.intValuation hvalImpl
  have e2 : v.intValuation b * max (v.intValuation a₁) (v.intValuation μ) =
      v.intValuation μ * max (v.intValuation a) (v.intValuation b) := by
    rw [← max_mul_mul_left, ← max_mul_mul_left, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm b a₁, h,
      mul_comm b μ]
  have pb : 0 < v.intValuation b ^ q := zero_lt_iff.mpr (pow_ne_zero _ (v.intValuation_ne_zero _ hb))
  have hIntValuationEqZeroLtIff : 0 < v.intValuation μ ^ q := zero_lt_iff.mpr (pow_ne_zero _ (v.intValuation_ne_zero _ hμ))
  rw [← mul_lt_mul_iff_right₀ pb, e1, ← mul_pow, e2, mul_pow, mul_lt_mul_iff_right₀ hIntValuationEqZeroLtIff]

end NumberFieldMvPolynomialCondition_19

theorem unfoldFinsumCongr : NumberFieldMvPolynomialCondition_19 := by
  intro F _ _ q G a b a₁ μ hG hb hμ h
  unfold heightOneSpectrumIntValuation
  congr 1
  refine finsum_congr fun v => ?_
  rw [propext (NumberFieldMvPolynomialCondition_19.intValuationIff hG hb hμ h v)]

end Arithmetic.BinaryForms

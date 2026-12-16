module
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.FrickeFunctions.MvPolynomialIdentity
public import P.EllipticGaloisImages.FrickeFunctions.PowLeOne
public import P.EllipticGaloisImages.FrickeFunctions.MvPolynomialLePow
public import P.EllipticGaloisImages.FrickeFunctions.RBound

@[expose] public section

namespace Corollaries

open scoped NNReal

theorem mapSubMaxLe : ValuationPolynomialCondition := by
  intro K _ v μ₀ e x₀ x Q y he hQ hx hint hdegImpl hy
  set r : ℝ≥0 := ⨆ k, (v (x k - x₀ k) : ℝ≥0) ^ ((1 : ℝ) / e k) with aevalCoeff_6
  have hr1 : r ≤ 1 := powLeOne_6 e _ fun k =>
    (v.map_sub (x k) (x₀ k)).trans (max_le (hx k).2 (hx k).1)
  have ht : ∀ k, v ((x - x₀) k) ≤ r ^ e k := fun k =>
    show v (x k - x₀ k) ≤ r ^ e k from powBoundInProof_867 e he (fun j => v (x j - x₀ j)) k
  have hpmImpl : (Q.map (MvPolynomial.eval x)).Monic := hQ.map _
  have coeffInProof_54 : (Q.map (MvPolynomial.eval x)).natDegree = Q.natDegree := hQ.natDegree_map _
  refine rBound_25 v _ (r ^ μ₀) y hpmImpl (fun i hi => ?_) hy
  rw [Polynomial.coeff_map, coeffInProof_54, ← pow_mul]
  have hsh := mvPolynomialIdentity_259 x₀ (x - x₀) (Q.coeff i)
  rw [sub_add_cancel] at hsh
  rw [← hsh]
  refine mvPolynomialLePow_13 v e _ r (x - x₀) _ hr1 ht (hint i) ?_
  intro m hm
  rw [mul_comm]
  exact hdegImpl i m hm

end Corollaries

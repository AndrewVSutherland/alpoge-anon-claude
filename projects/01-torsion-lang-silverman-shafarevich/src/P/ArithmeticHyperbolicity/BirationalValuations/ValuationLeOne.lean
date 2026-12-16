import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData

namespace Arithmetic.BombieriLang.ToRatAlgHomProdDivDistribTheory

open Arithmetic.V.SchemeSetting

theorem valuationLeOne_24 {k K : Type} [Field k] [Field K] [Algebra k K] {Y : Model k K}
    (Δ : ModelCountSizeEqnData Y) (O : ValuationSubring K) (hk : ∀ a : k, algebraMap k K a ∈ O) {j : Fin Δ.count} {z : K}
    (hz : Δ.GroundMvPolynomialMonicDownData O j z) : O.valuation z ≤ 1 := by
  obtain ⟨b, l, hO, hvImpl, -⟩ := hz
  rw [hvImpl, ValuationSubring.valuation_le_one_iff, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Finset.sum_div]
  refine sum_mem fun m hm => ?_
  have hdegImpl : ∑ i, m i = Δ.deg j := by
    have h := Δ.homogeneous j l (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  rw [← hdegImpl, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc, ← Finset.prod_div_distrib]
  simp_rw [← div_pow]
  exact mul_mem (hk _) (prod_mem fun i _ => pow_mem (hO i) _)

end Arithmetic.BombieriLang.ToRatAlgHomProdDivDistribTheory

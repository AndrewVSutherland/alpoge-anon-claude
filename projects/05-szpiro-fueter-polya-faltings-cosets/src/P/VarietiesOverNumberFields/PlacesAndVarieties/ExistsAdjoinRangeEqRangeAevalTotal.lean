module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition

@[expose] public section
namespace Arithmetic.CompleteVarieties.IsTranscendenceBasisMvPolynomial

variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

theorem powLePowRight {b : ι → K} {e e' : ℕ} {f : K} (h : e ≤ e') (hf : ValuationSubringAlgebraMapCondition_9 k b e f) :
    ValuationSubringAlgebraMapCondition_9 k b e' f := by
  intro O hO B hB hb
  exact (hf O hO B hB hb).trans (pow_le_pow_right₀ hB h)

theorem totalDegreeMvPolynomial_2 (b : ι → K) (Q : MvPolynomial ι k) :
    ValuationSubringAlgebraMapCondition_9 k b Q.totalDegree (MvPolynomial.aeval b Q) := by
  intro O hO B hB hb
  conv_lhs => rw [Q.as_sum, map_sum]
  refine Valuation.map_sum_le _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, Valuation.map_mul, Finsupp.prod, map_prod]
  calc O.valuation (algebraMap k K (Q.coeff m)) * ∏ i ∈ m.support, O.valuation (b i ^ m i)
      ≤ 1 * ∏ i ∈ m.support, B ^ m i := by
        refine mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod fun i _ => ?_)
        rw [Valuation.map_pow]
        exact pow_le_pow_left' (hb i) _
    _ = B ^ (m.sum fun _ e => e) := by rw [one_mul, Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ Q.totalDegree := pow_le_pow_right₀ hB (MvPolynomial.le_totalDegree hm)

theorem existsAdjoinRangeEqRangeAevalTotal {b : ι → K} {f : K} (hf : f ∈ Algebra.adjoin k (Set.range b)) :
    ∃ e, ValuationSubringAlgebraMapCondition_9 k b e f := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨Q, rfl⟩ := hf
  exact ⟨Q.totalDegree, totalDegreeMvPolynomial_2 b Q⟩

end Arithmetic.CompleteVarieties.IsTranscendenceBasisMvPolynomial

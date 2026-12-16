import P.AbcPolynomialMethod.FinalStage.LinearOrderArchPlaceData

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.SymbolBound
open Polynomial

namespace NumberFieldValuationIdentity_2

theorem sumIdentity_353 {d : ℕ} (c : ℚ) (u u' : Fin d → ℚ) :
    (∑ i, C ((c • u + u') i) * X ^ (i : ℕ)) =
      c • (∑ i, C (u i) * X ^ (i : ℕ)) + ∑ i, C (u' i) * X ^ (i : ℕ) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_add, C_mul, add_mul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_eq_C_mul, mul_assoc]

end NumberFieldValuationIdentity_2

theorem arithmeticOne_5 : NumberFieldValuationIdentity_2 := by
  intro F _ _ d x₀ c u u'
  simp only [NumberFieldAbc.FinalStage.valuationIdentity_5]
  rw [NumberFieldValuationIdentity_2.sumIdentity_353, map_add, map_smul, map_add, map_smul, Algebra.smul_def, eq_ratCast]
  ring

end ExplicitBounds.NumberFieldAbc.SymbolBound

module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.PowIdentity
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LogHeightIdentity
public import P.EffectiveFunctionFields.IntegralPointCorollaries.CorollariesIntegral

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic.V AbcStatement Corollaries.Curves

theorem powDistinctFin : NumberFieldCondition_10 := by
  obtain ⟨C, hC, h⟩ := powDistinct_8
  refine ⟨C, hC, fun F _ _ a b x y hy hΔ => ⟨valueNonneg_280 a b x, (h F a b x y hy hΔ).1,
    fun u hu => powIdentity_221 hu a b x, (h F a b x y hy hΔ).2, fun E _ _ f => ?_⟩⟩
  have h := logHeightIdentity_5 f ![x ^ 6, a ^ 3, b ^ 2]
  have hf : f ∘ ![x ^ 6, a ^ 3, b ^ 2] = ![f x ^ 6, f a ^ 3, f b ^ 2] := by
    ext i; fin_cases i <;> simp
  rw [hf] at h
  simp only [logHeightFinrank_2]
  rw [mul_comm (12 : ℝ), mul_comm (12 : ℝ), ← div_div, ← div_div, h]

end Corollaries.Integral

import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

theorem aevalMemS_4 {L : Type} [Field L] (S : Subring L) (p : ℤ[X]) (x : L)
    (hx : x ∈ S) : aeval x p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using S.add_mem hp hq
  | monomial n a _ =>
    simpa using S.mul_mem (intCast_mem S a) (S.pow_mem hx (n + 1))

theorem subfieldClosure_5 : SpecAlgebraicClosureCarrier := by
  intro L _ D O G x y hx hy hG h2 ⟨i, hi, hvImpl⟩
  have hxcl : x ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have hSubfieldIdentity_2 : y ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have hclImpl : ∀ p : ℤ[X], aeval x p ∈ Subfield.closure ({x, y} : Set L) := fun p =>
    aevalMemS_4 (Subfield.closure _).toSubring p x hxcl
  have hint : ∀ p : ℤ[X], O.valuation (aeval x p) ≤ 1 := fun p =>
    (O.valuation_le_one_iff _).2 (aevalMemS_4 O.toSubring p x hx)
  have hvy : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hy1 : O.valuation y ≤ 1 := by
    have : O.valuation y ^ 2 ≤ 1 := by rw [← map_pow, hG]; exact hint G
    exact (pow_le_one_iff two_ne_zero).1 this
  have hDy : 2 * y * D y = aeval x (derivative G) * D x := by
    have := congrArg D hG
    rw [Derivation.leibniz_pow, Derivation.map_aeval] at this
    simp only [smul_eq_mul, nsmul_eq_mul] at this
    norm_num at this
    linear_combination this
  by_cases hDx : D x = 0
  · exact ⟨x, hxcl, by simp [hDx]⟩
  by_cases hc : O.valuation y ≤ O.valuation (aeval x (derivative G))
  · refine ⟨y, hSubfieldIdentity_2, ?_⟩
    have memComplSingletonIff : (2 : L) ≠ 0 := by
      intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
    have e1 : D y / y = aeval x (derivative G) * D x / (2 * (y * y)) := by
      rw [← hDy]; field_simp
    have e2 : 1 / y * D x = D x * y / (y * y) := by field_simp
    simp only [e1, e2, map_div₀, map_mul, h2, one_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left ?_ _
    rw [mul_comm (O.valuation (aeval x (derivative G)))]
    exact mul_le_mul_right hc _
  push Not at hc
  rcases i with _ | _ | _ | i
  · simp only [Function.iterate_zero, id] at hvImpl
    have hCoeffIdentity_8 : O.valuation y = 1 := by
      refine le_antisymm hy1 ?_
      by_contra hlt
      push Not at hlt
      have : O.valuation y ^ 2 < 1 := pow_lt_one' hlt two_ne_zero
      rw [← map_pow, hG, hvImpl] at this
      exact lt_irrefl 1 this
    refine ⟨x, hxcl, ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl; exact hDx (map_zero D)
    have hvx : 0 < O.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
    rw [map_mul, one_div, map_inv₀, hCoeffIdentity_8, inv_one, one_mul, map_div₀, le_div_iff₀ hvx]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at hvImpl
    exact absurd (hc.trans_le hy1) (by rw [hvImpl]; exact lt_irrefl 1)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at hvImpl
    have hCastSuccIdentity : D (aeval x (derivative G)) = aeval x (derivative (derivative G)) * D x := by
      rw [Derivation.map_aeval, smul_eq_mul]
    have hNeInProof : aeval x (derivative (derivative G)) ≠ 0 := by
      intro h'; rw [h', map_zero] at hvImpl; exact zero_ne_one hvImpl
    have hg0 : aeval x (derivative G) ≠ 0 := by
      intro h; apply hDx
      have : aeval x (derivative (derivative G)) * D x = 0 := by rw [← hCastSuccIdentity, h, map_zero]
      exact (mul_eq_zero.1 this).resolve_left hNeInProof
    have hValuationIdentity_4 : 0 < O.valuation (aeval x (derivative G)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)
    refine ⟨aeval x (derivative G), hclImpl _, ?_⟩
    simp only [hCastSuccIdentity, map_div₀, map_mul, hvImpl, one_mul, one_div, map_inv₀]
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_right ((inv_le_inv₀ (zero_lt_iff.2 hvy) hValuationIdentity_4).2 hc.le) _
  · omega

end Arithmetic.MilnorWood.SharpnessExamples

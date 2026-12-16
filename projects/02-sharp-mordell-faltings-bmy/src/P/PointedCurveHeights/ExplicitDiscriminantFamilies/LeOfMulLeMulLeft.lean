import P.PointedCurveHeights.ExplicitDiscriminantFamilies.RootSetDiscr

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic.MilnorWood.CosSinDistCondition
open CoversAndRothBounds

theorem leOfMulLeMulLeft : ArithmeticCondition_485 := by
  rintro hfam d hd ⟨e, rfl⟩
  obtain ⟨B, hB, h⟩ := hfam e (by omega)
  have hB0 : 0 < B := by linarith
  refine ⟨B * (B * 2), fun M => ?_⟩
  obtain ⟨t, f, ht, hm, hdegImpl, -, -, hlowImpl, hupImpl, α, hα, β, hβ, hSubmoduleIdentity_36, hβα⟩ := h (B * M)
  refine ⟨f, hm, hdegImpl, le_of_mul_le_mul_left (ht.trans hlowImpl) hB0, α, hα, β, hβ, hupImpl.trans ?_⟩
  have h1 : ‖α‖ ≤ 2 * ‖α - β‖ := by linarith [norm_sub_norm_le α β]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hSubmoduleIdentity_36.trans (mul_le_mul_of_nonneg_left h1 hB0.le)) hB0.le

end Arithmetic.MilnorWood.CosSinDistCondition

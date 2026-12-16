import P.PointedCurveHeights.RootDifferenceHeights.RothCondition

noncomputable section

namespace Arithmetic.MilnorWood.CoversAndRothBounds

open NumberField Height Module Polynomial

theorem maxHdisc : RothUniformConditionCondition_4 := by
  intro hS hD d ε hε
  obtain ⟨B, hB⟩ := hD d ε hε
  refine ⟨max B 0, fun f hm hdegImpl hdisc α hα β hβ => ?_⟩
  have h1 := (hB f hdegImpl hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  have hIdealMembershipEqDiscr : 1 ≤ idealMembership f.discr := (hS.1 f.discr).1
  have hIdealMembershipEqDiscr_2 : idealMembership f.discr ≤ |(f.discr : ℝ)| := (hS.1 f.discr).2.1 hdisc
  have hDiscrIdentity : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have hexpImpl : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  have depGt_2 : idealMembership f.discr ≤ minDiscr f := by
    unfold minDiscr
    apply le_min hIdealMembershipEqDiscr_2
    have := Real.one_le_rpow hDiscrIdentity hexpImpl
    nlinarith
  have hdb : 0 < minDiscr f := lt_of_lt_of_le (by linarith) depGt_2
  calc ‖α - β‖ ≤ B * minDiscr f * idealMembership f.discr ^ ε := h1
    _ ≤ max B 0 * minDiscr f * idealMembership f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ max B 0 * minDiscr f * minDiscr f ^ ε := by
        gcongr
    _ = max B 0 * minDiscr f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end Arithmetic.MilnorWood.CoversAndRothBounds

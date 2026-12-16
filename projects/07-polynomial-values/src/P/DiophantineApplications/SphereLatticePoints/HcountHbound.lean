module
public import P.DiophantineApplications.SphereLatticePoints.LiftCardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory
open MeasureTheory Arithmetic.V.EffectiveForm

namespace LiftCardConditionCondition_4

theorem logIdentity_229 (G : ℕ → ℕ) (n : ℕ) :
    (28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) + 3) ^ 7 *
        max ((G ⌈1 / ((1 / ((n : ℝ) + 1)) / 2)⌉₊ : ℕ) : ℝ) 0 =
      (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ) := by
  have h1 : 1 / ((1 / ((n : ℝ) + 1)) / 2) = ((2 * n + 2 : ℕ) : ℝ) := by
    push_cast; field_simp
  have h2 : 28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) = 28 * (n + 1) / Real.log 2 := by
    field_simp
  rw [h1, Nat.ceil_natCast, h2, max_eq_left (Nat.cast_nonneg _)]

end LiftCardConditionCondition_4

theorem hcountHbound (hK : IccConditionLogCondition) (hR : CardConditionIccConditionCondition) (hT : IccExpCondition)
    (hC : LogCondition_10) : LiftCardConditionCondition_4 := by
  intro G G' hG hcountImpl n N hN a
  have hbound := hK _ (hR G hcountImpl)
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h := hbound _ hε N hN a
  simp only at h
  rw [LiftCardConditionCondition_4.logIdentity_229] at h
  rw [hT]
  refine h.trans ?_
  unfold arithmeticInProof_128
  gcongr
  exact hC G G' hG n

end Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory

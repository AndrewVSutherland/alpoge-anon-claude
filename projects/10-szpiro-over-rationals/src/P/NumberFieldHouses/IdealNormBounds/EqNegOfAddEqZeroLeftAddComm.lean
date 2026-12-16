import P.NumberFieldHouses.IdealNormBounds.BoundedDegree

namespace Arithmetic.F
open NumberField

theorem abcStatementBound_17 (hL : NumberFieldAlgebraMapCondition) (F : Type) [Field F] [NumberField F] (y : F) :
    AbcStatement.ht (-(-(2 * (y + 1)⁻¹) + 1)) ≤ AbcStatement.ht y + 3 * Real.log 2 := by
  have A := (hL F y).1
  have B := (hL F (y + 1)).2.2.1
  have C := (hL F (y + 1)⁻¹).2.1
  have D := (hL F (2 * (y + 1)⁻¹)).2.2.2.2
  have E := (hL F (-(2 * (y + 1)⁻¹))).1
  have G := (hL F (-(2 * (y + 1)⁻¹) + 1)).2.2.2.2
  linarith

theorem eqNegOfAddEqZeroLeftAddComm : BoundedDegreeCondition_14 := by
  intro hL F _ _ X hX
  have hX1 : X + 1 ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_left h)
  have hAddNeZero_5 : 1 + X ≠ 0 := by rw [add_comm]; exact hX1
  have hlt : 7 * Real.log 2 < 5 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨Y, differentiableOnBall_3⟩ : ∃ Y : F, Y = -(-(2 * (X + 1)⁻¹) + 1) := ⟨_, rfl⟩
  have hY : AbcStatement.ht Y ≤ AbcStatement.ht X + 3 * Real.log 2 := differentiableOnBall_3 ▸ abcStatementBound_17 hL F X
  have hContinuousEqBy : maxLeRange X = -(Y ^ 2) + 1 := by
    rw [differentiableOnBall_3]; simp only [maxLeRange]; field_simp; ring
  have hOneIdentity_12 : Y ^ 2 = -(maxLeRange X) + 1 := by rw [hContinuousEqBy]; ring
  have hHahnSeriesIdentity : Y + 1 = 2 * (X + 1)⁻¹ := by rw [differentiableOnBall_3]; ring
  have hXY : -(-(2 * (Y + 1)⁻¹) + 1) = X := by
    rw [hHahnSeriesIdentity]; field_simp; ring
  have hXLeMax : AbcStatement.ht X ≤ AbcStatement.ht Y + 3 * Real.log 2 := hXY ▸ abcStatementBound_17 hL F Y
  have S := (hL F Y).2.2.2.1
  have U1Impl := (hL F (-(Y ^ 2))).1
  have U2Impl := (hL F (Y ^ 2)).2.2.2.2
  have Vleft := (hL F (-(maxLeRange X))).1
  have Vright := (hL F (maxLeRange X)).2.2.2.2
  rw [← hContinuousEqBy] at U1Impl
  rw [← hOneIdentity_12] at Vleft
  constructor <;> linarith

end Arithmetic.F

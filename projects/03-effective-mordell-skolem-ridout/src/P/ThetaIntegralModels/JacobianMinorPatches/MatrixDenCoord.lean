module
public import P.ThetaIntegralModels.JacobianMinorPatches.FractionRingRedCondition
public import P.ThetaIntegralModels.JacobianMinorPatches.FieldDeriv

public section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open Matrix Arithmetic.CharZeroOpensCondition MinorPatches IsNoetherianRingCharZeroCondition

public theorem matrixDenCoord : MatrixDetCondition_20 := by
  intro R K _ _ _ g F B _ _ _ π hg I
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨v, hvImpl⟩ := π.isUnitDenCoord
  have hX : (Matrix.of fun i a => algebraMapMinor π id (I i) a) =
      (Matrix.of fun b i => π.denCoord.minor (Function.update π.base b (I i))).transpose *
        Matrix.diagonal fun a => Ring.inverse (π.expBound a) := by
    ext i a
    simp [algebraMapMinor, Matrix.mul_diagonal, π.evalIdentity_15]
  have hidImpl := (fieldDeriv _ _ _ _ _ _ π.denCoord π.injective).2.2.2 I π.base
  rw [← hvImpl] at hidImpl
  have hw : ∏ a, Ring.inverse (π.expBound a) = (↑v⁻¹ : B) ^ n := by
    rw [Fin.prod_univ_succ]
    simp [GenData.expBound, arithmeticAbelianHeights_10, ← hvImpl, Ring.inverse_unit]
  rw [hX, det_mul, det_transpose, det_diagonal, hw, ← π.evalIdentity_15]
  have hC : (Matrix.of fun b i => π.denCoord.minor (Function.update π.base b (I i))).det =
      (v : B) ^ n * π.denCoord.minor I := by
    rw [← v.isUnit.mul_left_inj, hidImpl]
    ring
  rw [hC, mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]

end Arithmetic.AbelianHeights.ThetaNullHeight

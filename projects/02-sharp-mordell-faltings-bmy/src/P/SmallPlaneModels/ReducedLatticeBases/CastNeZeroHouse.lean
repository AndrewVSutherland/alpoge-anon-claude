module
public import P.SmallPlaneModels.ReducedLatticeBases.ArithmeticCondition

@[expose] public section

namespace Arithmetic.CurveReduction.MatrixPosDefCondition_2

open NumberField

theorem castNeZeroHouse : NumberFieldCondition_36 := by
  intro K _ _ κ hκ m hm a
  obtain ⟨α, hα⟩ := hκ fun _ => (a : K) / m
  refine ⟨a - m * α, ⟨α, by ring⟩, ?_⟩
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [house]
  refine (pi_norm_le_iff_of_nonempty _).2 fun φ => ?_
  have hb : ((a - m * α : 𝓞 K) : K) = m * ((a : K) / m - α) := by
    push_cast
    field_simp
  rw [canonicalEmbedding.apply_at, hb, map_mul, norm_mul, map_natCast, Complex.norm_natCast,
    ← InfinitePlace.apply]
  exact mul_le_mul_of_nonneg_left (hα _) m.cast_nonneg

end Arithmetic.CurveReduction.MatrixPosDefCondition_2

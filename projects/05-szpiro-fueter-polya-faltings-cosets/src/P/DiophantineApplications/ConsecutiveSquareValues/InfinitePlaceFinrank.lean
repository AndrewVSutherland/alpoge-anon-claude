module
public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition2

@[expose] public section

namespace Corollaries

open NumberField Module AbcStatement Real

theorem infinitePlaceFinrank : NumberFieldLogCondition_33 := by
  intro F _ _ φ x
  set w := InfinitePlace.mk φ
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := F)).ne'
  rw [ht, mul_div_cancel₀ _ hd, NumberField.logHeight₁_eq,
    ← posLog_eq_log_max_one (norm_nonneg _)]
  calc log⁺ ‖φ x‖ = 1 * log⁺ (w x) := by rw [InfinitePlace.apply, one_mul]
    _ ≤ w.mult * log⁺ (w x) :=
      mul_le_mul_of_nonneg_right InfinitePlace.one_le_mult posLog_nonneg
    _ ≤ ∑ v : InfinitePlace F, v.mult * log⁺ (v x) :=
      Finset.single_le_sum (f := fun v : InfinitePlace F ↦ (v.mult : ℝ) * log⁺ (v x))
        (fun v _ ↦ mul_nonneg v.mult.cast_nonneg posLog_nonneg) (Finset.mem_univ w)
    _ ≤ _ := le_add_of_nonneg_right (finsum_nonneg fun _ ↦ posLog_nonneg)

end Corollaries

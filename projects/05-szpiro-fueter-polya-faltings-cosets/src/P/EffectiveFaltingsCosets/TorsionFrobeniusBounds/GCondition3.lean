module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.FinrankLeLog

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module

theorem gCondition_2 : GCondition_7 := by
  intro G G' hJImpl g F E _ _ _ _ V hV
  obtain ⟨inst, hm, c, hc, differentiableOnEqExp⟩ := GCondition_7.finrankLeLog (F := F) V hV
  obtain ⟨hg, realInProof_59, hT⟩ := GCondition_7.powLeLog hJImpl (n := finrank ℚ F) hm hc
  refine ⟨inst, hm.trans hg, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ F] at differentiableOnEqExp
  have hDF : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  calc _ ≤ _ := differentiableOnEqExp
    _ ≤ G' (g + finrank ℚ F) + G' (g + finrank ℚ F) * Real.log |(discr F : ℝ)| :=
        add_le_add (by exact_mod_cast hT) (mul_le_mul_of_nonneg_right (by exact_mod_cast realInProof_59) hDF)
    _ = _ := by ring

end Corollaries.LogCotangent

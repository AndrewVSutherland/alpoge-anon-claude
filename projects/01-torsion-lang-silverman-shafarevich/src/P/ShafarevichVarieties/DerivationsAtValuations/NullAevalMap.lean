import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.RangeEqIdeal
set_option autoImplicit false

noncomputable section
open MeasureTheory Topology MvPolynomial

namespace ProjectiveVarieties

theorem nullAevalMap : CramerGeneratesSolutionsGlobalData → MeasurableSetAnalyticAtCondition → CompletionCondition → SubalgebraIsFractionRingCondition_6 → SubalgebraIsFractionRingCondition_4 := by
  intro _ pairwiseEqInjOn null memSupportIffCoeffSum k L ι _ _ _ _ _ _ B _ z D g fg tb du coeffIffRange
  by_cases g0Impl : g = 0
  · exact ⟨0, fun V Θ _ => by simp [g0Impl]⟩
  obtain ⟨Δ, q, m, u, a, R, hAevalGt, cd, fr⟩ := memSupportIffCoeffSum k L ι B z D g fg tb du coeffIffRange g0Impl
  refine OfRealNormEqEnormOpensMeasurableTheory.rangeEqIdeal z g (aeval z Δ) u a R (fun w => eval w (map (algebraMap k ℂ) Δ)) (fun φ => ?_) (fun W U => pairwiseEqInjOn ι W U _ m) (fun U => null ι U _ fun e =>
    hAevalGt (map_injective _ (algebraMap k ℂ).injective (e.trans (map_zero _).symm))) cd fr
  exact (eval_map _ _ _).trans (comp_aeval_apply z φ Δ).symm

end ProjectiveVarieties

import P.ShafarevichVarieties.HolomorphicMaps.ValuationSubringMatrixConditionData
import P.ShafarevichVarieties.HolomorphicMaps.RangeEqIdeal

namespace ProjectiveVarieties.Hodge
open SmoothHypersurfaces.Hodge

theorem finProdFinEquivPowLePowLeftMap : NormedAddCommGroupInnerProduct_7 → SubmoduleFinrankCondition_8 := fun gp N n r x T A l S u s hT hs => by
  obtain ⟨w, μ, a, b, κ, c, d⟩ := hMap_64.rangeEqIdeal gp finProdFinEquiv x T A l S hT
  have e := pow_le_pow_left₀ (norm_nonneg _) (hs w a) 2
  rw [norm_mul] at e
  rw [norm_mul, b, d]
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (mul_le_mul c e (sq_nonneg _) (by positivity)) (sq_nonneg μ))

end ProjectiveVarieties.Hodge

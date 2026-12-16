import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.ScalarColumnImage
set_option autoImplicit false

theorem CanonicalHeights.P.canonicalHeights_5 : CanonicalHeights.AddSubgroupMatrixCondition_4 := fun _ _ _ k h i => by
  obtain ⟨e, f, n, T, a, b, c, t, p⟩ := CanonicalHeights.P.MatrixLiftCondition.rangeEqIdeal k h i
  exact ⟨_, _, n, b, a, c, by simpa only [t] using p⟩

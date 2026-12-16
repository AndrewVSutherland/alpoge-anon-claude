import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull
import P.ShafarevichVarieties.HarmonicForms.ValueEqZero

set_option autoImplicit false
namespace ProjectiveVarieties.Hodge

theorem hasCompactSupportFiniteDimensional : NormedAddCommGroupNormedSpace_20 := by
  intro n F F' Z _ _ _ _ _ _ _ ν _ φ K f hφ ⟨hK, hf, h0⟩
  have cf : HasCompactSupport f := .intro hK h0
  have := FiniteDimensional.complete ℝ F'
  exact ⟨fun m u hm m0 _ h => SubPairwiseCondition.starIdentity hφ (g := fun y => ‖f y‖) (u := fun y => ‖u y‖) hf.continuous.norm cf.norm hm m0 (fun _ => norm_nonneg _) h,
    fun c ε hc hε => ⟨⟨hK.cthickening, SubPairwiseCondition.algebraMapLocalization hφ hc hf cf, SubPairwiseCondition.valueEqZero_7 h0 hε⟩, fun y => (SubPairwiseCondition.aevalEqPolynomial hφ hc hf cf y).2⟩⟩

end ProjectiveVarieties.Hodge

import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.Chart
set_option autoImplicit false

theorem CanonicalHeights.P.cardMemIdeal : CanonicalHeights.CutOutInWeightRowCondition := by
  intro ι Z _ x β e K ne inj cut cl f
  lift K to Finset Z using f
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.2 (CanonicalHeights.P.CardLeOneOfSubsingletonResultantEqTheory.rangeEqIdeal x β e K inj cut (fun _ h => cl h) ne)

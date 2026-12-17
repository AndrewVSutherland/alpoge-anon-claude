import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.InterpolationDeterminants.SubsemiringClassOfSub
set_option autoImplicit false

theorem CanonicalHeights.P.zariskiClosureAndRationalPointsSubgroup : CanonicalHeights.ValuationSubringCondition_2 := fun _ _ _ _ _ L h =>
  ⟨CanonicalHeights.P.IsAlgebraicSubfieldCondition.mulMembership (L := L) (lw := CanonicalHeights.castGtNeSec L) (fun _ _ _ => rfl) h.ne h.add, fun k m => CanonicalHeights.P.IsAlgebraicSubfieldCondition.elimBound_3 (L := L) (lw := CanonicalHeights.castGtNeSec L) (fun _ _ _ => rfl) h.ne h.add k m⟩

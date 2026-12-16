module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.RangeConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem fieldRangeSubfield : RangeCondition_15 := by
  intro M L _ i ζ hζ x hx
  have hle : subfieldInProof_15 M ≤ i.fieldRange :=
    Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_fieldRange.mpr ⟨ζ, hζ⟩))
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hle hx)
  exact ⟨y, hy⟩

end Arithmetic.AbelianHeights

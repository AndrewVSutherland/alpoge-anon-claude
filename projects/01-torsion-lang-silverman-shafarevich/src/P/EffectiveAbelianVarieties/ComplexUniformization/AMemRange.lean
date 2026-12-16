import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers3

namespace AlgebraicNumberSetting.OverIndepCondition

open Filter Height

theorem aMemRange (k : snocLast) {z : AlgebraicNumbers} (h : ∀ g : DualCondition k, g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end AlgebraicNumberSetting.OverIndepCondition

import P.EffectiveVojtaInequality.TangentFormHeights.DualConditionOrderOneCenters

noncomputable section
namespace Arithmetic.TangentFormHeights.PrimeCharPCondition
open NumberField Height IsWeightedHomogeneousLogHeightTheory

namespace NumberFieldLogHeightCondition_20

def isLeftInProof_6 (κ τ : Type) : {l : κ ⊕ τ // l.isLeft = true} ≃ κ where
  toFun l := l.1.getLeft l.2
  invFun k := ⟨.inl k, rfl⟩
  left_inv := by rintro ⟨(k | t), h⟩ <;> simp_all
  right_inv k := rfl

def isLeftInProof_5 (κ τ : Type) : {l : κ ⊕ τ // l.isLeft = false} ≃ τ where
  toFun l := l.1.getRight (by simpa using l.2)
  invFun t := ⟨.inr t, rfl⟩
  left_inv := by rintro ⟨(k | t), h⟩ <;> simp_all
  right_inv t := rfl

end NumberFieldLogHeightCondition_20

open NumberFieldLogHeightCondition_20 in
theorem logHeightLogHeightCompEquiv : NumberFieldLogHeightCondition_20 := by
  intro κ τ F _ _ _ _ c z Λ
  refine ⟨?_, ?_, ?_⟩
  · rw [logHeightInProof, ← logHeight_comp_equiv (isLeftInProof_6 κ τ) c]
    congr 1
    funext ⟨l, h⟩
    cases l with
    | inl k => rfl
    | inr t => simp at h
  · rw [logHeightInProof, ← logHeight_comp_equiv (isLeftInProof_5 κ τ) z]
    congr 1
    funext ⟨l, h⟩
    cases l with
    | inl k => simp at h
    | inr t => rfl
  · unfold Arithmetic.TangentFormHeights.finitePlaceLog
    refine finsum_congr fun w => ?_
    congr 1
    apply propext
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, l', hl', hw⟩
      cases l' with
      | inl k => simp at hl'
      | inr t' => exact ⟨t, ht, t', rfl, hw⟩
    · rintro ⟨t, ht, t', -, hw⟩
      exact ⟨.inr t, ⟨t, ht, rfl⟩, .inr t', rfl, hw⟩

module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionEtaleCoordinates

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory

namespace CharZeroIntermediateFieldCondition_44

def constantsImpl (K K' : Type) [Field K] [Field K'] [CharZero K'] [Algebra K K'] (u : Derivation ℚ K' K')
    (hK : ∀ f, u (algebraMap K K' f) = 0) : IntermediateField K K' where
  carrier := {a | u a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' f := hK f
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

end CharZeroIntermediateFieldCondition_44

theorem intermediateFieldAdjoin_31 : CharZeroIntermediateFieldCondition_44 := by
  intro K K' ι _ _ _ _ x hx u hK hxu
  have hle : IntermediateField.adjoin K (Set.range x) ≤ CharZeroIntermediateFieldCondition_44.constantsImpl K K' u hK := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hxu i
  ext a
  have ha : a ∈ CharZeroIntermediateFieldCondition_44.constantsImpl K K' u hK := hle (hx ▸ IntermediateField.mem_top)
  exact ha

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory

module
public import P.FaltingsHeightBounds.GoodReduction.IsCompositumAlgebraMap
public import P.FaltingsHeightBounds.GoodReduction.HuHcardIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_10
open Module

theorem arithmeticAbelianHeights_173 : CharZeroFiniteDimensionalCondition_10 := by
  intro L K L₃ K₃ L' K' _ _ _ _ _ _ _ _ _ _ p q j c φ β hK hpq hclImpl hφ hβ hfin
  subst hβ
  obtain ⟨f, hfq, hf⟩ := NumberFieldTopFormModelCondition.huHcardIdentity_3 β c φ
    (isCompositumAlgebraMap p q hK hpq hclImpl) hφ hfin
  exact ⟨f, hfq, hf.1, hf⟩

end Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_10

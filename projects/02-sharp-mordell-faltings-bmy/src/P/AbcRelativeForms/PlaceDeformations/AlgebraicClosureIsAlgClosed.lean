module
public import P.AbcRelativeForms.PlaceDeformations.LinearOrderArchPlaceData

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.SymbolBound
open IntermediateField

theorem algebraicClosureIsAlgClosed : NumberFieldFinrankCondition_150 := by
  intro F _ _ d hd
  have : Nonempty (F →ₐ[ℚ] AlgebraicClosure ℚ) := ⟨IsAlgClosed.lift⟩
  let K := normalClosure ℚ F (AlgebraicClosure ℚ)
  have : NumberField K := ⟨⟩
  have hc : Fintype.card (F →ₐ[ℚ] K) = d :=
    hd ▸ AlgHom.card_of_splits ℚ F K IsNormalClosure.splits
  exact ⟨K, inferInstance, inferInstance, inferInstance, ⟨(Fintype.equivFinOfCardEq hc).symm⟩⟩

end Arithmetic.Variants.Toolkit.SymbolBound

module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open KaehlerDifferential

private def intermediateFieldAdjoin_48 {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    Fin g → IntermediateField.adjoin k (Set.range x) :=
  fun j => ⟨x j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩

private lemma intermediateFieldAdjoin_41 {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    IntermediateField.adjoin k (Set.range (intermediateFieldAdjoin_48 (k := k) x)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

private lemma algebraicIndependent_44 {k K : Type} [Field k] [Field K] [Algebra k K]
    {g : ℕ} {x : Fin g → K} (hx : AlgebraicIndependent k x) :
    AlgebraicIndependent k (intermediateFieldAdjoin_48 (k := k) x) :=
  AlgebraicIndependent.of_comp (IntermediateField.adjoin k (Set.range x)).val hx

theorem intermediateFieldAdjoin_3 : ArithmeticAbelianHeightsCondition_280 := by
  intro hT hS k K _ _ _ g x hx
  obtain ⟨hB, hsep⟩ := hx
  have hE := hT k (IntermediateField.adjoin k (Set.range x)) g (intermediateFieldAdjoin_48 x)
    (algebraicIndependent_44 hB.1) (intermediateFieldAdjoin_41 x)
  exact hS k (IntermediateField.adjoin k (Set.range x)) K g (intermediateFieldAdjoin_48 x) hE.1 hE.2

end Arithmetic.AbelianHeights

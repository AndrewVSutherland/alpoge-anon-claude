import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.AlgebraMapGalCondition
import P.ClassFieldTheory.ArtinReciprocity.SumEqCard

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem surjectiveInProof_19 {Q G : Type*} [CommGroup Q] [Finite Q] [Group G] [Finite G]
    (hab : ∀ a b : G, a * b = b * a) (θ : (G →* ℂˣ) → (Q →* ℂˣ)) (hθ : Function.Injective θ)
    (hcard : Nat.card Q ≤ Nat.card G) : Function.Surjective θ := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  have : Finite (Q →* ℂˣ) := DeductionImpl.ArtinReciprocity.AlgebraMapCondition_5.dualNumberPerm
  have hQ : Nat.card (Q →* ℂˣ) = Nat.card Q := DeductionImpl.ArtinReciprocity.AlgebraMapCondition_5.cardIdentity_61
  have hG : Nat.card (G →* ℂˣ) = Nat.card G := DeductionImpl.ArtinReciprocity.AlgebraMapCondition_5.cardIdentity_61
  have hle : Nat.card (G →* ℂˣ) ≤ Nat.card (Q →* ℂˣ) := Nat.card_le_card_of_injective θ hθ
  exact (hθ.bijective_of_nat_card_le (by omega)).2

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

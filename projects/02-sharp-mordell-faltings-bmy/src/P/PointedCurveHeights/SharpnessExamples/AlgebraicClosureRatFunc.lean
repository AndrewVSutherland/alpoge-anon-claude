import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace algebraicClosureRatFunc_2

theorem adjoinEqTop_27 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (a b : Ω) :
    adjoin k {(⟨a, subset_adjoin k _ (by simp)⟩ : adjoin k ({a, b} : Set Ω)),
      ⟨b, subset_adjoin k _ (by simp)⟩} = ⊤ := by
  apply map_injective (adjoin k ({a, b} : Set Ω)).val
  rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, Set.image_pair]
  rfl

end algebraicClosureRatFunc_2

theorem algebraicClosureRatFunc_2 : ArithmeticCondition_262 := by
  intro k _ G
  let x0 : AlgebraicClosure (RatFunc k) := algebraMap (RatFunc k) _ RatFunc.X
  obtain ⟨y0Impl, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (aeval x0 G) two_pos
  let E := adjoin k ({x0, y0Impl} : Set (AlgebraicClosure (RatFunc k)))
  refine ⟨E, inferInstance, inferInstance, ⟨x0, subset_adjoin k _ (by simp)⟩,
    ⟨y0Impl, subset_adjoin k _ (by simp)⟩, ?_, ?_, algebraicClosureRatFunc_2.adjoinEqTop_27 x0 y0Impl⟩
  · have h1 : Transcendental k x0 :=
      (transcendental_algebraMap_iff (algebraMap (RatFunc k) _).injective).2
        RatFunc.transcendental_X
    exact fun h ↦ h1 ((isAlgebraic_algHom_iff E.val E.val.injective).2 h)
  · apply Subtype.val_injective
    rw [IntermediateField.coe_pow]
    change y0Impl ^ 2 = E.val (aeval _ G)
    rw [← aeval_algHom_apply]
    exact hy0

end Arithmetic.MilnorWood.SharpnessExamples

import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableCondition

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory IsWeightedHomogeneousLogHeightTheory

def TrueCondition_2 : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → ∃ D A, NumberFieldDimCondition_3 g M d k D A

def DimCondition_10 : Prop := ∀ (K : snocLast) (X : OverSpecGrpGaloisData K) (σ : K →+* ℂ),
  ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ Pt X σ), OpensSurjSurjectiveData (U := U) t u

def DimConditionValuationCondition : Prop := DimCondition_10 ∧
  (valuationInProof → DimCondition_3 ∧ TrueCondition_2 ∧ ∀ g d, ComputableNumberFieldCondition_12 fun g' d' => g' = g ∧ d' ≤ d) ∧
    (ComputableCondition → ComputableCondition_33 ∧ (ComputableNumberFieldCondition_12 fun _ _ => True) ∧ ComputableNumberFieldCondition_9)

end ExplicitAbelianVarieties

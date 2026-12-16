import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap
import P.EffectiveAbelianVarieties.ComputableUniformBounds.FoundationsLemmas

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory

def NumberFieldFinrankCondition_37 (g d t : ℕ) : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K), Module.finrank ℚ K ≤ d →
  dim A ≤ g → {P : Pt A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : MatrixMvPolynomialMatrixZeroLocus A | IsOfFinAddOrder P ∧ ∀ s : DualCondition K, s • P = P}.encard ≤ t

def ValuationComputableCondition : Prop := (IsWeightedHomogeneousLogHeightTheory.valuationInProof → ∀ g d, ∃ t, NumberFieldFinrankCondition_37 g d t) ∧
  (IsWeightedHomogeneousLogHeightTheory.ComputableCondition → ∃ t : ℕ → ℕ → ℕ, Computable₂ t ∧ ∀ g d, NumberFieldFinrankCondition_37 g d (t g d))

end ExplicitAbelianVarieties

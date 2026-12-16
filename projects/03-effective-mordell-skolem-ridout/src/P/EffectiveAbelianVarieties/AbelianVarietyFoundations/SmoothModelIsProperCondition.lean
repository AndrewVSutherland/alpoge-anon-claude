module
public import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.IntermediateFieldAlgebraicClosure
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open CategoryTheory AlgebraicGeometry MonObj NumberField Neron Dual

def SurjectiveLocallyQuasiFinite {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety L} (𝒩 : SmoothModel A R) :
    Prop := Surjective 𝒩.hom ∧ ∀ n : ℕ, 0 < n → ∃ f : 𝒩.left ⟶ 𝒩.left, LocallyQuasiFinite f ∧ f ≫ 𝒩.hom = 𝒩.hom ∧
      𝒩.generic ≫ f = (𝟙 A.toOver ^ n).left ≫ 𝒩.generic

def IntermediateFieldAlgebraicClosure_13 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
  (m : TopFormModel K A.functionField A.dim) (𝒩 : SmoothModel A (𝓞 K)), m.Regular →
  SurjectiveLocallyQuasiFinite 𝒩 ∨ IsProper 𝒩.hom → ∀ H, DegreeBelowInProof m (𝒩.multipliersInProof (m.algebraMapCoeff K A.functionField)) H ↔
    Eventually K A.functionField fun L' K' _ _ _ _ _ => DegreeBelowInProof m (smoothMultipliers L' (𝓞 L') (m.algebraMapCoeff L' K')) H

def SmoothModelIsProperCondition (C : ℕ → ℕ → ℕ → ℕ) : Prop := IntermediateFieldAlgebraicClosure_21 C fun K _ _ A m H =>
  ∀ 𝒩 : SmoothModel A (𝓞 K), SurjectiveLocallyQuasiFinite 𝒩 ∨ IsProper 𝒩.hom →
    DegreeBelowInProof m (𝒩.multipliersInProof (m.algebraMapCoeff K A.functionField)) H

end Arithmetic.AbelianHeights.SmoothPlaces

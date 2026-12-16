import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

def CharZeroSchemeCondition_4 (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ],
    φ ≫ f = f' → IsPullbackBlowupSequence φ (R k X' f') (R k X f)

def ResolutionRuleIsStrongResolution_2 : Prop :=
  ∃ R : ResolutionRule.{u},
    IsStrongResolutionRule R ∧ CharZeroSchemeCondition_4 R ∧ IsCompatibleWithFieldExtension R

theorem isCompatibleWithSmoothMorphisms
    {R : ResolutionRule.{u}} (h : CharZeroSchemeCondition_4 R) :
    IsCompatibleWithSmoothMorphisms R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  have : AlgebraicGeometry.Smooth φ := SmoothOfRelativeDimension.smooth r φ
  exact h k X X' f f' φ hφ

theorem strongResolutionOfSingularities_2
    (h : ResolutionRuleIsStrongResolution_2.{u}) :
    StrongResolutionOfSingularitiesCharZero.{u} := by
  obtain ⟨R, hres, hsmImpl, hfieldImpl⟩ := h
  exact ⟨R, hres, isCompatibleWithSmoothMorphisms hsmImpl, hfieldImpl⟩

end FunctorialResolution

end

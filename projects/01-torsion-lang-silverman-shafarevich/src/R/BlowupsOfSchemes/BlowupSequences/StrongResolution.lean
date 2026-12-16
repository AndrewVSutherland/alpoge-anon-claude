import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.ResolutionRuleIsStrongResolution

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

def IsStrongResolution (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    (s : SequenceOfBlowups X) : Prop :=
  AlgebraicGeometry.Smooth (s.lastMap ≫ f) ∧
  AlgebraicGeometry.IsProper s.lastMap ∧
  CategoryTheory.IsIso
    (AlgebraicGeometry.morphismRestrict s.lastMap f.smoothLocus) ∧
  Dense (s.lastMap.base ⁻¹' (f.smoothLocus : Set X)) ∧
  s.CentersLieOver ((smoothLocusComplement f : TopologicalSpace.Closeds X) : Set X) ∧
  IsStrictNormalCrossingsDivisor (reducedInverseImage s.lastMap (smoothLocusComplement f))

theorem isStrongResolutionRule_iff (R : ResolutionRule.{u}) :
    IsStrongResolutionRule R ↔
      ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
        (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
        [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
        IsStrongResolution k X f (R k X f) :=
  Iff.rfl

end FunctorialResolution

end

import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.ControlledTransform
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.StrictTransforms.PowerContainmentAndOrderLocus
import R.ResolutionOfSingularities.StrictTransforms.ControlledTransformOrderBound
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedSequenceTransforms
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

theorem orderAt_level_le (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl)
    (hordImpl : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) (s : T.SequenceOfBlowups_2) :
    ∀ (i : ℕ), i ≤ s.toSequenceOfBlowups.length →
      ∀ x : ↥(s.toSequenceOfBlowups.schemeAt i), orderAt (s.ideal i) x ≤ (T.mult : ℕ∞) := by
  have : CharZero T.base := hT.charZero
  intro i
  induction i with
  | zero =>
      intro _ x
      have : AlgebraicGeometry.IsOpenImmersion s.toSequenceOfBlowups.isoZero.hom := inferInstance
      rw [s.ideal_zero, orderAt_comap_of_isOpenImmersion]
      exact hordImpl _
  | succ n ih =>
      intro hn x
      have hn' : n < s.toSequenceOfBlowups.length := hn
      have hihImpl := ih (le_of_lt hn')
      have hno : AlgebraicGeometry.IsNoetherian (s.toSequenceOfBlowups.schemeAt (n + 1)) :=
        MarkedSequenceOfBlowups.isNoetherian_schemeAt effectiveCartierSupportContainsNoComponent hT s (n + 1) hn
      have : AlgebraicGeometry.IsLocallyNoetherian (s.toSequenceOfBlowups.schemeAt (n + 1)) := inferInstance
      have hsmImpl : AlgebraicGeometry.Smooth (s.projectionToSpec n) :=
        MarkedSequenceOfBlowups.smooth_projectionToSpec effectiveCartierSupportContainsNoComponent hT s n (le_of_lt hn')
      have hsnc : HasStrictNormalCrossingsWith (s.projectionToSpec n) (s.toSequenceOfBlowups.center n) (s.boundary n) := by
        rw [MarkedSequenceOfBlowups.projectionToSpec_eq]
        exact s.center_snc n hn'
      have hle : s.ideal n ≤ s.toSequenceOfBlowups.center n ^ T.mult :=
        le_pow_of_hasStrictNormalCrossingsWith (s.projectionToSpec n) (s.toSequenceOfBlowups.center n) (s.ideal n)
          (s.boundary n) hsnc T.mult (s.center_order n hn')
      have heq : s.ideal (n + 1) =
          controlledTransform_2 (s.toSequenceOfBlowups.transitionMapSucc n) (s.toSequenceOfBlowups.center n)
            (s.ideal n) T.mult (s.toSequenceOfBlowups.isBlowupAlongIdealSheaf_blowupMorphism n hn') hle :=
        eq_controlledTransform_of_mul_eq_comap (s.toSequenceOfBlowups.transitionMapSucc n) (s.toSequenceOfBlowups.center n)
          (s.ideal n) T.mult (s.toSequenceOfBlowups.isBlowupAlongIdealSheaf_blowupMorphism n hn') hle
          (s.ideal (n + 1)) (s.ideal_succ n hn')
      rw [heq]
      exact orderAt_controlledTransform_le_of_forall_le T.base (s.projectionToSpec n)
        (s.toSequenceOfBlowups.transitionMapSucc n) (s.toSequenceOfBlowups.center n) (s.boundary n) hsnc
        (s.toSequenceOfBlowups.isBlowupAlongIdealSheaf_blowupMorphism n hn') (s.ideal n) T.mult hle hihImpl x

end FunctorialResolution

import Mathlib
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothOfIsEmpty
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.ResolutionOfSingularities.StrictTransforms.MaxContactGeometry
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.OrderReduction.IteratedStrictTransformPullback
import R.ResolutionOfSingularities.OrderReduction.MaxContactCoverProperties
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

namespace MaxContactFunctoriality

theorem isPullback_of_orderAtLeastLocus_comap_eq_empty
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u})
    (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : SequenceOfBlowups Y) (hn : n.length = 0)
    (hempty : orderAtLeastLocus (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    IsPullbackBlowupSequence φ n (maxContactPrincipalization hinv A T).toSequenceOfBlowups := by
  have : CharZero T.base := h.valid.charZero
  have : AlgebraicGeometry.Smooth T.objSpec := h.valid.smooth
  refine isPullback_of_length_zero_of_comap_center_eq_top φ n
    (maxContactPrincipalization hinv A T).toSequenceOfBlowups hn ?_
  intro i hi ψ hψ
  refine comap_eq_top_of_notMem_support ψ ((maxContactPrincipalization hinv A T).toSequenceOfBlowups.center i) ?_
  intro y hy
  have hmem : ((maxContactPrincipalization hinv A T).toSequenceOfBlowups.objSpec i).base (ψ.base y)
      ∈ orderAtLeastLocus T.ideal T.mult :=
    OrderReductionCorrectness.xMemCenter T h.valid (maxContactPrincipalization hinv A T) i hi
      (ψ.base y) hy
  have hfy : φ.base y ∈ orderAtLeastLocus T.ideal T.mult := by
    have h1 : φ.base y
        = ((maxContactPrincipalization hinv A T).toSequenceOfBlowups.objSpec i).base (ψ.base y) := by
      rw [← hψ]
      rfl
    rw [h1]
    exact hmem
  have hcs := orderAtLeastLocusEqBase T.base T.objSpec φ T.ideal T.mult
  rw [hempty] at hcs
  have hy2 : y ∈ (∅ : Set ↥Y) := by
    rw [hcs]
    exact hfy
  exact hy2.elim

theorem MaxContactFunctoriality_2
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u})
    (B : PrincipalizationAssignment.{u})
    (rootMaxContactCoverProperties : MaxContactCoverProperties hinv P A) (descentHypotheses : DescentHypotheses hinv P A B)
    (T : MarkedIdealWithBoundary.{u}) (h : OrderReductionHypotheses P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : SequenceOfBlowups Y) (hn : n.length = 0)
    (hempty : orderAtLeastLocus (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    IsPullbackBlowupSequence φ n (maxContactPrincipalization hinv A T).toSequenceOfBlowups :=
  isPullback_of_orderAtLeastLocus_comap_eq_empty hinv P A T h Y φ n hn hempty

end MaxContactFunctoriality

end FunctorialResolution

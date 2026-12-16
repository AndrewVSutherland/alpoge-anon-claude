import Mathlib
import P.EllipticTranscendence.ModularGroupAction.OverLinearEquiv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I.MaxSynthPendingDepthPiPosTheory

open Metric

def DifferentiableOnBallCondition_9 : Prop :=
  ∀ (f : ℂ → ℂ) (K : ℝ), DifferentiableOn ℂ f HsInProof → (∀ u ∈ HsInProof, f (u + 1) = f u) →
    (∀ u ∈ HsInProof, |u.re| ≤ 1 → ‖f u‖ ≤ K) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ ∀ u ∈ HsInProof, g (eeImpl u) = f u

end JInvariantUnlikelyIntersections.I.MaxSynthPendingDepthPiPosTheory

import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.DifferentiableEqMul
import P.ClassFieldTheory.LSeriesContinuation.ExistsFractionalIdeal
import P.ClassFieldTheory.LSeriesContinuation.DifferentiableEqExp2
import P.ClassFieldTheory.LSeriesContinuation.NormBound2

namespace DeductionImpl

theorem normBoundInProof_14 : NumberFieldDifferentiableCondition := by
  intro K _ _ c
  obtain ⟨ξ, hξ, hMulIdentity_24, hnp, -⟩ := LSeriesContinuation.differentiableEqExp c
  exact ⟨⟨ξ, hξ, hMulIdentity_24, hnp⟩, LSeriesContinuation.normBoundInProof_94 c⟩

end DeductionImpl

import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.DifferentiableEqMul
import P.ClassFieldTheory.LSeriesContinuation.ExistsFractionalIdeal
import P.ClassFieldTheory.LSeriesContinuation.DifferentiableEqExp2
import P.ClassFieldTheory.LSeriesContinuation.ExpBound

namespace DeductionImpl

theorem deductionInProof_3 : NumberFieldDifferentiableCondition_4 := by
  intro K _ _ c ξ hξ hMulIdentity_24
  obtain ⟨mvPolynomialInProof_1018, stepCondition_30, hInProof_7, -, -, ⟨C, hC⟩, -⟩ := LSeriesContinuation.differentiableEqExp c
  have h : ξ = mvPolynomialInProof_1018 := LSeriesContinuation.fEqG_12 hξ stepCondition_30 fun s hs ↦ by rw [hMulIdentity_24 s hs, hInProof_7 s hs]
  exact ⟨C, fun s ↦ h ▸ hC s⟩

end DeductionImpl

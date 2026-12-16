import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare

namespace DeductionImpl
namespace Core

open Complex

def ExpCondition_7 (F : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))

noncomputable def sumLePow (F : ℂ → ℂ) (g : ℂ → ℂ) : ℂ :=
  ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ

noncomputable def analyticOrderNatAtInProof (F : ℂ → ℂ) (g : ℂ → ℝ) : ℝ :=
  ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g ρ

noncomputable def coreInProof_35 (x t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t ≤ 2 then (x - 2) * (t - 1) else if t ≤ x then x - t else 0

noncomputable def coreInProof_7 (x : ℝ) (s : ℂ) : ℂ :=
  ∫ t in (1 : ℝ)..x, ((coreInProof_35 x t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)

end Core
end DeductionImpl

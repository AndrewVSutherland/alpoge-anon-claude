import Mathlib
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory

noncomputable section

def IntermediateFieldFiniteDimensional_18 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x : F,
    Real.log ‖(x : ℂ)‖ ≤ (Module.finrank ℚ F : ℝ) * IsogenyEstimates.affineHeightImpl x

def IntermediateFieldFiniteDimensional_14 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ r : ℂ, r ^ 2 ∈ F →
    ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ r ∈ F' ∧ FiniteDimensional ℚ F' ∧
      Module.finrank ℚ F' ≤ 2 * Module.finrank ℚ F

def PeriodPairMatrixCondition_2 : Prop :=
  ∀ (L : PeriodPair) (β : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), JInvariantUnlikelyIntersections.J.SubgroupCondition g → 0 < g.det →
    β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ →
    β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ →
      ∃ w : ℂ, ∀ z : ℂ, β * z ∈ L.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def LogCondition_35 : Prop :=
  ∀ x : ℝ, 1 ≤ x → Real.log (6 * x) ≤ 8 * x ^ ((1 : ℝ) / 4)

end

end JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory

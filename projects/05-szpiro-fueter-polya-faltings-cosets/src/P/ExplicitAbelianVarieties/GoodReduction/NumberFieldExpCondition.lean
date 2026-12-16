import Mathlib.NumberTheory.Height.NumberField
import P.ExplicitAbelianVarieties.ThetaFunctions.ExistsLift

section

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

open NumberField Height Matrix Module

variable {g : ℕ}

noncomputable def expInProof_5 (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) :
    ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def NumberFieldExpCondition_3 (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ (L : intermediateFieldInProof_5) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), expInProof_5 Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

theorem hasFDerivAtIdentity_2 {K : intermediateFieldInProof_5} (X : OverSpecGrpData K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (topologicalKrullDimUnbotD X) → _) (u : _ →+ AdditiveOverSpecCarrier X σ),
      IntermediateFieldOpensSurjSpecData (U := U) t u := by
  obtain ⟨c⟩ := etaleChartSec K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end ExplicitAbelianVarieties

end

module
public import P.EffectiveHeightBounds.LinearRecurrences.CardConditionCondition

public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

private theorem affineHeightEqHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) (hx : x ≠ 0) :
    affineHeight x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight, relativeLogHeight, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem heightIdentity_19 {K : Type} [Field K] [NumberField K] (a : K) :
    formHeightInProof a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have h1 : (Fin.cons 1 ![a] : Fin 2 → K) = ![1, a] := rfl
  have hNeInProof : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  rw [formHeightInProof, formHeight, h1, affineHeightEqHeight _ hNeInProof, Height.logHeight₁_eq_logHeight,
    Height.logHeight_swap]

theorem heightIdentity_3 : NumberFieldFormHeightCondition_10 :=
  ⟨fun _ _ _ a => heightIdentity_19 a, fun _ _ _ _ x hx => affineHeightEqHeight x hx⟩

end Arithmetic.Roth.Subspace

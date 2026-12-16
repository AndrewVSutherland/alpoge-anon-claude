module
public import P.EffectiveVojtaInequality.UltrafilterFrames.Dominates

@[expose] public section

noncomputable section
namespace Arithmetic.V.CharZeroCondition
open NumberField Height

theorem finCasesLogHeight : NumberFieldLogHeightCondition_5 := by
  intro F _ _ M y hy i
  have e : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    funext k
    fin_cases k <;> simp [hy]
  rw [logHeight₁_eq_logHeight, e]
  exact logHeight_comp_le _ y

end Arithmetic.V.CharZeroCondition

import P.VojtaSharpForm.GermDepthBounds.SizeDepthCondition

noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open NumberField Arithmetic.V.SharpForm

theorem expLeExp : NumberFieldMatrixCondition_38 := by
  intro F _ _ s ι N Λ Λ' x Z hΛ hZImpl
  exact ⟨fun w a l => (hZImpl.1 w a l).trans (Real.exp_le_exp.mpr hΛ), hZImpl.2⟩

end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory

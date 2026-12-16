module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem injOnOfComplex : MeasurableSetOfComplexCondition := by
  intro g γ s hs
  have hinj : Set.InjOn (fun z ↦ ↑((γ : GL (Fin 2) ℝ) • ofComplex z) : ℂ → ℂ) (UpperHalfPlane.coe '' s) :=
    .image_of_comp <| by simp
  have main := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (Set.forall_mem_image.mpr fun z _ ↦
      (hasStrictFDerivAt_smul (γ : GL (Fin 2) ℝ) z).hasFDerivAt.hasFDerivWithinAt) hinj
    (fun w ↦ ‖g (ofComplex w)‖ₑ ^ 2)
  have himgImpl : UpperHalfPlane.coe '' ((fun τ ↦ γ • τ) '' s) =
      (fun z ↦ ↑((γ : GL (Fin 2) ℝ) • ofComplex z) : ℂ → ℂ) '' (UpperHalfPlane.coe '' s) := by
    simp [Set.image_image, ModularGroup.sl_moeb]
  unfold ofComplexInProof_3
  rw [himgImpl, main]
  apply setLIntegral_congr_fun hs
  rintro _ ⟨τ, -, rfl⟩
  simp [ModularForm.SL_slash_apply, det_smulFDeriv]
  rw [mul_pow, ← ENNReal.inv_pow, ← pow_mul, mul_comm]

end Corollaries

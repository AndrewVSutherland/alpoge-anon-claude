module
public import P.EllipticGaloisImages.FrickeFunctions.HasDerivAtGtModularForm

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma analyticAtGtModularForm_2 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₄ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₄)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma analyticAtGtModularForm (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₆ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₆)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma analyticAtGtModularForm_3 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.discriminant (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (CuspFormClass.holo CuspForm.discriminant)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma analyticOrderAtEqOne_2 {g : ℂ → ℂ} {x c : ℂ} (hg : AnalyticAt ℂ g x)
    (hd : HasDerivAt g c x) (hc : c ≠ 0) : analyticOrderAt (fun z => g z - g x) x = 1 :=
  hg.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (hd.deriv ▸ hc)

theorem modularFormDiscriminant_5 : AnalyticOrderAtOfComplexCondition := by
  intro τ₀
  have hΔ : ModularForm.discriminant τ₀ ≠ 0 := ModularForm.discriminant_ne_zero τ₀
  have hMulEqMatrix := (analyticAtGtModularForm_3 τ₀).inv (ModularForm.discriminant_ne_zero _)
  have hinv :
      analyticOrderAt (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ (τ₀ : ℂ) = 0 :=
    hMulEqMatrix.analyticOrderAt_eq_zero.2 (by simp [ModularForm.discriminant_ne_zero])
  split_ifs with h0 h1
  · have hMap_7 : ModularForm.E₄ τ₀ = 0 := by
      simpa [modularFormDiscriminant, hΔ] using h0
    have hModularFormEqBy : ModularForm.E₆ τ₀ ≠ 0 := by
      intro h6Impl
      apply hΔ
      rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, hMap_7, h6Impl]
      ring
    have hfunImpl : (fun z : ℂ => modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ₀) =
        (fun z : ℂ => ModularForm.E₄ (ofComplex z)) ^ 3 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h0]
      simp only [sub_zero, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, modularFormDiscriminant, div_eq_mul_inv]
    have h4 : analyticOrderAt (fun z : ℂ => ModularForm.E₄ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := analyticOrderAtEqOne_2 (analyticAtGtModularForm_2 τ₀) (hasDerivAtGtModularForm_2 hMap_7)
        (by simp [hModularFormEqBy, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, hMap_7] using this
    rw [hfunImpl, analyticOrderAt_mul ((analyticAtGtModularForm_2 τ₀).pow 3) hMulEqMatrix,
      analyticOrderAt_pow (analyticAtGtModularForm_2 τ₀), h4, hinv]
    norm_num
  · have hMap_7 : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [modularFormDiscriminant, h])
    have hModularFormEqBy : ModularForm.E₆ τ₀ = 0 := by
      have h := subEqModularForm τ₀
      rw [h1, sub_self, eq_comm, div_eq_zero_iff] at h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (h.resolve_right hΔ)
    have hfunImpl : (fun z : ℂ => modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ₀) =
        (fun z : ℂ => ModularForm.E₆ (ofComplex z)) ^ 2 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h1, subEqModularForm]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, div_eq_mul_inv]
    have h6Impl : analyticOrderAt (fun z : ℂ => ModularForm.E₆ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := analyticOrderAtEqOne_2 (analyticAtGtModularForm τ₀) (hasDerivAtGtModularForm hModularFormEqBy)
        (by simp [hMap_7, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, hModularFormEqBy] using this
    rw [hfunImpl, analyticOrderAt_mul ((analyticAtGtModularForm τ₀).pow 2) hMulEqMatrix,
      analyticOrderAt_pow (analyticAtGtModularForm τ₀), h6Impl, hinv]
    norm_num
  · have hMap_7 : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [modularFormDiscriminant, h])
    have hModularFormEqBy : ModularForm.E₆ τ₀ ≠ 0 := by
      intro h
      apply h1
      have h' := subEqModularForm τ₀
      rw [h] at h'
      simpa [sub_eq_zero] using h'
    have hj : AnalyticAt ℂ (fun z : ℂ => modularFormDiscriminant (ofComplex z)) τ₀ :=
      ((analyticAtGtModularForm_2 τ₀).pow 3).div (analyticAtGtModularForm_3 τ₀)
        (ModularForm.discriminant_ne_zero _)
    have := analyticOrderAtEqOne_2 hj (hasDerivAtGtOfComplex τ₀)
      (by simp [hMap_7, hModularFormEqBy, hΔ, Real.pi_ne_zero, Complex.I_ne_zero])
    simpa [ofComplex_apply] using this

end Corollaries

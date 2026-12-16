module
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology ModularForm
open scoped MatrixGroups Manifold

private theorem hasDerivAtOfComplex {F : ℍ → ℂ} (hF : MDiff F) (τ : ℍ) :
    HasDerivAt (fun z : ℂ => F (ofComplex z))
      (2 * π * Complex.I * Derivative.normalizedDerivOfComplex F τ) τ := by
  have hc : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h := (UpperHalfPlane.mdifferentiableAt_iff.mp (hF τ)).hasDerivAt
  rw [Derivative.normalizedDerivOfComplex, mul_inv_cancel_left₀ hc]
  exact h

theorem subEqModularForm (τ : ℍ) :
    modularFormDiscriminant τ - 1728 = ModularForm.E₆ τ ^ 2 / ModularForm.discriminant τ := by
  have hd := discriminant_ne_zero τ
  rw [modularFormDiscriminant, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd, discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem hasDerivAtGtOfComplex (τ : ℍ) :
    HasDerivAt (fun z : ℂ => modularFormDiscriminant (ofComplex z))
      (-(2 * π * Complex.I) * ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ /
        ModularForm.discriminant τ) τ := by
  have h4 := hasDerivAtOfComplex (F := (E₄ : ℍ → ℂ)) E₄.holo' τ
  have h6Impl := hasDerivAtOfComplex (F := (E₆ : ℍ → ℂ)) E₆.holo' τ
  rw [Derivative.normalizedDerivOfComplex_E₄] at h4
  rw [Derivative.normalizedDerivOfComplex_E₆] at h6Impl
  have hΔ : HasDerivAt (fun z : ℂ => discriminant (ofComplex z)) _ τ :=
    (((h4.pow 3).sub (h6Impl.pow 2)).div_const 1728).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => discriminant_eq_E₄_cube_sub_E₆_sq _)
  have hj := (h4.pow 3).div hΔ (discriminant_ne_zero (ofComplex τ))
  convert hj using 1
  · funext z
    rfl
  have hd := discriminant_ne_zero τ
  simp only [ofComplex_apply, Nat.cast_ofNat, Pi.pow_apply, Pi.smul_apply, Pi.mul_apply,
    Pi.sub_apply, smul_eq_mul,
    Nat.reduceSub, pow_one]
  rw [div_eq_div_iff hd (pow_ne_zero 2 hd), discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem hasDerivAtGtModularForm_2 {τ : ℍ} (h : ModularForm.E₄ τ = 0) :
    HasDerivAt (fun z : ℂ => ModularForm.E₄ (ofComplex z))
      (-(2 * π * Complex.I) * ModularForm.E₆ τ / 3) τ := by
  have h4 := hasDerivAtOfComplex (F := (E₄ : ℍ → ℂ)) E₄.holo' τ
  rw [Derivative.normalizedDerivOfComplex_E₄] at h4
  convert h4 using 1
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, smul_eq_mul, h]
  ring

theorem hasDerivAtGtModularForm {τ : ℍ} (h : ModularForm.E₆ τ = 0) :
    HasDerivAt (fun z : ℂ => ModularForm.E₆ (ofComplex z))
      (-(2 * π * Complex.I) * ModularForm.E₄ τ ^ 2 / 2) τ := by
  have h6Impl := hasDerivAtOfComplex (F := (E₆ : ℍ → ℂ)) E₆.holo' τ
  rw [Derivative.normalizedDerivOfComplex_E₆] at h6Impl
  convert h6Impl using 1
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul, h]
  ring

end Corollaries

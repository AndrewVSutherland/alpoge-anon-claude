import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Space

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff

namespace Arithmetic.Hyperbolic.ConjCLEApplyIntegralMulFderivEqNegTheory

open Arithmetic.Hyperbolic

variable {n : ℕ}

theorem conjIdentity_8 {φ : Space n → ℝ} {A G : Space n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (hasCompactSupportInProof_5 : HasCompactSupport A) (hG : ContDiff ℝ ∞ G) (u : Space n) :
    ∫ y, (endInProof_2 A y u - endInProof_2 (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * (Real.exp (-φ y) : ℂ) =
      -∫ y, A y * conj (fderivInProof_2 G y u) * (Real.exp (-φ y) : ℂ) := by
  set W : Space n → ℂ := fun y => ((Real.exp (-φ y) : ℝ) : ℂ) with hW
  set F : Space n → ℂ := fun y => A y * W y with hF
  set g : Space n → ℂ := fun y => conjCLE (G y) with hg
  have hHasDerivAtEqDifferentiableAt : ∀ y, HasFDerivAt φ (fderiv ℝ φ y) y := fun y =>
    (hφ.differentiable (by simp) y).hasFDerivAt
  have etaleInProof_14 : ∀ y, HasFDerivAt W (ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y))) y := fun y =>
    ofRealCLM.hasFDerivAt.comp y ((hHasDerivAtEqDifferentiableAt y).neg.exp)
  have coeffInProof_56 : ∀ y, HasFDerivAt A (fderiv ℝ A y) y := fun y =>
    (hA.differentiable (by simp) y).hasFDerivAt
  have isHomogeneousInProof_97 : ∀ y, HasFDerivAt F (A y • ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y)) +
      W y • fderiv ℝ A y) y := fun y => (coeffInProof_56 y).mul (etaleInProof_14 y)
  have hgh : ∀ y, HasFDerivAt g ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ G y)) y := fun y =>
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y ((hG.differentiable (by simp) y).hasFDerivAt)
  have hφc : ∀ y v, fderiv ℝ (fun z => (φ z : ℂ)) y v = (fderiv ℝ φ y v : ℂ) := fun y v => by
    have h : HasFDerivAt (fun z => (φ z : ℂ)) (ofRealCLM.comp (fderiv ℝ φ y)) y :=
      ofRealCLM.hasFDerivAt.comp y (hHasDerivAtEqDifferentiableAt y)
    rw [h.fderiv]; rfl
  have hHcoordEachIdentity : ∀ y v, fderiv ℝ F y v = fderiv ℝ A y v * W y - A y * (fderiv ℝ φ y v : ℂ) * W y := by
    intro y v; rw [(isHomogeneousInProof_97 y).fderiv]; simp [hW]; ring
  have torsionPoints : ∀ y v, fderiv ℝ g y v = conj (fderiv ℝ G y v) := by
    intro y v; rw [(hgh y).fderiv]; simp
  have hWEqPolynomial : ContDiff ℝ ∞ W := ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ.neg)
  have finiteDimensionalInProof_43 : ContDiff ℝ ∞ F := hA.mul hWEqPolynomial
  have hgd : ContDiff ℝ ∞ g := (conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hG
  have hFc : HasCompactSupport F := hasCompactSupportInProof_5.mul_right
  have hContinuousEqContinuousFderiv : Continuous (fderiv ℝ F) := finiteDimensionalInProof_43.continuous_fderiv (by simp)
  have hContinuousEqContinuousFderiv_2 : Continuous (fderiv ℝ g) := hgd.continuous_fderiv (by simp)
  have hFderivIdentity_20 : ∀ v, ∫ y, F y * fderiv ℝ g y v = -∫ y, fderiv ℝ F y v * g y := fun v =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((hContinuousEqContinuousFderiv.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right))
      ((finiteDimensionalInProof_43.continuous.mul (hContinuousEqContinuousFderiv_2.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right)
      ((finiteDimensionalInProof_43.continuous.mul hgd.continuous).integrable_of_hasCompactSupport hFc.mul_right)
      (fun x _ => (isHomogeneousInProof_97 x).differentiableAt) (fun x _ => (hgh x).differentiableAt)
  have e1 : ∀ y, (endInProof_2 A y u - endInProof_2 (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (fderiv ℝ F y u * g y - I * (fderiv ℝ F y (I • u) * g y)) / 2 := by
    intro y; simp only [endInProof_2, hφc, hHcoordEachIdentity, hg, hW, conjCLE_apply]; ring
  have e2 : ∀ y, A y * conj (fderivInProof_2 G y u) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (F y * fderiv ℝ g y u - I * (F y * fderiv ℝ g y (I • u))) / 2 := by
    intro y; simp only [fderivInProof_2, torsionPoints, hF, hW, map_div₀, map_add, map_mul, conj_I, map_ofNat]; ring
  have i1Impl : ∀ v, Integrable (fun y => fderiv ℝ F y v * g y) :=  fun v =>
    ((hContinuousEqContinuousFderiv.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right)
  have i2Impl : ∀ v, Integrable (fun y => F y * fderiv ℝ g y v) := fun v =>
    (finiteDimensionalInProof_43.continuous.mul (hContinuousEqContinuousFderiv_2.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right
  simp_rw [e1, e2]
  rw [integral_div, integral_div, integral_sub (i1Impl u) ((i1Impl _).const_mul I),
    integral_sub (i2Impl u) ((i2Impl _).const_mul I), integral_const_mul, integral_const_mul, hFderivIdentity_20, hFderivIdentity_20]
  ring

end Arithmetic.Hyperbolic.ConjCLEApplyIntegralMulFderivEqNegTheory

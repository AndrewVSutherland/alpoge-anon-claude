module

public import Mathlib

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology FourierTransform
open scoped ContDiff SchwartzMap

noncomputable def onePosOneLtTwo : ℝ → ℂ :=
  fun x => (((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) x : ℝ) : ℂ)

theorem contDiffInProof_13 : ContDiff ℝ ∞ onePosOneLtTwo :=
  Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)

theorem hasCompactSupportInProof_2 : HasCompactSupport onePosOneLtTwo :=
  (ContDiffBump.hasCompactSupport _).comp_left Complex.ofReal_zero

theorem continuousInProof_25 : Continuous onePosOneLtTwo :=
  contDiffInProof_13.continuous

theorem oneIdentity_392 : onePosOneLtTwo 0 = 1 := by
  simp [onePosOneLtTwo, ContDiffBump.one_of_mem_closedBall]

noncomputable def toSchwartzMapContDiff : 𝓢(ℝ, ℂ) :=
  hasCompactSupportInProof_2.toSchwartzMap contDiffInProof_13

noncomputable def contDiffBumpInProof_4 : 𝓢(ℝ, ℂ) := 𝓕⁻ toSchwartzMapContDiff

noncomputable def contDiffBumpInProof_2 : 𝓢(ℝ, ℂ) := 𝓕 toSchwartzMapContDiff

noncomputable def contDiffBumpInProof : ℝ → ℂ := 𝓕⁻ onePosOneLtTwo

theorem schwartzMapFourierInvCoeEq : contDiffBumpInProof = ⇑contDiffBumpInProof_4 := by
  rw [contDiffBumpInProof_4, SchwartzMap.fourierInv_coe]
  rfl

theorem expIdentity_132 (u : ℝ) :
    contDiffBumpInProof u = ∫ ξ : ℝ, Complex.exp (2 * π * (u * ξ) * Complex.I) * onePosOneLtTwo ξ := by
  rw [contDiffBumpInProof, Real.fourierInv_eq']
  simp [smul_eq_mul]

theorem integrableInProof_5 : Integrable contDiffBumpInProof := by
  rw [schwartzMapFourierInvCoeEq]
  exact contDiffBumpInProof_4.integrable (μ := volume)

theorem integrableGtNorm_3 :
    Integrable (fun u : ℝ => |u| * ‖contDiffBumpInProof u‖) := by
  rw [schwartzMapFourierInvCoeEq]
  simpa [Real.norm_eq_abs] using contDiffBumpInProof_4.integrable_pow_mul volume 1

theorem integralEqOne : ∫ u : ℝ, contDiffBumpInProof u = 1 := by
  have h1 : Integrable onePosOneLtTwo := toSchwartzMapContDiff.integrable
  have h2 : Integrable (𝓕 onePosOneLtTwo) := contDiffBumpInProof_2.integrable (μ := volume)
  have h3 := congrFun (continuousInProof_25.fourier_fourierInv_eq h1 h2) 0
  rw [Real.fourier_eq] at h3
  simpa [contDiffBumpInProof, oneIdentity_392] using h3

end ZeroFreeHalfPlane

import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleCharZeroCondition
import P.EllipticTranscendence.IsogenyEstimates.SubmodulePointSubmodule

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimates.C.ZeroNsmulMaxSynthPendingDepthTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {submoduleInProof : Type} [Field submoduleInProof] [DecidableEq submoduleInProof]

def distGt (e w r : submoduleInProof) : submoduleInProof := (2 * (1 + e * r) * (r + 1) + 4 * w * r) / (1 - e * r) ^ 2

def matrixZMod {l : submoduleInProof} (T : (weierstrassCurveSubmodule l).toAffine.Point) (j : ℕ) : submoduleInProof := pointSubmodule T * (pointSubmodule (j • T))⁻¹

theorem matrixZModEqRange {l : submoduleInProof} (T : (weierstrassCurveSubmodule l).toAffine.Point) : matrixZMod T 0 = 0 := by
  simp [matrixZMod, XEqIffSlopeOfYNeTheory.pointSubmoduleEqZero]

theorem matrixZModEqOne_2 {l : submoduleInProof} (T : (weierstrassCurveSubmodule l).toAffine.Point) (h : pointSubmodule T ≠ 0) : matrixZMod T 1 = 1 := by
  simp [matrixZMod, h]

theorem matrixZModEqZero {l : submoduleInProof} (T : (weierstrassCurveSubmodule l).toAffine.Point) (j : ℕ) (h : j • T = 0) :
    matrixZMod T j = 0 := by
  simp [matrixZMod, h, XEqIffSlopeOfYNeTheory.pointSubmoduleEqZero]

theorem pointSubmoduleDistinct_2 [CharZero submoduleInProof] (l : submoduleInProof) (hl : l ≠ 0) (hl1Impl : l ≠ 1) (S T : (weierstrassCurveSubmodule l).toAffine.Point)
    (hT : T ≠ 0) (hxTImpl : pointSubmodule T ≠ 0) (hS : S ≠ 0 → pointSubmodule S ≠ 0) (hNeInProof : pointSubmodule S * pointSubmodule T ≠ l) :
    (S + T ≠ 0 → pointSubmodule (S + T) ≠ 0) ∧
      pointSubmodule T * (pointSubmodule (S + T))⁻¹ + pointSubmodule T * (pointSubmodule (S - T))⁻¹ =
        distGt (l * (pointSubmodule T)⁻¹ ^ 2) (arrIdentity l * (pointSubmodule T)⁻¹) (pointSubmodule T * (pointSubmodule S)⁻¹) := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [zero_add, zero_sub, XEqIffSlopeOfYNeTheory.pointSubmoduleIdentity_6, XEqIffSlopeOfYNeTheory.pointSubmoduleEqZero, inv_zero, mul_zero]
    refine ⟨fun _ => hxTImpl, ?_⟩
    rw [mul_inv_cancel₀ hxTImpl]
    unfold distGt
    norm_num
  · have hxS := hS hS0
    obtain ⟨h1, -, hp⟩ := submodulePointSubmodule_2 submoduleInProof l hl hl1Impl S T hS0 hT hNeInProof
    refine ⟨h1, ?_⟩
    have hne' : pointSubmodule S * pointSubmodule T - l ≠ 0 := sub_ne_zero.mpr hNeInProof
    have hc : (pointSubmodule S * pointSubmodule T - l) ^ 2 ≠ 0 := pow_ne_zero 2 hne'
    have hsum : (pointSubmodule S * pointSubmodule T - l) ^ 2 * ((pointSubmodule (S + T))⁻¹ + (pointSubmodule (S - T))⁻¹) =
        2 * (pointSubmodule S + pointSubmodule T) * (pointSubmodule S * pointSubmodule T + l) + 4 * arrIdentity l * pointSubmodule S * pointSubmodule T := by
      have h := congrArg (fun p => Polynomial.coeff p 1) hp
      rw [XEqIffSlopeOfYNeTheory.distBound_4] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_C] at h
      norm_num at h
      first | linear_combination h | linear_combination -h
    have hr : (pointSubmodule (S + T))⁻¹ + (pointSubmodule (S - T))⁻¹ =
        (2 * (pointSubmodule S + pointSubmodule T) * (pointSubmodule S * pointSubmodule T + l) + 4 * arrIdentity l * pointSubmodule S * pointSubmodule T) /
          (pointSubmodule S * pointSubmodule T - l) ^ 2 := by
      rw [eq_div_iff hc]; linear_combination hsum
    rw [← mul_add, hr]
    have key : 1 - l * (pointSubmodule T)⁻¹ ^ 2 * (pointSubmodule T * (pointSubmodule S)⁻¹) = (pointSubmodule S * pointSubmodule T - l) / (pointSubmodule S * pointSubmodule T) := by
      field_simp
      try ring
    unfold distGt
    rw [key]
    field_simp
    try ring

end

end IsogenyEstimates.C.ZeroNsmulMaxSynthPendingDepthTheory

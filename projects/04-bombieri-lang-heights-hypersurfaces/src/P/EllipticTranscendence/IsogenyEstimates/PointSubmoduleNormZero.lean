import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleCharZeroCondition
import P.EllipticTranscendence.IsogenyEstimates.SubmodulePointSubmodule
import P.EllipticTranscendence.IsogenyEstimates.MatrixZMod

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimates.C.ZeroNsmulMaxSynthPendingDepthTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem normEqPow_12 (j : ℕ) : ‖((j : ℂ)) ^ 2‖ = (j : ℝ) ^ 2 := by
  rw [norm_pow, Complex.norm_natCast]

theorem distGtLeMul (e w r : ℂ) (t R : ℝ) (hR : 2 ≤ R) (ht : 0 ≤ t) (hr : ‖r‖ ≤ R)
    (he : ‖e‖ ≤ t ^ 2) (hw : ‖w‖ ≤ 2 * t) (normAddLe : 15 * (t * R) ≤ 2) :
    ‖distGt e w r - 2 * (1 + r)‖ ≤ 15 * R * t := by
  have hR0Impl : 0 ≤ R := by linarith
  have hMulEqMulNonneg_27 : 0 ≤ t * R := mul_nonneg ht hR0Impl
  have hq : ‖e * r‖ ≤ t ^ 2 * R := by
    rw [norm_mul]; exact mul_le_mul he hr (norm_nonneg _) (by positivity)
  have ht1Impl : t ≤ 1 / 15 := by nlinarith
  have hq2Impl : t ^ 2 * R ≤ 2 / 225 := by nlinarith
  have hq' : ‖e * r‖ ≤ 2 / 225 := hq.trans hq2Impl
  have hChartEqIdeal : (9 / 10 : ℝ) ≤ ‖1 - e * r‖ := by
    have := norm_sub_norm_le (1 : ℂ) (e * r)
    rw [norm_one] at this; linarith
  have hNeInProof : 1 - e * r ≠ 0 := by
    intro h; rw [h, norm_zero] at hChartEqIdeal; norm_num at hChartEqIdeal
  have eq : distGt e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold distGt; field_simp; ring
  have hqqImpl : ‖3 * (e * r) - (e * r) ^ 2‖ ≤ 4 * (t ^ 2 * R) := by
    calc ‖3 * (e * r) - (e * r) ^ 2‖ ≤ ‖3 * (e * r)‖ + ‖(e * r) ^ 2‖ := norm_sub_le _ _
      _ = 3 * ‖e * r‖ + ‖e * r‖ ^ 2 := by rw [norm_mul, norm_pow]; norm_num
      _ ≤ 4 * (t ^ 2 * R) := by nlinarith [norm_nonneg (e * r)]
  have h1r : ‖1 + r‖ ≤ 1 + R := by
    calc ‖1 + r‖ ≤ ‖(1 : ℂ)‖ + ‖r‖ := norm_add_le _ _
      _ ≤ 1 + R := by rw [norm_one]; linarith
  have hN1 : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ ≤ 2 * (1 + R) * (4 * (t ^ 2 * R)) := by
    rw [norm_mul, norm_mul]
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left h1r (by norm_num)) hqqImpl (norm_nonneg _)
      (by positivity)
  have hN2 : ‖4 * w * r‖ ≤ 4 * (2 * t) * R := by
    rw [norm_mul, norm_mul]
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hr (norm_nonneg _)
      (by positivity)
  have finsuppSingle_53 : 2 * (1 + R) * (4 * (t ^ 2 * R)) ≤ 8 / 5 * (t * R) := by
    have h1 : t * (1 + R) ≤ 1 / 5 := by nlinarith
    nlinarith
  have hN : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r‖ ≤ 48 / 5 * (t * R) := by
    calc _ ≤ ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ + ‖4 * w * r‖ := norm_add_le _ _
      _ ≤ 48 / 5 * (t * R) := by linarith
  rw [eq, norm_div, norm_pow]
  have hd : (81 / 100 : ℝ) ≤ ‖1 - e * r‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem pointSubmoduleNeMatrixZMod (l : ℂ) (hl : l ≠ 0) (hl1Impl : l ≠ 1) (T : (weierstrassCurveSubmodule l).toAffine.Point) (hT : T ≠ 0)
    (hxTImpl : pointSubmodule T ≠ 0) (n : ℕ) (η : ℝ) (hValueNonneg_21 : 0 ≤ η) (hK : 30 * (n : ℝ) ^ 2 * η ≤ 2)
    (he : ‖l * (pointSubmodule T)⁻¹ ^ 2‖ ≤ η ^ 2) (hw : ‖arrIdentity l * (pointSubmodule T)⁻¹‖ ≤ 2 * η) (i : ℕ)
    (hi : i + 1 ≤ n) :
    (2 * ‖matrixZMod T i - (i : ℂ) ^ 2‖ ≤ (i : ℝ) * ((i : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        (i • T ≠ 0 → pointSubmodule (i • T) ≠ 0)) ∧
      (2 * ‖matrixZMod T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2‖ ≤
          ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        ((i + 1) • T ≠ 0 → pointSubmodule ((i + 1) • T) ≠ 0)) ∧
      ‖(matrixZMod T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2) - (matrixZMod T i - (i : ℂ) ^ 2)‖ ≤
        (i : ℝ) * (30 * (n : ℝ) ^ 2 * η) := by
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using hxTImpl⟩, ?_⟩
    · rw [matrixZModEqRange]; simp
    · rw [zero_add, matrixZModEqOne_2 T hxTImpl]; simp
    · rw [zero_add, matrixZModEqOne_2 T hxTImpl, matrixZModEqRange]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨hk1Impl, hNormAddLe⟩, hd⟩ := ih (by omega)
    have hn1 : ((k + 1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    have c1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have c2 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [c2] at hn1
    rw [c1] at hk1Impl
    have hK0 : 0 ≤ 30 * (n : ℝ) ^ 2 * η := by positivity
    have hR : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hrn : ‖matrixZMod T (k + 1)‖ ≤ 2 * (n : ℝ) ^ 2 := by
      have h1 : ‖matrixZMod T (k + 1)‖ ≤
          ‖matrixZMod T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ + ‖((k + 1 : ℕ) : ℂ) ^ 2‖ := by
        calc ‖matrixZMod T (k + 1)‖ = ‖(matrixZMod T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) + ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
              rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      rw [normEqPow_12, c1] at h1
      nlinarith [norm_nonneg (matrixZMod T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)]
    have hNeInProof : pointSubmodule ((k + 1) • T) * pointSubmodule T ≠ l := by
      intro h
      by_cases hx : pointSubmodule ((k + 1) • T) = 0
      · rw [hx, zero_mul] at h; exact hl h.symm
      · have h1 : l * (pointSubmodule T)⁻¹ ^ 2 * matrixZMod T (k + 1) = 1 := by
          unfold matrixZMod
          have e : l * (pointSubmodule T)⁻¹ ^ 2 * (pointSubmodule T * (pointSubmodule ((k + 1) • T))⁻¹) =
              l / (pointSubmodule ((k + 1) • T) * pointSubmodule T) := by
            field_simp
            try ring
          rw [e, div_eq_one_iff_eq (mul_ne_zero hx hxTImpl)]
          exact h.symm
        have hlt : ‖l * (pointSubmodule T)⁻¹ ^ 2 * matrixZMod T (k + 1)‖ < 1 := by
          rw [norm_mul]
          calc _ ≤ η ^ 2 * (2 * (n : ℝ) ^ 2) := mul_le_mul he hrn (norm_nonneg _) (by positivity)
            _ < 1 := by nlinarith
        rw [h1, norm_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := pointSubmoduleDistinct_2 l hl hl1Impl ((k + 1) • T) T hT hxTImpl hNormAddLe hNeInProof
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have e0Impl : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have hrec' : matrixZMod T (k + 1 + 1) + matrixZMod T k =
        distGt (l * (pointSubmodule T)⁻¹ ^ 2) (arrIdentity l * (pointSubmodule T)⁻¹) (matrixZMod T (k + 1)) := by
      unfold matrixZMod; rw [e2, e0Impl]; exact hrec
    have hE := distGtLeMul (l * (pointSubmodule T)⁻¹ ^ 2) (arrIdentity l * (pointSubmodule T)⁻¹) (matrixZMod T (k + 1)) η (2 * (n : ℝ) ^ 2)
      hR hValueNonneg_21 hrn he hw (by nlinarith)
    have key : (matrixZMod T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (matrixZMod T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) =
        ((matrixZMod T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) - (matrixZMod T k - (k : ℂ) ^ 2)) +
          (distGt (l * (pointSubmodule T)⁻¹ ^ 2) (arrIdentity l * (pointSubmodule T)⁻¹) (matrixZMod T (k + 1)) - 2 * (1 + matrixZMod T (k + 1))) := by
      rw [← hrec']; push_cast; ring
    have hdiff : ‖(matrixZMod T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
        (matrixZMod T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ ≤ ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by
      rw [key]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ (k : ℝ) * (30 * (n : ℝ) ^ 2 * η) + 15 * (2 * (n : ℝ) ^ 2) * η := add_le_add hd hE
        _ = ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by ring
    have htriImpl : ‖matrixZMod T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2‖ ≤
        ‖(matrixZMod T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (matrixZMod T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ +
          ‖matrixZMod T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
      calc _ = ‖((matrixZMod T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
            (matrixZMod T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)) + (matrixZMod T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ := by
              rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    refine ⟨⟨?_, hNormAddLe⟩, ⟨?_, by rw [e2]; exact nz⟩, ?_⟩
    · rw [c1]; exact hk1Impl
    · rw [c2]; nlinarith
    · rw [c1]; exact hdiff

end

end IsogenyEstimates.C.ZeroNsmulMaxSynthPendingDepthTheory

namespace IsogenyEstimates.C

open WeierstrassCurve.Affine

theorem pointSubmoduleNormZero : ToAffinePointCondition_3 := by
  intro l hl hl1Impl T n hn hLogBound_39 hT
  by_cases hxTImpl : pointSubmodule T = 0
  · rw [hxTImpl, norm_zero]; positivity
  by_contra hcon
  have hcon' : 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ < ‖pointSubmodule T‖ := lt_of_not_ge hcon
  have hm1 : (1 : ℝ) ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  have hx0 : 0 < ‖pointSubmodule T‖ := norm_pos_iff.mpr hxTImpl
  have hu : ‖(pointSubmodule T)⁻¹‖ = ‖pointSubmodule T‖⁻¹ := norm_inv _
  have hu0 : 0 ≤ ‖(pointSubmodule T)⁻¹‖ := norm_nonneg _
  have hValueNonneg_21 : 0 ≤ max 1 ‖l‖ * ‖(pointSubmodule T)⁻¹‖ := by positivity
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(pointSubmodule T)⁻¹‖) ≤ 2 := by
    have e : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(pointSubmodule T)⁻¹‖) = (30 * (n : ℝ) ^ 2 * max 1 ‖l‖) / ‖pointSubmodule T‖ := by
      rw [hu]; field_simp
    rw [e, div_le_iff₀ hx0]
    nlinarith
  have he : ‖l * (pointSubmodule T)⁻¹ ^ 2‖ ≤ (max 1 ‖l‖ * ‖(pointSubmodule T)⁻¹‖) ^ 2 := by
    rw [norm_mul, norm_pow, mul_pow]
    have h1 : ‖l‖ ≤ max 1 ‖l‖ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hw : ‖arrIdentity l * (pointSubmodule T)⁻¹‖ ≤ 2 * (max 1 ‖l‖ * ‖(pointSubmodule T)⁻¹‖) := by
    rw [norm_mul, arrIdentity, norm_neg]
    have h1 : ‖1 + l‖ ≤ 2 * max 1 ‖l‖ := by
      calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
        _ ≤ 2 * max 1 ‖l‖ := by rw [norm_one]; linarith
    calc ‖1 + l‖ * ‖(pointSubmodule T)⁻¹‖ ≤ 2 * max 1 ‖l‖ * ‖(pointSubmodule T)⁻¹‖ := mul_le_mul_of_nonneg_right h1 hu0
      _ = _ := by ring
  obtain ⟨-, ⟨h, -⟩, -⟩ := ZeroNsmulMaxSynthPendingDepthTheory.pointSubmoduleNeMatrixZMod l hl hl1Impl T hT hxTImpl n _ hValueNonneg_21 hK he hw (n - 1) (by omega)
  rw [Nat.sub_add_cancel hn, ZeroNsmulMaxSynthPendingDepthTheory.matrixZModEqZero T n hLogBound_39, zero_sub, norm_neg,
    ZeroNsmulMaxSynthPendingDepthTheory.normEqPow_12] at h
  have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hK hnn
  nlinarith

end IsogenyEstimates.C

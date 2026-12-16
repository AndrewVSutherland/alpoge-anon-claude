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

variable {submoduleInProof : Type} [Field submoduleInProof] [DecidableEq submoduleInProof]
variable {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]

theorem submoduleLeOne_2 (v : Valuation submoduleInProof Γ₀) (n : ℕ) : v (n : submoduleInProof) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ]; exact v.map_add_le ih (le_of_eq v.map_one)

theorem valuationDistinct_13 (v : Valuation submoduleInProof Γ₀) (e w r : submoduleInProof) (η : Γ₀) (hη : η < 1) (he : v e ≤ η)
    (hw : v w ≤ η) (hr : v r ≤ 1) : v (distGt e w r - 2 * (1 + r)) ≤ η := by
  have hPowIdentity_355 : v (e * r) ≤ η := by
    rw [v.map_mul]
    calc v e * v r ≤ η * 1 := mul_le_mul' he hr
      _ = η := mul_one η
  have torsionPoints_2 : v (e * r) < 1 := lt_of_le_of_lt hPowIdentity_355 hη
  have h1 : v (1 - e * r) = 1 := v.map_one_sub_of_lt torsionPoints_2
  have hNeInProof : 1 - e * r ≠ 0 := by
    intro h; rw [h, v.map_zero] at h1; exact zero_ne_one h1
  have eq : distGt e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold distGt; field_simp; ring
  rw [eq, map_div₀, map_pow, h1, one_pow, div_one]
  have h1r : v (1 + r) ≤ 1 := v.map_add_le (le_of_eq v.map_one) hr
  have h2 : v (2 : submoduleInProof) ≤ 1 := by exact_mod_cast submoduleLeOne_2 v 2
  have h3 : v (3 : submoduleInProof) ≤ 1 := by exact_mod_cast submoduleLeOne_2 v 3
  have h4 : v (4 : submoduleInProof) ≤ 1 := by exact_mod_cast submoduleLeOne_2 v 4
  have hq : v (3 * (e * r) - (e * r) ^ 2) ≤ η := by
    apply v.map_sub_le
    · rw [v.map_mul]
      calc v 3 * v (e * r) ≤ 1 * η := mul_le_mul' h3 hPowIdentity_355
        _ = η := one_mul η
    · rw [map_pow, sq]
      calc v (e * r) * v (e * r) ≤ 1 * η := mul_le_mul' torsionPoints_2.le hPowIdentity_355
        _ = η := one_mul η
  apply v.map_add_le
  · rw [v.map_mul, v.map_mul]
    calc v 2 * v (1 + r) * v (3 * (e * r) - (e * r) ^ 2) ≤ 1 * 1 * η :=
          mul_le_mul' (mul_le_mul' h2 h1r) hq
      _ = η := by rw [one_mul, one_mul]
  · rw [v.map_mul, v.map_mul]
    calc v 4 * v w * v r ≤ 1 * η * 1 := mul_le_mul' (mul_le_mul' h4 hw) hr
      _ = η := by rw [one_mul, mul_one]

theorem pointSubmoduleDistinct_5 [CharZero submoduleInProof] (v : Valuation submoduleInProof Γ₀) (l : submoduleInProof) (hl : l ≠ 0) (hl1Impl : l ≠ 1)
    (T : (weierstrassCurveSubmodule l).toAffine.Point) (hT : T ≠ 0) (hxTImpl : pointSubmodule T ≠ 0) (η : Γ₀) (hη : η < 1)
    (he : v (l * (pointSubmodule T)⁻¹ ^ 2) ≤ η) (hw : v (arrIdentity l * (pointSubmodule T)⁻¹) ≤ η) (i : ℕ) :
    (v (matrixZMod T i - (i : submoduleInProof) ^ 2) ≤ η ∧ (i • T ≠ 0 → pointSubmodule (i • T) ≠ 0)) ∧
      (v (matrixZMod T (i + 1) - ((i + 1 : ℕ) : submoduleInProof) ^ 2) ≤ η ∧
        ((i + 1) • T ≠ 0 → pointSubmodule ((i + 1) • T) ≠ 0)) := by
  have h2 : v (2 : submoduleInProof) ≤ 1 := by exact_mod_cast submoduleLeOne_2 v 2
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using hxTImpl⟩⟩
    · rw [matrixZModEqRange]; simp
    · rw [zero_add, matrixZModEqOne_2 T hxTImpl]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨hk1Impl, hNormAddLe⟩⟩ := ih
    refine ⟨⟨hk1Impl, hNormAddLe⟩, ?_⟩
    have hr1 : v (matrixZMod T (k + 1)) ≤ 1 := by
      have : matrixZMod T (k + 1) = (matrixZMod T (k + 1) - ((k + 1 : ℕ) : submoduleInProof) ^ 2) + ((k + 1 : ℕ) : submoduleInProof) ^ 2 := by
        ring
      rw [this]
      exact v.map_add_le (hk1Impl.trans hη.le) (by rw [map_pow]; exact pow_le_one' (submoduleLeOne_2 v _) 2)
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
        have hlt : v (l * (pointSubmodule T)⁻¹ ^ 2 * matrixZMod T (k + 1)) < 1 := by
          rw [v.map_mul]
          calc _ ≤ η * 1 := mul_le_mul' he hr1
            _ < 1 := by rwa [mul_one]
        rw [h1, v.map_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := pointSubmoduleDistinct_2 l hl hl1Impl ((k + 1) • T) T hT hxTImpl hNormAddLe hNeInProof
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have e0Impl : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have hrec' : matrixZMod T (k + 1 + 1) + matrixZMod T k =
        distGt (l * (pointSubmodule T)⁻¹ ^ 2) (arrIdentity l * (pointSubmodule T)⁻¹) (matrixZMod T (k + 1)) := by
      unfold matrixZMod; rw [e2, e0Impl]; exact hrec
    refine ⟨?_, by rw [e2]; exact nz⟩
    have hE := valuationDistinct_13 v _ _ _ η hη he hw hr1
    have key : matrixZMod T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : submoduleInProof) ^ 2 =
        (distGt (l * (pointSubmodule T)⁻¹ ^ 2) (arrIdentity l * (pointSubmodule T)⁻¹) (matrixZMod T (k + 1)) - 2 * (1 + matrixZMod T (k + 1))) +
          (2 * (matrixZMod T (k + 1) - ((k + 1 : ℕ) : submoduleInProof) ^ 2) - (matrixZMod T k - (k : submoduleInProof) ^ 2)) := by
      rw [← hrec']; push_cast; ring
    rw [key]
    apply v.map_add_le hE
    apply v.map_sub_le _ hk
    rw [v.map_mul]
    calc v 2 * _ ≤ 1 * η := mul_le_mul' h2 hk1Impl
      _ = η := one_mul η

end

end IsogenyEstimates.C.ZeroNsmulMaxSynthPendingDepthTheory

namespace IsogenyEstimates.C

open WeierstrassCurve.Affine

theorem submodulePointSubmodule : SubmoduleCharZeroCondition_3 := by
  intro submoduleInProof _ _ _ Γ₀ _ v l hl hl1Impl T n hn hLogBound_39 hT
  by_cases hxTImpl : pointSubmodule T = 0
  · rw [hxTImpl, v.map_zero, zero_mul]; exact zero_le'
  have hvx : v (pointSubmodule T) ≠ 0 := (Valuation.ne_zero_iff v).mpr hxTImpl
  have hinv : v (pointSubmodule T)⁻¹ = (v (pointSubmodule T))⁻¹ := map_inv₀ v _
  have hm1 : (1 : Γ₀) ≤ max 1 (v l) := le_max_left _ _
  by_cases hη : max 1 (v l) * v (pointSubmodule T)⁻¹ < 1
  · have hu : v (pointSubmodule T)⁻¹ ≤ max 1 (v l) * v (pointSubmodule T)⁻¹ := le_mul_of_one_le_left' hm1
    have hu1 : v (pointSubmodule T)⁻¹ ≤ 1 := hu.trans hη.le
    have he : v (l * (pointSubmodule T)⁻¹ ^ 2) ≤ max 1 (v l) * v (pointSubmodule T)⁻¹ := by
      rw [v.map_mul, map_pow, sq, ← mul_assoc]
      calc v l * v (pointSubmodule T)⁻¹ * v (pointSubmodule T)⁻¹ ≤ max 1 (v l) * v (pointSubmodule T)⁻¹ * 1 :=
            mul_le_mul' (mul_le_mul' (le_max_right _ _) le_rfl) hu1
        _ = _ := mul_one _
    have hw : v (arrIdentity l * (pointSubmodule T)⁻¹) ≤ max 1 (v l) * v (pointSubmodule T)⁻¹ := by
      rw [v.map_mul]
      apply mul_le_mul' _ le_rfl
      rw [arrIdentity, v.map_neg]
      exact v.map_add _ _ |>.trans (by rw [v.map_one])
    obtain ⟨⟨h, -⟩, -⟩ := ZeroNsmulMaxSynthPendingDepthTheory.pointSubmoduleDistinct_5 v l hl hl1Impl T hT hxTImpl _ hη he hw n
    rw [ZeroNsmulMaxSynthPendingDepthTheory.matrixZModEqZero T n hLogBound_39, zero_sub, v.map_neg, map_pow] at h
    calc v (pointSubmodule T) * v (n : submoduleInProof) ^ 2 ≤ v (pointSubmodule T) * (max 1 (v l) * v (pointSubmodule T)⁻¹) := mul_le_mul' le_rfl h
      _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
  · push Not at hη
    have hx : v (pointSubmodule T) ≤ max 1 (v l) := by
      calc v (pointSubmodule T) = v (pointSubmodule T) * 1 := (mul_one _).symm
        _ ≤ v (pointSubmodule T) * (max 1 (v l) * v (pointSubmodule T)⁻¹) := mul_le_mul' le_rfl hη
        _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
    calc v (pointSubmodule T) * v (n : submoduleInProof) ^ 2 ≤ max 1 (v l) * 1 :=
          mul_le_mul' hx (pow_le_one' (ZeroNsmulMaxSynthPendingDepthTheory.submoduleLeOne_2 v n) 2)
      _ = max 1 (v l) := mul_one _

end IsogenyEstimates.C

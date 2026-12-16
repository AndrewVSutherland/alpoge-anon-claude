module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.CorollariesCondition

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open AbcStatement NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma valueNonneg_2 (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma oneLeLog_2 : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

private lemma logBound_623 : log 1728 ≤ 8 := by
  have h : log 1728 ≤ log (2 ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem finrankHsplit : CorollariesCondition_316 := by
  intro hR hT A hA F _ _ W p hΔ hp hPowBound_90 hbig
  have hLogLeZ := hA (finrank ℚ F) F rfl W hΔ
  have hunitInProof_6 := hR F W p hΔ hp (by omega) hbig
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hl := oneLeLog_2 (F := F)
  set l := 1 + log |(discr F : ℝ)|
  set x := ht (jInv W)
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ hPowBound_90
  have hValuationIdentity : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hMulLeMulOfNonnegRightIdentity_39 := mul_le_mul_of_nonneg_right hValuationIdentity (valueNonneg_2 (jInv W))
  have hmax := mul_le_mul_of_nonneg_left (le_max_right (logMinDisc W) (x - log 1728))
    (by norm_num : (0 : ℝ) ≤ (1 - 5 * (1 / 3600)) / 6)
  have extraInProof : 0 ≤ (A (finrank ℚ F) 3599 : ℝ) * l := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  simp only [corollariesInProof_10, corollariesInProof_60, Nat.cast_ofNat] at hunitInProof_6 ⊢
  push_cast
  linarith [logBound_623]

end Corollaries.WeierstrassCurveBaseChangeTheory

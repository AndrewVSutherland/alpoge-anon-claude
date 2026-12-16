module
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition

namespace Corollaries

open AbcStatement NumberField Real Module

private lemma addPos_20 {x : ℝ} (hx : 0 ≤ x) : 0 < 1 / ((36 * x + 40) + 1) := by
  positivity

private lemma addStrictBound_25 {x : ℝ} (hx : 0 ≤ x) : 1 / ((36 * x + 40) + 1) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma mLeAdd_6 {x M T L c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : (1 - 5 * (1 / ((36 * x + 40) + 1))) / 6 * M ≤
      (1 + 1 / ((36 * x + 40) + 1)) * (T + 8 + L) + c) :
    M ≤ (6 + 1 / (x + 1)) * (T + L) + (7 * c + 56) := by
  have hk : 0 < 36 * x + 40 + 1 := by positivity
  have hx1 : 0 < x + 1 := by positivity
  have hl : (36 * x + 40 + 1) * ((1 - 5 * (1 / ((36 * x + 40) + 1))) / 6 * M) =
      (6 * x + 6) * M := by
    field_simp
    ring
  have hr : (36 * x + 40 + 1) * ((1 + 1 / ((36 * x + 40) + 1)) * (T + 8 + L) + c) =
      (36 * x + 42) * (T + 8 + L) + (36 * x + 41) * c := by
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_left h hk.le
  rw [hl, hr] at hm
  have he : (6 + 1 / (x + 1)) * (T + L) = 6 * (6 * x + 7) * (T + L) / (6 * x + 6) := by
    field_simp
    ring
  rw [he, div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx hc]

private lemma logStrictBound_16 : log 1728 < 8 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have h8Impl : exp 8 = exp 1 ^ 8 := by
    rw [← exp_nat_mul]
    norm_num
  rw [h8Impl]
  calc (1728 : ℝ) < 2.7 ^ 8 := by norm_num
    _ ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) he.le 8

public theorem keyNumberField_2 : CorollariesCondition_52 := by
  intro isIntegralInProof_181 locInProof_62 hZP disjointInProof_22 C hC
  have key : ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        max (logMinDisc W) (ht (jInv W) - log 1728) ≤
          (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) +
            (7 * (C d (szpiroIndex m) : ℝ) + 56) := by
    intro d m F _ _ hF W hW
    have hx : (0 : ℝ) ≤ m := m.cast_nonneg
    have hidx : ((szpiroIndex m : ℕ) : ℝ) = 36 * (m : ℝ) + 40 := by
      simp [szpiroIndex]
    have hSzpiroIndexIdentity := hC d (szpiroIndex m)
    rw [hidx] at hSzpiroIndexIdentity
    have hS := isIntegralInProof_181 d _ _ (addPos_20 hx) (addStrictBound_25 hx) hSzpiroIndexIdentity locInProof_62 hZP disjointInProof_22 F hF W hW
    exact mLeAdd_6 hx (Nat.cast_nonneg _) hS
  constructor
  · intro d m F _ _ hF W hW
    have hb := key d m F hF W hW
    have hm := le_max_left (logMinDisc W) (ht (jInv W) - log 1728)
    simp only [szpiroFieldSharpConst]
    push_cast
    linarith
  · intro d m F _ _ hF W hW
    have hb := key d m F hF W hW
    have hm := le_max_right (logMinDisc W) (ht (jInv W) - log 1728)
    have hl := logStrictBound_16
    simp only [szpiroFieldSharpConst]
    push_cast
    linarith

end Corollaries

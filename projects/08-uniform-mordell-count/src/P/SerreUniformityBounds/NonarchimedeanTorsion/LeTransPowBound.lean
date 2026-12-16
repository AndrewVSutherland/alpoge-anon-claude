module
public import P.SerreUniformityBounds.JInvariantValuations.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real

private def arithmeticInProof_50 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma corollariesEqArithmetic : corollariesInProof_4 = arithmeticInProof_50 160 := rfl

private lemma corollariesEqArithmetic_4 : corollariesInProof_38 = arithmeticInProof_50 2170 := rfl

private lemma powBoundInProof_1724 {k : ℕ} (hk : 4 ≤ k) : 2 ^ 16 ≤ arithmeticInProof_50 k := by
  unfold arithmeticInProof_50
  have h : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  calc (2 : ℕ) ^ 16 = 2 ^ 2 ^ 4 := by norm_num
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h

private lemma logBound_528 {p : ℕ} (hp : 2 ^ 16 ≤ p) : (80 : ℝ) ≤ log p ^ 2 := by
  have hp' : ((2 : ℝ) ^ 16) ≤ (p : ℝ) := by exact_mod_cast hp
  have differentiableOnEqExp : 16 * log 2 ≤ log p := by
    calc 16 * log 2 = log ((2 : ℝ) ^ 16) := by rw [Real.log_pow]; norm_num
      _ ≤ log p := Real.log_le_log (by positivity) hp'
  have h2 := Real.log_two_gt_d9
  have h11Impl : (11 : ℝ) ≤ log p := by linarith
  nlinarith

private lemma jInvBound_2 (hN : WeierstrassCurveBaseChangeTheory.CorollariesCondition_38) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime)
    (expInProof_148 : 2 ^ 16 ≤ p) (hbig : ¬ ZModMatrixCondition W p) :
    heightOneSpectrumValuation_3 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + log p ^ 2 := by
  have h3 : 3 ≤ p := le_trans (by norm_num) expInProof_148
  have h := hN F W p hΔ hp h3 hbig
  have h80 := logBound_528 expInProof_148
  simp only [WeierstrassCurveBaseChangeTheory.corollariesInProof_10, Nat.cast_ofNat] at h
  linarith

theorem leTransPowBound_2 : CorollariesCondition_345 := by
  intro hN F _ _ W p hΔ hp intermediateFieldAdjoin_53 _ hbig
  have expInProof_148 : 2 ^ 16 ≤ p := by
    rw [corollariesEqArithmetic] at intermediateFieldAdjoin_53
    exact le_trans (powBoundInProof_1724 (by norm_num)) intermediateFieldAdjoin_53
  exact jInvBound_2 hN W hΔ hp expInProof_148 hbig

theorem leTransPowBound_4 : CorollariesCondition_387 := by
  intro hN F _ _ W p hΔ hp intermediateFieldAdjoin_53 _ hbig
  have expInProof_148 : 2 ^ 16 ≤ p := by
    rw [corollariesEqArithmetic_4] at intermediateFieldAdjoin_53
    exact le_trans (powBoundInProof_1724 (by norm_num)) intermediateFieldAdjoin_53
  exact jInvBound_2 hN W hΔ hp expInProof_148 hbig

end Corollaries

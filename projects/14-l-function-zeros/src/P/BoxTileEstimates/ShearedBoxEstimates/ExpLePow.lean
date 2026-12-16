module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DivLeDivOfNonnegRightMulNonnegTheory

theorem finrankBound_30 {k σ' Xb xNeZeroIsHomogeneousXNotMem o g lo T NF : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ') (hT : 0 ≤ T) (eqnsInProof_3 : Xb ≤ T) (hValueNonneg_142 : 0 ≤ xNeZeroIsHomogeneousXNotMem)
    (hClosedBallMembership : xNeZeroIsHomogeneousXNotMem ≤ T) (ho : o ≤ 1) (hg0 : 0 ≤ g) (hg : g ≤ 1) (hLoNonneg_2 : 0 ≤ lo) (hlo : lo ≤ k * σ' / 4)
    (hNF : NF ≤ k * (σ' * Xb + σ' * o + 4) + (lo * xNeZeroIsHomogeneousXNotMem + lo * g + 4)) :
    NF ≤ (2 * k + 2) * (σ' * T + σ' + 4) := by
  have e1 : σ' * Xb + σ' * o + 4 ≤ σ' * T + σ' + 4 := by nlinarith
  have e1' : k * (σ' * Xb + σ' * o + 4) ≤ k * (σ' * T + σ' + 4) := mul_le_mul_of_nonneg_left e1 hk
  have e2 : lo * xNeZeroIsHomogeneousXNotMem ≤ k * σ' / 4 * T := mul_le_mul hlo hClosedBallMembership hValueNonneg_142 (by positivity)
  have e3Impl : lo * g ≤ lo := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg hk hσ) hT, mul_nonneg hσ hT, mul_nonneg hk hσ]

theorem addBound_287 {k σ' lo G a b : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ') (hG : 0 ≤ G) (hlo : lo ≤ k * σ' / 4)
    (ha : a ≤ k * (σ' * G)) (hb : b ≤ lo * G) : a + b ≤ (2 * k + 2) * (σ' * G) := by
  have h3 : lo * G ≤ k * σ' / 4 * G := mul_le_mul_of_nonneg_right hlo hG
  nlinarith [mul_nonneg (mul_nonneg hk hσ) hG, mul_nonneg hσ hG]

theorem expLePow {o k T l Λ : ℝ} (hk : 0 ≤ k) (hkT : k + 1 ≤ T) (hAlgebraMapNeZero : 0 ≤ l) (hl : l ≤ 1 + T) (hΛ : 0 < Λ) :
    o + (k + 2) ^ 2 * l / Λ ≤ o + (T + 1) ^ 2 * (1 + T) / Λ := by
  have h1 : (k + 2) ^ 2 ≤ (T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (k + 2) ^ 2 * l ≤ (T + 1) ^ 2 * (1 + T) := mul_le_mul h1 hl hAlgebraMapNeZero (by positivity)
  have h3 := div_le_div_of_nonneg_right h2 hΛ.le
  linarith

end ArtinLSeries.BoxTileEstimates.DivLeDivOfNonnegRightMulNonnegTheory

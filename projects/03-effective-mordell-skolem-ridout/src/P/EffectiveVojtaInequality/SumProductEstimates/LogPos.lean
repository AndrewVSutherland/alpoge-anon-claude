module
public import P.EffectiveVojtaInequality.SumProductEstimates.LamCondition

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.NegMulLogZeroDivSqrtTheory
open Real SuppLamTheory

theorem negMulLogLeLog_2 {c b q : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hq : 0 < q) (hq1Impl : q < 1) :
    negMulLog c + negMulLog b - negMulLog (c + b) ≤ c * -Real.log q + b * -Real.log (1 - q) := by
  have hlq : Real.log q < 0 := Real.log_neg hq hq1Impl
  have hLogIdentity_15 : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
  rcases hc.eq_or_lt with rfl | hc'
  · simp only [negMulLog_zero, zero_add, sub_self, zero_mul]
    nlinarith
  rcases hb.eq_or_lt with rfl | hb'
  · simp only [negMulLog_zero, add_zero, sub_self, zero_mul]
    nlinarith
  have hcb : 0 < c + b := by linarith
  have hq' : 0 < 1 - q := by linarith
  have h1 : Real.log (q * (c + b) / c) ≤ q * (c + b) / c - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((1 - q) * (c + b) / b) ≤ (1 - q) * (c + b) / b - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hc'.ne', Real.log_mul hq.ne' hcb.ne'] at h1
  rw [Real.log_div (by positivity) hb'.ne', Real.log_mul hq'.ne' hcb.ne'] at h2
  have e1 : c * (q * (c + b) / c - 1) = q * (c + b) - c := by field_simp
  have e2 : b * ((1 - q) * (c + b) / b - 1) = (1 - q) * (c + b) - b := by field_simp
  have m1 := mul_le_mul_of_nonneg_left h1 hc
  have prodEqMul := mul_le_mul_of_nonneg_left h2 hb
  simp only [negMulLog]
  nlinarith [m1, prodEqMul, e1, e2]

private lemma logBound_72 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
  have hi : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hvImpl : (1 - x)⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  nlinarith

private lemma logLeSqrt_6 {x : ℝ} (hx : 0 < x) : x * -Real.log x ≤ 2 * Real.sqrt x := by
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hxy : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
  have hl : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [hxy]
    rw [Real.log_pow]; push_cast; ring
  have h1 : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h1
  have h2 : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by rw [← div_eq_mul_inv, Real.div_sqrt]
  have h3 := mul_le_mul_of_nonneg_left h1 hx.le
  rw [hl]
  nlinarith

private lemma logPos_33 {om s P : ℝ} (pEqZero_2 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (hSBound_16 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 * s ^ 2 * P * -Real.log t + -Real.log (1 - t) ≤ om * logInProof_22 P + δ := by
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logInProof_22 P = P + P * -Real.log P := by unfold logInProof_22; ring
  have hAevalIdentity_13 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hs1' : s ≤ 1 := by linarith
  rcases hP.eq_or_lt with hP0 | hP0
  · subst hP0
    refine ⟨min (δ / 2) (1 / 2), lt_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    have := logBound_72 (le_min (by positivity) (by norm_num)) (min_le_right (δ / 2) (1 / 2))
    have := min_le_left (δ / 2) (1 / 2)
    simp only [mul_zero, zero_mul, zero_add, hφ]
    linarith
  · have ht : 2 * s ^ 2 * P ≤ 1 / 2 := by nlinarith
    refine ⟨2 * s ^ 2 * P, by positivity, by linarith, ?_⟩
    have h1 := logBound_72 (by positivity)     ht
    have h2 : Real.log (2 * s ^ 2 * P) = Real.log (2 * s ^ 2) + Real.log P :=
      Real.log_mul (by positivity) hP0.ne'
    have h3 := logLeSqrt_6 (show 0             < 2 * s ^ 2 by positivity)
    have h4 : Real.sqrt (2 * s ^ 2) ≤ 2 * s := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h5 : 2 * s ^ 2 * P * -Real.log (2 * s ^ 2) ≤ 4 * s * P := by
      have := mul_le_mul_of_nonneg_right h3 hP
      nlinarith
    have h6Impl : 2 * s ^ 2 * (P * -Real.log P) ≤ om * (P * -Real.log P) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hAevalIdentity_13
    have h8Impl : 4 * s + 4 * s ^ 2 ≤ om := by nlinarith
    have h7 : 4 * s * P + 4 * s ^ 2 * P ≤ om * P := by
      have := mul_le_mul_of_nonneg_right h8Impl hP
      linarith
    have e : 2 * s ^ 2 * P * -(Real.log (2 * s ^ 2) + Real.log P) =
        2 * s ^ 2 * P * -Real.log (2 * s ^ 2) + 2 * s ^ 2 * (P * -Real.log P) := by ring
    rw [h2, hφ, e]
    nlinarith

private lemma logPos_34 {om s P : ℝ} (pEqZero_2 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (hSBound_16 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w)
    (hs2Impl : Real.log s ≤ (1 / om) * Real.log om) (hPs : P < s) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logInProof_22 P + 2 * om * w := by
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logInProof_22 P = P + P * -Real.log P := by unfold logInProof_22; ring
  have hAevalIdentity_13 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hs1' : s ≤ 1 := by linarith
  refine ⟨om, pEqZero_2, by linarith, ?_⟩
  have h1 := logBound_72 pEqZero_2.le (by linarith)
  have h2 : P * -Real.log om ≤ om * (P * -Real.log P) := by
    rcases hP.eq_or_lt with hP0 | hP0
    · subst hP0; simp
    · have h3 : Real.log P < Real.log s := Real.log_lt_log hP0 hPs
      have h4 : -Real.log om ≤ om * -Real.log P := by
        have : om * Real.log P ≤ Real.log om := by
          have := mul_le_mul_of_nonneg_left (hs2Impl.trans' h3.le) pEqZero_2.le
          rwa [← mul_assoc, mul_one_div_cancel pEqZero_2.ne', one_mul] at this
        linarith
      have := mul_le_mul_of_nonneg_left h4 hP
      linarith
  have h6Impl : (2 * s ^ 2 * P + w) * -Real.log (1 - om) ≤ (2 * s ^ 2 * P + w) * (2 * om) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h7 : 2 * s ^ 2 ≤ 1 := by nlinarith
  have h8Impl := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * om * P)
  have e3Impl : (2 * s ^ 2 * P + w) * (2 * om) = 2 * om * P * (2 * s ^ 2) + 2 * om * w := by ring
  have e4 : 2 * om * (P + P * -Real.log P) = 2 * om * P * 1 + 2 * om * (P * -Real.log P) := by ring
  have h9Impl : 0 ≤ om * (P * -Real.log P) := by positivity
  rw [hφ, e4]
  linarith

private lemma logPos_28 {om s P : ℝ} (pEqZero_2 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (hSBound_16 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w) (hAlgebraMapIdentity_13 : w ≤ s ^ 2) (hPs : s ≤ P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logInProof_22 P + 2 * om * w := by
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logInProof_22 P = P + P * -Real.log P := by unfold logInProof_22; ring
  have hAevalIdentity_13 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hs1' : s ≤ 1 := by linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = 2 * s ^ 2 + s := ⟨_, rfl⟩
  have hValueNeZero_17 : 0 < ξ := by rw [hξ]; positivity
  have hss : s ^ 2 ≤ s := by nlinarith
  have hAlgOfSizeGt : ξ ≤ 3 * s := by rw [hξ]; linarith
  have hValueEqZero_25 : ξ ≤ om / 4096 := by linarith
  refine ⟨1 / (1 + ξ), by positivity, by rw [div_lt_one (by linarith)]; linarith, ?_⟩
  have e1 : -Real.log (1 / (1 + ξ)) = Real.log (1 + ξ) := by rw [one_div, Real.log_inv, neg_neg]
  have e2 : -Real.log (1 - 1 / (1 + ξ)) = Real.log (1 + ξ) - Real.log ξ := by
    have : 1 - 1 / (1 + ξ) = ξ / (1 + ξ) := by field_simp; ring
    rw [this, Real.log_div hValueNeZero_17.ne' (by linarith)]; ring
  have l1 : Real.log (1 + ξ) ≤ ξ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ξ by linarith); linarith
  have l2Impl := logLeSqrt_6 hValueNeZero_17
  have expLeNorm : Real.sqrt ξ ≤ om / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 3 * s ≤ (om / 4) ^ 2 := by nlinarith
    linarith
  have hsP : s ^ 2 ≤ s * P := by rw [sq]; exact mul_le_mul_of_nonneg_left hPs hs0.le
  have hb : 2 * s ^ 2 * P + w ≤ ξ * P := by
    have : ξ * P = 2 * s ^ 2 * P + s * P := by rw [hξ]; ring
    linarith
  have logInProof_152 : 0 ≤ Real.log (1 + ξ) - Real.log ξ := by
    have := Real.log_le_log hValueNeZero_17 (show ξ ≤ 1 + ξ by linarith); linarith
  rw [e1, e2]
  have k1Impl : (2 * s ^ 2 * P + w) * (Real.log (1 + ξ) - Real.log ξ) ≤ ξ * P * (ξ + -Real.log ξ) :=
    mul_le_mul hb (by linarith) logInProof_152 (by positivity)
  have k2Impl : ξ * P * (ξ + -Real.log ξ) ≤ P * (ξ * ξ + 2 * Real.sqrt ξ) := by
    have := mul_le_mul_of_nonneg_left l2Impl hP
    have e : ξ * P * (ξ + -Real.log ξ) = P * (ξ * ξ) + P * (ξ * -Real.log ξ) := by ring
    have e' : P * (ξ * ξ + 2 * Real.sqrt ξ) = P * (ξ * ξ) + P * (2 * Real.sqrt ξ) := by ring
    linarith
  have k3 : P * Real.log (1 + ξ) ≤ P * ξ := mul_le_mul_of_nonneg_left l1 hP
  have k4 : ξ * ξ + ξ + 2 * Real.sqrt ξ ≤ om := by
    have : ξ * ξ ≤ ξ := by nlinarith
    linarith
  have k5 := mul_le_mul_of_nonneg_left k4 hP
  have k6 : P * (ξ * ξ + ξ + 2 * Real.sqrt ξ) = P * ξ + P * (ξ * ξ + 2 * Real.sqrt ξ) := by ring
  have frameInProof_6 : 0 ≤ om * w := by positivity
  have frameInProof_7 : 0 ≤ om * (P * -Real.log P) := by positivity
  have frameInProof_21 : 0 ≤ P * om := by positivity
  have e5 : 2 * om * (P + P * -Real.log P) = 2 * (P * om) + 2 * (om * (P * -Real.log P)) := by ring
  rw [hφ, e5]
  linarith

theorem logPos_6 (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧
    ∀ P w δ : ℝ, 0 ≤ P → P ≤ 1 → 0 ≤ w → w ≤ θ → 0 < δ → ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * P * -Real.log t + -Real.log (1 - t) + P * -Real.log q + (2 * θ * P + w) * -Real.log (1 - q) ≤
        3 * ε / 256 * (logInProof_22 P + w) + δ := by
  obtain ⟨om, hom⟩ : ∃ om : ℝ, om = ε / 256 := ⟨_, rfl⟩
  have pEqZero_2 : 0 < om := by rw [hom]; positivity
  have hom1 : om ≤ 1 / 256 := by rw [hom]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om)) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min (by positivity) (Real.exp_pos _)
  have hs1 : s ≤ om ^ 2 / 64 := hs ▸ min_le_left _ _
  have hs2Impl : Real.log s ≤ (1 / om) * Real.log om := by
    have := min_le_right (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om))
    calc Real.log s ≤ Real.log (Real.exp ((1 / om) * Real.log om)) := Real.log_le_log hs0 (hs ▸ this)
      _ = _ := Real.log_exp _
  have hSBound_16 : s ≤ om / 16384 := by nlinarith
  refine ⟨s ^ 2, by positivity, by nlinarith, ?_⟩
  intro P w δ hP hP1 hw hAlgebraMapIdentity_13 hδ
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logInProof_22 P = P + P * -Real.log P := by unfold logInProof_22; ring
  have hAevalIdentity_13 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  obtain ⟨t, ht0Impl, ht1Impl, htbImpl⟩ := logPos_33 pEqZero_2 hom1 hs0 hs1 hSBound_16 hP hP1 hδ
  obtain ⟨q, hq0Impl, hq1Impl, hqb⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logInProof_22 P + 2 * om * w := by
    rcases lt_or_ge P s with hPs | hPs
    · exact logPos_34 pEqZero_2 hom1 hs0 hs1 hSBound_16 hP hP1 hw hs2Impl hPs
    · exact logPos_28 pEqZero_2 hom1 hs0 hs1 hSBound_16 hP hP1 hw hAlgebraMapIdentity_13 hPs
  refine ⟨t, q, ht0Impl, ht1Impl, hq0Impl, hq1Impl, ?_⟩
  have hConstantCoeffEqZero : 0 ≤ logInProof_22 P := by rw [hφ]; linarith
  have : 3 * ε / 256 = 3 * om := by rw [hom]; ring
  rw [this]
  have h9Impl : 0 ≤ om * logInProof_22 P := by positivity
  have h10Impl : 0 ≤ om * w := by positivity
  linarith

end Corollaries.SumProduct.NegMulLogZeroDivSqrtTheory

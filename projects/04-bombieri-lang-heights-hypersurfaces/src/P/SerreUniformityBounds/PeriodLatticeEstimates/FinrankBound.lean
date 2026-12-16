import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionCondition

namespace Corollaries.EllipticTranscendence

open AbcStatement Real Module

namespace CorollariesCondition_244

private lemma valueNonneg_18 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma powBoundInProof_1479 {p D d : ℕ} {h : ℝ} (hp : 1 ≤ p) (hd : 1 ≤ d) (hD : D ≤ 4320 * d)
    (hh : 0 ≤ h) (hs : (p : ℝ) ≤ evalIff D h p ^ 30) : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + h) ^ 120 := by
  set x : ℝ := (d : ℝ) + h with hxdef
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx1 : 1 ≤ x := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set q : ℝ := (p : ℝ) ^ ((1 : ℝ) / 60) with rangePolynomial_2
  have hq0Impl : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have hq1Impl : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have hNodes : q ^ 60 = (p : ℝ) := by
    rw [rangePolynomial_2, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hLogEqLogNonneg_2 : Real.log p = 60 * Real.log q := by
    rw [← hNodes, Real.log_pow]
    norm_num
  have logInProof_150 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hLogNonneg : 0 ≤ Real.log p := Real.log_nonneg hp1
  have differentiableOnEqExp : 1 + Real.log p ≤ 60 * q := by linarith
  have hD' : (D : ℝ) ≤ 4320 * d := by exact_mod_cast hD
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hdx : (d : ℝ) * (h + 1) ≤ x ^ 2 := by nlinarith
  have hdl : (d : ℝ) * Real.log p ≤ x ^ 2 * Real.log p :=
    mul_le_mul_of_nonneg_right (by nlinarith) hLogNonneg
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have hPowEqOneLeMulOfOneLeOfOneLe_10 : 1 ≤ x ^ 2 * q := one_le_mul_of_one_le_of_one_le hx2 hq1Impl
  have hint : 0 ≤ h + Real.log p + 1 := by linarith
  have hS0 : 0 ≤ evalIff D h p := by
    unfold evalIff
    have : 0 ≤ (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) := by positivity
    linarith
  have hS : evalIff D h p ≤ 10 ^ 10 * x ^ 2 * q := by
    unfold evalIff
    have h1 : (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) ≤ 10 ^ 4 * (4320 * d) * (h + Real.log p + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hint
    have h2 : (d : ℝ) * (h + Real.log p + 1) ≤ x ^ 2 * (1 + Real.log p) := by nlinarith
    have h3 : x ^ 2 * (1 + Real.log p) ≤ x ^ 2 * (60 * q) :=
      mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
    nlinarith
  set B : ℝ := 10 ^ 10 * x ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hPowBound_74 : q ^ 30 * q ^ 30 ≤ B ^ 30 * q ^ 30 := by
    calc q ^ 30 * q ^ 30 = (p : ℝ) := by rw [← hNodes]; ring
      _ ≤ evalIff D h p ^ 30 := hs
      _ ≤ (B * q) ^ 30 := pow_le_pow_left₀ hS0 hS 30
      _ = B ^ 30 * q ^ 30 := by ring
  have hPowEqLeOfMulLeMulRight : q ^ 30 ≤ B ^ 30 := le_of_mul_le_mul_right hPowBound_74 (by positivity)
  have coeffInProof_55 : q ≤ B := (pow_le_pow_iff_left₀ hq0Impl hB0 (by norm_num)).1 hPowEqLeOfMulLeMulRight
  calc (p : ℝ) = q ^ 60 := hNodes.symm
    _ ≤ B ^ 60 := pow_le_pow_left₀ hq0Impl coeffInProof_55 60
    _ = (10 : ℝ) ^ (10 * 60) * x ^ (2 * 60) := by rw [hB, mul_pow, pow_mul, pow_mul]
    _ ≤ 10 ^ 700 * x ^ 120 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity)

private lemma powIdentity_1078 : ((10 ^ 700 : ℕ) : ℝ) = (10 : ℝ) ^ 700 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

private lemma finrankBound_131 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) {p : ℕ}
    (hp : p < 5) : (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (jInv W)) ^ 120 := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hx : (1 : ℝ) ≤ (finrank ℚ F + ht (jInv W)) ^ 120 := one_le_pow₀ (by linarith [valueNonneg_18 (jInv W)])
  have hPowEqZeroLe : (p : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hp
  have h10Impl : (4 : ℝ) ≤ 10 ^ 700 := le_trans (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
  rw [powIdentity_1078]
  calc (p : ℝ) ≤ 10 ^ 700 * 1 := by rw [mul_one]; exact hPowEqZeroLe.trans h10Impl
    _ ≤ 10 ^ 700 * (finrank ℚ F + ht (jInv W)) ^ 120 :=
      mul_le_mul_of_nonneg_left hx (by positivity)

private lemma finrankBound_122 (hM : NumberFieldWeierstrassCurveCondition_80) (hE : PrimeIntermediateFieldCondition_4) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (hcmImpl : PeriodPairLatticeCondition_2 W) (hp : p.Prime)
    (hbig : ¬ ZModMatrixCondition W p) :
    (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (jInv W)) ^ 120 := by
  by_cases h5 : 5 ≤ p
  · have := Fact.mk hp
    obtain ⟨L, hL, j, Λ, A, hdegImpl, hFinrankIdentity, hred, hmul, finsuppSingle_53, hMem_20⟩ := hM F W p hΔ hcmImpl h5 hbig
    have hs := hE p L j Λ A hred hmul finsuppSingle_53 hMem_20
    rw [hFinrankIdentity] at hs
    rw [powIdentity_1078]
    exact powBoundInProof_1479 hp.one_lt.le Module.finrank_pos hdegImpl (valueNonneg_18 _) hs
  · exact finrankBound_131 W (by omega)

end CorollariesCondition_244

open CorollariesCondition_244 in
theorem finrankBound_81 : CorollariesCondition_244 := by
  intro hM hE hN
  refine ⟨fun F _ _ W p hΔ hcmImpl hp hbig => finrankBound_122 hM hE W hΔ hcmImpl hp hbig, ?_⟩
  intro F _ _ W p hΔ hcmImpl hp hns
  by_cases h5 : 5 ≤ p
  · exact finrankBound_122 hM hE W hΔ hcmImpl hp (hN F W p hp h5 hns)
  · exact finrankBound_131 W (by omega)

end Corollaries.EllipticTranscendence

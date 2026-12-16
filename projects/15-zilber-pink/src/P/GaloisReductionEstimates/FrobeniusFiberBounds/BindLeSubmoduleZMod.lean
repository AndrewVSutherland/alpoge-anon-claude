module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ReduceAddZpowOfNatTheory

theorem matrixLePow_16 {T β matrixInProof_19 k : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (isCoprimeAlgebraMap_2 : β ≤ matrixInProof_19) (hk : 0 < k) :
    4 * T ^ (-9 : ℤ) + √(2 * (k * matrixInProof_19 * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ))) / k) / matrixInProof_19 ≤
      9 * T ^ (-3 : ℤ) := by
  have hT0Impl : 0 < T := by linarith
  have hA0Impl : 0 < matrixInProof_19 := by linarith
  have filterInProof_54 : 0 ≤ β := by linarith
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.mpr hT0Impl
  have submoduleMatrix_214 : T * y = 1 := mul_inv_cancel₀ hT0Impl.ne'
  have hy1 : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (by linarith)
  have intermediateFieldIndepConditionMap : T ^ (-9 : ℤ) = y ^ 9 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have e8 : T ^ (-8 : ℤ) = y ^ 8 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have e3Impl : T ^ (-3 : ℤ) = y ^ 3 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  rw [intermediateFieldIndepConditionMap, e8, e3Impl]
  have hss : √T * √T = T := Real.mul_self_sqrt hT0Impl.le
  have hs : 10 ≤ √T := by
    have h := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ T by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hMulEqMulRightComm : √T * y * √T = 1 := by rw [mul_right_comm, hss, submoduleMatrix_214]
  have hMulEqMulNonneg_33 : 0 ≤ √T * y := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have hsy : √T * y ≤ 1 / 10 := by
    have h := mul_le_mul_of_nonneg_left hs hMulEqMulNonneg_33
    linarith
  have hinImpl : 2 * (k * matrixInProof_19 * (β * T ^ 2) * (6 * (4 * y ^ 9) * √T + y ^ 8)) / k =
      2 * matrixInProof_19 * β * ((T * y) ^ 2 * (24 * (√T * y) * y ^ 6 + y ^ 6)) := by
    rw [div_eq_iff hk.ne']; ring
  rw [hinImpl, submoduleMatrix_214, one_pow, one_mul]
  have hPowEqPowPos_9 : 0 < y ^ 6 := pow_pos hy0 6
  have h1 : 24 * (√T * y) * y ^ 6 + y ^ 6 ≤ 4 * y ^ 6 := by nlinarith
  have h2 : 2 * matrixInProof_19 * β * (24 * (√T * y) * y ^ 6 + y ^ 6) ≤ 2 * matrixInProof_19 * β * (4 * y ^ 6) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 * matrixInProof_19 * β * (4 * y ^ 6) ≤ (3 * matrixInProof_19 * y ^ 3) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hA0Impl.le hPowEqPowPos_9.le) (sub_nonneg.2 isCoprimeAlgebraMap_2),
      mul_nonneg (mul_nonneg hA0Impl.le hPowEqPowPos_9.le) filterInProof_54]
  have h4 : √(2 * matrixInProof_19 * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) ≤ 3 * matrixInProof_19 * y ^ 3 := by
    calc _ ≤ √((3 * matrixInProof_19 * y ^ 3) ^ 2) := Real.sqrt_le_sqrt (h2.trans h3)
      _ = 3 * matrixInProof_19 * y ^ 3 := Real.sqrt_sq (by positivity)
  have h5 : √(2 * matrixInProof_19 * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) / matrixInProof_19 ≤ 3 * y ^ 3 := by
    rw [div_le_iff₀ hA0Impl]; linarith
  have h6Impl : y ^ 9 ≤ y ^ 3 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have h7 : 0 ≤ y ^ 3 := pow_nonneg hy0.le 3
  linarith

theorem bindLeSubmoduleZMod {submoduleZMod_30 T β ε t nz resInProof_6 hNormIdentity_5 o₂ bindInProof quantitativeRes_2 Q quantitativeRes o₁ g : ℝ} (hT : 100 ≤ submoduleZMod_30) (hTT : T = submoduleZMod_30 ^ 30) (hβ : 1 ≤ β)
    (hε : β / (2 * submoduleZMod_30) ≤ ε) (ht0Impl : 0 ≤ t) (ht : t ≤ β * submoduleZMod_30 ^ 3) (hz0Impl : 0 ≤ nz) (hz : nz ≤ β * submoduleZMod_30 ^ 4)
    (mvPowerSeriesConstantCoeff_4 : 0 ≤ resInProof_6) (hΦ : resInProof_6 ≤ submoduleZMod_30 ^ 3) (hValueNeZero_18 : 0 ≤ hNormIdentity_5) (hω : hNormIdentity_5 ≤ 2 * submoduleZMod_30 ^ 3) (hValueNonneg_129 : 0 ≤ o₂)
    (ho₂ : o₂ ≤ 9 * T ^ (-3 : ℤ)) (hBindNonneg_2 : 0 ≤ bindInProof) (hBindLeSubmoduleZMod : bindInProof ≤ submoduleZMod_30 ^ (-145 : ℤ)) (hAevalGtElim : 0 ≤ Q) (hQ : Q ≤ 3 * submoduleZMod_30 ^ 3)
    (hAlgebraMapNeZero : 0 ≤ quantitativeRes_2) (hl : quantitativeRes_2 ≤ 3 * β * submoduleZMod_30 ^ 3) (hPowIdentity_19 : quantitativeRes = 20 * β * T ^ (-20 : ℤ)) (hValueNonneg_85 : 0 ≤ o₁)
    (ho₁ : o₁ ≤ (resInProof_6 + 1) * T ^ (-8 : ℤ)) (hg0 : 0 ≤ g)
    (hg : g ≤ quantitativeRes_2 * bindInProof + Q * (20 * β * T ^ (-20 : ℤ)) + β * (resInProof_6 + 1) * T ^ (-8 : ℤ) + nz * (4 * T ^ (-9 : ℤ))) :
    t * bindInProof - -quantitativeRes + o₂ * (nz + ε * resInProof_6) + hNormIdentity_5 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ ε * submoduleZMod_30 ^ (-31 : ℤ) := by
  subst hTT hPowIdentity_19
  have hT0Impl : 0 < submoduleZMod_30 := by linarith
  have filterInProof_54 : 0 ≤ β := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hε
  have hSubringBound_5 : β ≤ ε * (2 * submoduleZMod_30) := (div_le_iff₀ (by positivity)).mp hε
  set x := submoduleZMod_30⁻¹ with hx
  have hx0 : 0 < x := inv_pos.mpr hT0Impl
  have hEvalGtInl : submoduleZMod_30 * x = 1 := mul_inv_cancel₀ hT0Impl.ne'
  have hx1 : x ≤ 1 / 100 := by rw [hx, one_div]; exact inv_anti₀ (by norm_num) hT
  have hLamIdentity_2 : x ≤ 1 := by linarith
  have hxp : ∀ n : ℕ, 0 ≤ x ^ n := fun n => pow_nonneg hx0.le n
  have hPowEqPolynomial : ∀ n : ℕ, 0 ≤ submoduleZMod_30 ^ n := fun n => pow_nonneg hT0Impl.le n
  have red : ∀ k m : ℕ, submoduleZMod_30 ^ k * x ^ (k + m) = x ^ m := fun k m => by
    rw [pow_add, ← mul_assoc, ← mul_pow, hEvalGtInl, one_pow, one_mul]
  have small : ∀ m : ℕ, x ^ (m + 1) ≤ 1 / 100 := fun m =>
    (pow_le_of_le_one hx0.le hLamIdentity_2 (Nat.succ_ne_zero m)).trans hx1
  have hPowIdentity_483 : ∀ a m : ℕ, x ^ (a + (m + 1)) ≤ x ^ a / 100 := fun a m => by
    rw [pow_add]; have h := mul_le_mul_of_nonneg_left (small m) (hxp a); linarith
  have e3Impl : (submoduleZMod_30 ^ 30) ^ (-3 : ℤ) = x ^ 90 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have e8 : (submoduleZMod_30 ^ 30) ^ (-8 : ℤ) = x ^ 240 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have intermediateFieldIndepConditionMap : (submoduleZMod_30 ^ 30) ^ (-9 : ℤ) = x ^ 270 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have subNeZero_2 : (submoduleZMod_30 ^ 30) ^ (-20 : ℤ) = x ^ 600 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have hSubmoduleZModEqZpowNeg : submoduleZMod_30 ^ (-145 : ℤ) = x ^ 145 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  have hPowEqZpowNeg : submoduleZMod_30 ^ (-31 : ℤ) = x ^ 31 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  rw [e3Impl] at ho₂
  rw [e8] at ho₁
  rw [e8, intermediateFieldIndepConditionMap, subNeZero_2] at hg
  rw [hSubmoduleZModEqZpowNeg] at hBindLeSubmoduleZMod
  rw [subNeZero_2, hPowEqZpowNeg]
  have coefficientNormInProof : 1 ≤ submoduleZMod_30 ^ 3 := one_le_pow₀ (by linarith)
  have castAddCard : resInProof_6 + 1 ≤ 2 * submoduleZMod_30 ^ 3 := by linarith
  have hA : t * bindInProof ≤ 2 * ε * x ^ 141 :=
    calc t * bindInProof ≤ (β * submoduleZMod_30 ^ 3) * x ^ 145 := mul_le_mul ht hBindLeSubmoduleZMod hBindNonneg_2 (mul_nonneg filterInProof_54 (hPowEqPolynomial 3))
      _ ≤ (ε * (2 * submoduleZMod_30) * submoduleZMod_30 ^ 3) * x ^ 145 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSubringBound_5 (hPowEqPolynomial 3)) (hxp 145)
      _ = 2 * ε * (submoduleZMod_30 ^ 4 * x ^ (4 + 141)) := by ring
      _ = 2 * ε * x ^ 141 := by rw [red]
  have hB : 20 * β * x ^ 600 ≤ 40 * ε * x ^ 599 :=
    calc 20 * β * x ^ 600 ≤ 20 * (ε * (2 * submoduleZMod_30)) * x ^ 600 :=
        mul_le_mul_of_nonneg_right (by linarith) (hxp 600)
      _ = 40 * ε * (submoduleZMod_30 ^ 1 * x ^ (1 + 599)) := by ring
      _ = 40 * ε * x ^ 599 := by rw [red]
  have hnz : nz ≤ ε * (2 * submoduleZMod_30) * submoduleZMod_30 ^ 4 := hz.trans (mul_le_mul_of_nonneg_right hSubringBound_5 (hPowEqPolynomial 4))
  have hSubmoduleZModEqMulLeMulOfNonneg : ε * resInProof_6 ≤ ε * submoduleZMod_30 ^ 3 := mul_le_mul_of_nonneg_left hΦ hε0.le
  have hC : o₂ * (nz + ε * resInProof_6) ≤ 18 * ε * x ^ 85 + 9 * ε * x ^ 87 :=
    calc o₂ * (nz + ε * resInProof_6) ≤ (9 * x ^ 90) * (ε * (2 * submoduleZMod_30) * submoduleZMod_30 ^ 4 + ε * submoduleZMod_30 ^ 3) :=
        mul_le_mul ho₂ (by linarith) (add_nonneg hz0Impl (mul_nonneg hε0.le mvPowerSeriesConstantCoeff_4))
          (mul_nonneg (by norm_num) (hxp 90))
      _ = 18 * ε * (submoduleZMod_30 ^ 5 * x ^ (5 + 85)) + 9 * ε * (submoduleZMod_30 ^ 3 * x ^ (3 + 87)) := by ring
      _ = 18 * ε * x ^ 85 + 9 * ε * x ^ 87 := by rw [red, red]
  have g1 : quantitativeRes_2 * bindInProof ≤ 3 * β * x ^ 142 :=
    calc quantitativeRes_2 * bindInProof ≤ (3 * β * submoduleZMod_30 ^ 3) * x ^ 145 :=
        mul_le_mul hl hBindLeSubmoduleZMod hBindNonneg_2 (mul_nonneg (mul_nonneg (by norm_num) filterInProof_54) (hPowEqPolynomial 3))
      _ = 3 * β * (submoduleZMod_30 ^ 3 * x ^ (3 + 142)) := by ring
      _ = 3 * β * x ^ 142 := by rw [red]
  have g2 : Q * (20 * β * x ^ 600) ≤ 60 * β * x ^ 597 :=
    calc Q * (20 * β * x ^ 600) ≤ (3 * submoduleZMod_30 ^ 3) * (20 * β * x ^ 600) :=
        mul_le_mul_of_nonneg_right hQ (mul_nonneg (mul_nonneg (by norm_num) filterInProof_54) (hxp 600))
      _ = 60 * β * (submoduleZMod_30 ^ 3 * x ^ (3 + 597)) := by ring
      _ = 60 * β * x ^ 597 := by rw [red]
  have continuousLinearMapInProof : β * (resInProof_6 + 1) * x ^ 240 ≤ 2 * β * x ^ 237 :=
    calc β * (resInProof_6 + 1) * x ^ 240 ≤ β * (2 * submoduleZMod_30 ^ 3) * x ^ 240 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left castAddCard filterInProof_54) (hxp 240)
      _ = 2 * β * (submoduleZMod_30 ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * β * x ^ 237 := by rw [red]
  have subgroupInProof_2 : nz * (4 * x ^ 270) ≤ 4 * β * x ^ 266 :=
    calc nz * (4 * x ^ 270) ≤ (β * submoduleZMod_30 ^ 4) * (4 * x ^ 270) :=
        mul_le_mul_of_nonneg_right hz (mul_nonneg (by norm_num) (hxp 270))
      _ = 4 * β * (submoduleZMod_30 ^ 4 * x ^ (4 + 266)) := by ring
      _ = 4 * β * x ^ 266 := by rw [red]
  have s1 := hPowIdentity_483 142 454
  have s2 := hPowIdentity_483 142 94
  have s3Impl := hPowIdentity_483 142 123
  simp only [Nat.reduceAdd] at s1 s2 s3Impl
  have hgb : g ≤ 4 * β * x ^ 142 := by
    have k1Impl := mul_le_mul_of_nonneg_left s1 filterInProof_54
    have k2Impl := mul_le_mul_of_nonneg_left s2 filterInProof_54
    have k3 := mul_le_mul_of_nonneg_left s3Impl filterInProof_54
    linarith
  have hValuationIdentity_56 : o₁ ≤ 2 * x ^ 237 :=
    ho₁.trans (calc (resInProof_6 + 1) * x ^ 240 ≤ (2 * submoduleZMod_30 ^ 3) * x ^ 240 := mul_le_mul_of_nonneg_right castAddCard (hxp 240)
      _ = 2 * (submoduleZMod_30 ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * x ^ 237 := by rw [red])
  have hSubmoduleZModEqRed : submoduleZMod_30 * x ^ 142 = x ^ 141 := by simpa using red 1 141
  have q1Impl : ε ^ 2 * o₁ ≤ ε ^ 2 * (2 * x ^ 237) := mul_le_mul_of_nonneg_left hValuationIdentity_56 (sq_nonneg ε)
  have q2Impl : 2 * ε * g ≤ 2 * ε * (4 * β * x ^ 142) := mul_le_mul_of_nonneg_left hgb (by linarith)
  have q3Impl : ε * (β * x ^ 142) ≤ ε * (ε * (2 * submoduleZMod_30) * x ^ 142) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSubringBound_5 (hxp 142)) hε0.le
  have q4Impl : ε * (ε * (2 * submoduleZMod_30) * x ^ 142) = 2 * ε ^ 2 * x ^ 141 := by rw [← hSubmoduleZModEqRed]; ring
  have s4Impl := hPowIdentity_483 140 96
  have cardGt := hPowIdentity_483 140 0
  simp only [Nat.reduceAdd] at s4Impl cardGt
  have q5 := mul_le_mul_of_nonneg_left s4Impl (sq_nonneg ε)
  have q6 := mul_le_mul_of_nonneg_left cardGt (sq_nonneg ε)
  have hsq : (5 * ε * x ^ 70) ^ 2 = 25 * ε ^ 2 * x ^ 140 := by ring
  have hSubmoduleIdentity_4 : 0 ≤ ε ^ 2 * x ^ 140 := mul_nonneg (sq_nonneg ε) (hxp 140)
  have hinImpl : ε ^ 2 * o₁ + 2 * ε * g ≤ (5 * ε * x ^ 70) ^ 2 := by
    rw [hsq]; linarith only [q1Impl, q2Impl, q3Impl, q4Impl, q5, q6, hSubmoduleIdentity_4]
  have hNNRealEqBy : √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 5 * ε * x ^ 70 :=
    calc _ ≤ √((5 * ε * x ^ 70) ^ 2) := Real.sqrt_le_sqrt hinImpl
      _ = 5 * ε * x ^ 70 := Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hε0.le) (hxp 70))
  have hD : hNormIdentity_5 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 10 * ε * x ^ 67 :=
    calc hNormIdentity_5 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ (2 * submoduleZMod_30 ^ 3) * (5 * ε * x ^ 70) :=
        mul_le_mul hω hNNRealEqBy (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (hPowEqPolynomial 3))
      _ = 10 * ε * (submoduleZMod_30 ^ 3 * x ^ (3 + 67)) := by ring
      _ = 10 * ε * x ^ 67 := by rw [red]
  have f1 := mul_le_mul_of_nonneg_left (hPowIdentity_483 31 109) hε0.le
  have f2 := mul_le_mul_of_nonneg_left (hPowIdentity_483 31 567) hε0.le
  have f3Impl := mul_le_mul_of_nonneg_left (hPowIdentity_483 31 53) hε0.le
  have f4 := mul_le_mul_of_nonneg_left (hPowIdentity_483 31 55) hε0.le
  have f5 := mul_le_mul_of_nonneg_left (hPowIdentity_483 31 35) hε0.le
  simp only [Nat.reduceAdd] at f1 f2 f3Impl f4 f5
  have hPowEqMulNonneg_21 : 0 ≤ ε * x ^ 31 := mul_nonneg hε0.le (hxp 31)
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ReduceAddZpowOfNatTheory

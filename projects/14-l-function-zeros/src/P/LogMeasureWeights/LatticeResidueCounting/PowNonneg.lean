module
public import P.LogMeasureWeights.LatticeResidueCounting.SqrtLeOne

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.PowRpowInvNatCastRpowInvNatCastPowTheory

theorem sqrtBound {S t u c r : ℝ} {k Y P d H : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (hd1Impl : 1 ≤ d) (ht : S ^ (300 * d) ≤ t) (hk : S ^ (300 * d) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * d) ≤ Y) (hPY : Y < P) (erImpl : r = (Y : ℝ) ^ ((d : ℝ)⁻¹))
    (logInProof_5 : H = ⌊r * u ^ 200⌋₊) :
    (1 ≤ H ∧ k ≤ H ∧ 2 * H ^ d + k + 1 ≤ P ∧ 3 * c ^ 2 * (H : ℝ) ≤ r ∧
      (2 * c ^ 3 * (H : ℝ)) ^ d < P ∧ 2 * c * r ≤ (Y : ℝ) ^ 2) ∧
      (1 : ℝ) ≤ H ∧ (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H ∧ r * u ^ 200 ≤ 2 * H ∧ 0 ≤ r ∧ S ^ 1000 ≤ Y := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hd0Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have hFderivDistinct : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' : S ^ 300 ≤ (k : ℝ) := hSd.trans hk
  have extInProof_4 : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have hk1Impl : (1 : ℝ) ≤ k := by linarith
  have ht1Impl : 1 ≤ t := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe_4 : (1 : ℝ) ≤ k * t := one_le_mul_of_one_le_of_one_le hk1Impl ht1Impl
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe_4) hY
  have factInProof_2 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have keyImpl : ∀ a b : ℕ, S ^ (b + a) * u ^ a = S ^ b := fun a b => by
    rw [pow_add, mul_assoc, ← mul_pow, factInProof_2, one_pow, mul_one]
  have eSImpl_2 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    rw [pow_add, pow_one, mul_comm (u ^ b), ← mul_assoc, factInProof_2, one_mul]
  have hupImpl : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hc0 : 0 ≤ c := by linarith
  have hcSImpl : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have hc2Impl : c ^ 2 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 10)).trans hc
  have hLamEqLtOfLtOfLe : (0 : ℝ) ≤ k * t := by linarith
  have zeroLeCardDistinct : S ^ 600 ≤ (k : ℝ) * t := by
    have e : S ^ 600 = S ^ 300 * S ^ 300 := by rw [← pow_add]
    rw [e]; exact mul_le_mul hk' ht' (by positivity) (by positivity)
  have hPowEqBy_396 : ((k : ℝ) * t) ^ 300 ≤ r := by
    have e : (((k : ℝ) * t) ^ 300) ^ d ≤ Y := by rw [← pow_mul]; exact hY
    rw [erImpl]
    calc ((k : ℝ) * t) ^ 300 = ((((k : ℝ) * t) ^ 300) ^ d) ^ ((d : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg hLamEqLtOfLtOfLe _) hFderivDistinct).symm
      _ ≤ (Y : ℝ) ^ ((d : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (pow_nonneg hLamEqLtOfLtOfLe _) _) e (by positivity)
  have hPowEqDivMulCancel_2 : r ≤ Y := by
    rw [erImpl]
    calc (Y : ℝ) ^ ((d : ℝ)⁻¹) ≤ (Y : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hHahnSeriesIdentity (inv_le_one_of_one_le₀ hd0Impl)
      _ = Y := Real.rpow_one _
  have hrd : r ^ d = Y := by rw [erImpl]; exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hFderivDistinct
  have hr0 : 0 ≤ r := by rw [erImpl]; positivity
  have hrk : (k : ℝ) ^ 4 * S ^ 1000 ≤ r := by
    have e1 : (k : ℝ) ^ 4 ≤ ((k : ℝ) * t) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) ht1Impl) 4
    have e2 : S ^ 1000 ≤ ((k : ℝ) * t) ^ 296 :=
      calc S ^ 1000 ≤ S ^ (600 * 296) := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 600) ^ 296 := pow_mul S 600 296
        _ ≤ ((k : ℝ) * t) ^ 296 := pow_le_pow_left₀ (by positivity) zeroLeCardDistinct 296
    calc (k : ℝ) ^ 4 * S ^ 1000 ≤ ((k : ℝ) * t) ^ 4 * ((k : ℝ) * t) ^ 296 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = ((k : ℝ) * t) ^ 300 := by rw [← pow_add]
      _ ≤ r := hPowEqBy_396
  have hPowLeT_2 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hk1Impl (by norm_num)
  have hPowEqOneLePow_67 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1Impl
  have hPowEqLeSelfPow_39 : S ≤ S ^ 1000 := le_self_pow₀ hS1 (by norm_num)
  have hPowEqLeTrans_65 : S ^ 1000 ≤ r := le_trans (le_mul_of_one_le_left (by positivity) hPowEqOneLePow_67) hrk
  have hPowEqLeTrans_46 : S ^ 1000 ≤ Y := hPowEqLeTrans_65.trans hPowEqDivMulCancel_2
  have hY0Impl : (0 : ℝ) < Y := by linarith
  have hKeyIdentity : 100 * (k : ℝ) ≤ Y := by
    have := mul_le_mul hPowLeT_2 (show (100 : ℝ) ≤ S ^ 1000 by linarith) (by norm_num) (by positivity)
    linarith
  have hh : (k : ℝ) ^ 4 * S ^ 800 ≤ r * u ^ 200 := by
    have e2 : S ^ 1000 * u ^ 200 = S ^ 800 := keyImpl 200 800
    calc (k : ℝ) ^ 4 * S ^ 800 = (k : ℝ) ^ 4 * S ^ 1000 * u ^ 200 := by rw [mul_assoc, e2]
      _ ≤ r * u ^ 200 := mul_le_mul_of_nonneg_right hrk (pow_nonneg hu0.le 200)
  have hPowEqLeTrans_67 : (100 : ℝ) ≤ S ^ 800 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
  have hPowIdentity_275 : (k : ℝ) ^ 4 * 100 ≤ (k : ℝ) ^ 4 * S ^ 800 :=
    mul_le_mul_of_nonneg_left hPowEqLeTrans_67 (by positivity)
  have hh2Impl : (100 : ℝ) ≤ r * u ^ 200 := by linarith
  have hH : (H : ℝ) ≤ r * u ^ 200 := by
    rw [logInProof_5]; exact Nat.floor_le (mul_nonneg hr0 (pow_nonneg hu0.le _))
  have hHImpl : r * u ^ 200 < (H : ℝ) + 1 := by rw [logInProof_5]; exact Nat.lt_floor_add_one _
  have expInProof_149 : (1 : ℝ) ≤ H := by linarith
  have hLinearMapEqInfEqRight : (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H := by linarith
  have differentiableOnBall_4 : (H : ℝ) ^ d ≤ Y * u ^ 200 :=
    calc (H : ℝ) ^ d ≤ (r * u ^ 200) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hH d
      _ = r ^ d * u ^ (200 * d) := by rw [mul_pow, ← pow_mul]
      _ = Y * u ^ (200 * d) := by rw [hrd]
      _ ≤ Y * u ^ 200 := mul_le_mul_of_nonneg_left (hupImpl 200 (200 * d) (by omega)) hY0Impl.le
  have hPowEqCalc : u ^ 200 ≤ 1 / 100 := by
    have := hupImpl 1 200 (by norm_num); rw [pow_one] at this; linarith
  have b1Impl : 1 ≤ H := by exact_mod_cast expInProof_149
  have b2Impl : k ≤ H := by rw [logInProof_5]; apply Nat.le_floor; linarith
  have b3Impl : 2 * H ^ d + k + 1 ≤ P := by
    have hAddIdentity_418 : Y + 1 ≤ P := hPY
    have hAddIdentity_446 : (Y : ℝ) + 1 ≤ P := by exact_mod_cast hAddIdentity_418
    have e1 := mul_le_mul_of_nonneg_left hPowEqCalc hY0Impl.le
    exact_mod_cast (show 2 * (H : ℝ) ^ d + k + 1 ≤ P by linarith)
  have b4Impl : 3 * c ^ 2 * (H : ℝ) ≤ r := by
    have e1 : c ^ 2 * (H : ℝ) ≤ S * (r * u ^ 200) := mul_le_mul hc2Impl hH (Nat.cast_nonneg _) hS0.le
    have e : S * u ^ 200 = u ^ 199 := eSImpl_2 199
    have e2 : S * (r * u ^ 200) = r * u ^ 199 := by rw [← e]; ring
    have e3Impl : u ^ 199 ≤ 1 / 100 := by
      have := hupImpl 1 199 (by norm_num); rw [pow_one] at this; linarith
    have e4 := mul_le_mul_of_nonneg_left e3Impl hr0
    linarith
  have pointSubmoduleLePow : 2 * c * r ≤ (Y : ℝ) ^ 2 := by
    have hPowEqLeRfl : 2 * S ≤ S ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
    have hS2 : S ^ 2 ≤ S ^ 1000 := pow_le_pow_right₀ hS1 (by norm_num)
    have h2InProof_4 : 2 * c ≤ Y := by linarith
    calc 2 * c * r ≤ (Y : ℝ) * Y := mul_le_mul h2InProof_4 hPowEqDivMulCancel_2 hr0 hY0Impl.le
      _ = (Y : ℝ) ^ 2 := (sq _).symm
  have phiInProof : (2 * c ^ 3 * (H : ℝ)) ^ d < P := by
    have hc3 : c ^ 3 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 10)).trans hc
    have e0 : 0 ≤ 2 * c ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hc0 3)
    have e1 : 2 * c ^ 3 * (H : ℝ) ≤ 2 * c ^ 3 * (r * u ^ 200) := mul_le_mul_of_nonneg_left hH e0
    have e2 : 2 * c ^ 3 * (r * u ^ 200) = 2 * c ^ 3 * u ^ 200 * r := by ring
    have e : S * u ^ 200 = u ^ 199 := eSImpl_2 199
    have e3Impl : 2 * c ^ 3 * u ^ 200 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hu0.le 200)
      have := hupImpl 1 199 (by norm_num); rw [pow_one] at this; linarith
    have e4 : 0 ≤ 2 * c ^ 3 * u ^ 200 := mul_nonneg e0 (pow_nonneg hu0.le _)
    calc (2 * c ^ 3 * (H : ℝ)) ^ d ≤ (2 * c ^ 3 * u ^ 200 * r) ^ d :=
          pow_le_pow_left₀ (mul_nonneg e0 (Nat.cast_nonneg _)) (e1.trans e2.le) d
      _ = (2 * c ^ 3 * u ^ 200) ^ d * r ^ d := mul_pow _ _ _
      _ ≤ 1 * r ^ d := mul_le_mul_of_nonneg_right (pow_le_one₀ e4 e3Impl) (pow_nonneg hr0 _)
      _ = Y := by rw [one_mul, hrd]
      _ < P := by exact_mod_cast hPY
  exact ⟨⟨b1Impl, b2Impl, b3Impl, b4Impl, phiInProof, pointSubmoduleLePow⟩, expInProof_149, hLinearMapEqInfEqRight, by linarith, hr0, hPowEqLeTrans_46⟩

theorem powNonneg_7 {S u c τ η x₀ x₁ l : ℝ} {d : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (hd : (d : ℝ) ≤ c) (h00Impl : 0 ≤ x₀) (h0 : x₀ ≤ u ^ 1000) (h10Impl : 0 ≤ x₁)
    (h1 : x₁ ≤ u ^ 1000) (hl : l ≤ S / 2) (hPowIdentity_20 : τ = 4 * x₀ + 4 * d * (8 * c ^ 7 * u ^ 200 + x₁))
    (eη : η = 2 * Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2))) :
    0 ≤ τ ∧ τ ≤ u ^ 190 ∧ η ≤ 4 * u ^ 73 := by
  have hS0 : 0 < S := by linarith
  have factInProof_2 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, factInProof_2, one_pow, one_mul]
  have eSImpl_2 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have hupImpl : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hsmImpl : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have hcSImpl : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have hc7 : c ^ 7 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 10)).trans hc
  have hdSImpl : (d : ℝ) ≤ S := hd.trans hcSImpl
  have hClosedBallMembership : 0 ≤ 8 * c ^ 7 * u ^ 200 + x₁ :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc0 7)) (pow_nonneg hu0.le 200)) h10Impl
  have inlInProof_57 : 0 ≤ τ := by
    rw [hPowIdentity_20]; exact add_nonneg (by linarith) (mul_nonneg (by positivity) hClosedBallMembership)
  have hτ : τ ≤ 40 * u ^ 198 := by
    rw [hPowIdentity_20]
    have e1 : c ^ 7 * u ^ 200 ≤ S * u ^ 200 := mul_le_mul_of_nonneg_right hc7 (pow_nonneg hu0.le _)
    have hX : 8 * c ^ 7 * u ^ 200 + x₁ ≤ 8 * S * u ^ 200 + u ^ 1000 := by linarith
    have h4 := mul_le_mul (show 4 * (d : ℝ) ≤ 4 * S by linarith) hX hClosedBallMembership (by linarith)
    have e2 : 4 * S * (8 * S * u ^ 200 + u ^ 1000) = 32 * (S ^ 2 * u ^ 200) + 4 * (S * u ^ 1000) := by
      ring
    have e3Impl : S ^ 2 * u ^ 200 = u ^ 198 := key 2 198
    have e4 : S * u ^ 1000 = u ^ 999 := eSImpl_2 999
    have e5 := hupImpl 198 999 (by norm_num)
    have e6 := hupImpl 198 1000 (by norm_num)
    linarith
  have hPrimesENNRealEqBy : τ ≤ u ^ 196 := by
    have e : u ^ 198 ≤ u ^ 196 * (1 / 100) ^ 2 := hsmImpl 196 2; have := pow_pos hu0 196
    linarith
  have hPowEqBy_145 : τ ≤ u ^ 190 := by
    have e : u ^ 198 ≤ u ^ 190 * (1 / 100) ^ 8 := hsmImpl 190 8; have := pow_pos hu0 190
    linarith
  have hrp : τ ^ ((3 : ℝ) / 4) ≤ u ^ 147 := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (u ^ 196) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow inlInProof_57 hPrimesENNRealEqBy (by norm_num)
      _ = u ^ 147 := by
          rw [show u ^ 196 = (u ^ 49) ^ 4 by ring, ← Real.rpow_natCast (u ^ 49) 4,
            ← Real.rpow_mul (by positivity)]
          norm_num
          ring
  refine ⟨inlInProof_57, hPowEqBy_145, ?_⟩
  rw [eη]
  have hs : Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2)) ≤ 2 * u ^ 73 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by have := pow_pos hu0 73; linarith, ?_⟩
    have e1 : τ * (2 * l + 2) ≤ u ^ 196 * (S + 2) :=
      calc _ ≤ τ * (S + 2) := mul_le_mul_of_nonneg_left (by linarith) inlInProof_57
        _ ≤ u ^ 196 * (S + 2) := mul_le_mul_of_nonneg_right hPrimesENNRealEqBy (by linarith)
    have e2 : S * u ^ 196 = u ^ 195 := eSImpl_2 195
    have e3Impl := hupImpl 148 195 (by norm_num)
    have e4 := hupImpl 148 196 (by norm_num)
    have e5 : u ^ 148 ≤ u ^ 147 * (1 / 100) ^ 1 := hsmImpl 147 1
    have e6 := hupImpl 146 147 (by norm_num)
    have e7Impl : (2 * u ^ 73) ^ 2 = 4 * u ^ 146 := by ring
    rw [e7Impl]
    linarith
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.PowRpowInvNatCastRpowInvNatCastPowTheory

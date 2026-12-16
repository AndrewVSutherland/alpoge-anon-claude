module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl

theorem expPos_6 (c c' : ℕ) {u T : ℝ} (hu : 200 ≤ u) (hT : 50 * u ^ (c' + 1) ≤ T) {q₀ : ℕ}
    (hq : u ^ (c + c' + 4) ≤ q₀) :
    ∃ (η : ℝ) (Lp K : ℕ), 0 < η ∧ η ≤ 1 / 50 ∧ η ≤ (u ^ c')⁻¹ ∧ η ≤ u⁻¹ ∧ T⁻¹ ≤ η ∧
      q₀ * (1 - 6 / u) ≤ Real.exp (Lp * η) ∧ Real.exp (Lp * η) ≤ q₀ * (1 - 4 / u) ∧
      Real.exp (Lp * η) ≤ q₀ * (1 - 1 / T) ∧ Real.log q₀ ≤ Lp * η + 7 / u ∧
      u ^ c' ≤ Real.exp (Lp * η) ∧ 2 ≤ Real.exp (Lp * η) ∧ K ≤ 2 * Lp ∧
      4 * u ^ (c + 2) * Real.exp (Lp * η) ≤ Real.exp (K * η) ∧
      Real.exp (K * η) ≤ 8 * u ^ (c + 2) * q₀ ∧ (K : ℝ) ≤ 100 * u ^ (c' + 1) * Real.log q₀ := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hGenEqBy : ∀ n : ℕ, 1 ≤ u ^ n := fun n => one_le_pow₀ hu1
  have hValuationEqZeroLtIff_2 : ∀ n : ℕ, 0 < u ^ n := fun n => pow_pos hu0 n
  have hui : 0 < u⁻¹ := inv_pos.2 hu0
  have hByIdentity_598 : u⁻¹ ≤ 1 / 200 := by
    rw [show (1 : ℝ) / 200 = (200 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) hu
  have hPowEqLeTrans_29 : 4 / u = 4 * u⁻¹ := by ring
  have hHuIdentity_2 : 6 / u = 6 * u⁻¹ := by ring
  have hMulIdentity_255 : 7 / u = 7 * u⁻¹ := by ring
  set P : ℝ := u ^ (c' + 1) with hP
  have hP0 : 0 < P := hValuationEqZeroLtIff_2 (c' + 1)
  set η : ℝ := (50 * P)⁻¹ with hη
  have hP1 : u ^ c' ≤ P := pow_le_pow_right₀ hu1 (Nat.le_succ c')
  have hP2 : u ≤ P := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ P := pow_le_pow_right₀ hu1 (by omega)
  have hValueNonneg_21 : 0 < η := inv_pos.2 (by linarith)
  have hLe_62 : η ≤ 1 / 50 := by
    rw [hη, show (1 : ℝ) / 50 = (50 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [hGenEqBy (c' + 1)])
  have hPowEqBy_14 : η ≤ (u ^ c')⁻¹ := by
    rw [hη]; exact inv_anti₀ (hValuationEqZeroLtIff_2 c') (by linarith)
  have hByIdentity_6 : η ≤ u⁻¹ := by
    rw [hη]; exact inv_anti₀ hu0 (by linarith)
  have hTendstoRpowAtTopIdentity : T⁻¹ ≤ η := by
    rw [hη]; exact inv_anti₀ (by linarith) hT
  have hMemOpenIdentity : η⁻¹ = 50 * P := by rw [hη, inv_inv]
  have hLogBound_46 : u ^ (c + 3) ≤ (q₀ : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by omega)) hq
  have hSqrtEqLeTrans_2 : u ^ (c' + 1) ≤ (q₀ : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by omega)) hq
  have hq0Impl : (0 : ℝ) < q₀ := lt_of_lt_of_le (hValuationEqZeroLtIff_2 _) hq
  set s : ℝ := 1 - 4 / u with hs
  have hs1 : s ≤ 1 := by rw [hs, hPowEqLeTrans_29]; linarith
  have hs2Impl : 1 / 2 ≤ s := by rw [hs, hPowEqLeTrans_29]; linarith
  have hs0 : 0 < s := by linarith
  have hMemFilterDistinct_2 : 0 < (q₀ : ℝ) * s := mul_pos hq0Impl hs0
  have hMulEqBy_168 : (q₀ : ℝ) / 2 ≤ q₀ * s := by
    have := mul_le_mul_of_nonneg_left hs2Impl hq0Impl.le
    linarith
  set v : ℝ := Real.log (q₀ * s) with hvImpl
  have hv0Impl : 0 ≤ v := Real.log_nonneg (by linarith [hGenEqBy (c' + 1)])
  have hExpEqExpLog_5 : Real.exp v = q₀ * s := Real.exp_log hMemFilterDistinct_2
  have polynomialAeval_26 : v ≤ Real.log q₀ := by
    rw [hvImpl, Real.log_mul hq0Impl.ne' hs0.ne']; linarith [Real.log_nonpos hs0.le hs1]
  set Lp : ℕ := ⌊v / η⌋₊ with hL
  have hL0Impl : (Lp : ℝ) ≤ v / η := Nat.floor_le (div_nonneg hv0Impl hValueNonneg_21.le)
  have hL1Impl : (Lp : ℝ) * η ≤ v := (le_div_iff₀ hValueNonneg_21).1 hL0Impl
  have hL2 : v < ((Lp : ℝ) + 1) * η := (div_lt_iff₀ hValueNonneg_21).1 (Nat.lt_floor_add_one _)
  have hLogHeightIdentity_3 : v < (Lp : ℝ) * η + η := by rw [add_mul, one_mul] at hL2; exact hL2
  have hupImpl : Real.exp (Lp * η) ≤ q₀ * s := by rw [← hExpEqExpLog_5]; exact Real.exp_le_exp.2 hL1Impl
  have hlowImpl : (q₀ : ℝ) * (1 - 6 / u) ≤ Real.exp (Lp * η) := by
    have h1 : Real.exp (v + -η) ≤ Real.exp (Lp * η) := Real.exp_le_exp.2 (by linarith)
    have h2 : 1 - η ≤ Real.exp (-η) := by have := Real.add_one_le_exp (-η); linarith
    rw [Real.exp_add, hExpEqExpLog_5] at h1
    have hs' : s = 1 - 4 * u⁻¹ := by rw [hs, hPowEqLeTrans_29]
    have h3 : 1 - 6 / u ≤ s * (1 - η) := by
      rw [mul_sub, mul_one, hHuIdentity_2]; linarith [mul_le_of_le_one_left hValueNonneg_21.le hs1]
    have h4 : (q₀ : ℝ) * (s * (1 - η)) ≤ q₀ * s * Real.exp (-η) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hMemFilterDistinct_2.le
    calc (q₀ : ℝ) * (1 - 6 / u) ≤ q₀ * (s * (1 - η)) := mul_le_mul_of_nonneg_left h3 hq0Impl.le
      _ ≤ _ := h4
      _ ≤ _ := h1
  have hExpBound_9 : (q₀ : ℝ) / 2 ≤ Real.exp (Lp * η) := by
    have h1 : (1 : ℝ) / 2 ≤ 1 - 6 / u := by rw [hHuIdentity_2]; linarith
    have := mul_le_mul_of_nonneg_left h1 hq0Impl.le
    linarith
  set w : ℝ := Real.log (4 * u ^ (c + 2)) with hw
  have hPowEqAdd_8 : 1 ≤ 4 * u ^ (c + 2) := by linarith [hGenEqBy (c + 2)]
  have hw0 : 0 ≤ w := Real.log_nonneg hPowEqAdd_8
  have hExpEqExpLog_4 : Real.exp w = 4 * u ^ (c + 2) := Real.exp_log (by linarith)
  set J : ℕ := ⌈w / η⌉₊ with hJImpl
  have hJ1 : w ≤ (J : ℝ) * η := (div_le_iff₀ hValueNonneg_21).1 (Nat.le_ceil _)
  have hJ2 : (J : ℝ) * η < w + η := by
    have := Nat.ceil_lt_add_one (div_nonneg hw0 hValueNonneg_21.le)
    rw [← hJImpl] at this
    have h := mul_lt_mul_of_pos_right this hValueNonneg_21
    rw [add_mul, div_mul_cancel₀ _ hValueNonneg_21.ne', one_mul] at h
    exact h
  set K : ℕ := Lp + J with hK
  have expInProof_150 : (K : ℝ) * η = Lp * η + J * η := by rw [hK]; push_cast; ring
  have hwv : w + 2 * η ≤ v := by
    have hl2Impl : 2 * η ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h8Impl : 4 * u ^ (c + 2) * 2 ≤ q₀ * s := by
      have h4 : u ^ (c + 3) = u ^ (c + 2) * u := pow_succ u (c + 2)
      have h5 := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ u by linarith) (hValuationEqZeroLtIff_2 (c + 2)).le
      linarith
    have hLogEqLogNonneg_17 : Real.log (4 * u ^ (c + 2) * 2) ≤ v :=
      Real.log_le_log (by linarith [hValuationEqZeroLtIff_2 (c + 2)]) h8Impl
    rw [Real.log_mul (by linarith [hValuationEqZeroLtIff_2 (c + 2)] : (0 : ℝ) < 4 * u ^ (c + 2)).ne' (by norm_num)] at hLogEqLogNonneg_17
    rw [hw]; linarith
  have hMulEqLeMulOfOneLeRight_2 : J ≤ Lp := by
    have h1 : (J : ℝ) * η < (Lp : ℝ) * η := by linarith
    have h2 : (J : ℝ) < Lp := lt_of_mul_lt_mul_right h1 hValueNonneg_21.le
    exact_mod_cast h2.le
  refine ⟨η, Lp, K, hValueNonneg_21, hLe_62, hPowEqBy_14, hByIdentity_6, hTendstoRpowAtTopIdentity, hlowImpl, hupImpl, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
  ·
    have : s ≤ 1 - 1 / T := by rw [hs, hPowEqLeTrans_29, one_div]; linarith
    exact le_trans hupImpl (mul_le_mul_of_nonneg_left this hq0Impl.le)
  ·
    set r : ℝ := 1 - 6 / u with hr
    have hr0 : 0 < r := by rw [hr, hHuIdentity_2]; linarith
    have hlr : Real.log (q₀ * r) ≤ Lp * η := by
      have := Real.log_le_log (mul_pos hq0Impl hr0) hlowImpl
      rwa [Real.log_exp] at this
    rw [Real.log_mul hq0Impl.ne' hr0.ne'] at hlr
    have hinv : r⁻¹ ≤ 1 + 7 * u⁻¹ := by
      have hmul : 1 ≤ r * (1 + 7 * u⁻¹) := by
        have e : (1 - 6 * u⁻¹) * (1 + 7 * u⁻¹) = 1 + u⁻¹ - 42 * (u⁻¹ * u⁻¹) := by ring
        have := mul_le_mul_of_nonneg_left hByIdentity_598 hui.le
        rw [hr, hHuIdentity_2, e]; linarith
      calc r⁻¹ ≤ r⁻¹ * (r * (1 + 7 * u⁻¹)) := le_mul_of_one_le_right (inv_nonneg.2 hr0.le) hmul
        _ = 1 + 7 * u⁻¹ := by field_simp
    have := Real.one_sub_inv_le_log_of_pos hr0
    rw [hMulIdentity_255]; linarith
  ·
    have h4 : u ^ (c' + 1) = u ^ c' * u := pow_succ u c'
    have h5 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ u by linarith) (hValuationEqZeroLtIff_2 c').le
    linarith
  · linarith
  · have h1 : Real.exp (Lp * η + w) ≤ Real.exp (K * η) := Real.exp_le_exp.2 (by rw [expInProof_150]; linarith)
    rw [Real.exp_add, hExpEqExpLog_4] at h1
    linarith
  · have h1 : Real.exp (K * η) ≤ Real.exp (v + w + η) := Real.exp_le_exp.2 (by rw [expInProof_150]; linarith)
    rw [Real.exp_add, Real.exp_add, hExpEqExpLog_5, hExpEqExpLog_4] at h1
    have he : Real.exp η ≤ 2 := by
      have h2 : η ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      calc Real.exp η ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h2
        _ = 2 := Real.exp_log (by norm_num)
    have hMetricEqBy : (q₀ : ℝ) * s ≤ q₀ := mul_le_of_le_one_right hq0Impl.le hs1
    calc Real.exp (K * η) ≤ q₀ * s * (4 * u ^ (c + 2)) * Real.exp η := h1
      _ ≤ q₀ * (4 * u ^ (c + 2)) * 2 := by gcongr
      _ = 8 * u ^ (c + 2) * q₀ := by ring
  ·
    have hK2 : (K : ℝ) ≤ 2 * Lp := by exact_mod_cast (show K ≤ 2 * Lp by omega)
    have basisInProof_18 : (Lp : ℝ) ≤ 50 * P * v := by rw [div_eq_mul_inv, hMemOpenIdentity] at hL0Impl; linarith
    have := mul_le_mul_of_nonneg_left polynomialAeval_26 (by linarith : (0 : ℝ) ≤ 100 * P)
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl

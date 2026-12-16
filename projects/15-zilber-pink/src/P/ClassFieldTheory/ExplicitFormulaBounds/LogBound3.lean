import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare

namespace DeductionImpl
namespace VonMangoldtArithmeticFunctionTheory

open Complex

private def allRange_2 (k : ℕ) : Bool :=
  decide (2 ≤ k) && [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].all
    (fun p => !(k % p == 0) || (List.range 12).any (fun e => p ^ e == k))

private lemma allRangeEqTrue_2 (k : ℕ) (hk : k ≤ 3000) (h : IsPrimePow k) :
    allRange_2 k = true := by
  have h2 := h.two_le
  obtain ⟨q, e, hq, he, rfl⟩ := (isPrimePow_nat_iff _).1 h
  have key : ∀ p : ℕ, p.Prime → q ^ e % p = 0 → ∃ f, f < 12 ∧ p ^ f = q ^ e := by
    intro p hp hd
    have hd' : p ∣ q ^ e := Nat.dvd_of_mod_eq_zero hd
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hd')
    subst hpq
    refine ⟨e, ?_, rfl⟩
    by_contra hlt
    have h12 : 12 ≤ e := by omega
    have h1 : 2 ^ 12 ≤ p ^ e :=
      le_trans (Nat.pow_le_pow_left hp.two_le 12) (Nat.pow_le_pow_right hp.pos h12)
    have h3 := h1.trans hk
    norm_num at h3
  have hallImpl : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53],
      (!(q ^ e % p == 0) || (List.range 12).any (fun f => p ^ f == q ^ e)) = true := by
    intro p hp
    have hpp : p.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> norm_num
    by_cases hd : q ^ e % p = 0
    · obtain ⟨f, hf, hpf⟩ := key p hpp hd
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
      exact Or.inr ⟨f, hf, hpf⟩
    · simp [hd]
  simp only [allRange_2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨h2, hallImpl⟩

private lemma logBound_176 : (1 : ℝ) ≤ Real.log 3 := by
  have := Real.log_le_log (Real.exp_pos 1)
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
  rwa [Real.log_exp] at this

private lemma addLeLog_26 (M : ℝ) (a b : ℕ) (hab : (2 : ℝ) ^ a * 3 ^ b ≤ M) :
    (a : ℝ) * 0.6931471803 + b ≤ Real.log M := by
  have l2Impl := Real.log_two_gt_d9
  have expLeNorm := logBound_176
  have hpos : (0 : ℝ) < 2 ^ a * 3 ^ b := by positivity
  have differentiableOnEqExp : Real.log ((2 : ℝ) ^ a * 3 ^ b) = a * Real.log 2 + b * Real.log 3 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h1 := Real.log_le_log hpos hab
  have ha : (0 : ℝ) ≤ a := by positivity
  have hb : (0 : ℝ) ≤ b := by positivity
  nlinarith [mul_le_mul_of_nonneg_left l2Impl.le ha, mul_le_mul_of_nonneg_left expLeNorm hb]

private lemma iicLeLog_8 (x M : ℝ) (B c a b : ℕ) (r : ℝ) (hB : B ≤ 3000)
    (hxB : x < (B : ℝ) + 1) (hAevalEqZero : M ≤ x) (hab : (2 : ℝ) ^ a * 3 ^ b ≤ M) (hr0 : 0 ≤ r)
    (hr : r ^ 2 ≤ M)
    (hcountImpl : ((Finset.range (B + 1)).filter (fun k => allRange_2 k = true)).card ≤ c)
    (hc : (c : ℝ) ≤ 3 / 2 * r * ((a : ℝ) * 0.6931471803 + b)) :
    (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) ≤ 3 / 2 * √x * Real.log x := by
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hab
  have hL := addLeLog_26 M a b hab
  have hL0Impl : (0 : ℝ) ≤ (a : ℝ) * 0.6931471803 + b := by positivity
  have hx0 : 0 ≤ x := hM.le.trans hAevalEqZero
  have hfl : ⌊x⌋₊ ≤ B := by
    have : ⌊x⌋₊ < B + 1 := (Nat.floor_lt hx0).2 (by exact_mod_cast hxB)
    omega
  have hsub : (Finset.Iic ⌊x⌋₊).filter IsPrimePow ⊆
      (Finset.range (B + 1)).filter (fun k => allRange_2 k = true) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_range] at hk ⊢
    exact ⟨by omega, allRangeEqTrue_2 k (by omega) hk.2⟩
  have h1 : (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) ≤ c := by
    exact_mod_cast (Finset.card_le_card hsub).trans hcountImpl
  have hrs : r ≤ √x := by
    have := Real.sqrt_le_sqrt (hr.trans hAevalEqZero)
    rwa [Real.sqrt_sq hr0] at this
  have hLLeLam := hL.trans (Real.log_le_log hM hAevalEqZero)
  calc (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) ≤ c := h1
    _ ≤ 3 / 2 * r * ((a : ℝ) * 0.6931471803 + b) := hc
    _ ≤ 3 / 2 * √x * Real.log x := by
      apply mul_le_mul (by linarith) hLLeLam hL0Impl (by positivity)

theorem iicLeLog (x : ℝ) (hx : 2 ≤ x) (hx' : x ≤ 3000) :
    (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) ≤ 3 / 2 * √x * Real.log x := by
  rcases lt_or_ge x 3 with h3 | h3
  · exact iicLeLog_8 x 2 2 1 1 0 1.41 (by norm_num) (by push_cast; linarith) hx
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 4 with h4 | h4
  · exact iicLeLog_8 x 3 3 2 0 1 1.73 (by norm_num) (by push_cast; linarith) h3
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 7 with h7 | h7
  · exact iicLeLog_8 x 4 6 4 2 0 2 (by norm_num) (by push_cast; linarith) h4
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 9 with h9Impl | h9Impl
  · exact iicLeLog_8 x 7 8 6 1 1 2.64 (by norm_num) (by push_cast; linarith) h7
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 16 with expInProof_148 | expInProof_148
  · exact iicLeLog_8 x 9 15 9 3 0 3 (by norm_num) (by push_cast; linarith) h9Impl
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 31 with h31 | h31
  · exact iicLeLog_8 x 16 30 16 4 0 4 (by norm_num) (by push_cast; linarith) expInProof_148
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 61 with hPowEqOneLePow | hPowEqOneLePow
  · exact iicLeLog_8 x 31 60 25 3 1 5.56 (by norm_num) (by push_cast; linarith) h31
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 131 with hLtOrGe_2 | hLtOrGe_2
  · exact iicLeLog_8 x 61 130 44 4 1 7.81 (by norm_num) (by push_cast; linarith) hPowEqOneLePow
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 331 with hLtOrGe_4 | hLtOrGe_4
  · exact iicLeLog_8 x 131 330 83 7 0 11.44 (by norm_num) (by push_cast; linarith) hLtOrGe_2
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 729 with hPowEqPowLePowRight_69 | hPowEqPowLePowRight_69
  · exact iicLeLog_8 x 331 728 151 8 0 18.19 (by norm_num) (by push_cast; linarith) hLtOrGe_4
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 1427 with hLtOrGe | hLtOrGe
  · exact iicLeLog_8 x 729 1426 252 9 0 27 (by norm_num) (by push_cast; linarith) hPowEqPowLePowRight_69
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 2411 with hLtOrGe_3 | hLtOrGe_3
  · exact iicLeLog_8 x 1427 2410 392 10 0 37.77 (by norm_num) (by push_cast; linarith)
      hLtOrGe (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  exact iicLeLog_8 x 2411 3000 466 11 0 49.1 (by norm_num) (by push_cast; linarith)
    hLtOrGe_3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

private lemma logBound_688 (t : ℝ) (ht : 3 ≤ t) (ht' : t ≤ 3000) :
    √t ≤ Real.log t * (3 / 4 * Real.log t + 3 / 2) := by
  have l2Impl := Real.log_two_gt_d9
  have iteratedPreimage : ∀ a b ρ l : ℝ, 0 < a → a ≤ t → t ≤ b → 0 ≤ ρ → b ≤ ρ ^ 2 → 0 ≤ l →
      l ≤ Real.log a → ρ ≤ l * (3 / 4 * l + 3 / 2) →
      √t ≤ Real.log t * (3 / 4 * Real.log t + 3 / 2) := by
    intro a b ρ l ha hat htbImpl hρ hb hl hla hPowEqPowLePowOfLeOne
    have h1 : √t ≤ ρ := by
      have := Real.sqrt_le_sqrt (htbImpl.trans hb)
      rwa [Real.sqrt_sq hρ] at this
    have h2 : l ≤ Real.log t := hla.trans (Real.log_le_log ha hat)
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℝ) ≤ 3 / 4 * (Real.log t + l) + 3 / 2)]
  have lp : ∀ n : ℕ, Real.log ((2 : ℝ) ^ n) = n * Real.log 2 := fun n => by rw [Real.log_pow]
  rcases le_or_gt t 4 with h4 | h4
  · exact iteratedPreimage 3 4 2 1 (by norm_num) ht h4 (by norm_num) (by norm_num) (by norm_num)
      logBound_176 (by norm_num)
  rcases le_or_gt t 8 with h8Impl | h8Impl
  · have := lp 2
    norm_num at this
    exact iteratedPreimage 4 8 2.83 1.3862 (by norm_num) h4.le h8Impl (by norm_num) (by norm_num)
      (by norm_num) (by rw [this]; linarith) (by norm_num)
  rcases le_or_gt t 16 with expInProof_148 | expInProof_148
  · have := lp 3
    norm_num at this
    exact iteratedPreimage 8 16 4 2.0794 (by norm_num) h8Impl.le expInProof_148 (by norm_num) (by norm_num)
      (by norm_num) (by rw [this]; linarith) (by norm_num)
  rcases le_or_gt t 64 with hMDivisibility | hMDivisibility
  · have := lp 4
    norm_num at this
    exact iteratedPreimage 16 64 8 2.7725 (by norm_num) expInProof_148.le hMDivisibility (by norm_num) (by norm_num)
      (by norm_num) (by rw [this]; linarith) (by norm_num)
  rcases le_or_gt t 256 with hEqInProof_54 | hEqInProof_54
  · have := lp 6
    norm_num at this
    exact iteratedPreimage 64 256 16 4.1588 (by norm_num) hMDivisibility.le hEqInProof_54 (by norm_num) (by norm_num)
      (by norm_num) (by rw [this]; linarith) (by norm_num)
  rcases le_or_gt t 900 with hPowIdentity_87 | hPowIdentity_87
  · have := lp 8
    norm_num at this
    exact iteratedPreimage 256 900 30 5.545 (by norm_num) hEqInProof_54.le hPowIdentity_87 (by norm_num) (by norm_num)
      (by norm_num) (by rw [this]; linarith) (by norm_num)
  rcases le_or_gt t 1024 with hLogIdentity_42 | hLogIdentity_42
  · have := lp 9
    norm_num at this
    exact iteratedPreimage 512 1024 32 6.2383 (by norm_num) (by linarith) hLogIdentity_42 (by norm_num)
      (by norm_num) (by norm_num) (by rw [this]; linarith) (by norm_num)
  rcases le_or_gt t 2048 with hLeOrGt | hLeOrGt
  · have := lp 10
    norm_num at this
    exact iteratedPreimage 1024 2048 45.26 6.9314 (by norm_num) hLogIdentity_42.le hLeOrGt (by norm_num)
      (by norm_num) (by norm_num) (by rw [this]; linarith) (by norm_num)
  · have := lp 11
    norm_num at this
    exact iteratedPreimage 2048 3000 54.78 7.6246 (by norm_num) hLeOrGt.le ht' (by norm_num)
      (by norm_num) (by norm_num) (by rw [this]; linarith) (by norm_num)

theorem logBound_204 (x : ℝ) (hx : 2 ≤ x) (hx' : x ≤ 3000) :
    StarIdentityConstantCoeffCondition x ≤ 3 / 2 * √x * Real.log x := by
  have l2Impl := Real.log_two_gt_d9
  have hl2Impl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfc : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => 1 / Real.log t) MeasureTheory.volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1Impl : 1 < t := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.div (Real.continuousAt_log (by linarith)) (Real.log_pos ht1Impl).ne'
  have finsuppSingle_53 : ∀ y : ℝ, 2 ≤ y → y ≤ 3 → ∫ t in (2 : ℝ)..y, 1 / Real.log t ≤ 1.4428 := by
    intro y hy hy3Impl
    have hmono : ∫ t in (2 : ℝ)..y, 1 / Real.log t ≤ ∫ t in (2 : ℝ)..y, 1 / Real.log 2 := by
      apply intervalIntegral.integral_mono_on hy (hfc 2 y le_rfl hy) intervalIntegrable_const
      intro t ht
      exact one_div_le_one_div_of_le hl2Impl (Real.log_le_log (by norm_num) ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hc : 1 / Real.log 2 ≤ 1.4428 := by
      rw [div_le_iff₀ hl2Impl]
      linarith
    have hc0 : 0 ≤ 1 / Real.log 2 := by positivity
    nlinarith
  have hsq : ∀ (y ρ : ℝ), 0 ≤ ρ → ρ ^ 2 ≤ y → ρ ≤ √y := by
    intro y ρ hρ h
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hρ] at this
  unfold StarIdentityConstantCoeffCondition
  rcases le_or_gt x 3 with h3 | h3
  · have h1 := finsuppSingle_53 x hx h3
    have hs : (1.41 : ℝ) ≤ √x := hsq x 1.41 (by norm_num) (by norm_num; linarith)
    have hl : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    nlinarith
  have hpos : ∀ t ∈ Set.uIcc (3 : ℝ) x, 3 ≤ t := by
    intro t ht
    rw [Set.uIcc_of_le h3.le] at ht
    exact ht.1
  have hderiv : ∀ t ∈ Set.uIcc (3 : ℝ) x, HasDerivAt (fun y => 3 / 2 * √y * Real.log y)
      (3 / 2 * (1 / (2 * √t)) * Real.log t + 3 / 2 * √t * t⁻¹) t := by
    intro t ht
    have ht0Impl : 0 < t := by linarith [hpos t ht]
    have hs := (Real.hasDerivAt_sqrt ht0Impl.ne').const_mul (3 / 2)
    exact hs.mul (Real.hasDerivAt_log ht0Impl.ne')
  have hgcImpl : ContinuousOn (fun t => 3 / 2 * (1 / (2 * √t)) * Real.log t + 3 / 2 * √t * t⁻¹)
      (Set.uIcc (3 : ℝ) x) := by
    intro t ht
    have ht0Impl : 0 < t := by linarith [hpos t ht]
    have hs0 : 2 * √t ≠ 0 := by positivity
    apply ContinuousAt.continuousWithinAt
    exact ((continuousAt_const.mul (continuousAt_const.div
      (continuousAt_const.mul Real.continuous_sqrt.continuousAt) hs0)).mul
      (Real.continuousAt_log ht0Impl.ne')).add
      ((continuousAt_const.mul Real.continuous_sqrt.continuousAt).mul
      (continuousAt_inv₀ ht0Impl.ne'))
  have hmono : ∫ t in (3 : ℝ)..x, 1 / Real.log t ≤
      ∫ t in (3 : ℝ)..x, (3 / 2 * (1 / (2 * √t)) * Real.log t + 3 / 2 * √t * t⁻¹) := by
    apply intervalIntegral.integral_mono_on h3.le (hfc 3 x (by norm_num) h3.le)
      hgcImpl.intervalIntegrable
    intro t ht
    have ht0Impl : 0 < t := by linarith [ht.1]
    have hs : 0 < √t := Real.sqrt_pos.2 ht0Impl
    have hL : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hst : √t * √t = t := Real.mul_self_sqrt ht0Impl.le
    have key := logBound_688 t ht.1 (ht.2.trans hx')
    have e1 : 3 / 2 * (1 / (2 * √t)) * Real.log t + 3 / 2 * √t * t⁻¹ =
        (3 / 4 * Real.log t + 3 / 2) / √t := by
      rw [show t⁻¹ = 1 / (√t * √t) by rw [hst, inv_eq_one_div]]
      field_simp
      ring
    rw [e1, div_le_div_iff₀ hL hs]
    nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hgcImpl.intervalIntegrable] at hmono
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfc 2 3 le_rfl (by norm_num))
    (hfc 3 x (by norm_num) h3.le)]
  have h1 := finsuppSingle_53 3 (by norm_num) le_rfl
  have hEquivIdentity : (1.73 : ℝ) ≤ √3 := hsq 3 1.73 (by norm_num) (by norm_num)
  have realInProof_36 := logBound_176
  have hmapSpan : (1.4428 : ℝ) ≤ 3 / 2 * √3 * Real.log 3 := by nlinarith
  linarith

end VonMangoldtArithmeticFunctionTheory
end DeductionImpl

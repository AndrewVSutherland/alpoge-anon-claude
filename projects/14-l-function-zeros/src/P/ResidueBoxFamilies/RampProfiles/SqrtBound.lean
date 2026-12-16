module

public import Mathlib

@[expose] public section

noncomputable section

namespace ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.RpowNonnegRpowMulTheory

private theorem addBound_665 {x E e A B s C : ℝ} (hx : 0 ≤ x) (hE : 0 ≤ E) (hA : A ≤ s * B)
    (hB : 0 ≤ B) (hs : 0 ≤ s) (insertInProof_7 : s * E ≤ e) (hC : 2 * s ≤ C) :
    (2 * x + E) * A ≤ (C * x + e) * B := by
  calc (2 * x + E) * A ≤ (2 * x + E) * (s * B) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = (2 * s * x + s * E) * B := by ring
    _ ≤ (C * x + e) * B :=
        mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hC hx]) hB

private theorem sqrtLePow_13 {T Θ N C : ℝ} {M : ℕ} (coefficientNormInProof : 1 ≤ T) (hΘ : 100 ≤ Θ) (hN1 : 1 ≤ N)
    (hM : (M : ℝ) ≤ Θ) (hLogBound_68 : Real.log T ≤ Θ) (hC : 15 ≤ C) :
    2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T + 1 / T ≤
      Θ ^ C * N := by
  have hT0Impl : 0 < T := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have inlInr : (0 : ℝ) ≤ N := by linarith
  have hsN : Real.sqrt N ≤ N := by
    calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hN1 (by norm_num))
      _ = N := Real.sqrt_sq inlInr
  have hMulEqMulNonneg_99 : 0 ≤ Θ * N := mul_nonneg hFrameIdentity_4 inlInr
  have hSqrtEqBy : 1 ≤ Θ * N := by
    have h := mul_le_mul hOneStrictBound_2 hN1 zero_le_one hFrameIdentity_4
    linarith
  have hSqrtEqBy_32 : Real.sqrt ((M : ℝ) * N) ≤ Θ * N := by
    calc Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt ((Θ * N) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right hM inlInr,
            mul_le_mul_of_nonneg_left hSqrtEqBy hMulEqMulNonneg_99])
      _ = Θ * N := Real.sqrt_sq hMulEqMulNonneg_99
  have hLogEqLogNonneg_5 : 0 ≤ Real.log T := Real.log_nonneg coefficientNormInProof
  have hBlockTriangularEqMatrix : 1 / T ≤ N := by
    rw [div_le_iff₀ hT0Impl]
    have h := mul_le_mul hN1 coefficientNormInProof zero_le_one inlInr
    linarith
  have hPowEqPowNonneg_8 : (0 : ℝ) ≤ (2 * Θ) ^ 11 := pow_nonneg (by linarith) 11
  have ha := mul_le_mul_of_nonneg_left hsN (pow_nonneg hFrameIdentity_4 5)
  have hb : (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T ≤ (2 * Θ) ^ 11 * (Θ * N) * Θ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hSqrtEqBy_32 hPowEqPowNonneg_8) hLogBound_68 hLogEqLogNonneg_5 (mul_nonneg hPowEqPowNonneg_8 hMulEqMulNonneg_99)
  have hPowEqBy_540 : Θ ^ 15 ≤ Θ ^ C := by
    have h := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 hC
    rwa [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have primrecGt : Θ ^ 5 ≤ Θ ^ 13 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have p0 : 1 ≤ Θ ^ 13 := one_le_pow₀ hOneStrictBound_2
  have p2 : 10000 ≤ Θ ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 2
    norm_num at h
    linarith
  have hPN : 0 ≤ Θ ^ 13 * N := mul_nonneg (zero_le_one.trans p0) inlInr
  have key : 2 * (Θ ^ 5 * N) + (2 * Θ) ^ 11 * (Θ * N) * Θ + N ≤ Θ ^ 15 * N := by
    have e1 : (2 * Θ) ^ 11 * (Θ * N) * Θ = 2048 * (Θ ^ 13 * N) := by ring
    have e2 : Θ ^ 15 * N = Θ ^ 2 * (Θ ^ 13 * N) := by ring
    rw [e1, e2]
    linarith [mul_le_mul_of_nonneg_right primrecGt inlInr, mul_le_mul_of_nonneg_right p0 inlInr,
      mul_le_mul_of_nonneg_right p2 hPN]
  calc _ ≤ 2 * (Θ ^ 5 * N) + (2 * Θ) ^ 11 * (Θ * N) * Θ + N := by linarith
    _ ≤ Θ ^ 15 * N := key
    _ ≤ Θ ^ C * N := mul_le_mul_of_nonneg_right hPowEqBy_540 inlInr

private theorem powBoundInProof_1707 {T Θ : ℝ} {c : ℕ} (hc : 20000 ≤ c) (coefficientNormInProof : 1 ≤ T) (hΘ : 100 ≤ Θ)
    (hPowBound_3 : Θ ^ c ≤ T) : (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have hT0Impl : 0 < T := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hu : Θ ^ 20 ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 20) ^ 1000 ≤ (T ^ (1 / 1000 : ℝ)) ^ 1000 := by
      rw [← pow_mul, ← Real.rpow_natCast (T ^ (1 / 1000 : ℝ)), ← Real.rpow_mul hT0Impl.le]
      have h3 : (1 / 1000 : ℝ) * ((1000 : ℕ) : ℝ) = 1 := by norm_num
      rw [h3, Real.rpow_one]
      exact (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowBound_3
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hT0Impl.le _) h1
  have h2 : (2 * Θ) ^ 10 ≤ Θ ^ 20 := by
    have memComplSingletonIff_2 : 2 * Θ ≤ Θ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Θ) hFrameIdentity_4
      linarith
    calc (2 * Θ) ^ 10 ≤ (Θ ^ 2) ^ 10 := pow_le_pow_left₀ (by linarith) memComplSingletonIff_2 10
      _ = Θ ^ 20 := by rw [← pow_mul]
  have hexpImpl : (1 / 1000 : ℝ) + -(1 / 4 : ℝ) ≤ -((1 / 3 : ℝ) ^ 6) := by norm_num
  calc (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (1 / 1000 : ℝ) * T ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (h2.trans hu) (Real.rpow_nonneg hT0Impl.le _)
    _ = T ^ ((1 / 1000 : ℝ) + -(1 / 4 : ℝ)) := (Real.rpow_add hT0Impl _ _).symm
    _ ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hexpImpl

private theorem sqrtLePow_16 {T CutOutInWeightContainsSpecial : ℝ} {c : ℕ} (hT : (100 : ℝ) ^ c ≤ T)
    (hcKImpl : 1000 * Real.sqrt CutOutInWeightContainsSpecial ≤ c) :
    3 * Real.sqrt CutOutInWeightContainsSpecial * T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : 0 < T := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hLogEqBy_19 : 6 * Real.log 2 ≤ Real.log 100 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 6) (by norm_num : (2 : ℝ) ^ 6 ≤ 100)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hLogBound_42 : (c : ℝ) * Real.log 100 ≤ Real.log T := by
    have h := Real.log_le_log (by positivity) hT
    rwa [Real.log_pow] at h
  have hw : 3 * Real.sqrt CutOutInWeightContainsSpecial ≤ T ^ (26 / 19683 : ℝ) := by
    rw [Real.rpow_def_of_pos hT0Impl]
    have h := Real.add_one_le_exp (Real.log T * (26 / 19683))
    linarith [mul_le_mul_of_nonneg_left hLogEqBy_19 hc0,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hc0]
  have hexpImpl : -((1 / 3 : ℝ) ^ 9) = -((1 / 3 : ℝ) ^ 6) + 26 / 19683 := by norm_num
  rw [hexpImpl, Real.rpow_add hT0Impl, mul_comm (T ^ (-((1 / 3 : ℝ) ^ 6)))]
  exact mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg hT0Impl.le _)

theorem sqrtBound_31 {T Θ N ε δ C CutOutInWeightContainsSpecial : ℝ} {M M₁ c : ℕ} (hc : 20000 ≤ c) (hT : (100 : ℝ) ^ c ≤ T)
    (hΘ : 100 ≤ Θ) (hPowBound_3 : Θ ^ c ≤ T) (hN1 : 1 ≤ N) (hM : (M : ℝ) ≤ Θ) (hM₁ : 1 ≤ (M₁ : ℝ))
    (hKc : 0 < CutOutInWeightContainsSpecial) (lieInProof_141 : (M : ℝ) ≤ CutOutInWeightContainsSpecial * M₁) (hLogBound_68 : Real.log T ≤ Θ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hC : 15 ≤ C) (hCK : 2 * Real.sqrt CutOutInWeightContainsSpecial ≤ C) (hcKImpl : 1000 * Real.sqrt CutOutInWeightContainsSpecial ≤ c) :
    2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T + 1 / T ≤ Θ ^ C * N ∧
    ((2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) + (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ))) *
        Real.sqrt ((M : ℝ) * N) ≤ (C * ε + T ^ (-((1 / 3 : ℝ) ^ 9))) * Real.sqrt ((M₁ : ℝ) * N) ∧
    (2 * δ + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * Real.sqrt ((M : ℝ) * N) ≤
        (C * δ + T ^ (-((1 / 3 : ℝ) ^ 9))) * Real.sqrt ((M₁ : ℝ) * N) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : 0 < T := by linarith
  have inlInr : (0 : ℝ) ≤ N := by linarith
  have hsK : 0 ≤ Real.sqrt CutOutInWeightContainsSpecial := Real.sqrt_nonneg CutOutInWeightContainsSpecial
  have hB0 : 0 ≤ Real.sqrt ((M₁ : ℝ) * N) := Real.sqrt_nonneg _
  have hA : Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt CutOutInWeightContainsSpecial * Real.sqrt ((M₁ : ℝ) * N) := by
    rw [← Real.sqrt_mul hKc.le]
    apply Real.sqrt_le_sqrt
    linarith [mul_le_mul_of_nonneg_right lieInProof_141 inlInr]
  have hPowEqRpowNonneg_13 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_nonneg hT0Impl.le _
  have hPowEqRpowNonneg_7 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg hT0Impl.le _
  have hPowIdentity_203 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hClosedBallMembership : 0 ≤ (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) :=
    mul_nonneg (pow_nonneg (by linarith) 10) (Real.rpow_nonneg hT0Impl.le _)
  have hX := powBoundInProof_1707 hc coefficientNormInProof hΘ hPowBound_3
  have vAdd_7 := sqrtLePow_16 hT hcKImpl
  refine ⟨sqrtLePow_13 coefficientNormInProof hΘ hN1 hM hLogBound_68 hC, ?_, ?_⟩
  · have hE : Real.sqrt CutOutInWeightContainsSpecial * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
        (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ))) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h := mul_le_mul_of_nonneg_left (show T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
        (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ 3 * T ^ (-((1 / 3 : ℝ) ^ 6)) by linarith) hsK
      linarith
    calc _ = (2 * ε + (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
          (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)))) * Real.sqrt ((M : ℝ) * N) := by ring
      _ ≤ _ := addBound_665 hε (by linarith) hA hB0 hsK hE hCK
  · have hE : Real.sqrt CutOutInWeightContainsSpecial * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) ≤
        T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h := mul_le_mul_of_nonneg_left (show T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))
        ≤ 3 * T ^ (-((1 / 3 : ℝ) ^ 6)) by linarith) hsK
      linarith
    calc _ = (2 * δ + (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)))) *
          Real.sqrt ((M : ℝ) * N) := by ring
      _ ≤ _ := addBound_665 hδ (by linarith) hA hB0 hsK hE hCK

end ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.RpowNonnegRpowMulTheory

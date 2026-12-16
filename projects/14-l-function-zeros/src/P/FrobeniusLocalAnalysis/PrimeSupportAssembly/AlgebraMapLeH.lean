module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpGe

@[expose] public section

noncomputable section

namespace ArtinLSeries

theorem logLePow_124 {θ Z : ℝ} {m : ℕ} (hZImpl : 0 ≤ Z) (hValuePos_26 : 0 ≤ θ)
    (hθ : θ ≤ Real.exp (Z ^ m)) : Real.log (1 + θ) ≤ 1 + Z ^ m := by
  have he : 1 ≤ Real.exp (Z ^ m) := Real.one_le_exp (pow_nonneg hZImpl m)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  calc Real.log (1 + θ) ≤ Real.log (2 * Real.exp (Z ^ m)) :=
        Real.log_le_log (by linarith) (by linarith)
    _ = Real.log 2 + Z ^ m := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ 1 + Z ^ m := by linarith

theorem logLeSqrt_8 {h : ℝ} (hh : 1 ≤ h) : Real.log h ^ 2 ≤ 16 * Real.sqrt h := by
  have h0 : 0 ≤ h := by linarith
  set r := Real.sqrt (Real.sqrt h) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hr2Impl : r ^ 2 = Real.sqrt h := Real.sq_sqrt (Real.sqrt_nonneg h)
  have hr4 : r ^ 4 = h := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2Impl, Real.sq_sqrt h0]
  have differentiableOnEqExp : Real.log h = 4 * Real.log r := by
    rw [← hr4, Real.log_pow]; norm_num
  have hlr : Real.log r ≤ r := by
    have := Real.log_le_sub_one_of_pos hr0; linarith
  have hAlgebraMapNeZero : 0 ≤ Real.log h := Real.log_nonneg hh
  have hLogEqLogNonneg_89 : 0 ≤ Real.log r := by linarith
  calc Real.log h ^ 2 = 16 * Real.log r ^ 2 := by rw [differentiableOnEqExp]; ring
    _ ≤ 16 * r ^ 2 := by gcongr
    _ = 16 * Real.sqrt h := by rw [hr2Impl]

theorem algebraMapLeH (C Z h θ x s algebraMapInProof : ℝ) (m : ℕ) (hZImpl : 100 ≤ Z) (hAddLeZ_2 : 6000 * |C| + 2 ≤ Z) (hx : 1 ≤ x)
    (hxZImpl : x ≤ Z) (hValuePos_26 : 0 ≤ θ) (hθ : θ ≤ Real.exp (Z ^ m)) (hAlgebraMapLeT : |algebraMapInProof| ≤ Z)
    (hh : Z ^ (10 * m + 100) ≤ h) (hs0 : 0 ≤ s) (hvImpl : x ^ 6 * s ≤ Z) :
    C * algebraMapInProof * Z ^ 20 * Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) ^ 2 + 10 ≤ h := by
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ hZ1) hh
  have listHeightLog : 0 < h := by linarith
  have hx0 : 0 < x := by linarith
  have hw0 : 0 ≤ h * x * x ^ 5 * s := by positivity
  have hy : Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹ =
      Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) * (x * (1 + θ)) := by rw [div_inv_eq_mul]
  have differentiableOnEqExp : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) =
      20 * Real.log Z + Real.log (1 + θ + h * x * x ^ 5 * s) + (Real.log x + Real.log (1 + θ)) := by
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hLogEqLogLeSubOneOfPos_2 : Real.log Z ≤ Z := by have := Real.log_le_sub_one_of_pos hZ0; linarith
  have hLogLeLx : Real.log x ≤ Z := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hPosLog_2 := logLePow_124 hZ0.le hValuePos_26 hθ
  have hv0Impl : 0 ≤ x ^ 6 * s := by positivity
  have valuationInProof_86 : Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log (1 + θ) + Real.log h + Z := by
    have hle : 1 + θ + h * x * x ^ 5 * s ≤ (1 + θ) * (h * (1 + x ^ 6 * s)) := by
      have e : h * x * x ^ 5 * s = h * (x ^ 6 * s) := by ring
      have e2 : (1 + θ) * (h * (1 + x ^ 6 * s)) = h + h * (x ^ 6 * s) + θ * h + θ * (h * (x ^ 6 * s)) := by ring
      rw [e, e2]
      have t1 := mul_nonneg hValuePos_26 (mul_nonneg listHeightLog.le hv0Impl)
      have t2 := mul_le_mul_of_nonneg_left hh1Impl hValuePos_26
      rw [mul_one] at t2
      linarith
    have hl1Impl : Real.log (1 + x ^ 6 * s) ≤ x ^ 6 * s := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + x ^ 6 * s by linarith); linarith
    calc Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log ((1 + θ) * (h * (1 + x ^ 6 * s))) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (1 + θ) + (Real.log h + Real.log (1 + x ^ 6 * s)) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      _ ≤ Real.log (1 + θ) + Real.log h + Z := by linarith
  have hLogEqLogNonneg_93 : 0 ≤ Real.log Z := Real.log_nonneg hZ1
  have hLogEqLogNonneg_142 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hLogEqLogNonneg_125 : 0 ≤ Real.log (1 + θ) := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_145 : 0 ≤ Real.log (1 + θ + h * x * x ^ 5 * s) := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_116 : 0 ≤ Real.log h := Real.log_nonneg hh1Impl
  set M : ℝ := Z ^ (m + 1) with hM
  have hZM : Z ≤ M := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (m + 1) := pow_le_pow_right₀ hZ1 (by omega)
  have hPowEqPowLePowRight_213 : Z ^ m ≤ M := pow_le_pow_right₀ hZ1 (by omega)
  have hM1 : 1 ≤ M := le_trans hZ1 hZM
  generalize hΛ : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) = Λ at differentiableOnEqExp ⊢
  have hValueNonneg_23 : 0 ≤ Λ := by rw [differentiableOnEqExp]; positivity
  have hMulBound_48 : Λ ≤ Real.log h + 26 * M := by rw [differentiableOnEqExp]; linarith
  have hSqrtEqBy_25 : Λ ^ 2 ≤ 32 * Real.sqrt h + 1352 * M ^ 2 := by
    have h1 : Λ ^ 2 ≤ (Real.log h + 26 * M) ^ 2 := pow_le_pow_left₀ hValueNonneg_23 hMulBound_48 2
    have h2 := logLeSqrt_8 hh1Impl
    have e : (Real.log h + 26 * M) ^ 2 + (Real.log h - 26 * M) ^ 2 = 2 * Real.log h ^ 2 + 1352 * M ^ 2 := by ring
    have t := sq_nonneg (Real.log h - 26 * M)
    linarith
  have hFrontierEqSphere : C * algebraMapInProof * Z ^ 20 ≤ |C| * Z ^ 21 := by
    calc C * algebraMapInProof * Z ^ 20 ≤ |C * algebraMapInProof * Z ^ 20| := le_abs_self _
      _ = |C| * |algebraMapInProof| * Z ^ 20 := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 20)]
      _ ≤ |C| * Z * Z ^ 20 := by gcongr
      _ = |C| * Z ^ 21 := by ring
  have hPowEqSqNonneg_5 : 0 ≤ Λ ^ 2 := sq_nonneg _
  have hstep1 : C * algebraMapInProof * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by
    calc C * algebraMapInProof * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * Λ ^ 2 := mul_le_mul_of_nonneg_right hFrontierEqSphere hPowEqSqNonneg_5
      _ ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by gcongr
  have hsq : Z ^ 50 ≤ Real.sqrt h := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (Z ^ 50) ^ 2 = Z ^ 100 := by ring
      _ ≤ Z ^ (10 * m + 100) := pow_le_pow_right₀ hZ1 (by omega)
      _ ≤ h := hh
  have hC0Impl : 0 ≤ |C| := abs_nonneg C
  have hPowEqBy_690 : 64 * |C| * Z ^ 21 ≤ Z ^ 50 := by
    have : 64 * |C| ≤ Z ^ 29 := by
      calc 64 * |C| ≤ Z := by linarith
        _ = Z ^ 1 := (pow_one Z).symm
        _ ≤ Z ^ 29 := pow_le_pow_right₀ hZ1 (by omega)
    calc 64 * |C| * Z ^ 21 ≤ Z ^ 29 * Z ^ 21 := by gcongr
      _ = Z ^ 50 := by ring
  have hsh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt listHeightLog.le
  have hSqrtEqBy_12 : |C| * Z ^ 21 * (32 * Real.sqrt h) ≤ h / 2 := by
    have hs0Impl : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
    have : 64 * |C| * Z ^ 21 * Real.sqrt h ≤ Real.sqrt h * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (le_trans hPowEqBy_690 hsq) hs0Impl
    have e : |C| * Z ^ 21 * (32 * Real.sqrt h) = (64 * |C| * Z ^ 21 * Real.sqrt h) / 2 := by ring
    rw [e]
    linarith
  have hM2 : Z ^ 21 * M ^ 2 = Z ^ (2 * m + 23) := by rw [hM]; ring
  have hbig : Z ^ (2 * m + 24) ≤ h :=
    le_trans (pow_le_pow_right₀ hZ1 (by omega)) hh
  have hPowEqBy_235 : Z ≤ Z ^ (2 * m + 24) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (2 * m + 24) := pow_le_pow_right₀ hZ1 (by omega)
  have hpowImpl : Z ^ (2 * m + 24) = Z * Z ^ (2 * m + 23) := by ring
  have hP0 : 0 ≤ Z ^ (2 * m + 23) := by positivity
  have hAlgebraMapEqBy_23 : |C| * Z ^ 21 * (1352 * M ^ 2) + 10 ≤ h / 2 := by
    have e : |C| * Z ^ 21 * (1352 * M ^ 2) = 1352 * |C| * Z ^ (2 * m + 23) := by
      rw [← hM2]; ring
    rw [e]
    have hPowIdentity_653 : 5408 * |C| * Z ^ (2 * m + 23) ≤ Z * Z ^ (2 * m + 23) :=
      mul_le_mul_of_nonneg_right (by linarith) hP0
    rw [← hpowImpl] at hPowIdentity_653
    linarith
  have e : |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) =
      |C| * Z ^ 21 * (32 * Real.sqrt h) + |C| * Z ^ 21 * (1352 * M ^ 2) := by ring
  linarith
  
end ArtinLSeries

module
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.RevMeasureTheoryTheory

theorem powBoundInProof_1777 {x y P₀ A F M t T ε : ℝ} {c₁ c₂ : ℕ} (hT : 2 ≤ T) (hc : 2 * c₁ + 60 ≤ c₂)
    (hε : ε = (T ^ c₂)⁻¹) (ht : 1 ≤ t) (hM : 0 ≤ M) (hF : 0 ≤ F) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : 1 ≤ A) (conjInProof_2 : M * F ≤ A) (hF1Impl : F + 1 ≤ 2 * A) (onePointZMod_41 : F ≤ T)
    (hyP : y ^ 2 ≤ P₀ + ε) (hyA : y ^ 2 ≤ 4 * A) (hyT : y ^ 2 ≤ T ^ 2)
    (hxy : x ≤ y + 100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t)) :
    x ^ 2 ≤ P₀ + 4000000 * A / √t + (T ^ c₁)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have hAlgebraMapNeMapNeZero_2 : T ≠ 0 := hT0Impl.ne'
  have ht0Impl : 0 < t := by linarith
  have hε0 : 0 ≤ ε := by rw [hε]; exact inv_nonneg.2 (pow_nonneg hT0Impl.le _)
  set s := √ε with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = ε := Real.sq_sqrt hε0
  have hq : ε ≤ ((T ^ (c₁ + 30))⁻¹) ^ 2 := by
    rw [hε, inv_pow, ← pow_mul]
    exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ (by linarith) (by omega))
  have hsq : s ≤ (T ^ (c₁ + 30))⁻¹ := by
    calc s = √ε := hs
      _ ≤ √(((T ^ (c₁ + 30))⁻¹) ^ 2) := Real.sqrt_le_sqrt hq
      _ = (T ^ (c₁ + 30))⁻¹ := Real.sqrt_sq (inv_nonneg.2 (pow_nonneg hT0Impl.le _))
  have hs1 : s ≤ 1 := hsq.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have hss' : s ^ 2 ≤ s := by
    rw [pow_two]; calc s * s ≤ s * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = s := mul_one s
  have hPowStrictBound_2 : ε ≤ s := by rw [← hss]; exact hss'
  set r := 1 / √t with hr
  have hst : 0 < √t := Real.sqrt_pos.2 ht0Impl
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrrImpl : r ^ 2 = 1 / t := by rw [hr, div_pow, Real.sq_sqrt ht0Impl.le, one_pow]
  have hPrimesGt : 1 ≤ √t := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √t := Real.sqrt_le_sqrt ht
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hst]; exact hPrimesGt
  have hrr' : r ^ 2 ≤ r := by
    rw [pow_two]; calc r * r ≤ r * 1 := mul_le_mul_of_nonneg_left hr1 hr0.le
      _ = r := mul_one r
  set a := √A with ha
  have ha1Impl : 1 ≤ a := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √A := Real.sqrt_le_sqrt hA
  have haaImpl : a ^ 2 = A := Real.sq_sqrt (by linarith)
  have hR1 : √(ε + 100 * M * F / t) ≤ s + 10 * a * r := by
    have h1 : 100 * M * F / t = 100 * (M * F) * r ^ 2 := by rw [hrrImpl]; ring
    have h2 : 100 * (M * F) * r ^ 2 ≤ 100 * A * r ^ 2 := by
      have := mul_le_mul_of_nonneg_right conjInProof_2 (sq_nonneg r)
      linarith
    have h3 : 0 ≤ s * a * r := by positivity
    have hPowEqMul_6 : a ^ 2 * r ^ 2 = A * r ^ 2 := by rw [haaImpl]
    calc √(ε + 100 * M * F / t) ≤ √((s + 10 * a * r) ^ 2) := Real.sqrt_le_sqrt (by
          rw [h1]; linarith [h2, h3, hss, hPowEqMul_6])
      _ = s + 10 * a * r := Real.sqrt_sq (by positivity)
  have hR2Impl : √((ε + ε + 1 / t) * (F + 1)) ≤ 2 * T * s + 2 * a * r := by
    have hAddIdentity_97 : F + 1 ≤ T + 1 := by linarith
    have hT2Impl : 2 * (T + 1) ≤ 4 * T ^ 2 := by nlinarith
    have e1 : (ε + ε) * (F + 1) ≤ 4 * T ^ 2 * s ^ 2 := by
      have k1Impl := mul_le_mul_of_nonneg_left hAddIdentity_97 (by positivity : (0 : ℝ) ≤ 2 * s ^ 2)
      have k2Impl := mul_le_mul_of_nonneg_right hT2Impl (sq_nonneg s)
      rw [← hss]; linarith [k1Impl, k2Impl]
    have e2 : 1 / t * (F + 1) ≤ 4 * a ^ 2 * r ^ 2 := by
      have k1Impl := mul_le_mul_of_nonneg_left hF1Impl (sq_nonneg r)
      have k2Impl : 0 ≤ A * r ^ 2 := by positivity
      rw [← hrrImpl, haaImpl]; linarith [k1Impl, k2Impl]
    have h3 : 0 ≤ T * s * a * r := by positivity
    calc √((ε + ε + 1 / t) * (F + 1)) ≤ √((2 * T * s + 2 * a * r) ^ 2) := Real.sqrt_le_sqrt (by linarith [e1, e2, h3])
      _ = 2 * T * s + 2 * a * r := Real.sqrt_sq (by positivity)
  have h1t : 1 / t ≤ a * r := by
    rw [← hrrImpl]; linarith [hrr', le_mul_of_one_le_left hr0.le ha1Impl]
  have hTs : 2 * s ≤ T * s := mul_le_mul_of_nonneg_right hT hs0
  have hxD : x ≤ y + 350 * T * s + 1300 * a * r := by linarith [hxy, hR1, hR2Impl, hPowStrictBound_2, h1t, hTs]
  have h2aImpl : (2 * a) ^ 2 = 4 * A := by rw [mul_pow, haaImpl]; norm_num
  have hMulEqPowLePowIffLeft : y ≤ 2 * a := (pow_le_pow_iff_left₀ hy (by linarith) two_ne_zero).1 (by rw [h2aImpl]; exact hyA)
  have hPowLePowIffLeftIdentity_3 : y ≤ T := (pow_le_pow_iff_left₀ hy hT0Impl.le two_ne_zero).1 hyT
  have hx2 : x ^ 2 ≤ (y + 350 * T * s + 1300 * a * r) ^ 2 := pow_le_pow_left₀ hx hxD 2
  have hPowEqBy_234 : 2 * (350 * T * s) * (1300 * a * r) ≤ (350 * T * s) ^ 2 + (1300 * a * r) ^ 2 := by
    linarith [sq_nonneg (350 * T * s - 1300 * a * r)]
  have b1Impl : y * (700 * T * s) ≤ T * (700 * T * s) := mul_le_mul_of_nonneg_right hPowLePowIffLeftIdentity_3 (by positivity)
  have b2Impl : T ^ 2 * s ^ 2 ≤ T ^ 2 * s := mul_le_mul_of_nonneg_left hss' (sq_nonneg T)
  have b3Impl : y * (2600 * a * r) ≤ 2 * a * (2600 * a * r) := mul_le_mul_of_nonneg_right hMulEqPowLePowIffLeft (by positivity)
  have b4Impl : a ^ 2 * r ^ 2 ≤ a ^ 2 * r := mul_le_mul_of_nonneg_left hrr' (sq_nonneg a)
  have pointSubmoduleLePow : s ≤ T ^ 2 * s := le_mul_of_one_le_left hs0 (one_le_pow₀ (by linarith))
  have hAr : 0 ≤ A * r := by positivity
  have hmainImpl : x ^ 2 ≤ P₀ + 250000 * T ^ 2 * s + 4000000 * (A * r) := by
    have completionEqZero : a ^ 2 * r = A * r := by rw [haaImpl]
    have hPowEqBy_316 : 0 ≤ T ^ 2 * s := by positivity
    linarith [hx2, hPowEqBy_234, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, hyP, hPowStrictBound_2, completionEqZero, hAr, hPowEqBy_316]
  have hpowImpl : T ^ (c₁ + 30) = T ^ c₁ * (T ^ 2 * T ^ 28) := by
    rw [← pow_add, ← pow_add]
  have hPowLeT_6 : (250000 : ℝ) ≤ T ^ 28 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 28)
  have finsuppSingle_53 : 250000 * T ^ 2 * s ≤ (T ^ c₁)⁻¹ := by
    calc 250000 * T ^ 2 * s ≤ 250000 * T ^ 2 * (T ^ (c₁ + 30))⁻¹ :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (T ^ c₁)⁻¹ * (250000 / T ^ 28) := by
        rw [hpowImpl]; field_simp
      _ ≤ (T ^ c₁)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 hPowLeT_6) (inv_nonneg.2 (pow_nonneg hT0Impl.le _))
      _ = (T ^ c₁)⁻¹ := mul_one _
  have hfin : 4000000 * A / √t = 4000000 * (A * r) := by rw [hr]; ring
  rw [hfin]
  linarith

end ArtinLSeries.BoxTileEstimates.RevMeasureTheoryTheory

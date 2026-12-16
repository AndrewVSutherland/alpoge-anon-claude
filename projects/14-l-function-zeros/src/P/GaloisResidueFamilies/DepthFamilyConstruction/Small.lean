module

public import P.GaloisResidueFamilies.RationalApproximationBounds.AlgebraMapLogCondition

@[expose] public section

noncomputable section

namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.DivMulEqDivDivCTheory_2

variable {B T : ℝ}

def OutParamAbsLeScaleClass (B T x : ℝ) (i j : ℕ) : Prop := 0 ≤ x ∧ x ≤ B ^ i * T ^ j

theorem OutParamAbsLeScaleClass.mono (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j i' j' : ℕ} (h : OutParamAbsLeScaleClass B T x i j)
    (hi : i ≤ i') (hj : j ≤ j') : OutParamAbsLeScaleClass B T x i' j' :=
  ⟨h.1, h.2.trans (mul_le_mul (pow_le_pow_right₀ hB hi) (pow_le_pow_right₀ (by linarith) hj)
    (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))⟩

theorem OutParamAbsLeScaleClass.mul (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : OutParamAbsLeScaleClass B T x i j)
    (hy : OutParamAbsLeScaleClass B T y k l) : OutParamAbsLeScaleClass B T (x * y) (i + k) (j + l) := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  calc x * y ≤ (B ^ i * T ^ j) * (B ^ k * T ^ l) :=
        mul_le_mul hx.2 hy.2 hy.1 (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    _ = B ^ (i + k) * T ^ (j + l) := by ring

theorem OutParamAbsLeScaleClass.add (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : OutParamAbsLeScaleClass B T x i j)
    (hy : OutParamAbsLeScaleClass B T y k l) : OutParamAbsLeScaleClass B T (x + y) (max i k) (max j l + 1) := by
  have hx' := hx.mono hB hT (le_max_left i k) (le_max_left j l)
  have hy' := hy.mono hB hT (le_max_right i k) (le_max_right j l)
  have h0 : 0 ≤ B ^ max i k * T ^ max j l :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  refine ⟨add_nonneg hx.1 hy.1, ?_⟩
  calc x + y ≤ B ^ max i k * T ^ max j l + B ^ max i k * T ^ max j l := add_le_add hx'.2 hy'.2
    _ ≤ T * (B ^ max i k * T ^ max j l) := by nlinarith
    _ = B ^ max i k * T ^ (max j l + 1) := by ring

theorem OutParamAbsLeScaleClass.pow (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : OutParamAbsLeScaleClass B T x i j) (n : ℕ) :
    OutParamAbsLeScaleClass B T (x ^ n) (i * n) (j * n) := by
  refine ⟨pow_nonneg hx.1 n, ?_⟩
  calc x ^ n ≤ (B ^ i * T ^ j) ^ n := pow_le_pow_left₀ hx.1 hx.2 n
    _ = B ^ (i * n) * T ^ (j * n) := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem OutParamAbsLeScaleClass.powBoundInProof_80 (hT : 2 ≤ T) (a : ℕ) : OutParamAbsLeScaleClass B T (T ^ a) 0 a :=
  ⟨pow_nonneg (by linarith) a, by simp⟩

theorem OutParamAbsLeScaleClass.algebraMapIdentity (hB : 1 ≤ B) : OutParamAbsLeScaleClass B T B 1 0 := ⟨by linarith, by simp⟩

theorem OutParamAbsLeScaleClass.small {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ T) : OutParamAbsLeScaleClass B T x 0 1 :=
  ⟨h0, by simpa using h⟩

theorem OutParamAbsLeScaleClass.lamInProof_2 {x y : ℝ} {i j : ℕ} (h0 : 0 ≤ x) (h : x ≤ y) (hy : OutParamAbsLeScaleClass B T y i j) :
    OutParamAbsLeScaleClass B T x i j :=
  ⟨h0, h.trans hy.2⟩

theorem OutParamAbsLeScaleClass.valuationBound_8 {x : ℝ} {i j : ℕ} (h1 : 1 ≤ x) (hx : OutParamAbsLeScaleClass B T x i j) :
    OutParamAbsLeScaleClass B T (Real.log x) i j :=
  hx.lamInProof_2 (Real.log_nonneg h1) ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))

theorem OutParamAbsLeScaleClass.mapInvInProof (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : OutParamAbsLeScaleClass B T x i j)
    (hy : OutParamAbsLeScaleClass B T y k l) : OutParamAbsLeScaleClass B T (x / y⁻¹) (i + k) (j + l) := by
  rw [div_inv_eq_mul]
  exact hx.mul hB hT hy

theorem OutParamAbsLeScaleClass.invPowDivInvEqMul (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ}
    (hx : OutParamAbsLeScaleClass B T x i j) (hy : OutParamAbsLeScaleClass B T y k l) (n : ℕ) :
    OutParamAbsLeScaleClass B T (x / y⁻¹ ^ n) (i + k * n) (j + l * n) := by
  rw [inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hy.pow hB hT n)

theorem OutParamAbsLeScaleClass.divEqMulInvMulInv (hB : 1 ≤ B) (hT : 2 ≤ T) {x y z : ℝ} {i j k l : ℕ}
    (hx : OutParamAbsLeScaleClass B T x i j) (hyz : OutParamAbsLeScaleClass B T (y * z) k l) (n : ℕ) :
    OutParamAbsLeScaleClass B T (x / (y⁻¹ / z) ^ n) (i + k * n) (j + l * n) := by
  rw [div_eq_mul_inv y⁻¹, ← mul_inv, inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hyz.pow hB hT n)

theorem OutParamAbsLeScaleClass.valDual (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : OutParamAbsLeScaleClass B T x i j) {c' : ℕ}
    (hi : i ≤ c') (hj : j ≤ c') : x ≤ (B * T) ^ c' := by
  rw [mul_pow]
  exact (hx.mono hB hT hi hj).2

theorem OutParamAbsLeScaleClass.eNNRealBound_2 (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : OutParamAbsLeScaleClass B T x i j) {m : ℕ}
    (hi : i ≤ 1) (hj : j ≤ m) : x ≤ B * T ^ m := by
  simpa using (hx.mono hB hT hi hj).2

theorem oneBound_338 {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x / y⁻¹ := by
  rw [div_inv_eq_mul]
  exact one_le_mul_of_one_le_of_one_le hx hy

theorem oneLeMul_12 {x y N : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) (hN : 1 ≤ N) :
    1 ≤ x / (31 * y⁻¹ / N) ∧ x / (31 * y⁻¹ / N) ≤ x * (N * y) := by
  have e : x / (31 * y⁻¹ / N) = x * (N * y) / 31 := by
    rw [div_div_eq_mul_div, div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h1 : 31 ≤ N * y := by nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0:ℝ) ≤ y)]
  have h2 : 31 ≤ x * (N * y) := by
    nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ N * y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem oneLeMul_8 {x y : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) :
    1 ≤ x / (31 * y⁻¹) ∧ x / (31 * y⁻¹) ≤ x * y := by
  have e : x / (31 * y⁻¹) = x * y / 31 := by
    rw [div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h2 : 31 ≤ x * y := by nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem powBoundInProof_978 {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (T ^ k)⁻¹ ≤ 1 / 10 ^ 6 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  calc (10:ℝ) ^ 6 = 100 ^ 3 := by norm_num
    _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk

theorem algebraMapLog_4 {d algebraMapInProof : ℝ} {c cH : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ algebraMapInProof)
    (hcTImpl : algebraMapInProof ≤ T) :
    OutParamAbsLeScaleClass B T (B * T ^ cH + algebraMapInProof * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      1 (2 * cH + c + 20) := by
  have hT2Impl : (2:ℝ) ≤ T := by linarith
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ coefficientNormInProof
  have hE1 : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ coefficientNormInProof
  have h2 : OutParamAbsLeScaleClass B T 2 0 1 := OutParamAbsLeScaleClass.small (by norm_num) hT2Impl
  have hP2 := (OutParamAbsLeScaleClass.powBoundInProof_80 (B := B) hT2Impl cH).add hB hT2Impl h2
  have hAlgebraMapLeT : OutParamAbsLeScaleClass B T algebraMapInProof 0 1 := OutParamAbsLeScaleClass.small (by linarith) hcTImpl
  have hargImpl := (h2.mul hB hT2Impl hP2).mapInvInProof hB hT2Impl (OutParamAbsLeScaleClass.powBoundInProof_80 hT2Impl (c + 10))
  have h1 : (1:ℝ) ≤ 2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹ := oneBound_338 (by linarith) hE1
  exact (((OutParamAbsLeScaleClass.algebraMapIdentity hB).mul hB hT2Impl (OutParamAbsLeScaleClass.powBoundInProof_80 hT2Impl cH)).add hB hT2Impl
    ((hAlgebraMapLeT.mul hB hT2Impl hP2).mul hB hT2Impl (hargImpl.valuationBound_8 h1))).mono hB hT2Impl (by omega) (by omega)

theorem powBoundInProof_1836 {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (inlInr : 0 ≤ N)
    (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧
      3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ := by
  have hT0Impl : (0:ℝ) < T := by linarith
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹) := by
    rw [show c + 10 = c + (2 + 8) by omega, pow_add, pow_add, mul_inv, mul_inv]
  have ha0 : 0 ≤ (T ^ c)⁻¹ := inv_nonneg.2 (pow_nonneg hT0Impl.le _)
  have ha1Impl : (T ^ c)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (hT.trans (le_self_pow₀ coefficientNormInProof (by omega)))
  have hNLeP : N * (T ^ 2)⁻¹ ≤ 1 := by
    calc N * (T ^ 2)⁻¹ ≤ T ^ 2 * (T ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hN (inv_nonneg.2 (pow_nonneg hT0Impl.le _))
      _ = 1 := mul_inv_cancel₀ (pow_pos hT0Impl 2).ne'
  have hPowEqMulNonneg_22 : 0 ≤ N * (T ^ 2)⁻¹ := mul_nonneg inlInr (inv_nonneg.2 (pow_nonneg hT0Impl.le _))
  have hq : (T ^ 8)⁻¹ ≤ 1 / 10 ^ 6 := powBoundInProof_978 hT (by norm_num)
  have hq0Impl : 0 ≤ (T ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg hT0Impl.le _)
  have hprodImpl : N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul hNLeP hq hq0Impl zero_le_one
  have hGenNeMulNeZero : 0 ≤ N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ := mul_nonneg hPowEqMulNonneg_22 hq0Impl
  rw [hsplit]
  constructor
  · have e : N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        31 * ((T ^ c)⁻¹ * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    nlinarith [mul_le_mul ha1Impl hprodImpl hGenNeMulNeZero (by norm_num : (0:ℝ) ≤ 1 / 100)]
  · have e : 3600 * N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    calc (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) ≤ (T ^ c)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) ha0
      _ = (T ^ c)⁻¹ := mul_one _

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.DivMulEqDivDivCTheory_2

namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.DivMulEqDivDivCTheory

open ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.DivMulEqDivDivCTheory_2

theorem powLeC {T B Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hc : 1 ≤ c)
    (hcImpl : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    (T ^ c)⁻¹ ≤ 1 / T ∧ (T ^ c'')⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 ∧ (B * T ^ c'' / (T ^ c)⁻¹) ^ 20 ≤ Λ ∧
      T ≤ B * T ^ c'' ∧ (T ^ c'')⁻¹ ≤ (T ^ (4 * (c + 10) + 4))⁻¹ := by
  have hT2Impl : (2:ℝ) ≤ T := by linarith
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hT0Impl : (0:ℝ) < T := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [one_div]
    exact inv_anti₀ hT0Impl (le_self_pow₀ coefficientNormInProof (by omega))
  · rw [div_eq_mul_inv, ← mul_inv, inv_pow]
    refine inv_anti₀ (pow_pos (mul_pos (pow_pos hT0Impl _) hT0Impl) 4) ?_
    rw [← pow_succ, ← pow_mul]
    exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  · have h := (((OutParamAbsLeScaleClass.algebraMapIdentity (T := T) hB).mul hB hT2Impl (OutParamAbsLeScaleClass.powBoundInProof_80 hT2Impl c'')).mapInvInProof hB hT2Impl
      (OutParamAbsLeScaleClass.powBoundInProof_80 hT2Impl c)).pow hB hT2Impl 20
    exact (h.valDual hB hT2Impl (by omega) (by omega)).trans hΛ
  · exact (OutParamAbsLeScaleClass.small (B := B) hT0Impl.le le_rfl).eNNRealBound_2 hB hT2Impl (by omega) (by omega)
  · exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof (by omega))

theorem algebraMapBound_14 {T B d algebraMapInProof Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ algebraMapInProof)
    (hcTImpl : algebraMapInProof ≤ T) (hcImpl : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (T ^ cH + 2) * (B * T ^ cH + algebraMapInProof * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))) /
      (T ^ (c + 10))⁻¹ ^ 3 ≤ Λ := by
  have hT2Impl : (2:ℝ) ≤ T := by linarith
  have hI := algebraMapLog_4 (c := c) (cH := cH) hT hB hd hdc hcTImpl
  have hd' : OutParamAbsLeScaleClass B T d 0 1 := OutParamAbsLeScaleClass.small (by linarith) (hdc.trans hcTImpl)
  have h8Impl : OutParamAbsLeScaleClass B T 8 0 1 := OutParamAbsLeScaleClass.small (by norm_num) (by linarith)
  have h2 : OutParamAbsLeScaleClass B T 2 0 1 := OutParamAbsLeScaleClass.small (by norm_num) hT2Impl
  have hP2 := (OutParamAbsLeScaleClass.powBoundInProof_80 (B := B) hT2Impl cH).add hB hT2Impl h2
  have h := (hd'.mul hB hT2Impl ((h8Impl.mul hB hT2Impl hP2).mul hB hT2Impl hI)).invPowDivInvEqMul hB hT2Impl
    (OutParamAbsLeScaleClass.powBoundInProof_80 hT2Impl (c + 10)) 3
  exact (h.valDual hB hT2Impl (by omega) (by omega)).trans hΛ

theorem algebraMapLeC {T B d algebraMapInProof Λ : ℝ} {c cH c'' c' totalDegreeIffEval : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hdn : (totalDegreeIffEval : ℝ) = d)
    (hd : 1 ≤ d) (hdc : d ≤ algebraMapInProof) (hcTImpl : algebraMapInProof ≤ T) (hcImpl : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c')
    (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (totalDegreeIffEval * (T ^ cH + 2)) * (totalDegreeIffEval : ℝ) ^ 3 * (totalDegreeIffEval * (B * T ^ cH) + algebraMapInProof * totalDegreeIffEval * (totalDegreeIffEval * (T ^ cH + 2)) *
        Real.log (2 * (totalDegreeIffEval * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹))) / 1 ^ 3 ≤ Λ ∧
      2 * (totalDegreeIffEval * (T ^ cH + 2)) ≤ B * T ^ c'' ∧
      totalDegreeIffEval * (B * T ^ cH) + algebraMapInProof * totalDegreeIffEval * (totalDegreeIffEval * (T ^ cH + 2)) * Real.log (2 * (totalDegreeIffEval * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹) ≤
        B * T ^ c'' ∧
      20 * totalDegreeIffEval * (T ^ (c + 10))⁻¹ ≤ (T ^ c)⁻¹ / T ^ 2 := by
  have hT2Impl : (2:ℝ) ≤ T := by linarith
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hT0Impl : (0:ℝ) < T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ coefficientNormInProof
  have hE1 : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ coefficientNormInProof
  have h2 : OutParamAbsLeScaleClass B T 2 0 1 := OutParamAbsLeScaleClass.small (by norm_num) hT2Impl
  have h8Impl : OutParamAbsLeScaleClass B T 8 0 1 := OutParamAbsLeScaleClass.small (by norm_num) (by linarith)
  have hd' : OutParamAbsLeScaleClass B T d 0 1 := OutParamAbsLeScaleClass.small (by linarith) (hdc.trans hcTImpl)
  have hn : OutParamAbsLeScaleClass B T (totalDegreeIffEval : ℝ) 0 1 := OutParamAbsLeScaleClass.small (Nat.cast_nonneg _) (by rw [hdn]; linarith)
  have hAlgebraMapLeT : OutParamAbsLeScaleClass B T algebraMapInProof 0 1 := OutParamAbsLeScaleClass.small (by linarith) hcTImpl
  have hP2 := (OutParamAbsLeScaleClass.powBoundInProof_80 (B := B) hT2Impl cH).add hB hT2Impl h2
  have hnPImpl := hn.mul hB hT2Impl hP2
  have h1 : (1:ℝ) ≤ 2 * (totalDegreeIffEval * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹ :=
    oneBound_338 (by rw [hdn]; nlinarith) hE1
  have hJImpl := (hn.mul hB hT2Impl ((OutParamAbsLeScaleClass.algebraMapIdentity hB).mul hB hT2Impl (OutParamAbsLeScaleClass.powBoundInProof_80 hT2Impl cH))).add hB hT2Impl
    (((hAlgebraMapLeT.mul hB hT2Impl hn).mul hB hT2Impl hnPImpl).mul hB hT2Impl
      (((h2.mul hB hT2Impl hnPImpl).mapInvInProof hB hT2Impl (OutParamAbsLeScaleClass.powBoundInProof_80 hT2Impl (c + 10))).valuationBound_8 h1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_pow, div_one]
    exact ((hd'.mul hB hT2Impl (((h8Impl.mul hB hT2Impl hnPImpl).mul hB hT2Impl (hn.pow hB hT2Impl 3)).mul hB hT2Impl hJImpl)).valDual
      hB hT2Impl (by omega) (by omega)).trans hΛ
  · exact (h2.mul hB hT2Impl hnPImpl).eNNRealBound_2 hB hT2Impl (by omega) (by omega)
  · exact hJImpl.eNNRealBound_2 hB hT2Impl (by omega) (by omega)
  · have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)) := by
      rw [show c + 10 = c + (2 + (1 + 7)) by omega, pow_add, pow_add, pow_add, pow_one, mul_inv, mul_inv,
        mul_inv]
    rw [hsplit, div_eq_mul_inv]
    have ha : 0 ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ :=
      mul_nonneg (inv_nonneg.2 (pow_nonneg hT0Impl.le _)) (inv_nonneg.2 (pow_nonneg hT0Impl.le _))
    have hdt : (totalDegreeIffEval : ℝ) * T⁻¹ ≤ 1 := by
      calc (totalDegreeIffEval : ℝ) * T⁻¹ ≤ T * T⁻¹ :=
            mul_le_mul_of_nonneg_right (by rw [hdn]; linarith) (inv_nonneg.2 hT0Impl.le)
        _ = 1 := mul_inv_cancel₀ hT0Impl.ne'
    have hq : (T ^ 7)⁻¹ ≤ 1 / 10 ^ 6 := powBoundInProof_978 hT (by norm_num)
    have hq0Impl : 0 ≤ (T ^ 7)⁻¹ := inv_nonneg.2 (pow_nonneg hT0Impl.le _)
    have hprodImpl : (totalDegreeIffEval : ℝ) * T⁻¹ * (T ^ 7)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul hdt hq hq0Impl zero_le_one
    calc 20 * (totalDegreeIffEval : ℝ) * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)))
        = (T ^ c)⁻¹ * (T ^ 2)⁻¹ * (20 * ((totalDegreeIffEval : ℝ) * T⁻¹ * (T ^ 7)⁻¹)) := by ring
      _ ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith) ha
      _ = (T ^ c)⁻¹ * (T ^ 2)⁻¹ := mul_one _

theorem powBoundInProof_879 {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (inlInr : 0 ≤ N) (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧ 3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ :=
  powBoundInProof_1836 hT hc inlInr hN

theorem algebraMapLog_3 {T B d algebraMapInProof Λ N : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d)
    (hdc : d ≤ algebraMapInProof) (hcTImpl : algebraMapInProof ≤ T) (hN1 : 1 ≤ N) (hN : N ≤ T ^ 2) (hcImpl : 2 * cH + 5 * c + 50 ≤ c'')
    (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    FilterEqNilIffFilterConsTheory.AlgebraMapLogCondition_2 d algebraMapInProof N (2 * (T ^ cH + 2))
      (B * T ^ cH + algebraMapInProof * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      (31 * (T ^ (c + 10))⁻¹) (T ^ c)⁻¹ (B * T ^ c'') Λ := by
  have hT2Impl : (2:ℝ) ≤ T := by linarith
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ coefficientNormInProof
  have hE : (31:ℝ) ≤ T ^ (c + 10) := by
    have : T ≤ T ^ (c + 10) := le_self_pow₀ coefficientNormInProof (by omega)
    linarith
  have hI := algebraMapLog_4 (c := c) (cH := cH) hT hB hd hdc hcTImpl
  have h2 : OutParamAbsLeScaleClass B T 2 0 1 := OutParamAbsLeScaleClass.small (by norm_num) hT2Impl
  have h4 : OutParamAbsLeScaleClass B T 4 0 1 := OutParamAbsLeScaleClass.small (by norm_num) (by linarith)
  have h8Impl : OutParamAbsLeScaleClass B T 8 0 1 := OutParamAbsLeScaleClass.small (by norm_num) (by linarith)
  have hd' : OutParamAbsLeScaleClass B T d 0 1 := OutParamAbsLeScaleClass.small (by linarith) (hdc.trans hcTImpl)
  have hAlgebraMapLeT : OutParamAbsLeScaleClass B T algebraMapInProof 0 1 := OutParamAbsLeScaleClass.small (by linarith) hcTImpl
  have hN' : OutParamAbsLeScaleClass B T N 0 2 := (OutParamAbsLeScaleClass.powBoundInProof_80 hT2Impl 2).lamInProof_2 (by linarith) hN
  have hP2 := (OutParamAbsLeScaleClass.powBoundInProof_80 (B := B) hT2Impl cH).add hB hT2Impl h2
  have hA := hN'.mul hB hT2Impl ((h2.mul hB hT2Impl hP2).add hB hT2Impl h2)
  have hA1 : (1:ℝ) ≤ N * (2 * (T ^ cH + 2) + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have hq1Impl := oneLeMul_12 (x := 2 * (N * (2 * (T ^ cH + 2) + 2))) (by linarith) hE hN1
  have hL1Impl := (((h2.mul hB hT2Impl hA).mul hB hT2Impl (hN'.mul hB hT2Impl (OutParamAbsLeScaleClass.powBoundInProof_80 hT2Impl (c + 10)))).lamInProof_2
    (by linarith [hq1Impl.1]) hq1Impl.2).valuationBound_8 hq1Impl.1
  have hJImpl := (hN'.mul hB hT2Impl hI).add hB hT2Impl (((hAlgebraMapLeT.mul hB hT2Impl hN').mul hB hT2Impl hA).mul hB hT2Impl hL1Impl)
  have hA2 := hN'.mul hB hT2Impl ((h2.mul hB hT2Impl hA).add hB hT2Impl h2)
  have hPowEqOneLePow_48 : (1:ℝ) ≤ N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2) :=
    one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have hq2Impl := oneLeMul_8 (x := 2 * (N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2))) (by linarith) hE
  have hL2 := (((h2.mul hB hT2Impl hA2).mul hB hT2Impl (OutParamAbsLeScaleClass.powBoundInProof_80 hT2Impl (c + 10))).lamInProof_2
    (by linarith [hq2Impl.1]) hq2Impl.2).valuationBound_8 hq2Impl.1
  have hK := (hN'.mul hB hT2Impl hJImpl).add hB hT2Impl (((hAlgebraMapLeT.mul hB hT2Impl hN').mul hB hT2Impl hA2).mul hB hT2Impl hL2)
  unfold FilterEqNilIffFilterConsTheory.AlgebraMapLogCondition_2
  refine ⟨hJImpl.1, ?_, ?_, ?_, ?_⟩
  · exact ((hd'.mul hB hT2Impl (((h8Impl.mul hB hT2Impl hA).mul hB hT2Impl (hN'.pow hB hT2Impl 3)).mul hB hT2Impl hJImpl)).divEqMulInvMulInv
      hB hT2Impl ((OutParamAbsLeScaleClass.powBoundInProof_80 hT2Impl c).mul hB hT2Impl (h4.mul hB hT2Impl hN')) 3).valDual hB hT2Impl (by omega) (by omega)
      |>.trans hΛ
  · exact ((hd'.mul hB hT2Impl (((h8Impl.mul hB hT2Impl hA2).mul hB hT2Impl (hN'.pow hB hT2Impl 3)).mul hB hT2Impl hK)).divEqMulInvMulInv
      hB hT2Impl ((OutParamAbsLeScaleClass.powBoundInProof_80 hT2Impl c).mul hB hT2Impl h4) 3).valDual hB hT2Impl (by omega) (by omega) |>.trans hΛ
  · exact (h2.mul hB hT2Impl hA2).eNNRealBound_2 hB hT2Impl (by omega) (by omega)
  · exact hK.eNNRealBound_2 hB hT2Impl (by omega) (by omega)

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.DivMulEqDivDivCTheory

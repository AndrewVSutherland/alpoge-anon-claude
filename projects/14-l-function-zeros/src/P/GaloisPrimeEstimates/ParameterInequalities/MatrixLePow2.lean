module

public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

theorem submoduleLePow_9 {T β submoduleInProof_35 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ submoduleInProof_35) (cardInProof_125 : submoduleInProof_35 ≤ T) (hR : 1 ≤ R) :
    submoduleInProof_35 * (β * R) + 2000 * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) * Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (36001 * T ^ 203 * R ^ 2) := by
  have hT0Impl : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos hT0Impl 200
  have hA : submoduleInProof_35 * (R + 2) ≤ 3 * T * R := by nlinarith
  have hA0Impl : 0 < submoduleInProof_35 * (R + 2) := by positivity
  have hLogNonneg : 0 ≤ Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹) := by
    rw [div_inv_eq_mul]
    apply Real.log_nonneg
    have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have differentiableOnEqExp : Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹) ≤ 6 * T ^ 201 * R := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : T ^ 201 = T * T ^ 200 := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_right hA hS.le
    nlinarith
  have h2 : 2000 * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) * Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹) ≤
      2000 * T * (3 * T * R) * (6 * T ^ 201 * R) := by
    have hNoetherian : 2000 * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) ≤ 2000 * T * (3 * T * R) := by
      have := mul_le_mul cardInProof_125 hA hA0Impl.le (by linarith)
      nlinarith
    exact mul_le_mul hNoetherian differentiableOnEqExp hLogNonneg (by positivity)
  have h3 : submoduleInProof_35 * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right cardInProof_125 (by positivity)
  have h4 : T * (β * R) ≤ β * (T ^ 203 * R ^ 2) := by
    have hTT : T ≤ T ^ 203 := by
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 203 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hCardLeR : R ≤ R ^ 2 := by nlinarith
    have := mul_le_mul hTT hCardLeR (by linarith) (by positivity)
    nlinarith
  have h5 : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) ≤ β * (36000 * T ^ 203 * R ^ 2) := by
    have e : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) = 36000 * T ^ 203 * R ^ 2 := by ring
    rw [e]
    have : 0 ≤ 36000 * T ^ 203 * R ^ 2 := by positivity
    nlinarith
  nlinarith

theorem ordBound_2 {T β submoduleInProof_35 R Λ : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ submoduleInProof_35) (cardInProof_125 : submoduleInProof_35 ≤ T) (hR : 1 ≤ R)
    (hΛ : β * T ^ 810 * R ^ 3 ≤ Λ) :
    8 * (submoduleInProof_35 * (R + 2)) * submoduleInProof_35 ^ 3 * (submoduleInProof_35 * (β * R) + 2000 * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) *
      Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹)) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have hT0Impl : 0 < T := by linarith
  have hA : submoduleInProof_35 * (R + 2) ≤ 3 * T * R := by nlinarith
  have hinImpl := submoduleLePow_9 hT hβ hN1 cardInProof_125 hR
  have hPowBound_4 : submoduleInProof_35 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) cardInProof_125 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  have hLogEqAddNonneg : 0 ≤ submoduleInProof_35 * (β * R) + 2000 * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) *
      Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹) := by
    have : 0 ≤ Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹) := by
      rw [div_inv_eq_mul]
      apply Real.log_nonneg
      have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
      have h1 : 1 ≤ submoduleInProof_35 * (R + 2) := by nlinarith
      nlinarith
    positivity
  have step : 8 * (submoduleInProof_35 * (R + 2)) * submoduleInProof_35 ^ 3 * (submoduleInProof_35 * (β * R) + 2000 * submoduleInProof_35 * (submoduleInProof_35 * (R + 2)) *
      Real.log (2 * (submoduleInProof_35 * (R + 2)) / (T ^ 200)⁻¹)) * (T ^ 200) ^ 3 ≤
      8 * (3 * T * R) * T ^ 3 * (β * (36001 * T ^ 203 * R ^ 2)) * (T ^ 200) ^ 3 := by
    gcongr
  refine step.trans (le_trans ?_ hΛ)
  have e : 8 * (3 * T * R) * T ^ 3 * (β * (36001 * T ^ 203 * R ^ 2)) * (T ^ 200) ^ 3 =
      864024 * (β * T ^ 807 * R ^ 3) := by ring
  have e2 : β * T ^ 810 * R ^ 3 = T ^ 3 * (β * T ^ 807 * R ^ 3) := by ring
  rw [e, e2]
  have h3 : (864024 : ℝ) ≤ T ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
    norm_num at this
    linarith
  have : 0 ≤ β * T ^ 807 * R ^ 3 := by positivity
  nlinarith

theorem powIdentity_760 {T : ℝ} (hT : 0 < T) : (T ^ 190)⁻¹ = T ^ 10 * (T ^ 200)⁻¹ := by
  have : T ^ 200 = T ^ 190 * T ^ 10 := by ring
  rw [this, mul_inv]
  field_simp

theorem factorialLePow_7 {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (864024 : ℝ) ≤ T ^ k := by
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
  have hk' : T ^ 3 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  norm_num at h3
  linarith

theorem submoduleLePow_2 {T submoduleInProof_35 : ℝ} (hT : 100 ≤ T) (cardInProof_125 : submoduleInProof_35 ≤ T) :
    submoduleInProof_35 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ (T ^ 190)⁻¹ ∧ (T ^ 190)⁻¹ < 1 := by
  have hT0Impl : 0 < T := by linarith
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have h10Impl := factorialLePow_7 hT (k := 10) (by norm_num)
  rw [powIdentity_760 hT0Impl]
  refine ⟨?_, ?_⟩
  · have : submoduleInProof_35 * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right cardInProof_125 hu.le
    have h1 : T + 1 ≤ T ^ 10 := by
      have h9Impl := factorialLePow_7 hT (k := 9) (by norm_num)
      have e : T ^ 10 = T * T ^ 9 := by ring
      rw [e]
      nlinarith
    nlinarith
  · rw [← powIdentity_760 hT0Impl]
    apply inv_lt_one_of_one_lt₀
    have := factorialLePow_7 hT (k := 190) (by norm_num)
    linarith

theorem submoduleLeMatrix {T β matrixInProof_19 submoduleInProof_35 : ℝ} (hT : 100 ≤ T) (inlInr : 0 ≤ submoduleInProof_35) (cardInProof_125 : submoduleInProof_35 ≤ T) (hβ : T ^ 200 ≤ β)
    (isCoprimeAlgebraMap_2 : matrixInProof_19 ≤ β * T ^ 2) :
    41 * submoduleInProof_35 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 1 ∧
    4 * (matrixInProof_19 * (41 * submoduleInProof_35 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹)) + 2 * matrixInProof_19 / T ^ 200 + 4 +
      matrixInProof_19 * (41 * submoduleInProof_35 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * (T ^ 190)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos hT0Impl 200
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have hPMemS : (T ^ 200)⁻¹ * T ^ 200 = 1 := inv_mul_cancel₀ hS.ne'
  have filterInProof_54 : 0 ≤ β := le_trans hS.le hβ
  have he : 41 * submoduleInProof_35 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 42 * T * (T ^ 200)⁻¹ := by
    have : submoduleInProof_35 * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right cardInProof_125 hu.le
    nlinarith
  have he0 : 0 ≤ 41 * submoduleInProof_35 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ := by positivity
  have h10Impl := factorialLePow_7 hT (k := 10) (by norm_num)
  have coefficientNormMvPolynomial : T ^ 3 * (T ^ 200)⁻¹ ≤ T ^ 10 * (T ^ 200)⁻¹ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hu.le
  refine ⟨?_, ?_⟩
  · have h1 : 42 * T ≤ T ^ 200 := by
      have : 42 * T ≤ T ^ 2 := by nlinarith
      have : T ^ 2 ≤ T ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right h1 hu.le
    rw [mul_inv_cancel₀ hS.ne'] at this
    linarith
  · rw [powIdentity_760 hT0Impl, div_eq_mul_inv]
    have hA1 : matrixInProof_19 * (41 * submoduleInProof_35 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) :=
      mul_le_mul isCoprimeAlgebraMap_2 he he0 (by positivity)
    have hA2 : 2 * matrixInProof_19 * (T ^ 200)⁻¹ ≤ 2 * (β * T ^ 2) * (T ^ 200)⁻¹ := by gcongr
    have hA3 : (4 : ℝ) ≤ 4 * β * (T ^ 200)⁻¹ := by
      have := mul_le_mul_of_nonneg_right hβ hu.le
      rw [mul_inv_cancel₀ hS.ne'] at this
      linarith
    have aevalEqEvalEval : 210 * T ^ 3 + 2 * T ^ 2 + 4 ≤ T ^ 10 := by
      have h7 := factorialLePow_7 hT (k := 7) (by norm_num)
      have e : T ^ 10 = T ^ 7 * T ^ 3 := by ring
      have h23 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h13 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
      rw [e]
      nlinarith
    have hfin := mul_le_mul_of_nonneg_left aevalEqEvalEval (by positivity : 0 ≤ β * (T ^ 200)⁻¹)
    have e1 : β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) = 42 * (β * (T ^ 200)⁻¹) * T ^ 3 := by ring
    rw [e1] at hA1
    nlinarith

theorem powBoundInProof_243 {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ (T ^ 1000)⁻¹ := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hc1 : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hc)
  have h1 : (T ^ 1000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have he1 : e ≤ 1 := by linarith
  have hd : e / T ≤ e := div_le_self he0.le coefficientNormInProof
  have h4 : (e / T) ^ 4 ≤ e ^ 4 := pow_le_pow_left₀ (by positivity) hd 4
  have h5 : e ^ 4 ≤ e := pow_le_of_le_one he0.le he1 (by norm_num)
  linarith

theorem algebraicNumbersLePow {T k AlgebraicNumbersImpl subringInProof_13 : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hk : k ≤ T ^ 61)
    (hAevalGtElim : 0 < AlgebraicNumbersImpl) (polynomialCondition_12 : AlgebraicNumbersImpl * T ^ c ≤ subringInProof_13) : (k + 2) * AlgebraicNumbersImpl / subringInProof_13 ≤ 3 * (T ^ 939)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
  have inlInr : 0 < subringInProof_13 := lt_of_lt_of_le (by positivity) polynomialCondition_12
  rw [div_le_iff₀ inlInr]
  have hvImpl : (T ^ 939)⁻¹ * T ^ 939 = 1 := inv_mul_cancel₀ (by positivity)
  have hN' : AlgebraicNumbersImpl * (T ^ 939 * T ^ 61) ≤ subringInProof_13 := by
    have : T ^ 1000 = T ^ 939 * T ^ 61 := by ring
    rw [← this]
    exact le_trans (mul_le_mul_of_nonneg_left hc' hAevalGtElim.le) polynomialCondition_12
  have hv0Impl : 0 ≤ (T ^ 939)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hN' hv0Impl
  have e : (T ^ 939)⁻¹ * (AlgebraicNumbersImpl * (T ^ 939 * T ^ 61)) = AlgebraicNumbersImpl * T ^ 61 := by
    calc (T ^ 939)⁻¹ * (AlgebraicNumbersImpl * (T ^ 939 * T ^ 61)) = ((T ^ 939)⁻¹ * T ^ 939) * (AlgebraicNumbersImpl * T ^ 61) := by ring
      _ = AlgebraicNumbersImpl * T ^ 61 := by rw [hvImpl, one_mul]
  rw [e] at h1
  have h2 : k + 2 ≤ 3 * T ^ 61 := by
    have : 1 ≤ T ^ 61 := one_le_pow₀ coefficientNormInProof
    linarith
  have := mul_le_mul_of_nonneg_right h2 hAevalGtElim.le
  nlinarith

theorem addLePow_14 {T τ w : ℝ} (hT : 100 ≤ T) (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) (hw : w ≤ 3 * (T ^ 939)⁻¹) :
    τ / 4 + (τ / 4 + w) ≤ (T ^ (4 * 200 + 4))⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have h1 : (T ^ 1000)⁻¹ ≤ (T ^ 939)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have h2 : 4 * (T ^ 939)⁻¹ ≤ (T ^ (4 * 200 + 4))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have e : T ^ 939 = T ^ 135 * T ^ (4 * 200 + 4) := by ring
    rw [e, mul_comm (T ^ 135), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have := factorialLePow_7 hT (k := 135) (by norm_num)
    linarith
  linarith

theorem subringLePow {T PullBindCondition evalTaylor_3 G AlgebraicNumbersImpl subringInProof_13 : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hP0 : 0 ≤ PullBindCondition)
    (hPY : PullBindCondition ≤ evalTaylor_3) (hG : 1 ≤ G) (hMulLeAlgebraicNumbers : evalTaylor_3 * G ≤ AlgebraicNumbersImpl) (polynomialCondition_12 : AlgebraicNumbersImpl * T ^ c ≤ subringInProof_13) : PullBindCondition / subringInProof_13 ≤ (T ^ 1000)⁻¹ := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hY0Impl : 0 ≤ evalTaylor_3 := le_trans hP0 hPY
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
  have hS : 0 < T ^ 1000 := by positivity
  have hN : PullBindCondition * T ^ 1000 ≤ subringInProof_13 := by
    have a1 : PullBindCondition * T ^ 1000 ≤ evalTaylor_3 * T ^ c := mul_le_mul hPY hc' hS.le hY0Impl
    have a2 : evalTaylor_3 ≤ AlgebraicNumbersImpl := le_trans (le_mul_of_one_le_right hY0Impl hG) hMulLeAlgebraicNumbers
    have a3 : evalTaylor_3 * T ^ c ≤ AlgebraicNumbersImpl * T ^ c := mul_le_mul_of_nonneg_right a2 (by positivity)
    linarith
  rcases hP0.lt_or_eq with hP | hP
  · have inlInr : 0 < subringInProof_13 := lt_of_lt_of_le (by positivity) hN
    rw [div_le_iff₀ inlInr, ← div_eq_inv_mul, le_div_iff₀ hS]
    linarith
  · rw [← hP, zero_div]
    positivity

theorem powBoundInProof_389 {T β Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    β * T ^ 810 * (T ^ cH) ^ 3 ≤ Λ := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  refine le_trans ?_ hΛ
  rw [mul_pow, ← pow_mul]
  have h1 : β ≤ β ^ (3 * cH + 1000) := by
    calc β = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h2 : T ^ 810 * T ^ (cH * 3) ≤ T ^ (3 * cH + 1000) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have : 0 ≤ T ^ 810 * T ^ (cH * 3) := by positivity
  calc β * T ^ 810 * T ^ (cH * 3) = β * (T ^ 810 * T ^ (cH * 3)) := by ring
    _ ≤ β ^ (3 * cH + 1000) * T ^ (3 * cH + 1000) := mul_le_mul h1 h2 this (by positivity)

theorem matrixLePow_15 {T β matrixInProof_19 : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hMatrixNonneg_3 : 0 ≤ matrixInProof_19) (isCoprimeAlgebraMap_2 : matrixInProof_19 ≤ β * T ^ 2) :
    matrixInProof_19 * (β * (36001 * T ^ 203 * (T ^ cH) ^ 2)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  have h0 : 0 ≤ β * (36001 * T ^ 203 * (T ^ cH) ^ 2) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right isCoprimeAlgebraMap_2 h0) ?_
  rw [mul_pow, ← pow_mul]
  have h1 : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h5 := factorialLePow_7 hT (k := 5) (by norm_num)
  have h2 : 36001 * T ^ 205 * T ^ (cH * 2) ≤ T ^ (3 * cH + 1000) := by
    have e : T ^ (3 * cH + 1000) = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by
      rw [← pow_add, ← pow_add, ← pow_add, show 5 + 205 + cH * 2 + (cH + 790) = 3 * cH + 1000 by omega]
    rw [e]
    have a : 1 ≤ T ^ (cH + 790) := one_le_pow₀ coefficientNormInProof
    have b : 0 ≤ T ^ 205 * T ^ (cH * 2) := by positivity
    have c2 : 36001 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) b
    have c3Impl : T ^ 5 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) * T ^ (cH + 790) :=
      le_mul_of_one_le_right (by positivity) a
    calc 36001 * T ^ 205 * T ^ (cH * 2) = 36001 * (T ^ 205 * T ^ (cH * 2)) := by ring
      _ ≤ _ := c2.trans c3Impl
      _ = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by ring
  have e2 : β * T ^ 2 * (β * (36001 * T ^ 203 * T ^ (cH * 2))) = β ^ 2 * (36001 * T ^ 205 * T ^ (cH * 2)) := by
    ring
  rw [e2]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

end ZeroFreeHalfPlane

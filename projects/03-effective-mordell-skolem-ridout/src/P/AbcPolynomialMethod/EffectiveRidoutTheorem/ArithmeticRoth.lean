module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.NeZeroPolynomial
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.HxCastNeZero

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

theorem mvPolynomialIdentity_672 (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    optionEquivLeftEqAeval_2 (mvPolynomialInProof_437 d f) x y = optionEquivLeftEqAeval_2 (mvPolynomialInProof_191 d f) x y * x * y := by
  simp [mvPolynomialInProof_437, optionEquivLeftEqAeval_2]

theorem powLtB_2 {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem mulLtSubmoduleSubfield {d ε a h lx lF submoduleSubfield_3 memOfValuationLeOne off σ K N : ℝ} (hd : 2 ≤ d) (hSubMemPow : ε ≤ 1) (integerInProof_19 : a ≤ h)
    (hxh : lx ≤ h) (hSB : (d + 2 - (2 + 2 / 3 * ε) - 2 * (ε / 12)) * h < off + N * σ)
    (hoff : off ≤ lF + lx + a + memOfValuationLeOne) (hF : lF ≤ d * a + K + submoduleSubfield_3) (hK : K + N * σ ≤ ε * a / 6) :
    a * (-2 - ε) < submoduleSubfield_3 + memOfValuationLeOne := by
  have h5 : 0 ≤ (d - 1 - 5 / 6 * ε) * (h - a) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem logInProof_135 (D t : ℕ) : SqrtCondition (logInProof_29 D t) D (2 + 2 / (3 * ((t : ℝ) + 1))) := by
  left
  set T : ℝ := (t : ℝ) + 1 with hT
  have coefficientNormInProof : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hT0Impl : 0 < T := by linarith
  have hValueNonneg : 0 < 2 / (3 * T) := by positivity
  set κ : ℝ := 2 + 2 / (3 * T) with hκ
  have hCardBound_13 : 2 ≤ κ := by linarith
  have hValueNonneg_22 : 0 < κ := by linarith
  refine ⟨hCardBound_13, ?_⟩
  set s : ℝ := 1 / κ with hs
  have hseq : s = 3 * T / (6 * T + 2) := by
    rw [hs, hκ]
    field_simp
    ring
  have hs1 : s ≤ 1 := by rw [hseq, div_le_one (by positivity)]; linarith
  set M : ℝ := 3 * T * (3 * T + 2) with hM
  have hM0Impl : 0 < M := by positivity
  set q : ℝ := 4 * s * (1 - s) with hq
  have hq0Impl : 0 ≤ q := mul_nonneg (by positivity) (by linarith)
  have hqa : q * (1 + 1 / M) = 1 := by
    rw [hq, hseq, hM]
    field_simp
    ring
  have hq1Impl : q ≤ 1 := by
    have : 0 ≤ q * (1 / M) := mul_nonneg hq0Impl (by positivity)
    nlinarith
  have hLamEqBy_7 : 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) :=
    one_add_mul_le_pow (by have : 0 ≤ 1 / M := by positivity
                           linarith) _
  have h4 : (19 : ℝ) / 15 ≤ 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) := by
    have hc : ((4 * (t + 1) ^ 2 : ℕ) : ℝ) = 4 * T ^ 2 := by
      rw [hT]
      push_cast
      ring
    rw [hc, hM]
    have : (4 : ℝ) / 15 ≤ 4 * T ^ 2 * (1 / (3 * T * (3 * T + 2))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpow2 : 2 ≤ (1 + 1 / M) ^ (12 * (t + 1) ^ 2) := by
    have h12 : 12 * (t + 1) ^ 2 = 4 * (t + 1) ^ 2 * 3 := by ring
    rw [h12, pow_mul]
    have memComplSingletonIff_6 : (19 : ℝ) / 15 ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) := h4.trans hLamEqBy_7
    calc (2 : ℝ) ≤ (19 / 15) ^ 3 := by norm_num
      _ ≤ ((1 + 1 / M) ^ (4 * (t + 1) ^ 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) memComplSingletonIff_6 3
  have hqm : q ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 := by
    have honeImpl : q ^ (12 * (t + 1) ^ 2) * (1 + 1 / M) ^ (12 * (t + 1) ^ 2) = 1 := by
      rw [← mul_pow, hqa, one_pow]
    have hValuationNePowNeZero : 0 ≤ q ^ (12 * (t + 1) ^ 2) := pow_nonneg hq0Impl _
    nlinarith
  have hdk : (D : ℝ) < 2 ^ (Nat.log 2 D + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) D
  have hn : logInProof_29 D t = 12 * (t + 1) ^ 2 * (Nat.log 2 D + 1) + 2 := by
    unfold logInProof_29
    ring
  have hpn : q ^ logInProof_29 D t ≤ (1 / 2) ^ (Nat.log 2 D + 1) :=
    calc q ^ logInProof_29 D t ≤ q ^ (12 * (t + 1) ^ 2 * (Nat.log 2 D + 1)) :=
          pow_le_pow_of_le_one hq0Impl hq1Impl (by omega)
      _ = (q ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 D + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 D + 1) := pow_le_pow_left₀ (pow_nonneg hq0Impl _) hqm _
  have hAdjoinMembership_3 : (D : ℝ) * q ^ logInProof_29 D t ≤ 1 :=
    calc (D : ℝ) * q ^ logInProof_29 D t ≤ D * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg D)
      _ ≤ 2 ^ (Nat.log 2 D + 1) * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  have flatVleft_3 : 4 * (κ - 1) = q * κ ^ 2 := by
    rw [hq, hs]
    field_simp
  calc (D : ℝ) * (4 * (κ - 1)) ^ logInProof_29 D t = (D * q ^ logInProof_29 D t) * κ ^ (2 * logInProof_29 D t) := by
        rw [flatVleft_3, mul_pow, ← pow_mul]; ring
    _ ≤ 1 * κ ^ (2 * logInProof_29 D t) := mul_le_mul_of_nonneg_right hAdjoinMembership_3 (by positivity)
    _ = κ ^ (2 * logInProof_29 D t) := one_mul _

theorem neZeroPolynomial_6 (hF : PolynomialNatDegreeCondition_10) (hP : PrimeLogCondition_3) : SqrtConditionRidoutWithCondition := by
  intro C hC d t hd f hfd hirr α hα S hS x y hx hy hxy hFieldTermLeMul
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hX : (0 : ℝ) < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hx)
  have hd0Impl : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hF0 : optionEquivLeftEqAeval_2 (mvPolynomialInProof_191 d f) x y ≠ 0 := mvPolynomialNeZero_10 hfd hd hirr x y hy.ne'
  obtain ⟨hG, hLc⟩ := hF d f hfd hd hirr
  have hL1Impl : 1 ≤ coefficientNorm f := by
    rw [← mvPolynomialEqCoefficientNorm d f]
    apply oneBound_28
    intro h
    apply hF0
    rw [h]
    simp [optionEquivLeftEqAeval_2]
  have hAbsPosIdentity : 0 < coefficientNorm f := by linarith
  have hLogIdentity_11 : 0 ≤ Real.log (coefficientNorm f) := Real.log_nonneg hL1Impl
  have hσ : 0 ≤ logSum S :=
    Finset.sum_nonneg fun l hl => Real.log_nonneg (by exact_mod_cast (hS l hl).one_lt.le)
  have hLogIdentity_3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hSubMemPow : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have hOneLeMul_9 : ε * ((t : ℝ) + 1) = 1 := by rw [hε]; field_simp
  have hκ : (2 : ℝ) / (3 * ((t : ℝ) + 1)) = 2 / 3 * ε := by rw [hε]; field_simp
  have hβ : 1 / (((arithmeticRoth_9 t : ℕ) : ℝ) + 1) = ε / 12 := by
    rw [hε, show ((arithmeticRoth_9 t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold arithmeticRoth_9; push_cast; ring]
    field_simp
  have hc0 : (0 : ℝ) ≤ (C (logInProof_29 (d + 2) t) (d + 2) (arithmeticRoth_9 t) : ℝ) := Nat.cast_nonneg _
  have hn0Impl : (0 : ℝ) ≤ (logInProof_29 (d + 2) t : ℝ) := Nat.cast_nonneg _
  have hT : (logInProof_48 C d t : ℝ) = ((d : ℝ) + 6) * ((C (logInProof_29 (d + 2) t) (d + 2) (arithmeticRoth_9 t) : ℝ) +
      8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (logInProof_29 (d + 2) t : ℝ) := by
    unfold logInProof_48; push_cast; ring
  have hQ1Impl : 1 + Real.log (coefficientNorm f) ≤ 1 + Real.log (coefficientNorm f) + logSum S := by linarith
  have hcTImpl : (C (logInProof_29 (d + 2) t) (d + 2) (arithmeticRoth_9 t) : ℝ) ≤ (logInProof_48 C d t : ℝ) := by
    have : 0 ≤ ((d : ℝ) + 6) * (8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (logInProof_29 (d + 2) t : ℝ) := by
      positivity
    rw [hT]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hc0]
  have hABound_6 : (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (logInProof_29 (d + 2) t : ℝ)) *
      (1 + Real.log (coefficientNorm f) + logSum S) ≤ ε * Real.log y := by
    have h1 : 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (logInProof_29 (d + 2) t : ℝ) ≤ ε * (logInProof_48 C d t : ℝ) := by
      rw [hT]
      have e : ε * (((d : ℝ) + 6) * ((C (logInProof_29 (d + 2) t) (d + 2) (arithmeticRoth_9 t) : ℝ) + 8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) +
          6 * ((t : ℝ) + 1) * (logInProof_29 (d + 2) t : ℝ)) = ((d : ℝ) + 6) * (C (logInProof_29 (d + 2) t) (d + 2) (arithmeticRoth_9 t) : ℝ) * ε +
          (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (logInProof_29 (d + 2) t : ℝ)) * (ε * ((t : ℝ) + 1)) := by ring
      rw [e, hOneLeMul_9]
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 6) hc0) hε0.le
      linarith
    calc _ ≤ ε * (logInProof_48 C d t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = ε * ((logInProof_48 C d t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S)) := by ring
      _ ≤ ε * Real.log y := mul_le_mul_of_nonneg_left hFieldTermLeMul hε0.le
  have hLogEqBy_263 : Real.log 2 + Real.log (coefficientNorm f) < ε * Real.log y := by
    have hW : (1 : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (logInProof_29 (d + 2) t : ℝ) := by nlinarith
    have := mul_le_mul hW hQ1Impl (by linarith) (by linarith)
    nlinarith
  obtain ⟨hoff, hHPIdentity⟩ := hP S hS (optionEquivLeftEqAeval_2 (mvPolynomialInProof_191 d f) x y) x y hF0 hx hy.ne'
  have hPosOfMulPosRightIdentity : 0 < ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) :=
    lt_of_lt_of_le (by positivity) hHPIdentity
  have hLogLeS : -(Real.log |(x : ℝ)| + Real.log y) ≤
      Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
    have := Real.log_le_log (by positivity) hHPIdentity
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul hX.ne' (abs_pos.mpr hY.ne').ne',
      abs_of_pos hY] at this
    linarith
  have hCastRingHomIdentity_3 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have eNNRealOfReal_10 : |α| ≤ coefficientNorm f := coefficientNormBound hfd (by omega) rEqZero hL1Impl hCastRingHomIdentity_3
  have hvImpl := mvPolynomialEqCastRingHom_2 (K := ℝ) hfd.le x y hY.ne'
  have hA0Impl : 0 < |α - x / y| := by
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq => hF0 ?_)
    have : ((optionEquivLeftEqAeval_2 (mvPolynomialInProof_191 d f) x y : ℤ) : ℝ) = 0 := by rw [hvImpl, ← heq, hCastRingHomIdentity_3, mul_zero]
    exact_mod_cast this
  apply powLtB_2 hY (mul_pos hA0Impl hPosOfMulPosRightIdentity)
  rw [Real.log_mul hA0Impl.ne' hPosOfMulPosRightIdentity.ne']
  by_cases h1 : |α - x / y| ≤ 1
  ·
    have integerInProof_19 : Real.log y ≤ Real.log (maxInProof_14 x y) :=
      Real.log_le_log hY (le_max_of_le_right (le_abs_self _))
    have hxh : Real.log |(x : ℝ)| ≤ Real.log (maxInProof_14 x y) := Real.log_le_log hX (le_max_left _ _)
    have hLogBound_109 : (C (logInProof_29 (d + 2) t) (d + 2) (arithmeticRoth_9 t) : ℝ) * (1 + Real.log (IsOpenIsConnectedCondition (mvPolynomialInProof_437 d f))) ≤
        Real.log (maxInProof_14 x y) := by
      rw [hLc]
      calc _ ≤ (logInProof_48 C d t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S) :=
            mul_le_mul hcTImpl hQ1Impl (by linarith) (by linarith)
        _ ≤ Real.log y := hFieldTermLeMul
        _ ≤ _ := integerInProof_19
    have hDetIdentityDistinct : optionEquivLeftEqAeval_2 (mvPolynomialInProof_437 d f) x y ≠ 0 := by
      rw [mvPolynomialIdentity_672]; exact mul_ne_zero (mul_ne_zero hF0 hx) hy.ne'
    have h2n : 2 ≤ logInProof_29 (d + 2) t := Nat.le_add_left 2 _
    have hIntermediateFieldNonneg : SqrtCondition (logInProof_29 (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) := logInProof_135 (d + 2) t
    have hLogInProof_5 : PrimeIsCoprimeCondition_2 (logInProof_29 (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) (1 / (((arithmeticRoth_9 t : ℕ) : ℝ) + 1))
        (C (logInProof_29 (d + 2) t) (d + 2) (arithmeticRoth_9 t)) (mvPolynomialInProof_437 d f) :=
      hC (logInProof_29 (d + 2) t) (d + 2) (arithmeticRoth_9 t) h2n (by omega) _ hIntermediateFieldNonneg _ hG
    have hSB := hLogInProof_5 S hS x y hxy hDetIdentityDistinct hLogBound_109
    rw [mvPolynomialIdentity_672, hκ, hβ] at hSB
    push_cast at hSB
    have hrR : |(x : ℝ) / y| ≤ coefficientNorm f + 1 := by
      have h := abs_add_le α ((x : ℝ) / y - α)
      rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
      linarith
    have hlip := castRingHomEval hfd (by linarith : (1 : ℝ) ≤ coefficientNorm f + 1) hrR (by linarith : |α| ≤ coefficientNorm f + 1)
    rw [hCastRingHomIdentity_3, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
    have hvle : |((optionEquivLeftEqAeval_2 (mvPolynomialInProof_191 d f) x y : ℤ) : ℝ)| ≤
        (y : ℝ) ^ d * ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) := by
      rw [hvImpl, abs_mul, abs_pow, abs_of_pos hY]
      exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le d)
    have hDPos : (0 : ℝ) < d := by linarith
    have p1 : (0 : ℝ) < (y : ℝ) ^ d := pow_pos hY d
    have p2 : (0 : ℝ) < (d : ℝ) * coefficientNorm f := mul_pos hDPos hAbsPosIdentity
    have p3Impl : (0 : ℝ) < (coefficientNorm f + 1) ^ d := pow_pos (by linarith) d
    have hOutDistinct : Real.log |((optionEquivLeftEqAeval_2 (mvPolynomialInProof_191 d f) x y : ℤ) : ℝ)| ≤ (d : ℝ) * Real.log y +
        (Real.log d + Real.log (coefficientNorm f) + (d : ℝ) * Real.log (coefficientNorm f + 1)) + Real.log |α - x / y| := by
      have := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hF0)) hvle
      rw [Real.log_mul p1.ne' (mul_pos (mul_pos p2 p3Impl) hA0Impl).ne', Real.log_mul (mul_pos p2 p3Impl).ne' hA0Impl.ne',
        Real.log_mul p2.ne' p3Impl.ne', Real.log_mul hDPos.ne' hAbsPosIdentity.ne', Real.log_pow, Real.log_pow] at this
      linarith
    have hN : (((logInProof_29 (d + 2) t - 1 : ℕ) : ℕ) : ℝ) ≤ (logInProof_29 (d + 2) t : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have aevalPderiv_5 : Real.log d + Real.log (coefficientNorm f) + (d : ℝ) * Real.log (coefficientNorm f + 1) +
        (((logInProof_29 (d + 2) t - 1 : ℕ) : ℕ) : ℝ) * logSum S ≤ ε * Real.log y / 6 := by
      have e1 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hDPos
      have e2 : Real.log (coefficientNorm f + 1) ≤ 1 + Real.log (coefficientNorm f) := by
        have := Real.log_le_log (by linarith) (show coefficientNorm f + 1 ≤ 2 * coefficientNorm f by linarith)
        rw [Real.log_mul two_ne_zero hAbsPosIdentity.ne'] at this
        linarith
      have e3Impl : (d : ℝ) * Real.log (coefficientNorm f + 1) ≤ d * (1 + Real.log (coefficientNorm f)) :=
        mul_le_mul_of_nonneg_left e2 hDPos.le
      have e4 : 12 * (d : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) := by
        linarith [sq_nonneg (d : ℝ), hDPos]
      have e5 : 0 ≤ (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) - 6 * ((d : ℝ) + 1)) * Real.log (coefficientNorm f) :=
        mul_nonneg (by linarith [sq_nonneg (d : ℝ), hDPos]) hLogIdentity_11
      have e6 : 0 ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) * logSum S := by positivity
      have e7Impl : 0 ≤ (logInProof_29 (d + 2) t : ℝ) * Real.log (coefficientNorm f) := mul_nonneg hn0Impl hLogIdentity_11
      have e8 := mul_le_mul_of_nonneg_right hN hσ
      linarith
    rw [abs_of_pos hY] at hoff
    exact mulLtSubmoduleSubfield hd0Impl hSubMemPow integerInProof_19 hxh hSB hoff hOutDistinct aevalPderiv_5
  ·
    push_neg at h1
    have hlAImpl : 0 < Real.log |α - x / y| := Real.log_pos h1
    have hfarImpl : -(Real.log 2 + Real.log (coefficientNorm f)) - 2 * Real.log y ≤
        Real.log |α - x / y| + Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
      by_cases h2 : |(x : ℝ)| ≤ 2 * coefficientNorm f * y
      · have := Real.log_le_log hX h2
        rw [Real.log_mul (by positivity) hY.ne', Real.log_mul two_ne_zero hAbsPosIdentity.ne'] at this
        linarith
      · push_neg at h2
        have habs : |(x : ℝ) / y| - |α| ≤ |α - x / y| := by
          rw [abs_sub_comm α]; exact abs_sub_abs_le_abs_sub _ _
        rw [abs_div, abs_of_pos hY] at habs
        have hL2 : coefficientNorm f ≤ |(x : ℝ)| / (2 * y) := by rw [le_div_iff₀ (by positivity)]; linarith
        have e : |(x : ℝ)| / y - |(x : ℝ)| / (2 * y) = |(x : ℝ)| / (2 * y) := by field_simp; ring
        have hgeImpl : |(x : ℝ)| / (2 * y) ≤ |α - x / y| := by linarith
        have := Real.log_le_log (by positivity) hgeImpl
        rw [Real.log_div hX.ne' (by positivity), Real.log_mul two_ne_zero hY.ne'] at this
        linarith
    linarith


theorem arithmeticRoth_70 : SqrtConditionRidoutWithCondition := neZeroPolynomial_6 neZeroPolynomial_3 hxCastNeZero

end Arithmetic.Roth

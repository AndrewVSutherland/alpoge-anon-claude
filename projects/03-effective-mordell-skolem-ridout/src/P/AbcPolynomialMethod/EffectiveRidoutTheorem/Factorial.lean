module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth

private theorem valueNonneg_320 (n : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ rangeInProof_8 n s := by
  unfold rangeInProof_8
  refine Finset.sum_nonneg fun i _ => ?_
  have : 0 ≤ 1 - s := by linarith
  positivity

private theorem powLtOne_21 (hC : RangeCondition_7) {n d : ℕ} {κ η s e : ℝ} (hn : 1 ≤ n) (hκ : 2 ≤ κ)
    (hd : (d : ℝ) * rangeInProof_8 n (1 / κ) ≤ 1) (he : 0 < e) (hη : 8 * (n : ℝ) / e ≤ η) (hValueNonneg_21 : 0 < η)
    (hs0 : 0 ≤ s) (hs1 : κ * s ≤ 1 - η) :
    (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * rangeInProof_8 n s < 1 := by
  have hValueNonneg_22 : 0 < κ := by linarith
  have hinv : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have hDivPosIdentity : 0 ≤ 1 / κ := (one_div_pos.mpr hValueNonneg_22).le
  have hκs : 0 ≤ κ * s := mul_nonneg hValueNonneg_22.le hs0
  have hI0 : 0 ≤ rangeInProof_8 n (1 / κ) := valueNonneg_320 n hDivPosIdentity (by linarith)
  have hcvx : rangeInProof_8 n ((κ * s) * (1 / κ)) ≤ (κ * s) * rangeInProof_8 n (1 / κ) :=
    hC n (κ * s) (1 / κ) hn hκs (by linarith) hDivPosIdentity hinv
  have hss : (κ * s) * (1 / κ) = s := by
    rw [mul_one_div]
    exact mul_div_cancel_left₀ s hValueNonneg_22.ne'
  rw [hss] at hcvx
  have isIntegralInProof_188 : (d : ℝ) * rangeInProof_8 n s ≤ 1 - η := by
    calc (d : ℝ) * rangeInProof_8 n s ≤ d * ((κ * s) * rangeInProof_8 n (1 / κ)) :=
          mul_le_mul_of_nonneg_left hcvx (Nat.cast_nonneg d)
      _ = (κ * s) * (d * rangeInProof_8 n (1 / κ)) := by ring
      _ ≤ (κ * s) * 1 := mul_le_mul_of_nonneg_left hd hκs
      _ ≤ 1 - η := by linarith
  have hExpEqBy_14 : 0 < 4 / e := div_pos (by norm_num) he
  have hToRealEqENNReal : 0 < (1 + 4 / e) ^ (2 * n - 1) := pow_pos (by linarith) _
  have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  have hExpEqBy_80 : (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (8 * n / e) := by
    calc (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (4 / e) ^ (2 * n - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (4 / e)]) _
      _ = Real.exp (((2 * n - 1 : ℕ) : ℝ) * (4 / e)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (8 * n / e) := by
          apply Real.exp_le_exp.mpr
          calc ((2 * n - 1 : ℕ) : ℝ) * (4 / e) ≤ (2 * n) * (4 / e) :=
                mul_le_mul_of_nonneg_right h2n hExpEqBy_14.le
            _ = 8 * n / e := by ring
  have hlt : 1 - η < Real.exp (-η) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hValueNonneg_21.ne')]
  calc (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * rangeInProof_8 n s
        = (1 + 4 / e) ^ (2 * n - 1) * (d * rangeInProof_8 n s) := by ring
    _ ≤ (1 + 4 / e) ^ (2 * n - 1) * (1 - η) := mul_le_mul_of_nonneg_left isIntegralInProof_188 hToRealEqENNReal.le
    _ < (1 + 4 / e) ^ (2 * n - 1) * Real.exp (-η) := mul_lt_mul_of_pos_left hlt hToRealEqENNReal
    _ ≤ Real.exp (8 * n / e) * Real.exp (-η) := mul_le_mul_of_nonneg_right hExpEqBy_80 (Real.exp_pos _).le
    _ = Real.exp (8 * n / e + -η) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem factorialInProof_132 : RangeConditionFactorialCondition := by
  intro hC n d t hn hd κ hκ hβ
  obtain ⟨hCardBound_13, lamInProof_90⟩ := hκ
  set β : ℝ := 1 / ((t : ℝ) + 1) with hAddIdentity_9
  set e : ℕ := arithmeticRoth_13 n d t with he
  set K : ℕ := arithmeticRoth_12 n d t with hK
  set h : ℕ := factorialInProof_9 n d t with hh
  set r : ℕ := arithmeticRoth_23 n d t with hr
  set k : ℕ := factorialInProof_37 n d t with hk
  have hEEqPow : e = 32 * n * d ^ 2 * (t + 1) := rfl
  have hKEqAdd : K = (d - 1) * (n + 2) * (e + 1) := rfl
  have hHEqFactorial : h = factorialInProof_5 (2 * (n - 1)) e + K + 4 * n := rfl
  have hFactorialEqAdd : factorialInProof_27 n d t = 6 * h + e + 8 * (d + 2) := rfl
  have hREqAdd : r = 2 * n * (d + 1) * (t + 1) := rfl
  have hKEqFactorial : k = (r ^ 2 + 1) * (factorialInProof_27 n d t + (d + 2 * arithmeticRoth_24 d t + 2) ^ 8 + 1) + 2 * r ^ 2 + 7 := rfl
  have hFactorialEqBy_8 : (r ^ 2 + 1) * factorialInProof_27 n d t ≤ k := by
    have := Nat.mul_le_mul_left (r ^ 2 + 1)
      (show factorialInProof_27 n d t ≤ factorialInProof_27 n d t + (d + 2 * arithmeticRoth_24 d t + 2) ^ 8 + 1 by omega)
    omega
  have hLeTransIdentity_90 : factorialInProof_27 n d t ≤ k := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hFactorialEqBy_8
  have hr2Impl : 2 ≤ r := by
    rw [hREqAdd]
    calc 2 = 2 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * n * (d + 1) * (t + 1) := by gcongr <;> omega
  have hPowEqBy_124 : 64 * d ^ 2 ≤ e := by
    rw [hEEqPow]
    calc 64 * d ^ 2 = 32 * 2 * d ^ 2 * 1 := by ring
      _ ≤ 32 * n * d ^ 2 * (t + 1) := by gcongr <;> omega
  have hPowEqLeTrans_49 : 9 ≤ d ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have hMulDivAssoc_2 : 4 ≤ e := by omega
  have toIntegerInProof : (2 * d) ^ 3 ≤ K := by
    have hdd : 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d) ^ 3 = 8 * d * d ^ 2 := by ring
      _ ≤ 256 * (d - 1) * d ^ 2 := Nat.mul_le_mul_right _ hdd
      _ = (d - 1) * 4 * (64 * d ^ 2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le hPowEqBy_124)
      _ = K := hKEqAdd.symm
  have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have ht1Impl : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have filterInProof_54 : 0 < β := by rw [hAddIdentity_9]; positivity
  have hAddBound_15 : β ≤ 1 := by
    have := one_div_le_one_div_of_le one_pos (show (1 : ℝ) ≤ t + 1 by linarith)
    rw [div_one] at this
    exact this
  have hn0Impl : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0Impl : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hValueNonneg_22 : 0 < κ := by linarith
  have hAddIdentity_77 : κ + β ≤ d := by linarith
  have hLogFactorial : κ ≤ d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [hEEqPow]; push_cast; ring
  have hByIdentity_77 : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast hMulDivAssoc_2
    linarith
  have hBijectiveKerEqSpanEq : (0 : ℝ) < (e : ℝ) + 4 := by linarith
  have effectiveForm_25 : β * e = 32 * n * d ^ 2 := by
    rw [heR, hAddIdentity_9, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self ht1Impl.ne', mul_one]
  have hrR : (r : ℝ) = 2 * n * (d + 1) * (t + 1) := by rw [hREqAdd]; push_cast; ring
  have hIsRootEqMemRoots : β * r = 2 * n * (d + 1) := by
    rw [hrR, hAddIdentity_9, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self ht1Impl.ne', mul_one]
  set η : ℝ := β / (4 * κ) with antidiagonalTupleInProof_5
  have hMulIdentity_89 : 4 * κ * η = β := by
    rw [antidiagonalTupleInProof_5, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) hValueNonneg_22).ne'
  have hValueNonneg_21 : 0 < η := div_pos filterInProof_54 (by linarith)
  have hAlgebraMapEqMapPow_2 : 8 * η ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hCardBound_13 hValueNonneg_21.le]
  have hq : κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg filterInProof_54.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith)]
  set x : ℝ := (1 - η) * ((e : ℝ) + 4) / κ with hxdef
  have hMulEqAdd_3 : κ * x = (1 - η) * ((e : ℝ) + 4) := by
    rw [hxdef, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hValueNonneg_22.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) hBijectiveKerEqSpanEq.le) hValueNonneg_22.le
  have hnd : 0 ≤ (n : ℝ) * d * (d - κ) := mul_nonneg (by positivity) (by linarith)
  have hAddEqBy_43 : κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((e : ℝ) + 4) + 16 * n * d ^ 2 + 2 * β := by
          linarith
      _ = κ * ((e : ℝ) + 4) + β * e / 2 + 2 * β := by rw [effectiveForm_25]; ring
      _ = (κ + β / 2) * ((e : ℝ) + 4) := by ring
      _ ≤ ((κ + β) * (1 - η)) * ((e : ℝ) + 4) := mul_le_mul_of_nonneg_right hq hBijectiveKerEqSpanEq.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * hMulEqAdd_3
  have hF1Impl : (e : ℝ) + 4 + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left hAddEqBy_43 hValueNonneg_22
  have hdx : (e : ℝ) + 4 + 16 * n * d ≤ d * x :=
    le_trans hF1Impl (mul_le_mul_of_nonneg_right hAddIdentity_77 hx0)
  have hSubalgebraEqLeTrans_3 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set N : ℕ := ⌊x⌋₊ with hXIdentity_2
  have hNle : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hAddEqLtFloorAddOne : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have extInProof_11 : 4 * n + 2 ≤ N := by
    have : ((4 * n + 1 : ℕ) : ℝ) < N := by push_cast; linarith
    have : 4 * n + 1 < N := by exact_mod_cast this
    omega
  set ν : ℕ := N - 2 with hMaxSqrtIdentity
  set t₀ : ℕ := N + 2 - 4 * n with mulDivAssoc
  have onePoint_34 : ν + 2 = N := by omega
  have hAddIdentity_65 : t₀ + 4 * n = N + 2 := by omega
  have hCastMatrixIdentity_2 : (ν : ℝ) + 2 = N := by exact_mod_cast onePoint_34
  have hAdjoinEqBy_3 : (t₀ : ℝ) + 4 * n = N + 2 := by exact_mod_cast hAddIdentity_65
  have hMulEqMulLeMulOfNonnegLeft_4 : κ * N ≤ κ * x := mul_le_mul_of_nonneg_left hNle hValueNonneg_22.le
  have hAddEqBy_164 : (2 : ℝ) * N ≤ e + 4 := by
    linarith [mul_le_mul_of_nonneg_right hCardBound_13 (Nat.cast_nonneg N : (0 : ℝ) ≤ N), mul_nonneg hValueNonneg_21.le hBijectiveKerEqSpanEq.le]
  have coreInProof_93 : 2 * N ≤ e + 4 := by exact_mod_cast hAddEqBy_164
  have hMulEqAdd_6 : t₀ ≤ e := by omega
  have hdt : d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d hMulEqAdd_6
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := hKEqAdd.symm
  have hKBound_2 : 8 * ((d : ℝ) + 2) ≤ k := by
    have : 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have hkInProof : (0 : ℝ) < k := by linarith
  have hValuationIdentity : 4 * ((d : ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ hkInProof]
    linarith
  have lamInProof_91 : 8 * (n : ℝ) / e ≤ η := by
    rw [div_le_iff₀ hByIdentity_77]
    have hMulEqPow_12 : κ * (η * e) = 8 * n * d ^ 2 := by
      linear_combination ((e : ℝ) / 4) * hMulIdentity_89 + (1 / 4 : ℝ) * effectiveForm_25
    have hPowEqBy_468 : (d : ℝ) ≤ d ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ d by linarith) (show (0 : ℝ) ≤ d by linarith)]
    have : κ * (8 * n) ≤ κ * (η * e) := by
      rw [hMulEqPow_12]
      linarith [mul_le_mul_of_nonneg_right (le_trans hLogFactorial hPowEqBy_468) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact le_of_mul_le_mul_left this hValueNonneg_22
  have hs1 : κ * (((ν : ℝ) + 2) / ((e : ℝ) + 4)) ≤ 1 - η := by
    rw [hCastMatrixIdentity_2, mul_div_assoc', div_le_iff₀ hBijectiveKerEqSpanEq]
    linarith
  have hcountImpl := powLtOne_21 hC (d := d) (by omega) hCardBound_13 lamInProof_90 hByIdentity_77 lamInProof_91 hValueNonneg_21
    (by positivity) hs1
  refine ⟨K, h, e, t₀, ν, ?_, ?_, by omega, by omega, hcountImpl⟩
  · unfold ArithmeticRothCondition_9
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ factorialInProof_27 n d t by omega)) hFactorialEqBy_8,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), hr2Impl, filterInProof_54, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have hMatrixBound : (κ + β) * (x - 4 * n - 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left hAddIdentity_77 (by positivity : (0 : ℝ) ≤ 4 * n + 1),
        mul_le_mul_of_nonneg_right hn0Impl (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold FactorialCondition_8
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end Arithmetic.Roth

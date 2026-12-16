module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.SqrtCondition2

@[expose] public section

namespace Arithmetic.Roth

theorem sqrtCondition_3 : SqrtCondition_17 := by
  intro d t hd κ hκ _
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = 2 * arithmeticRoth_24 d t := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = d + ν + 2 := ⟨_, rfl⟩
  have hMulEqNNReal : (ν : ℝ) = 2 * (3 * (d : ℝ) + 4) * ((t : ℝ) + 1) := by
    rw [hν]; simp only [arithmeticRoth_24]; push_cast; ring
  have h13 : 13 ≤ (3 * d + 4) * (t + 1) := by nlinarith [Nat.zero_le (d * t)]
  have hArithmeticRothIdentity_7 : 26 ≤ ν := by rw [hν]; simp only [arithmeticRoth_24]; omega
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_nonneg _
  have hs2Impl : Real.sqrt (2 * (d : ℝ)) ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
  have hsdImpl : Real.sqrt (2 * (d : ℝ)) ≤ 2 * d := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ⌈Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1⌉₊ := ⟨_, rfl⟩
  have hE1 : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 ≤ E := by rw [hE]; exact Nat.le_ceil _
  have hE2Impl : (E : ℝ) < Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 + 1 :=
    by rw [hE]; exact Nat.ceil_lt_add_one (by positivity)
  have hMap_3 : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) ≤ 2 * d * ((ν : ℝ) + 1 / 2) :=
    mul_le_mul_of_nonneg_right hsdImpl (by positivity)
  have hAddBound_21 : E ≤ 2 * d * (ν + 1) + 2 := by
    have : (E : ℝ) ≤ ((2 * d * (ν + 1) + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hA3 : 3 ≤ A := by omega
  have gam_3 : d + 2 ≤ A := by omega
  have hEAImpl : 2 * d * (ν + 1) + 2 ≤ 2 * A ^ 2 := by rw [hA]; nlinarith
  have hPowEqPowLePowRight_36 : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqPowSucc_7 : 3 * A ^ 3 ≤ A ^ 4 := by rw [pow_succ A 3, mul_comm 3]; exact Nat.mul_le_mul_left _ hA3
  have hPowEqPowLePowRight_87 : A ^ 4 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqPowLePowRight_193 : A ^ 5 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have isAlgebraicInProof_149 : A ^ 3 + E ≤ A ^ 8 := by omega
  have hk : factorialInProof_37 2 d t = (arithmeticRoth_23 2 d t ^ 2 + 1) * (factorialInProof_27 2 d t + A ^ 8 + 1) + 2 * arithmeticRoth_23 2 d t ^ 2 + 7 := by
    subst hA; subst hν; rfl
  have hKBound_2 : A ^ 8 + 1 ≤ factorialInProof_37 2 d t := by
    have : factorialInProof_27 2 d t + A ^ 8 + 1 ≤ (arithmeticRoth_23 2 d t ^ 2 + 1) * (factorialInProof_27 2 d t + A ^ 8 + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hAddLeLog : (arithmeticRoth_23 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ factorialInProof_37 2 d t := by
    have : (arithmeticRoth_23 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ (arithmeticRoth_23 2 d t ^ 2 + 1) * (factorialInProof_27 2 d t + A ^ 8 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hFactorialIdentity_25 : 2 * arithmeticRoth_23 2 d t ^ 2 + 7 ≤ factorialInProof_37 2 d t := by omega
  have hCardEqBy_65 : 8 * d * (d + 1) ≤ A ^ 3 := by
    have h1 : 8 * d * (d + 1) ≤ A * A * A :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    rw [pow_succ, pow_two]; exact h1
  have hCardEqBy_9 : 4 * (d + 2) ≤ A ^ 3 := by
    have : 4 * (d + 2) ≤ A * A := Nat.mul_le_mul (by omega) gam_3
    rw [← pow_two] at this; omega
  have hDegreeEqAdd : d * (ν - 1) ≤ A ^ 3 := by
    have : d * (ν - 1) ≤ A * A := Nat.mul_le_mul (by omega) (by omega)
    rw [← pow_two] at this; omega
  have hr : arithmeticRoth_23 2 d t = 2 * 2 * (d + 1) * (t + 1) := rfl
  have hr2Impl : 2 ≤ arithmeticRoth_23 2 d t := by rw [hr]; nlinarith [Nat.zero_le (d * t)]
  have hk0Impl : (0 : ℝ) < (factorialInProof_37 2 d t : ℝ) := by exact_mod_cast (show 0 < factorialInProof_37 2 d t by omega)
  have hPowLeT_2 : 4 * ((d : ℝ) + 2) / (factorialInProof_37 2 d t : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show 4 * (d + 2) ≤ factorialInProof_37 2 d t by omega)) hk0Impl.le
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hMulEqOne_9 : 6 * (d : ℝ) + 6 ≤ 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) := by
    have e1 : 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) = 2 * (3 * (d : ℝ) + 4) - 2 / ((t : ℝ) + 1) := by
      rw [hMulEqNNReal]; field_simp <;> ring
    have e2 : 2 / ((t : ℝ) + 1) ≤ 2 := div_le_self (by norm_num) (by have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith)
    rw [e1]; linarith
  have onePoint_34 : (0 : ℝ) ≤ (ν : ℝ) - 2 := by
    have : (26 : ℝ) ≤ ν := by exact_mod_cast hArithmeticRothIdentity_7
    linarith
  have hκν : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) - 2) ≤ κ * ((ν : ℝ) - 2) :=
    mul_le_mul_of_nonneg_right hκ onePoint_34
  have hMatrixBound : (E : ℝ) + 3 + 4 * ((d : ℝ) + 2) / (factorialInProof_37 2 d t : ℝ) ≤
      (κ + 1 / ((t : ℝ) + 1)) * ((ν : ℝ) - 2) := by
    linarith
  have hIsRootEqMemRoots : 2 * (2 : ℝ) * ((d : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) * (arithmeticRoth_23 2 d t : ℝ) := by
    have key : ∀ X : ℝ, X ≤ 1 / ((t : ℝ) + 1) * (X * ((t : ℝ) + 1)) := fun X => by
      rw [mul_comm X, ← mul_assoc, one_div_mul_cancel hT.ne', one_mul]
    have h4 := key (4 * ((d : ℝ) + 1))
    rw [hr]; push_cast; linarith
  refine ⟨1, E, ν, ?_, by omega, ?_, le_trans hCardEqBy_65 (by omega), hE1⟩
  swap
  · rw [← hA]; omega
  rw [← hA]
  unfold ArithmeticRothCondition_9
  refine ⟨le_rfl, by omega, by omega, by norm_num, by omega, by omega, by omega, by omega, hFactorialIdentity_25, hAddLeLog,
    le_trans hDegreeEqAdd (by omega),
    hr2Impl, by positivity, ?_, ?_, ?_⟩
  · exact_mod_cast hIsRootEqMemRoots
  · have : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
    linarith
  · exact_mod_cast hMatrixBound

end Arithmetic.Roth

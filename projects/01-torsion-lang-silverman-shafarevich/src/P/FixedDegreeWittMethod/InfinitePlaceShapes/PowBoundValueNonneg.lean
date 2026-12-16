import P.FixedDegreeWittMethod.InfinitePlaceShapes.ArithmeticFixedDegreeCondition2

namespace Arithmetic.FixedDegree
open Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm Arithmetic.RelativeForm NumberField Module
open AbcStatement (ht)

private theorem valueNonneg_47 (F : Type) [Field F] [NumberField F] : 0 ≤ cfInProof_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ cfInProof F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold cfInProof_2
  positivity

private theorem heightNonneg {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ heightImpl c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold heightImpl
  linarith

private theorem powBoundInProof_779 (b : ℕ) : 100 * (b + 1) ^ 3 ≤ arithmeticInProof 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = arithmeticInProof 0 b := by simp only [arithmeticInProof]; ring

private theorem leRflIterateOneLe (hF : MonotoneConditionCondition) (b : ℕ) : arithmeticInProof 0 b ≤ existsLogCard 0 2 b := by
  have h := ((hF 0).2.2 (arithmeticInProof 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem powBoundInProof_906 (hF : MonotoneConditionCondition) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ existsLogCard 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ arithmeticInProof 0 g := powBoundInProof_779 g
    _ ≤ existsLogCard 0 2 g := leRflIterateOneLe hF g

theorem powBoundValueNonneg : ArithmeticFixedDegreeCondition_21 := by
  intro hF F _ _ K W g γ _ c J hK hW hJImpl
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (existsLogCard 0 2 g : ℝ) := by
    exact_mod_cast powBoundInProof_906 hF hK hW
  have he := valueNonneg_47 F
  have hh := heightNonneg c
  have hL : (0 : ℝ) ≤ (existsLogCard 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * cfInProof_2 F
      ≤ (existsLogCard 0 2 g : ℝ) * cfInProof_2 F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (existsLogCard 0 2 g : ℝ) * (heightImpl c + cfInProof_2 F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := hJImpl

end Arithmetic.FixedDegree

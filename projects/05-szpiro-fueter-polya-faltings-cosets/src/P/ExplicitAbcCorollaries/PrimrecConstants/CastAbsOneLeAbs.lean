module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.ArithmeticCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries

namespace FactorialConditionCondition_9

theorem factorialPos_4 {b : ℤ} {n : ℕ} (hn : b.natAbs < n) :
    0 < (Nat.factorial n : ℤ) + b := by
  have h1 : n ≤ Nat.factorial n := Nat.self_le_factorial n
  omega

theorem factorialBound_25 (hR : NaturalRadicalCondition_3) {K : ℝ}
    (hK : FactorialCondition_3 1 K) {b : ℤ} (hb : b ≠ 0) {n : ℕ} (hn : b.natAbs < n) :
    (Nat.factorial n : ℝ) ≤ (|K| + 1) * |(b : ℝ)| ^ 3 *
      (4 : ℝ) ^ (2 * (n + primeFactorsSup ((Nat.factorial n : ℤ) + b).natAbs)) := by
  have hNeInProof : (Nat.factorial n : ℤ) + b ≠ 0 := (factorialPos_4 hn).ne'
  have hbdImpl := hK b n hb hNeInProof
  rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hbdImpl
  have hradImpl : (naturalRadicalNatAbs ((Nat.factorial n : ℤ) + b) : ℝ) ≤
      (4 : ℝ) ^ primeFactorsSup ((Nat.factorial n : ℤ) + b).natAbs := by
    unfold naturalRadicalNatAbs
    exact_mod_cast hR _
  have hr0 : (0 : ℝ) ≤ naturalRadicalNatAbs ((Nat.factorial n : ℤ) + b) := Nat.cast_nonneg _
  calc (Nat.factorial n : ℝ)
      ≤ K * |(b : ℝ)| * ((4 : ℝ) ^ n * |(b : ℝ)| * naturalRadicalNatAbs ((Nat.factorial n : ℤ) + b)) ^ 2 :=
        hbdImpl
    _ ≤ (|K| + 1) * |(b : ℝ)| *
          ((4 : ℝ) ^ n * |(b : ℝ)| * naturalRadicalNatAbs ((Nat.factorial n : ℤ) + b)) ^ 2 := by
        gcongr
        linarith [le_abs_self K]
    _ ≤ (|K| + 1) * |(b : ℝ)| * ((4 : ℝ) ^ n * |(b : ℝ)| *
          (4 : ℝ) ^ primeFactorsSup ((Nat.factorial n : ℤ) + b).natAbs) ^ 2 := by
        gcongr
    _ = (|K| + 1) * |(b : ℝ)| ^ 3 *
          (4 : ℝ) ^ (2 * (n + primeFactorsSup ((Nat.factorial n : ℤ) + b).natAbs)) := by
        ring

end FactorialConditionCondition_9

open FactorialConditionCondition_9 in
theorem castAbsOneLeAbs_2 : FactorialConditionCondition_9 := by
  intro hR hLog ⟨K, hK⟩ b hb
  set A : ℝ := (|K| + 1) * |(b : ℝ)| ^ 3 with hA
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg K])
    (one_le_pow₀ hb1)
  have hL : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ha : 0 ≤ Real.log A := Real.log_nonneg hA1
  set T : ℝ := 2 * (1 + 2 * Real.log 4 + Real.log A) with hT
  refine ⟨1 / (4 * Real.log 4), by positivity, max (b.natAbs + 1) ⌈Real.exp T⌉₊, ?_⟩
  intro n hn
  have hn1 : b.natAbs < n := by have := le_max_left (b.natAbs + 1) ⌈Real.exp T⌉₊; omega
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hexpImpl : Real.exp T ≤ n := Nat.ceil_le.mp ((le_max_right _ _).trans hn)
  have hy : T ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos T) hexpImpl
    rwa [Real.log_exp] at this
  set P := primeFactorsSup ((Nat.factorial n : ℤ) + b).natAbs with hP
  have hfactImpl := factorialBound_25 hR hK hb hn1
  rw [← hA, ← hP] at hfactImpl
  have hpos : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have differentiableOnEqExp := Real.log_le_log hpos hfactImpl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at differentiableOnEqExp
  have canonicalHeights_8 := hLog n
  push_cast at differentiableOnEqExp
  have h1 : (n : ℝ) * (1 + 2 * Real.log 4 + Real.log A) ≤ (n : ℝ) * Real.log n / 2 := by
    have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ n)
    rw [hT] at this
    linarith
  have h2 : Real.log A ≤ (n : ℝ) * Real.log A := by nlinarith
  have h3 : (n : ℝ) * Real.log n ≤ 4 * Real.log 4 * P := by nlinarith
  rw [show 1 / (4 * Real.log 4) * (n : ℝ) * Real.log n = (n : ℝ) * Real.log n / (4 * Real.log 4)
    by ring, div_le_iff₀ (by positivity)]
  linarith

end Arithmetic.IntegerAbcCorollaries

module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MinDiscrCondition

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

namespace NatDegreeCoeffCondition_11

theorem evalLeRange_4 (f : ℤ[X]) {H m X : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (hm : 1 ≤ m) (realInProof_58 : m ≤ X) :
    (f.eval ((m : ℕ) : ℤ)).natAbs ≤ (f.natDegree + 1) * H * X ^ f.natDegree := by
  rw [eval_eq_sum_range]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i * (m : ℤ) ^ i).natAbs
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), H * X ^ f.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have hc : (f.coeff i).natAbs ≤ H := by
            have h := hH i
            rw [← Int.natCast_natAbs] at h
            exact_mod_cast h
          exact Nat.mul_le_mul hc ((Nat.pow_le_pow_left realInProof_58 i).trans
            (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
    _ = (f.natDegree + 1) * H * X ^ f.natDegree := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]

theorem powBoundInProof_156 {A Y t : ℝ} (hA : 1 ≤ A) (hY : 0 ≤ Y) (ht1Impl : t ≤ 1) :
    (A * Y) ^ t ≤ A * Y ^ t := by
  rw [Real.mul_rpow (by linarith) hY]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hY _)
  calc A ^ t ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA ht1Impl
    _ = A := Real.rpow_one A

end NatDegreeCoeffCondition_11

open NatDegreeCoeffCondition_11 in
theorem natDegreeEval (hO : PrimeFactorsCardCondition_3) : NatDegreeCoeffCondition_11 := by
  intro f H N hr hN hH m X hm realInProof_58 h0
  set r := f.natDegree with aevalCoeff_6
  set n := (f.eval ((m : ℕ) : ℤ)).natAbs with denInProof_13
  have hn : 1 ≤ n := Int.natAbs_pos.mpr h0
  have hM : 1 ≤ 4 * r * N := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 4) hr) hN
    omega
  have hO' := hO 2 (4 * r * N) n hM hn
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have realInProof_33 : (0 : ℝ) < N := by exact_mod_cast hN
  have naturalInProof_41 : (((4 * r * N : ℕ) : ℝ)) = 4 * r * N := by push_cast; ring
  have ht0Impl : (0 : ℝ) ≤ 1 / ((4 * r * N : ℕ) : ℝ) := by positivity
  have ht1Impl : 1 / ((4 * r * N : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hM
  have hle : (n : ℝ) ≤ ((r + 1 : ℝ) * (H + 1)) * (X : ℝ) ^ r := by
    have h := evalLeRange_4 f hH hm realInProof_58
    have h' : (n : ℝ) ≤ ((r + 1 : ℝ) * H) * (X : ℝ) ^ r := by exact_mod_cast h
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hA : (1 : ℝ) ≤ (r + 1 : ℝ) * (H + 1) := by
    have h1 : (1 : ℝ) ≤ r + 1 := by linarith
    have h2 : (1 : ℝ) ≤ H + 1 := by have := (Nat.cast_nonneg H : (0 : ℝ) ≤ H); linarith
    nlinarith
  have hexpImpl : ((X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ)) = (X : ℝ) ^ (1 / (4 * (N : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX, naturalInProof_41]
    congr 1
    field_simp
  have hC : (0 : ℝ) ≤ (arithmeticExplicitInequalities_3 2 (4 * r * N) : ℝ) := Nat.cast_nonneg _
  calc (2 : ℝ) ^ n.primeFactors.card
        ≤ (arithmeticExplicitInequalities_3 2 (4 * r * N) : ℝ) * (n : ℝ) ^ (1 / ((4 * r * N : ℕ) : ℝ)) := by
          simpa using hO'
    _ ≤ (arithmeticExplicitInequalities_3 2 (4 * r * N) : ℝ) *
          (((r + 1 : ℝ) * (H + 1)) * (X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle ht0Impl) hC
    _ ≤ (arithmeticExplicitInequalities_3 2 (4 * r * N) : ℝ) *
          (((r + 1 : ℝ) * (H + 1)) * ((X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (powBoundInProof_156 hA (by positivity) ht1Impl) hC
    _ = (arithmeticExplicitInequalities_15 r H N : ℝ) * (X : ℝ) ^ (1 / (4 * (N : ℝ))) := by
          rw [hexpImpl, arithmeticExplicitInequalities_15]
          push_cast
          ring

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl

module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

public section

namespace Corollaries

open AbcStatement

private lemma kPos {ε K : ℝ} (h : FibNaturalRadicalCondition ε K) : 0 < K := by
  have h1 := h 1 le_rfl
  by_contra hK
  have : 0 ≤ (30 * (Nat.fib 1 : ℝ) * naturalRadical (Nat.fib 1)) ^ (1 + ε) := by positivity
  simp only [Nat.fib_one, Nat.cast_one, one_pow] at h1 this
  nlinarith

theorem kPosRpowPosOfPos : CorollariesCondition_212 := by
  intro hB δ hδ
  obtain ⟨K, hK⟩ := hB (δ / 2) (by positivity)
  set ε := δ / 2 with hε
  have hCoefficientNormEqMulPos := kPos hK
  set A : ℝ := 4 * K * 30 ^ (1 + ε) with hA
  have hToRealEqENNReal : 0 < A := by positivity
  have hz : 0 < 1 + ε := by positivity
  refine ⟨A ^ (-(1 + ε)⁻¹), Real.rpow_pos_of_pos hToRealEqENNReal _, fun n hn => ?_⟩
  set F : ℝ := (Nat.fib n : ℝ) with hF
  set R : ℝ := (naturalRadical (Nat.fib n) : ℝ)
  have hFactorialEqFactorialPos : 0 < F := by simpa [hF] using Nat.fib_pos.2 hn
  have hF1Impl : 1 ≤ F := by simpa [hF] using Nat.one_le_iff_ne_zero.2 (Nat.fib_pos.2 hn).ne'
  have hR0Impl : 0 ≤ R := by positivity
  rw [← Real.rpow_le_rpow_iff (by positivity) hR0Impl hz, Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_mul hToRealEqENNReal.le, ← Real.rpow_mul hFactorialEqFactorialPos.le,
    neg_mul, inv_mul_cancel₀ hz.ne', Real.rpow_neg_one]
  have hbound : F ^ (2 : ℝ) ≤ A * F ^ (1 + ε) * R ^ (1 + ε) := by
    have := hK n hn
    rw [Real.mul_rpow (by positivity) hR0Impl, Real.mul_rpow (by norm_num) hFactorialEqFactorialPos.le] at this
    rw [Real.rpow_two, hA]
    linarith
  have hexpImpl : (1 - δ) * (1 + ε) ≤ 1 - ε := by rw [hε]; nlinarith
  calc A⁻¹ * F ^ ((1 - δ) * (1 + ε)) ≤ A⁻¹ * F ^ (1 - ε) := by
        gcongr
    _ ≤ R ^ (1 + ε) := by
        rw [inv_mul_le_iff₀ hToRealEqENNReal]
        have hsplit : F ^ (2 : ℝ) = F ^ (1 - ε) * F ^ (1 + ε) := by
          rw [← Real.rpow_add hFactorialEqFactorialPos]; ring_nf
        have hpos : 0 < F ^ (1 + ε) := Real.rpow_pos_of_pos hFactorialEqFactorialPos _
        nlinarith

end Corollaries

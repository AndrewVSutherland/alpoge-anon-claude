module

public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

@[expose] public section

namespace Corollaries

open AbcStatement

theorem hbAbsPos : CorollariesCondition_266 := by
  intro h a ha b hb δ hδ
  obtain ⟨K, hK⟩ := h δ hδ
  have hb' : 0 < |(b : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hb)
  have ha1Impl : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hK1 : 0 < max K 1 := lt_max_of_lt_right one_pos
  have hD : 0 < max K 1 * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)|) ^ (1 + δ) := by positivity
  refine ⟨(max K 1 * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)|) ^ (1 + δ)) ^ (-(1 + δ)⁻¹),
    by positivity, fun n hn => ?_⟩
  have hr : (0 : ℝ) ≤ naturalRadicalNatAbs ((a : ℤ) ^ n + b) := Nat.cast_nonneg _
  have key : (a : ℝ) ^ n ≤ max K 1 * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)|) ^ (1 + δ) *
      (naturalRadicalNatAbs ((a : ℤ) ^ n + b) : ℝ) ^ (1 + δ) := by
    calc (a : ℝ) ^ n
        ≤ K * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)| * naturalRadicalNatAbs ((a : ℤ) ^ n + b)) ^ (1 + δ) :=
          hK a b n ha hb hn
      _ ≤ max K 1 * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)| * naturalRadicalNatAbs ((a : ℤ) ^ n + b)) ^ (1 + δ) := by
          gcongr
          exact le_max_left _ _
      _ = _ := by rw [Real.mul_rpow (by positivity) hr]; ring
  have hδ1 : 0 < 1 + δ := by linarith
  rw [← Real.rpow_le_rpow_iff (by positivity) hr hδ1, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hD.le, ← Real.rpow_mul (by positivity),
    show -(1 + δ)⁻¹ * (1 + δ) = -1 by field_simp, Real.rpow_neg_one, inv_mul_le_iff₀ hD]
  have hn0Impl : (0 : ℝ) ≤ n * δ ^ 2 := by positivity
  calc (a : ℝ) ^ ((n : ℝ) * (1 - δ) * (1 + δ)) ≤ (a : ℝ) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ha1Impl (by nlinarith)
    _ = (a : ℝ) ^ n := Real.rpow_natCast _ _
    _ ≤ _ := key

end Corollaries

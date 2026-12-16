module
public import P.SzpiroConjecture.DiscriminantVolumes.ComputableMaxCondition

public section

namespace Corollaries.ConductorCountBounds

open AbcStatement

private theorem maxBound_103 (A B : ℤ) :
    integralExistsLift A B ≤ max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (negCubicDiscr A B).natAbs :=
  le_max_of_le_left (max_le_max (Nat.le_mul_of_pos_left _ (by norm_num))
    (Nat.le_mul_of_pos_left _ (by norm_num)))

private theorem maxLeMul_4 (A B : ℤ) :
    max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (negCubicDiscr A B).natAbs ≤
      31 * integralExistsLift A B := by
  have hA : A.natAbs ^ 3 ≤ integralExistsLift A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ integralExistsLift A B := le_max_right _ _
  have hD : (negCubicDiscr A B).natAbs ≤ 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by
    refine (Int.natAbs_add_le _ _).trans ?_
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

private theorem natAbsLePow_16 (A B : ℤ) :
    (A.natAbs * B.natAbs : ℝ) ≤ (integralExistsLift A B : ℝ) ^ ((5 : ℝ) / 6) := by
  have hA : (A.natAbs : ℝ) ^ 3 ≤ integralExistsLift A B := by exact_mod_cast le_max_left _ _
  have hB : (B.natAbs : ℝ) ^ 2 ≤ integralExistsLift A B := by exact_mod_cast le_max_right _ _
  have h6Impl : ((integralExistsLift A B : ℝ) ^ ((5 : ℝ) / 6)) ^ 6 = (integralExistsLift A B : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
  calc (A.natAbs * B.natAbs : ℝ) ^ 6 = ((A.natAbs : ℝ) ^ 3) ^ 2 * ((B.natAbs : ℝ) ^ 2) ^ 3 := by
        ring
    _ ≤ (integralExistsLift A B : ℝ) ^ 2 * (integralExistsLift A B : ℝ) ^ 3 := by gcongr
    _ = _ := by rw [h6Impl]; ring

theorem natAbsMaxBound : CorollariesCondition_193 := by
  intro hT hR A B hred hA hB hD
  obtain ⟨-, -, -, hg, -⟩ := hT A B hA hB hD
  have hradImpl := hR A B hred hA hB hD
  set c := (natAbsInProof_7 A B).1 + (natAbsInProof_7 A B).2
  have hH : integralExistsLift A B ≤ c * gcdNatAbs A B := hg ▸ maxBound_103 A B
  have hGPos : 0 < gcdNatAbs A B :=
    Nat.gcd_pos_of_pos_left _ (by positivity)
  refine ⟨?_, (Nat.le_mul_of_pos_right c hGPos).trans (hg ▸ maxLeMul_4 A B)⟩
  have hnatImpl : naturalRadical ((natAbsInProof_7 A B).1 * (natAbsInProof_7 A B).2 * c) * gcdNatAbs_2 A B * integralExistsLift A B ≤
      corollariesInProof_10 * natAbsPrimeFactors_2 A B * A.natAbs * B.natAbs * c := by
    refine (Nat.mul_le_mul_left _ hH).trans ?_
    rw [show ∀ x y z w : ℕ, x * y * (z * w) = x * w * y * z by intros; ring]
    exact Nat.mul_le_mul_right _ hradImpl
  have hpos : (0 : ℝ) < integralExistsLift A B := by
    have : 0 < A.natAbs ^ 3 := by positivity
    exact_mod_cast this.trans_le (le_max_left _ _)
  rw [show -(1 : ℝ) / 6 = 5 / 6 - 1 by norm_num, Real.rpow_sub hpos, Real.rpow_one,
    ← mul_div_assoc, le_div_iff₀ hpos]
  calc _ ≤ (corollariesInProof_10 * natAbsPrimeFactors_2 A B * A.natAbs * B.natAbs * c : ℝ) := by
        exact_mod_cast hnatImpl
    _ = corollariesInProof_10 * natAbsPrimeFactors_2 A B * c * (A.natAbs * B.natAbs : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (natAbsLePow_16 A B) (by positivity)

end Corollaries.ConductorCountBounds

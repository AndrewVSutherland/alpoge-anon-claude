module
public import P.SzpiroConjecture.DiscriminantVolumes.ComputableMaxCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

private lemma natAbsLeMul_4 (A B : ℤ) : (negCubicDiscr A B).natAbs ≤ 31 * integralExistsLift A B := by
  have hA : A.natAbs ^ 3 ≤ integralExistsLift A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ integralExistsLift A B := le_max_right _ _
  calc (negCubicDiscr A B).natAbs ≤ (4 * A ^ 3).natAbs + (27 * B ^ 2).natAbs := Int.natAbs_add_le _ _
    _ = 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
    _ ≤ 31 * integralExistsLift A B := by omega

private lemma maxBound_23 (p q : ℤ) (hq : q ≠ 0) :
    max ((p : ℚ) / q).num.natAbs ((p : ℚ) / q).den ≤ max p.natAbs q.natAbs := by
  rw [← Rat.divInt_eq_div]
  refine max_le_max ?_ ?_
  · rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd p hq) hp
  · have := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd p q)
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (by simpa using this)

theorem natAbsLeMaxLeft : MaxNumCondition := by
  intro A B hD
  have hA : A.natAbs ^ 3 ≤ integralExistsLift A B := le_max_left _ _
  have hnum : (6912 * A ^ 3).natAbs = 6912 * A.natAbs ^ 3 := by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine (maxBound_23 _ _ hD).trans (max_le ?_ ?_)
  · omega
  · have := natAbsLeMul_4 A B
    omega

end Corollaries.ConductorCountBounds

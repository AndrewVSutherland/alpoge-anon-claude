import P.NumberFieldHouses.IntegralPointsAllDegrees.NumberFieldMvPolynomialCondition
import P.NumberFieldHouses.RestrictionOfScalars.TowerGt
import P.NumberFieldHouses.RestrictionOfScalars.PointsExplicitInequalities

namespace Arithmetic.IntegralPoints.AllDegrees
open AllDegreesForm AllDegreesForm.KeepKeepData E E.LamIdentityAbcStatementCondition Module
open SubIffFamCondition_2 (belowInProof_4)
open TowerConstantsImpl (belowInProof_3)

theorem powBoundInProof_1396 : maxConstantFamily 2 ≤ 2 ^ 55 := by decide

theorem belowInProof_51 {z k : ℕ} (hz : 20 ≤ z) (hk : BelowInProof 0 z 0 k) : BelowInProof 0 (z + 385) 0 (towerConstantsMax_2 2 5 k) := by
  have c := @belowBelow 0 z hz
  unfold towerConstantsMax_2 arithmeticAllDegreesForm_9 TowerConstantsImpl.arithmeticInProof_16 towerConstantsMax constantFamilyComparisonConstant_3 constantFamilyComparisonConstant
  have a₂ : (5 * (6 * (3 * 5) ^ 2) ^ 2) ^ 2 ≤ 2 ^ 47 := by norm_num
  have e : (4 * (6 * (3 * 5) ^ 2) + 14) * ((2 * (6 * (3 * 5) ^ 2) + 3) * (6 * (3 * 5) ^ 2) * 2) +
      10 * (6 * (3 * 5) ^ 2 + 2) ≤ 2 ^ 36 := by norm_num
  have hs := powBoundInProof_1396
  generalize maxConstantFamily 2 = s at hs
  generalize 6 * (3 * 5) ^ 2 = b at a₂ e
  have k' : BelowInProof 0 z 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : BelowInProof 0 (z + 56) 0 (RationalAbc.towerConstantsSize_2 b b 2 (1000 * (8 * k ^ 2) ^ 8)) :=
    belowInProof_4 (belowInProof_3
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize RationalAbc.towerConstantsSize_2 b b 2 (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @belowBelow 0 (z + 56) (by omega)
  have h2 : BelowInProof 0 6 0 (2 * (5 * b ^ 2) ^ 2) := show _ ≤ 2 ^ 64 by omega
  have D := SubIffFamCondition_2.belowConstantFamily (y := z + 56 + 6) (by omega) a₂ (by omega)
    (belowInProof_4 (belowInProof_3 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).isTranscendenceBasisInProof
  have m := ((belowInProof_4 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((belowInProof_4 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := belowInProof_4 (belowInProof_3 Q hs) (show _ ≤ z + 365 by omega)
  have u := @belowBelow 0 (z + 365) (by omega) 1
  have A := belowInProof_4 (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide)) (show _ ≤ z + 365 by omega)
  have A' := belowInProof_4 (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide)) (show _ ≤ z + 365 by omega)
  exact belowInProof_4 ((A'.mul (((A.mul (((M.add u).mul (belowInProof_4 T (by omega))).add u)).pow 2).add u)).mono
    (c' := 20) (by decide)) (by omega)

theorem continuousLeReal {k : ℕ} (hk : 2 ≤ k) : ∃ z, k ≤ 2 ^ 2 ^ z ∧ 2 ^ 2 ^ z ≤ k ^ 2 := by
  have ex : ∃ z, k ≤ 2 ^ 2 ^ z := ⟨k, (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | z
  · exact hk.trans (Nat.le_self_pow two_ne_zero k)
  · rw [pow_succ 2 z, pow_mul]
    exact Nat.pow_le_pow_left (not_le.1 (Nat.find_min ex (by omega))).le 2

theorem sizeLeTower {k : ℕ} (hk : 2 ≤ k) : towerConstantsMax_2 2 5 k ≤ k ^ 2 ^ 406 := by
  obtain ⟨z, h₁, h₂⟩ := continuousLeReal hk
  have h : towerConstantsMax_2 2 5 k ≤ 2 ^ 2 ^ (z + 405) :=
    belowInProof_51 (z := z + 20) (by omega) (belowInProof_4 (show BelowInProof 0 z 0 k from h₁) (by omega))
  rw [pow_add, pow_mul] at h
  rw [show 406 = 405 + 1 from rfl, pow_succ' 2, pow_mul]
  exact h.trans (Nat.pow_le_pow_left h₂ _)

theorem boundedDegreeSubDep : NumberFieldMvPolynomialCondition_16 := fun k hk => ⟨_, sizeLeTower (by omega), fun F _ _ J hJImpl =>
  leSelfPowTwoNeZeroGt BoundedDegree.subDep_5 two_pos (by norm_num) F (Fin 5) (Fin 2) 1 k J (by simp) (by simp)
    (by norm_num) hk (le_trans (mul_le_mul_of_nonneg_left ((add_comm _ _).trans_le (add_le_add le_rfl
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _)) powBoundInProof_1396))) (Nat.cast_nonneg _)) hJImpl)⟩

end Arithmetic.IntegralPoints.AllDegrees

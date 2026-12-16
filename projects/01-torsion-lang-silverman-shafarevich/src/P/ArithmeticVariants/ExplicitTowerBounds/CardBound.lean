import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition2

namespace Arithmetic.PointsImpl.IterateZeroApplyLogHeightZeroTheory
open Arithmetic.V Arithmetic.V.GrowthSteps
open AbcStatement (tower)

private theorem powBoundInProof_329 (c n : ℕ) : c ^ n ≤ 2 ^ (c * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := c)).le n

private theorem powLeTower_9 (g : ℕ) :
    (g + 1 + g + 2) ^ (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) ≤
      tower 2 (2918 * (g + 12)) := by
  have hb : g + 1 + g + 2 ≤ (g + 12) ^ 2 := by nlinarith
  have he : (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) = (g + 12) ^ 2916 := by
    norm_num
  rw [he]
  calc (g + 1 + g + 2) ^ (g + 12) ^ 2916 ≤ 2 ^ ((g + 1 + g + 2) * (g + 12) ^ 2916) :=
        powBoundInProof_329 _ _
    _ ≤ 2 ^ ((g + 12) ^ 2918) := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc (g + 1 + g + 2) * (g + 12) ^ 2916 ≤ (g + 12) ^ 2 * (g + 12) ^ 2916 :=
              Nat.mul_le_mul_right _ hb
          _ = (g + 12) ^ 2918 := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ ((g + 12) * 2918) :=
        Nat.pow_le_pow_right (by norm_num) (powBoundInProof_329 _ _)
    _ = tower 2 (2918 * (g + 12)) := by simp [tower, mul_comm]

private theorem monotoneTower (h : ℕ) {x y : ℕ} (hxy : x ≤ y) : tower h x ≤ tower h y := by
  induction h with
  | zero => simpa [tower] using hxy
  | succ h ih => simpa [tower] using Nat.pow_le_pow_right (by norm_num) ih

private theorem towerBoundInProof_38 {c Y : ℕ} (hc : c ≤ tower 2 Y) :
    c * tower 3 Y ≤ tower 3 (Y + 1) := by
  have h3 : tower 3 Y = 2 ^ tower 2 Y := by simp [tower]
  have h3Impl : tower 3 (Y + 1) = 2 ^ 2 ^ 2 ^ (Y + 1) := by simp [tower]
  have h2 : tower 2 Y = 2 ^ 2 ^ Y := by simp [tower]
  rw [h3, h3Impl]
  calc c * 2 ^ tower 2 Y ≤ 2 ^ c * 2 ^ tower 2 Y :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := c)).le
    _ = 2 ^ (c + tower 2 Y) := by rw [pow_add]
    _ ≤ 2 ^ 2 ^ (2 ^ Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ, ← h2]; omega
    _ ≤ 2 ^ 2 ^ 2 ^ (Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := Y)
        omega

private theorem iccLeLog_2 (g : ℕ) :
    10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5 ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2918 * (g + 12) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2 * (2 * g + 3) ≤ tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      2 * 10 ^ 22 * (g + 1) ^ 60 + 1 ≤ 10 ^ 23 * (g + 1) ^ 60 := by
  have hu : 1 ≤ (g + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have relIndexInProof_2 : g + 1 ≤ (g + 1) ^ 60 := Nat.le_self_pow (by norm_num) _
  have h1 : (2 * (g + 1) ^ 4 + 1) ^ 3 + 1 ≤ 28 * ((g + 1) ^ 4) ^ 3 := by
    have : 2 * (g + 1) ^ 4 + 1 ≤ 3 * (g + 1) ^ 4 := by omega
    have h3 := Nat.pow_le_pow_left this 3
    have : 1 ≤ ((g + 1) ^ 4) ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [mul_pow] at h3
    omega
  have h2 := Nat.pow_le_pow_left h1 5
  rw [mul_pow, ← pow_mul, ← pow_mul] at h2
  norm_num at h2
  have hY : 2 * (2 * g + 3) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have a1 := Nat.lt_two_pow_self (n := 2 * 10 ^ 22 * (g + 1) ^ 60)
  have a2 := Nat.lt_two_pow_self (n := 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60))
  have : tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp [tower]
  omega

private theorem addLeTower_4 {g m R e : ℕ} (hm : m ≤ g)
    (hR : R ≤ tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60))
    (he : e ≤ tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1) :
    2 * (m * e + (m + 2) * R) ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨-, -, hc, hY⟩ := iccLeLog_2 g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have hgt : g + 1 ≤ tower 3 Y := by
    have : tower 3 Y = 2 ^ tower 2 Y := by simp [tower]
    have := Nat.lt_two_pow_self (n := tower 2 Y)
    omega
  have h1 : 2 * (m * e + (m + 2) * R) ≤ 2 * (2 * g + 3) * tower 3 Y := by
    have := Nat.mul_le_mul hm he
    have := Nat.mul_le_mul (show m + 2 ≤ g + 2 by omega) hR
    nlinarith
  exact h1.trans ((towerBoundInProof_38 hc).trans (monotoneTower 3 hY))

private theorem gLeTower (hSubmoduleLeM : MonotoneConditionCondition) (g : ℕ) : g ≤ (arithmeticInProof (g + 1))^[9 ^ (2 + 1)] g ∧
    (arithmeticInProof (g + 1))^[9 ^ (2 + 1)] g ≤ tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      (arithmeticInProof (g + 1))^[9 ^ (2 + 1)] ((arithmeticInProof (g + 1))^[9 ^ (2 + 1)] g) ≤
        tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
  obtain ⟨hcastInProof, hclosed, hframesInProof⟩ := hSubmoduleLeM (g + 1)
  obtain ⟨hiterImpl, -⟩ := hframesInProof (arithmeticInProof (g + 1)) hcastInProof
  obtain ⟨-, hWY, -, -⟩ := iccLeLog_2 g
  have extInProof_4 : (arithmeticInProof (g + 1))^[9 ^ (2 + 1)] ((arithmeticInProof (g + 1))^[9 ^ (2 + 1)] g) ≤
      tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    rw [← Function.iterate_add_apply]
    exact (hclosed _ g).trans ((powLeTower_9 g).trans (monotoneTower 2 hWY))
  have hgSImpl := hiterImpl 0 (9 ^ (2 + 1)) g g (Nat.zero_le _) le_rfl
  have hS2 := hiterImpl 0 (9 ^ (2 + 1)) ((arithmeticInProof (g + 1))^[9 ^ (2 + 1)] g)
    ((arithmeticInProof (g + 1))^[9 ^ (2 + 1)] g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at hgSImpl hS2
  exact ⟨hgSImpl, hS2.trans extInProof_4, extInProof_4⟩

private theorem towerBoundInProof_18 (g : ℕ) :
    tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      tower 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤
        tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ∧
      tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨hXY, -, -, -⟩ := iccLeLog_2 g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have h3 : tower 3 Y = 2 ^ tower 2 Y := by simp [tower]
  have hExpEqLogLeIffLeExp : tower 2 Y < tower 3 Y := by rw [h3]; exact Nat.lt_two_pow_self
  have hTowerEqBy_2 : tower 3 Y + 1 ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) := by
    have := addLeTower_4 (g := g) (m := 0) (R := tower 3 Y) (e := 0) (Nat.zero_le _) le_rfl
      (Nat.zero_le _)
    have h1 : 1 ≤ tower 3 Y := by rw [h3]; exact Nat.one_le_two_pow
    omega
  exact ⟨by omega, Nat.add_le_add_right (monotoneTower 3 hXY) 1, hTowerEqBy_2⟩
theorem cardBound_18 (hSubmoduleLeM : MonotoneConditionCondition) {g m : ℕ} (hm : m ≤ g) :
    g ≤ (arithmeticInProof (g + 1))^[9 ^ (2 + 1)] g ∧
      (arithmeticInProof (g + 1))^[9 ^ (2 + 1)] ((arithmeticInProof (g + 1))^[9 ^ (2 + 1)] g) ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      tower 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      ∀ R, R ≤ 2 ^ (arithmeticInProof (g + 1))^[9 ^ (2 + 1)] g →
        2 * (m * (tower 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1) + (m + 2) * R) ≤
          tower 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨hgSImpl, hSYImpl, extInProof_4⟩ := gLeTower hSubmoduleLeM g
  obtain ⟨hPowEqLeTrans_3, hEImpl, realInProof_81⟩ := towerBoundInProof_18 g
  refine ⟨hgSImpl, extInProof_4.trans (by omega), hEImpl.trans realInProof_81, fun R hR => addLeTower_4 hm ?_ hEImpl⟩
  have h3 : tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp only [tower]
  rw [h3]
  exact hR.trans (Nat.pow_le_pow_right (by norm_num) hSYImpl)

end Arithmetic.PointsImpl.IterateZeroApplyLogHeightZeroTheory

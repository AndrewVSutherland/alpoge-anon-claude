import P.VojtaSharpForm.GermDepthBounds.GermCoeProp
import P.VojtaSharpForm.GermDepthBounds.TowerCondition

namespace Arithmetic.V.SharpForm.TowerConditionTowerCondition
open AbcStatement (tower)

theorem towerIdentity (h k x : ℕ) : tower (h + k) x = tower h (tower k x) := by
  induction h with
  | zero => simp [AbcStatement.tower]
  | succ h ih => rw [Nat.add_right_comm, AbcStatement.tower, ih, AbcStatement.tower]

theorem monotoneTower (h : ℕ) : Monotone (tower h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

theorem yLeTower (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

def factorialInProof_23 (g : ℕ) : ℕ := g + 1 + dimInProof (g + 1) 1 + dimInProof (g + 1) 2

theorem logBound_6 {g d : ℕ} (hd : d ≤ g) :
    10 ^ 4 * (g + d + 1) ^ 3 + 4 * (factorialInProof_23 g + 1) ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (g + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (g + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h2 : 1 ≤ g + 1 := by omega
  have h6Impl : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right h2 (by norm_num)
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 2) ^ 2 ≤ 4 * (g + 1) ^ 3 := by nlinarith
  have h4 : g + 2 ≤ 2 * (g + 1) ^ 3 := by linarith
  have h5 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ h2
  simp only [factorialInProof_23, dimInProof, pow_one]
  nlinarith

theorem towerBoundInProof_11 {g d : ℕ} (hd : d ≤ g) : towerInProof (g + d) (2 ^ factorialInProof_23 g) ≤ towerInProof_2 g := by
  have he := logBound_6 hd
  unfold towerInProof towerInProof_2
  rw [show (5 : ℕ) = 4 + 1 from rfl, towerIdentity]
  refine monotoneTower 4 ?_
  have hb : (2 ^ factorialInProof_23 g + 1) ^ 4 ≤ 2 ^ (4 * (factorialInProof_23 g + 1)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := factorialInProof_23 g); omega) 4
  calc 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * (2 ^ factorialInProof_23 g + 1)
      ≤ 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * 2 ^ (4 * (factorialInProof_23 g + 1)) :=
        Nat.mul_le_mul_left _ ((Nat.le_self_pow (by norm_num) _).trans hb)
    _ = 2 ^ (10 ^ 4 * (g + d + 1) ^ 3 + 4 * (factorialInProof_23 g + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (10 ^ 8 * (g + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) he
    _ = tower 1 (10 ^ 8 * (g + 1) ^ 3) := rfl

theorem sizeLeTower_3 (g : ℕ) : size (factorialInProof_23 g) ≤ towerInProof_2 g := by
  have he := logBound_6 (le_refl g)
  unfold towerInProof_2
  rw [show (5 : ℕ) = 2 + 3 from rfl, towerIdentity]
  refine monotoneTower 2 ?_
  exact (show factorialInProof_23 g ≤ 10 ^ 8 * (g + 1) ^ 3 by omega).trans (yLeTower 3 _)

theorem lLtSize (g : ℕ) : g < size (factorialInProof_23 g) :=
  (show g < factorialInProof_23 g by unfold factorialInProof_23; omega).trans_le (sizeBound_3 _)

end Arithmetic.V.SharpForm.TowerConditionTowerCondition

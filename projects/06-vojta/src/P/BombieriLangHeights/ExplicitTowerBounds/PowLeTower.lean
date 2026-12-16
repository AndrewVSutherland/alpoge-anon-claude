module
public import P.AbcPolynomialMethod.AbcStatements.Tower

public section

namespace Arithmetic.TowerFactorials.PowLtPowRightAddRightCommTheory
open AbcStatement

theorem xLeTower : ∀ (h y : ℕ), y ≤ tower h y
  | 0, _ => le_rfl
  | h + 1, y => (xLeTower h y).trans Nat.lt_two_pow_self.le

theorem towerBoundInProof : ∀ (h : ℕ) {y z : ℕ}, y ≤ z → tower h y ≤ tower h z
  | 0, _, _, hyz => hyz
  | h + 1, _, _, hyz => Nat.pow_le_pow_right (by norm_num) (towerBoundInProof h hyz)

theorem towerStrictBound : ∀ (h y : ℕ), tower h y < tower h (y + 1)
  | 0, y => Nat.lt_succ_self y
  | h + 1, y => Nat.pow_lt_pow_right (by norm_num) (towerStrictBound h y)

theorem towerIdentity_4 (k y : ℕ) : ∀ h, tower h (tower k y) = tower (h + k) y
  | 0 => by rw [Nat.zero_add]; rfl
  | h + 1 => by
    rw [Nat.add_right_comm h 1 k]
    exact congrArg (2 ^ ·) (towerIdentity_4 k y h)

theorem towerBoundInProof_7 (h y : ℕ) : 2 * tower (h + 1) y ≤ tower (h + 1) (y + 1) := by
  change 2 * 2 ^ tower h y ≤ 2 ^ tower h (y + 1)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (towerStrictBound h y)

theorem towerBoundInProof_26 (h y : ℕ) : tower (h + 2) y * tower (h + 2) y ≤ tower (h + 2) (y + 1) := by
  change 2 ^ tower (h + 1) y * 2 ^ tower (h + 1) y ≤ 2 ^ tower (h + 1) (y + 1)
  rw [← pow_add, ← two_mul]
  exact Nat.pow_le_pow_right (by norm_num) (towerBoundInProof_7 h y)

variable {h h' y y' z a b n : ℕ}

theorem nLeTower (hn : n ≤ y) : n ≤ tower h y := hn.trans (xLeTower h y)

theorem aLeTower (ha : a ≤ tower h y) (hh : h ≤ h') (hyz : y ≤ z) : a ≤ tower h' z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  refine (ha.trans (towerBoundInProof h hyz)).trans ?_
  rw [Nat.add_comm, ← towerIdentity_4]
  exact xLeTower k _

theorem addLeTower_2 (ha : a ≤ tower h y) (hyz : y + 1 ≤ z) : a + 1 ≤ tower h z :=
  (Nat.succ_le_of_lt (lt_of_le_of_lt ha (towerStrictBound h y))).trans (towerBoundInProof h hyz)

theorem addLeTower (ha : a ≤ tower (h + 1) y) (hb : b ≤ tower (h + 1) y') (hyz : y + 1 ≤ z)
    (hYDistinct : y' + 1 ≤ z) : a + b ≤ tower (h + 1) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  have ha' := ha.trans (towerBoundInProof (h + 1) (show y ≤ w by omega))
  have hb' := hb.trans (towerBoundInProof (h + 1) (show y' ≤ w by omega))
  have := towerBoundInProof_7 h w
  omega

theorem mulLeTower (ha : a ≤ tower (h + 2) y) (hb : b ≤ tower (h + 2) y') (hyz : y + 1 ≤ z)
    (hYDistinct : y' + 1 ≤ z) : a * b ≤ tower (h + 2) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  exact (Nat.mul_le_mul (ha.trans (towerBoundInProof (h + 2) (show y ≤ w by omega)))
    (hb.trans (towerBoundInProof (h + 2) (show y' ≤ w by omega)))).trans (towerBoundInProof_26 h w)

theorem powLeTower (ha : a ≤ tower h y) : 2 ^ a ≤ tower (h + 1) y :=
  Nat.pow_le_pow_right (by norm_num) ha

end Arithmetic.TowerFactorials.PowLtPowRightAddRightCommTheory

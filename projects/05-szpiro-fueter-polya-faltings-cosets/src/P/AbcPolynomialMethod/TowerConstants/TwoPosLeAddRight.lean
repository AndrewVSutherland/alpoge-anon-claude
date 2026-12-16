import P.AbcPolynomialMethod.TowerConstants.AbcStatementTowerCondition2
import P.AbcPolynomialMethod.TowerConstants.LamIdentityMonicConditionCondition

namespace Arithmetic.TowerConstantsImpl
open E modularFormCard E.LamIdentityAbcStatementCondition

theorem maxSubmoduleLePow (n : ℕ) : maxSubmodule 2000 n ≤ 2 ^ (12 * n + 48) := by
  have hP : n < 2 ^ n := Nat.lt_two_pow_self
  have hQ : 1755 ^ n ≤ 2 ^ (11 * n) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  have hPQ : 2 ^ n ≤ 2 ^ (11 * n) := Nat.pow_le_pow_right two_pos (by omega)
  have hP1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e : 2 ^ (12 * n + 48) = 2 ^ 48 * (2 ^ n * 2 ^ (11 * n)) := by ring
  have hm : max (max n 10) 2000 ≤ n + 2000 := by omega
  have hB : rootsInProof_2 2000 n ≤ 2023 * 2 ^ (11 * n) := by unfold rootsInProof_2 maxInProof_2; omega
  have hC : maxInProof_13 2000 n ≤ rootsInProof_2 2000 n * cW n + (100 * n + 610) := by unfold maxInProof_13; omega
  unfold maxSubmodule
  rw [e]
  have hc : cW n = 1729 * 2 ^ n := rfl
  rw [hc] at hC ⊢
  generalize rootsInProof_2 2000 n = B at *
  generalize 2 ^ n = P at *
  generalize 2 ^ (11 * n) = Q at *
  nlinarith

variable {y : ℕ} (hy : 20 ≤ y)
include hy

theorem belowMaxSubmodule {a : ℕ} (ha : a ≤ 2 ^ y) : BelowInProof 0 y 6 (200 * maxSubmodule 2000 a ^ 2) := by
  have h1 : 200 * maxSubmodule 2000 a ^ 2 ≤ 2 ^ (24 * a + 104) := by
    calc 200 * maxSubmodule 2000 a ^ 2 ≤ 2 ^ 8 * (2 ^ (12 * a + 48)) ^ 2 := 
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (maxSubmoduleLePow a) 2)
      _ = 2 ^ (24 * a + 104) := by ring
  have memComplSingletonIff : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
  have h2 : 24 * a + 104 ≤ 2 ^ (y + 6) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem belowInProof_50 {a : ℕ} (ha : a ^ 2 ≤ 2 ^ y) : BelowInProof 0 y 3 (3 ^ (a ^ 2 + a + 8)) := by
  have h1 : 3 ^ (a ^ 2 + a + 8) ≤ 2 ^ (2 * (a ^ 2 + a + 8)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have memComplSingletonIff : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 3) = 8 * 2 ^ y := by ring
  have haaImpl : a ≤ a ^ 2 := by nlinarith
  have h2 : 2 * (a ^ 2 + a + 8) ≤ 2 ^ (y + 3) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem belowInProof_59 {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : BelowInProof 1 y 0 k) :
    BelowInProof 1 y 6 (towerConstantsSize_2 a k) := by
  have n := @belowBelow 1 y hy
  unfold towerConstantsSize_2
  exact ((((n 2).mul hk).add (n 2)).belowMax (belowInProof_50 hy ha)).mono (c' := 6) (by decide)

theorem belowConstantFamily {a K : ℕ} (ha : a ≤ 2 ^ y) (hK : BelowInProof 1 y 0 K) : BelowInProof 1 y 80 (ConstantFamily.comparisonConstant (a ^ 2) a K) := by
  have n₀ := @belowBelow 0 y hy
  have n := @belowBelow 1 y hy
  have A : BelowInProof 0 y 0 a := belowInProof ha
  have b₀ := A.pow 2
  have b := b₀.up
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).belowMax b₀)).mul hK).add (n 1)))).mono (c' := 20) (by decide)
  have Ab := (((n 4).mul A.up).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).belowMax ((n₀ 25).add b₀)).mul (E.belowMax (b₀.add (n₀ 2)))).belowMax ((n₀ 8).mul (A.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul A.up).mul H).mul b).mul (E.pow 3)).mul (Ab.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul A.up).mul (E.pow 3)).mul Ab).mul (Y.belowMax ((n₀ 2).mul b₀))).add (n 100)).mono
    (by decide)

theorem belowMaxSubmodule_2 {a m : ℕ} (ha : a ≤ 2 ^ y) (hm : BelowInProof 1 y 0 m) : BelowInProof 1 y 8 (RuleSystemTransfer.maxSubmodule_2 a m) := by
  have n := @belowBelow 1 y hy
  unfold RuleSystemTransfer.maxSubmodule_2
  exact (((n 100).mul (hm.pow 3)).belowMax (belowMaxSubmodule hy ha)).mono (c' := 8) (by decide)

theorem belowInProof_45 {a k : ℕ} (ha : a ≤ 2 ^ y) (hk : BelowInProof 1 y 0 k) : BelowInProof 1 y 96 (RuleSystemTransfer.maxSubmoduleConstantFamily a k) := by
  have n := @belowBelow 1 y hy
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := (belowConstantFamily (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 6)))
    K.isTranscendenceBasisInProof).belowInProof_5
  have m := (((n 2).mul hk).mul D).mono (c' := 88) (by decide)
  have P := (belowMaxSubmodule_2 (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 88)))
    m.isTranscendenceBasisInProof).belowInProof_5
  unfold RuleSystemTransfer.maxSubmoduleConstantFamily
  exact P.mono (by decide)

theorem belowInProof_62 {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : BelowInProof 1 y 0 k) :
    BelowInProof 1 y 106 (towerConstantsSize_3 RuleSystemTransfer.maxSubmoduleConstantFamily a k) := by
  have n := @belowBelow 1 y hy
  have T := belowInProof_59 hy ha hk
  have h5 : 5 * a ^ 2 ≤ 2 ^ (y + 6) := by
    have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
    omega
  have M := (belowInProof_45 (le_add_right hy) h5 T.isTranscendenceBasisInProof).belowInProof_5
  unfold towerConstantsSize_3
  exact ((M.add (n 1)).mul T).mono (by decide)

theorem belowInProof_12 {a k : ℕ} (ha : a ^ 4 ≤ 2 ^ y) (hk : BelowInProof 1 y 0 k) : BelowInProof 1 y 122 (towerConstantsSize a k) := by
  have n := @belowBelow 1 y hy
  have K := ((n 1000).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have h6Impl : (6 * a ^ 2) ^ 2 ≤ 2 ^ (y + 10) := by
    have e : (6 * a ^ 2) ^ 2 = 36 * (a ^ 2 * a ^ 2) := by ring
    have e4 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
    have memComplSingletonIff : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
    have e' : 2 ^ (y + 10) = 1024 * 2 ^ y := by ring
    rw [e, e']
    rw [e4] at ha
    linarith
  have L := (belowInProof_62 (le_add_right hy) h6Impl K.isTranscendenceBasisInProof).belowInProof_5
  have A := ((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have B := ((A.mul (L.add (n 1))).pow 2).mono (c' := 122) (by decide)
  exact B

omit hy in
theorem jumpInProof_11 (h : LamIdentityMonicConditionCondition) : LamIdentityAbcStatementCondition := by
  intro d t
  obtain ⟨-, hs, -, hZImpl⟩ := h d t
  obtain ⟨y, eyImpl⟩ : ∃ y, y = 4 * lamIdentity MonicCondition.submoduleInProof_50 d t + 32 := ⟨_, rfl⟩
  have el : lamIdentity MonicCondition.submoduleInProof_50 d t = 8800 * (2 ^ d * (t + 2)) := by rw [lamIdentity, MonicCondition.submoduleIdentity_49]; ring
  have erImpl : lamIdentityMatrix d t = 88 * (2 ^ d * (t + 2)) := by rw [lamIdentityMatrix]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  have hy : 20 ≤ y := by omega
  have hLogBound_51 : 2 ^ (lamIdentity MonicCondition.submoduleInProof_50 d t + 11) ≤ 2 ^ y := Nat.pow_le_pow_right two_pos (by omega)
  have hll : lamIdentity MonicCondition.submoduleInProof_50 d t < 2 ^ (lamIdentity MonicCondition.submoduleInProof_50 d t + 11) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hSBound_4 : cNePolynomial d t ^ 4 ≤ 2 ^ y := by
    calc cNePolynomial d t ^ 4 ≤ (2 ^ (lamIdentity MonicCondition.submoduleInProof_50 d t + 8)) ^ 4 := Nat.pow_le_pow_left hs 4
      _ = 2 ^ (4 * lamIdentity MonicCondition.submoduleInProof_50 d t + 32) := by ring
      _ = 2 ^ y := by rw [eyImpl]
  have h8Impl : 8 * cNePolynomial d t ≤ 2 ^ y := by
    have e : 2 ^ (lamIdentity MonicCondition.submoduleInProof_50 d t + 11) = 8 * 2 ^ (lamIdentity MonicCondition.submoduleInProof_50 d t + 8) := by ring
    omega
  have Z : BelowInProof 1 y 0 (size d t) :=
    hZImpl.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h8Impl))
  have B := belowInProof_12 hy hSBound_4 Z
  have R : BelowInProof 0 y 0 (lamIdentityMatrix d t) := belowInProof (by rw [Nat.add_zero]; omega)
  have D : BelowInProof 0 y 0 d := belowInProof (by rw [Nat.add_zero]; omega)
  have n₀ := @belowBelow 0 y hy
  have one := @belowBelow 1 y hy 1
  have C : BelowInProof 0 y 20 (lamIdentityMatrix d t * F.arithmeticInProof_18 d (lamIdentityMatrix d t)) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono
      (by decide)
  have X : lamIdentity_11 d t + 1 ≤ AbcStatement.tower 3 (y + 132) :=
    ((((C.up.add B).add ((B.add one).mul Z)).add one).add one).mono (c' := 132) (by decide)
  have e5 : 10 ^ 5 * 2 ^ d * (t + 2) = 100000 * (2 ^ d * (t + 2)) := by ring
  calc lamIdentity_11 d t < lamIdentity_11 d t + 1 := Nat.lt_succ_self _
    _ ≤ AbcStatement.tower 3 (y + 132) := X
    _ ≤ AbcStatement.tower 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1) := monotoneTower 3 (by rw [e5]; omega)

end Arithmetic.TowerConstantsImpl

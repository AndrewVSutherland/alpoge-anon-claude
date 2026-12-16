import P.VojtaSharpForm.GermDepthBounds.Depth
import P.VojtaSharpForm.GermDepthBounds.GermCoeProp

namespace Arithmetic.V.SharpForm
open AbcStatement (tower)

namespace TowerConditionCondition_3

theorem logEqPow_2 (a β : ℕ) : Nat.log 2 (arithmeticInProof_35 a β) = (a + 11) ^ 163 * (β + 1) :=
  Nat.log_pow (by norm_num) _

theorem powIdentity_251 (a β : ℕ) :
    arithmeticExplicitInequalities_2 a β = 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
  rw [arithmeticExplicitInequalities_2, logInProof_15, logEqPow_2, ← pow_mul]
  generalize (a + 11) ^ 163 * (β + 1) = R
  rw [show 32 ^ (0 + 2) * (R + 6) * 4 = 4096 * (R + 6) by ring]

theorem dimLePow_5 (l : ℕ) : dimInProof (2 ^ l) 9 ≤ 2 ^ (9 * (l + 11)) := by
  have h : 1000 * (2 ^ l + 1) ≤ 2 ^ (l + 11) := by
    have h1 := Nat.one_le_two_pow (n := l)
    have h2 : (2 : ℕ) ^ 11 = 2048 := by norm_num
    rw [pow_add, h2]
    omega
  rw [dimInProof, mul_comm 9, pow_mul]
  exact Nat.pow_le_pow_left h 9

theorem depthLeMin (hM : LogFinInfCondition) (a β : ℕ) :
    depth a β ≤ 2 ^ (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
      (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)) := by
  rw [depth, powIdentity_251, pow_add]
  refine Nat.mul_le_mul (dimLePow_5 _) ?_
  have h := hM.2 (a ^ 2 + 1) (2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)))
  rwa [Nat.log_pow (by norm_num), show a ^ 2 + 1 + 1 = a ^ 2 + 2 by ring] at h

theorem powStrictBound_137 (a : ℕ) :
    24 + (a + 5) * 652 + ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) + (2 * a + 3) < 10 ^ 4 * (a + 1) ^ 3 := by
  nlinarith [Nat.zero_le (a ^ 3), Nat.zero_le (a ^ 2)]

theorem powStrictBound_107 (a : ℕ) :
    2 ^ 24 * (a + 11) ^ 652 * ((100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10) * (2 * a ^ 2 + 2) <
      2 ^ (10 ^ 4 * (a + 1) ^ 3) := by
  have hx : a + 1 < 2 ^ (a + 1) := Nat.lt_two_pow_self
  have e5 : 2 ^ (a + 5) = 2 ^ (a + 1) * 16 := by ring
  have subNeZero : 2 ^ (2 * a + 10) = 2 ^ (a + 1) * 2 ^ (a + 1) * 256 := by ring
  have e3Impl : 2 ^ (2 * a + 3) = 2 ^ (a + 1) * 2 ^ (a + 1) * 2 := by ring
  have h1 : a + 11 ≤ 2 ^ (a + 5) := by rw [e5]; omega
  have h2 : 100 * (a ^ 2 + 2) ≤ 2 ^ (2 * a + 10) := by
    rw [subNeZero]
    generalize 2 ^ (a + 1) = x at hx ⊢
    nlinarith [Nat.mul_le_mul hx.le hx.le]
  have h3 : 2 * a ^ 2 + 2 ≤ 2 ^ (2 * a + 3) := by
    rw [e3Impl]
    generalize 2 ^ (a + 1) = x at hx ⊢
    nlinarith [Nat.mul_le_mul hx.le hx.le]
  have h4 : (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) ≤ 2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2))) := by
    rw [pow_mul 2]; exact Nat.pow_le_pow_left h2 _
  have h5 : (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10 ≤
      2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) := by
    have h6Impl := Nat.one_le_two_pow (n := (2 * a + 10) * (10 * (a ^ 2 + 2)))
    have h7 : (2 : ℕ) ^ 4 = 16 := by norm_num
    rw [pow_add, h7]
    omega
  have h8Impl : (a + 11) ^ 652 ≤ 2 ^ ((a + 5) * 652) := by
    rw [pow_mul]; gcongr
  calc 2 ^ 24 * (a + 11) ^ 652 * ((100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10) * (2 * a ^ 2 + 2)
      ≤ 2 ^ 24 * 2 ^ ((a + 5) * 652) * 2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) * 2 ^ (2 * a + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h8Impl) h5) h3
    _ = 2 ^ (24 + (a + 5) * 652 + ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) + (2 * a + 3)) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ < 2 ^ (10 ^ 4 * (a + 1) ^ 3) := Nat.pow_lt_pow_right (by norm_num) (powStrictBound_137 a)

theorem expStrictBound_2 {R l M q A c B : ℕ} (hR : 1 ≤ R) (hl : l = 4096 * (R + 6)) (hq : 1 ≤ q)
    (hA : R ≤ A * c) (hB : 2 ^ 24 * A * (M + 10) * q < B) (hc : 1 ≤ c) :
    (9 * (l + 11) + M * (l + 3)) * q + l < B * c := by
  have e2 : l ≤ q * (l + 11) := by nlinarith
  have e3Impl : M * (l + 3) * q ≤ M * (l + 11) * q := by gcongr; norm_num
  have e4 : l + 11 ≤ 2 ^ 24 * (A * c) := by
    generalize A * c = y at hA
    omega
  calc (9 * (l + 11) + M * (l + 3)) * q + l
      ≤ (M + 10) * q * (l + 11) := by nlinarith
    _ ≤ (M + 10) * q * (2 ^ 24 * (A * c)) := Nat.mul_le_mul_left _ e4
    _ = 2 ^ 24 * A * (M + 10) * q * c := by ring
    _ < B * c := Nat.mul_lt_mul_of_pos_right hB hc

theorem addStrictBound_5 (a β : ℕ) :
    (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
      (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)) *
        (2 * a ^ 2 + 2) + 4096 * ((a + 11) ^ 163 * (β + 1) + 6) <
      2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1) := by
  have hR : 1 ≤ (a + 11) ^ 163 * (β + 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  have hA : (a + 11) ^ 163 * (β + 1) ≤ (a + 11) ^ 652 * (β + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  exact expStrictBound_2 hR rfl (by omega) hA (powStrictBound_107 a) (Nat.succ_pos β)

theorem powStrictBound_56 (hM : LogFinInfCondition) (a β : ℕ) :
    depthInProof_12 a β < 2 ^ (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1)) := by
  calc depthInProof_12 a β
      ≤ (2 ^ (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
          (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)))
            ^ (2 * a ^ 2 + 2) * 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
        rw [depthInProof_12, powIdentity_251]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (depthLeMin hM a β) _)
    _ < 2 ^ (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1)) := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_lt_pow_right (by norm_num) (addStrictBound_5 a β)

theorem powStrictBound_87 (hM : LogFinInfCondition) (a β : ℕ) : (a + 11) ^ 163 * (β + 1) < depthInProof_12 a β := by
  have hpos : 0 < depth a β :=
    Nat.mul_pos (dimPos _ _) (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1
  have hR : ∀ R : ℕ, R ≤ 4096 * (R + 6) := fun R => by nlinarith
  calc (a + 11) ^ 163 * (β + 1) ≤ 4096 * ((a + 11) ^ 163 * (β + 1) + 6) := hR _
    _ < arithmeticExplicitInequalities_2 a β := by rw [powIdentity_251]; exact Nat.lt_two_pow_self
    _ ≤ depthInProof_12 a β := by
        rw [depthInProof_12]; exact Nat.le_mul_of_pos_left _ (pow_pos hpos _)

theorem sqrtBound_3 {R L T : ℕ} (injectiveAlgebraMap_25 : R < L) (hLogBound_47 : L < 2 ^ T) : 2 ^ R * (1 + 2 ^ size L) ≤ tower 4 T := by
  have hRs : R + 1 ≤ size L := injectiveAlgebraMap_25.trans_le (sizeBound_3 L)
  have hs : 1 + 2 ^ size L ≤ 2 ^ (size L + 1) := by
    have := Nat.one_le_two_pow (n := size L); rw [pow_succ]; omega
  have h2s : size L + size L = 2 ^ (2 ^ L + 1) := by rw [size, pow_succ]; ring
  have hL1Impl : 2 ^ L + 1 ≤ 2 ^ 2 ^ T :=
    calc 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
          have := Nat.one_le_two_pow (n := L); rw [pow_succ]; omega
      _ ≤ 2 ^ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hLogBound_47
  calc 2 ^ R * (1 + 2 ^ size L) ≤ 2 ^ R * 2 ^ (size L + 1) := Nat.mul_le_mul_left _ hs
    _ = 2 ^ (R + 1 + size L) := by rw [← pow_add, add_comm (size L) 1, ← add_assoc]
    _ ≤ 2 ^ (size L + size L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ 2 ^ (2 ^ L + 1) := by rw [h2s]
    _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ T :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hL1Impl)
    _ = tower 4 T := rfl

end TowerConditionCondition_3

open TowerConditionCondition_3 in
theorem sqrtBound_22 : TowerConditionCondition_3 := by
  intro hM a β
  have hLogBound_47 := powStrictBound_56 hM a β
  have injectiveAlgebraMap_25 := powStrictBound_87 hM a β
  rw [arithmeticInProof_35, towerInProof]
  exact sqrtBound_3 injectiveAlgebraMap_25 hLogBound_47

end Arithmetic.V.SharpForm

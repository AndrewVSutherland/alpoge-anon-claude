import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition3
import P.VojtaSharpForm.GermDepthBounds.DimTower

noncomputable section
namespace Arithmetic.ErrSizeTheory
open AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm Arithmetic.TowerFactorials.PowLtPowRightAddRightCommTheory TowerSizeCondition

namespace ArithmeticCondition_366

variable {P a k : ℕ}

theorem powLeTower_5 (hP : 1 ≤ P) {y t : ℕ} (ha : a ≤ P ^ tower 1 y) (hk : k ≤ tower 1 t) :
    a ^ k ≤ P ^ tower 1 (y + t) :=
  (powBoundInProof_154 ha k).trans (Nat.pow_le_pow_right hP ((Nat.mul_le_mul_left _ hk).trans_eq (pow_add 2 y t).symm))

theorem uniformBoundsLeCard (g : ℕ) : 10 ^ 15 ≤ dimInProof g 5 ∧ g + 1 ≤ dimInProof g 5 ∧ dimInProof g 3 ≤ dimInProof g 5 ∧ dimInProof g 4 ≤ dimInProof g 5 := by
  unfold dimInProof
  refine ⟨?_, le_trans (by omega) (Nat.le_self_pow (by norm_num) _), Nat.pow_le_pow_right (by omega) (by norm_num),
    Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  calc 10 ^ 15 = 1000 ^ 5 := by norm_num
    _ ≤ (1000 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5

theorem dimLogLeTower (g j : ℕ) : 2 ^ dimLog g j ≤ (j + 2) ^ tower 1 (dimInProof g 5 + 2) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 1 := Nat.pow_log_le_self 2 (by omega)
  have hl2Impl : 2 ^ (Nat.log 2 (j + 1) + 1) ≤ (j + 2) ^ 2 := by
    rw [pow_succ]
    nlinarith
  rw [dimLog, pow_add]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ j + 2 by omega) _) hl2Impl).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  change 2 ^ dimInProof g 5 + 2 ≤ 2 ^ (dimInProof g 5 + 2)
  have h1 := Nat.one_le_two_pow (n := dimInProof g 5)
  have e : 2 ^ (dimInProof g 5 + 2) = 2 ^ dimInProof g 5 * 4 := by rw [pow_add]; norm_num
  omega

end ArithmeticCondition_366

open ArithmeticCondition_366 in
theorem dimLogTower : ErrSizeTheory.ArithmeticCondition_366 := by
  intro hF g j
  obtain ⟨depInProof_131, hg, h3, h4⟩ := uniformBoundsLeCard g
  have hP : 2 ≤ j + 2 := by omega
  have hB := dimLogLeTower g j
  have hG := (hF 0).2.1 9 (2 ^ dimLog g j)
  have hE : (0 + 11) ^ (2 * 9) ≤ tower 1 64 := by
    change _ ≤ 2 ^ 64
    norm_num
  have e2 : 2 * 10 ^ 15 * (g + 1) ^ 5 = 2 * dimInProof g 5 := by
    unfold dimInProof
    ring
  rw [expFactorialFactorial, threeFold, e2, factorialInProof_31]
  generalize 2 ^ dimLog g j = B at hB hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (GrowthSteps.arithmeticInProof 0)^[9] B = F at hG ⊢
  generalize dimInProof g 3 = c3Impl at h3 ⊢
  generalize dimInProof g 4 = ofNatCond at h4 ⊢
  generalize dimInProof g 5 = W at depInProof_131 hg h3 h4 hB ⊢
  have hT : ∀ {c : ℕ}, c ≤ W → c ≤ (j + 2) ^ tower 1 W := fun h => aLeTower_2 hP (nLeTower h)
  have hW2Impl : 2 ≤ W := by linarith
  have h1 : 0 + B + 2 ≤ (j + 2) ^ tower 1 (W + 3) := by
    rw [Nat.zero_add]
    exact addLeTower_3 (h := 0) hP hB (hT hW2Impl) (by omega) (by omega)
  have h2 : F ≤ (j + 2) ^ tower 1 (W + 3 + 64) := hG.trans (powLeTower_5 (by omega) h1 hE)
  have h3Impl : B * F ≤ (j + 2) ^ tower 1 (W + 68) := mulLeTower_2 (h := 0) hP hB h2 (by omega) (by omega)
  have h4Impl : 1 + B * F ≤ (j + 2) ^ tower 1 (W + 69) :=
    addLeTower_3 (h := 0) hP (hT (by omega)) h3Impl (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (j + 2) ^ tower 1 (W + 70) := mulLeTower_2 (h := 0) hP hB h4Impl (by omega) (by omega)
  have h6Impl : g + B * (1 + B * F) ≤ (j + 2) ^ tower 1 (W + 71) :=
    addLeTower_3 (h := 0) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (j + 2) ^ tower 1 (W + 72) :=
    addLeTower_3 (h := 0) hP h6Impl (hT (by omega)) (by omega) (by omega)
  have h8Impl : (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ tower 1 (W + 72 + 3) :=
    powLeTower_5 (by omega) h7 (by change 5 ≤ 2 ^ 3; norm_num)
  have hA : 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ tower 1 (W + 76) :=
    mulLeTower_2 (h := 0) hP (hT depInProof_131) h8Impl (by omega) (by omega)
  generalize 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 = A at hA ⊢
  have hc4Impl : 2 ^ ofNatCond ≤ (j + 2) ^ tower 1 W := powLeTower_2 hP (nLeTower h4)
  have hM : c3Impl + 2 ^ ofNatCond + 1 + 1 ≤ (j + 2) ^ tower 1 (W + 3) :=
    addLeTower_3 (h := 0) (z := W + 3) hP
      (addLeTower_3 (h := 0) (z := W + 2) hP (addLeTower_3 (h := 0) (z := W + 1) hP (hT h3) hc4Impl
        (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)
  have hs : A + (c3Impl + 2 ^ ofNatCond + 1 + 1) + 1 ≤ (j + 2) ^ tower 1 (W + 78) :=
    addLeTower_3 (h := 0) hP (addLeTower_3 (h := 0) (z := W + 77) hP hA hM (by omega) (by omega))
      (hT (by omega)) (by omega) (by omega)
  have hMulIdentity_14 : tower 1 (W + 78) ≤ 2 ^ (2 * W) := Nat.pow_le_pow_right (n := 2) (by norm_num) (show W + 78 ≤ 2 * W by linarith)
  have e4 : tower 4 ofNatCond = tower 3 (2 ^ ofNatCond) := (towerIdentity_4 1 ofNatCond 3).symm
  calc tower 3 A + (tower 3 c3Impl + tower 4 ofNatCond + 1) ≤ tower 3 A + tower 3 (c3Impl + 2 ^ ofNatCond + 1 + 1) := by
        rw [e4]
        exact Nat.add_le_add_left (addLeTower_2 (towerBoundInProof_6 2 c3Impl (2 ^ ofNatCond)) le_rfl) _
    _ ≤ tower 3 (A + (c3Impl + 2 ^ ofNatCond + 1 + 1) + 1) := towerBoundInProof_6 2 _ _
    _ ≤ _ := towerBoundInProof 3 (hs.trans (Nat.pow_le_pow_right (by omega) hMulIdentity_14))

end Arithmetic.ErrSizeTheory

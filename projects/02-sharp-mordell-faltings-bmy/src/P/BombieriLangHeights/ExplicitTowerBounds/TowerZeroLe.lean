import P.BombieriLangHeights.ExplicitTowerBounds.Depth
import P.BombieriLangHeights.ExplicitTowerBounds.PowLeTower

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm Arithmetic.ExplicitHeights Arithmetic.DivisorialModels
open PowLtPowRightAddRightCommTheory

namespace AbcStatementTowerCondition

variable {g x : ℕ}

theorem logLePow_80 (S : ℕ) : Nat.log 2 ((logInProof 1 S : ℕ+) : ℕ) ≤ S * 2 ^ S * S := by
  have e : ((logInProof 1 S : ℕ+) : ℕ) = (2 ^ S).factorial ^ S := by
    simp only [logInProof, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
    try rfl
  rw [e]
  calc Nat.log 2 ((2 ^ S).factorial ^ S) ≤ Nat.log 2 (2 ^ (S * 2 ^ S * S)) := by
        refine Nat.log_mono_right ?_
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (Nat.factorial_le_pow _) S
    _ = S * 2 ^ S * S := Nat.log_pow (by norm_num) _

theorem sizeEqTower (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : size (depth g) = tower 4 x := by
  rw [depth, hX]
  rfl

theorem sqrtBound_6 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : 10 ^ 15 ≤ x ∧ 4 * g + 2 ≤ x ∧ dimInProof (g + 1) 2 ≤ x ∧
    (0 + 11) ^ (2 * 9) ≤ x := by
  subst hX
  have hp : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)
  · nlinarith
  · rw [dimInProof, show (1000 * (g + 1 + 1)) ^ 2 = 10 ^ 6 * (g + 2) ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by norm_num)
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)

theorem towerBoundInProof_28 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : sizeDepth_2 g ≤ tower 4 (x + 1) := by
  have hc := (sqrtBound_6 hX).2.2.1
  rw [sizeDepth_2, depth, hX]
  have hs : tower 2 x + dimInProof (g + 1) 2 ≤ tower 2 (x + 1) :=
    addLeTower (h := 1) le_rfl (nLeTower hc) le_rfl le_rfl
  exact (towerBoundInProof 2 hs).trans_eq (towerIdentity_4 2 (x + 1) 2)

theorem finsuppLeCard (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : countImpl g ≤ tower 5 (x + 2) := by
  rw [countImpl]
  exact powLeTower (addLeTower_2 (towerBoundInProof_28 hX) le_rfl)

theorem sizeLeTower_5 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (countImpl g + dimInProof (countImpl g) 4) ≤ tower 7 (x + 7) := by
  have hc := finsuppLeCard hX
  have depInProof_131 := (sqrtBound_6 hX).1
  generalize countImpl g = C at hc ⊢
  rw [dimInProof]
  have hcomapImpl : C + 1 ≤ tower 5 (x + 3) := addLeTower_2 hc (by omega)
  have hPowEqLeTrans_2 : 1000 ≤ tower 5 x := nLeTower (le_trans (by norm_num) depInProof_131)
  have hm : 1000 * (C + 1) ≤ tower 5 (x + 4) := mulLeTower hPowEqLeTrans_2 hcomapImpl (by omega) (by omega)
  have hm2Impl : 1000 * (C + 1) * (1000 * (C + 1)) ≤ tower 5 (x + 5) := mulLeTower hm hm (by omega) (by omega)
  have hltInProof_2 : (1000 * (C + 1)) ^ 4 ≤ tower 5 (x + 6) := by
    calc (1000 * (C + 1)) ^ 4 = 1000 * (C + 1) * (1000 * (C + 1)) * (1000 * (C + 1) * (1000 * (C + 1))) := by
          ring
      _ ≤ tower 5 (x + 6) := mulLeTower hm2Impl hm2Impl (by omega) (by omega)
  have hsum : C + (1000 * (C + 1)) ^ 4 ≤ tower 5 (x + 7) := addLeTower hc hltInProof_2 (by omega) (by omega)
  exact (towerBoundInProof 2 hsum).trans_eq (towerIdentity_4 5 (x + 7) 2)

theorem sizeLeTower (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (depth g) * (size (countImpl g + 1) + Nat.log 2 (logSize g : ℕ) + 3) ≤ tower 8 (x + 12) := by
  have depInProof_131 := (sqrtBound_6 hX).1
  have hc1 : countImpl g + 1 ≤ tower 5 (x + 3) := addLeTower_2 (finsuppLeCard hX) (by omega)
  have h1 : size (countImpl g + 1) ≤ tower 8 (x + 9) :=
    aLeTower ((towerBoundInProof 2 hc1).trans_eq (towerIdentity_4 5 (x + 3) 2)) (by norm_num) (by omega)
  have h2 : Nat.log 2 (logSize g : ℕ) ≤ tower 8 (x + 9) := by
    rw [logSize]
    refine (logLePow_80 _).trans ?_
    have hS := sizeLeTower_5 hX
    generalize size (countImpl g + dimInProof (countImpl g) 4) = S at hS ⊢
    have frameInProof_11 : S ≤ tower 8 (x + 7) := aLeTower hS (by norm_num) le_rfl
    have hPowEqLeRfl : 2 ^ S ≤ tower 8 (x + 7) := powLeTower hS
    have hS2 : S * 2 ^ S ≤ tower 8 (x + 8) := mulLeTower frameInProof_11 hPowEqLeRfl (by omega) (by omega)
    exact mulLeTower hS2 frameInProof_11 (by omega) (by omega)
  have h3 : 3 ≤ tower 8 x := nLeTower (le_trans (by norm_num) depInProof_131)
  have h12 : size (countImpl g + 1) + Nat.log 2 (logSize g : ℕ) ≤ tower 8 (x + 10) :=
    addLeTower h1 h2 (by omega) (by omega)
  have hsum : size (countImpl g + 1) + Nat.log 2 (logSize g : ℕ) + 3 ≤ tower 8 (x + 11) :=
    addLeTower h12 h3 (by omega) (by omega)
  have hd : size (depth g) ≤ tower 8 (x + 11) := by
    rw [sizeEqTower hX]
    exact aLeTower le_rfl (by norm_num) (by omega)
  exact mulLeTower hd hsum (by omega) (by omega)

theorem towerBoundInProof_24 (hF : GrowthSteps.MonotoneConditionCondition) (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : towerFactorial g ≤ tower 8 (x + 13) := by
  obtain ⟨depInProof_131, hg, -, hE⟩ := sqrtBound_6 hX
  have hβ := towerBoundInProof_28 hX
  have hG := (hF 0).2.1 9 (2 ^ sizeDepth_2 g)
  rw [towerFactorial, factorialInProof_31]
  generalize sizeDepth_2 g = β at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  have hB2 : 0 + 2 ^ β + 2 ≤ 2 ^ (β + 1 + 1) := by
    have e : 2 ^ (β + 1 + 1) = 4 * 2 ^ β := by ring
    have := Nat.one_le_two_pow (n := β)
    omega
  have hBBound_7 : β + 1 + 1 ≤ tower 4 (x + 3) := addLeTower_2 (addLeTower_2 hβ le_rfl) le_rfl
  have hMap_7 : E ≤ tower 4 x := nLeTower hE
  have hpowImpl : (0 + 2 ^ β + 2) ^ E ≤ tower 5 (x + 4) :=
    calc (0 + 2 ^ β + 2) ^ E ≤ (2 ^ (β + 1 + 1)) ^ E := Nat.pow_le_pow_left hB2 E
      _ = 2 ^ ((β + 1 + 1) * E) := (pow_mul 2 (β + 1 + 1) E).symm
      _ ≤ tower 5 (x + 4) := powLeTower (mulLeTower hBBound_7 hMap_7 (by omega) (by omega))
  have branchInProof_26 := hG.trans hpowImpl
  generalize (GrowthSteps.arithmeticInProof 0)^[9] (2 ^ β) = F at branchInProof_26 ⊢
  have hB : 2 ^ β ≤ tower 5 (x + 1) := powLeTower hβ
  have h1 : 2 ^ β * F ≤ tower 5 (x + 5) := mulLeTower hB branchInProof_26 (by omega) (by omega)
  have h2 : 1 + 2 ^ β * F ≤ tower 5 (x + 6) :=
    addLeTower (nLeTower (le_trans (by norm_num) depInProof_131)) h1 (by omega) (by omega)
  have h3 : 2 ^ β * (1 + 2 ^ β * F) ≤ tower 5 (x + 7) := mulLeTower hB h2 (by omega) (by omega)
  have h4 : g + 1 + 2 ^ β * (1 + 2 ^ β * F) ≤ tower 5 (x + 8) :=
    addLeTower (nLeTower (by omega : g + 1 ≤ x)) h3 (by omega) (by omega)
  generalize g + 1 + 2 ^ β * (1 + 2 ^ β * F) = p at h4 ⊢
  have h5 : p + 1 ≤ tower 5 (x + 9) := addLeTower_2 h4 (by omega)
  have hq : (p + 1) * (p + 1) ≤ tower 5 (x + 10) := mulLeTower h5 h5 (by omega) (by omega)
  have hq4 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) ≤ tower 5 (x + 11) := mulLeTower hq hq (by omega) (by omega)
  have hPowEqLeSelfPow_4 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1) ≤ tower 5 (x + 12) :=
    mulLeTower hq4 h5 (by omega) (by omega)
  have h6Impl : 10 ^ 15 * (p + 1) ^ 5 ≤ tower 5 (x + 13) :=
    calc 10 ^ 15 * (p + 1) ^ 5 = 10 ^ 15 * ((p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1)) := by ring
      _ ≤ tower 5 (x + 13) := mulLeTower (nLeTower depInProof_131) hPowEqLeSelfPow_4 (by omega) (by omega)
  exact (towerBoundInProof 3 h6Impl).trans_eq (towerIdentity_4 5 (x + 13) 3)

end AbcStatementTowerCondition

open AbcStatementTowerCondition in
theorem towerZeroLe : TowerFactorials.AbcStatementTowerCondition := by
  intro hF g d c
  obtain ⟨x, hX⟩ : ∃ x, 10 ^ 24 * (g + 2) ^ 2 = x := ⟨_, rfl⟩
  have hc : c ≤ tower 8 (x + 12) := sizeLeTower hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · have depCondition_6 : x + 14 ≤ 10 ^ 25 * (g + 1) ^ 2 := by
      rw [← hX]
      nlinarith [Nat.zero_le (g * g)]
    rw [towerInProof_3]
    exact (mulLeTower hc (towerBoundInProof_24 hF hX) (by omega) (by omega)).trans (towerBoundInProof 8 depCondition_6)
  · obtain ⟨m, hM⟩ : ∃ m, 10 ^ 24 * (g + d + 2) ^ 2 = m := ⟨_, rfl⟩
    have hxm : x ≤ m := by
      rw [← hX, ← hM]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have hn : g + 1 + d + 1 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have h4 : 10 ^ 4 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have hPowEqBy_136 : m + 13 ≤ 10 ^ 25 * (g + d + 1) ^ 2 := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    rw [towerInProof, towerInProof_3]
    generalize g + 1 + d + 1 = n at hn ⊢
    have h1 : n * n ≤ tower 2 (m + 1) := mulLeTower (nLeTower hn) (nLeTower hn) (by omega) (by omega)
    have h2 : n * n * n ≤ tower 2 (m + 2) := mulLeTower h1 (nLeTower hn) (by omega) (by omega)
    have toIntegerInProof : 10 ^ 4 * n ^ 3 ≤ tower 2 (m + 3) :=
      calc 10 ^ 4 * n ^ 3 = 10 ^ 4 * (n * n * n) := by ring
        _ ≤ tower 2 (m + 3) := mulLeTower (nLeTower       h4) h2 (by omega) (by omega)
    have hpowImpl : 2 ^ (10 ^ 4 * n ^ 3) ≤ tower 4 (m + 3) :=
      aLeTower (powLeTower toIntegerInProof) (by norm_num) le_rfl
    have differentiableOnEqExp : sizeDepth_2 g + 1 ≤ tower 4 (m + 3) := addLeTower_2 (towerBoundInProof_28 hX) (by omega)
    have hA : 2 ^ (10 ^ 4 * n ^ 3) * (sizeDepth_2 g + 1) ≤ tower 4 (m + 4) :=
      mulLeTower hpowImpl differentiableOnEqExp (by omega) (by omega)
    have himageInProof : tower 4 (2 ^ (10 ^ 4 * n ^ 3) * (sizeDepth_2 g + 1)) ≤ tower 8 (m + 12) :=
      aLeTower ((towerBoundInProof 4 hA).trans_eq (towerIdentity_4 4 (m + 4) 4)) (by norm_num) (by omega)
    have hc' : c ≤ tower 8 (m + 12) := aLeTower hc le_rfl (by omega)
    exact (mulLeTower hc' himageInProof (by omega) (by omega)).trans (towerBoundInProof 8 hPowEqBy_136)
  · rw [sizeEqTower hX]
    exact nLeTower (sqrtBound_6 hX).2.1
  · rw [towerInProof_3, towerInProof_8]
    refine towerBoundInProof 8 ?_
    have h : (g + 2) ^ 2 + 1 ≤ 10 * (g + 1) ^ 2 := by
      rw [show (g + 2) ^ 2 + 1 = g * g + 4 * g + 5 by ring, show 10 * (g + 1) ^ 2 = 10 * (g * g) + 20 * g + 10 by ring]
      omega
    calc 10 ^ 25 * ((g + 2) ^ 2 + 1) ^ 2 ≤ 10 ^ 25 * (10 * (g + 1) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
      _ = 10 ^ 27 * (g + 1) ^ 4 := by ring

end Arithmetic.TowerFactorials

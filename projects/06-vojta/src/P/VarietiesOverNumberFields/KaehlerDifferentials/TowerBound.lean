module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.PairLogFinrankCondition
import P.BombieriLangHeights.ExplicitTowerBounds.PowLeTower

public section

namespace Arithmetic.TowerBounds.PairLogFinrankCondition
open AbcStatement Arithmetic.TowerFactorials Arithmetic.TowerFactorials.PowLtPowRightAddRightCommTheory

private theorem powBoundInProof_1376 (g r κ : ℕ) (hκ : κ ≤ g) :
    10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 + 5 ≤ 10 ^ 27 * (g + r + 1) ^ 4 := by
  have hNNRealIdentity_3 : κ * r ≤ g * r := Nat.mul_le_mul_right r hκ
  have h1 : 4 * (g + 1) ^ 2 + κ * r + 1 ≤ 9 * (g + r + 1) ^ 2 := by nlinarith
  have h2 : (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 ≤ 81 * (g + r + 1) ^ 4 :=
    calc _ ≤ (9 * (g + r + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 81 * (g + r + 1) ^ 4 := by ring
  have h3 : 1 ≤ (g + r + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = u at h2 ⊢
  generalize (g + r + 1) ^ 4 = s at h2 h3 ⊢
  omega

private theorem powBoundInProof_1805 (g κ r : ℕ) :
    3 * (g + 2) ^ 3 ≤ 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := by
  have h1 : (g + 1) ^ 2 ≤ 4 * (g + 1) ^ 2 + κ * r + 1 := by omega
  have h2 : ((g + 1) ^ 2) ^ 2 ≤ (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (g + 2) ^ 3 ≤ 8 * ((g + 1) ^ 2) ^ 2 := by
    have h4 : (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h5 : (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    calc (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := h4
      _ = 8 * (g + 1) ^ 3 := by ring
      _ ≤ 8 * ((g + 1) ^ 2) ^ 2 := Nat.mul_le_mul_left 8 h5
  generalize (g + 2) ^ 3 = a at h3 ⊢
  generalize ((g + 1) ^ 2) ^ 2 = b at h2 h3
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = c at h2 ⊢
  omega

theorem logBound_5 {g a κ r : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * towerInProof_3 (4 * (g + 1) ^ 2 + κ * r) + (g * logFinrank_11 g + (a + 1) * (g * logFinrank_11 g)) +
      logFinrank_11 g ≤ towerInProof_8 (g + r) := by
  have hY := powBoundInProof_1376 g r κ hκ
  have hG := powBoundInProof_1805 g κ r
  generalize hy : 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = y at hY hG
  have hB : towerInProof_3 (4 * (g + 1) ^ 2 + κ * r) ≤ tower 8 y := by rw [← hy]; exact le_rfl
  have hgy : g + 2 ≤ y := by
    have : g + 2 ≤ 3 * (g + 2) ^ 3 := by nlinarith [Nat.one_le_pow 2 (g + 2) (by omega)]
    omega
  have hS : logFinrank_11 g ≤ tower 8 y :=
    aLeTower (powLeTower (xLeTower 0 _)) (by norm_num) hG
  have hPowEqPowBound_7 : κ ≤ tower 8 y := nLeTower (by omega)
  have hPowEqSum : g ≤ tower 8 y := nLeTower (by omega)
  have hay : a + 1 ≤ tower 8 y := nLeTower (by omega)
  have t1 : κ * towerInProof_3 (4 * (g + 1) ^ 2 + κ * r) ≤ tower 8 (y + 1) :=
    mulLeTower (h := 6) hPowEqPowBound_7 hB (by omega) (by omega)
  have mvPowerSeries_4 : g * logFinrank_11 g ≤ tower 8 (y + 1) :=
    mulLeTower (h := 6) hPowEqSum hS (by omega) (by omega)
  have t2 : (a + 1) * (g * logFinrank_11 g) ≤ tower 8 (y + 2) :=
    mulLeTower (h := 6) hay mvPowerSeries_4 (by omega) (by omega)
  have t3Impl := addLeTower (h := 7) mvPowerSeries_4 t2 (z := y + 3) (by omega) (by omega)
  have univPiFinset := addLeTower (h := 7) t1 t3Impl (z := y + 4) (by omega) (by omega)
  have ltOfLeOfNeSubAddCancel := addLeTower (h := 7) univPiFinset hS (z := y + 5) (by omega) (by omega)
  exact ltOfLeOfNeSubAddCancel.trans (towerBoundInProof 8 hY)

theorem towerLeAck_3 {g κ r : ℕ} (hκ : κ ≤ g) :
    towerInProof_3 (4 * (g + 1) ^ 2 + κ * r) ≤ towerInProof_8 (g + r) :=
  towerBoundInProof 8 ((Nat.le_add_right _ 5).trans (powBoundInProof_1376 g r κ hκ))

theorem towerBoundInProof_14 {g a κ : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * towerInProof_3 (4 * (g + 1) ^ 2) + (g * logFinrank_11 g + (a + 1) * (g * logFinrank_11 g)) ≤
      towerInProof_8 g := by
  have h := logBound_5 (r := 0) ha hκ
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact (Nat.le_add_right _ _).trans h

theorem towerBoundInProof_17 (g : ℕ) : towerInProof_3 (4 * (g + 1) ^ 2) ≤ towerInProof_8 g := by
  have h := towerLeAck_3 (g := g) (κ := 0) (r := 0) (Nat.zero_le g)
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact h

theorem towerBoundInProof_10 (g : ℕ) : tower 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ towerInProof_8 g := by
  refine aLeTower le_rfl (by norm_num) ?_
  have h1 : (g + 1) ^ 2 ≤ (g + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize (g + 1) ^ 2 = u at h1 h2 ⊢
  generalize (g + 1) ^ 4 = s at h1 ⊢
  omega

theorem towerBoundInProof_8 {g g' : ℕ} (h : g ≤ g') : towerInProof_8 g ≤ towerInProof_8 g' :=
  towerBoundInProof 8 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))

end Arithmetic.TowerBounds.PairLogFinrankCondition

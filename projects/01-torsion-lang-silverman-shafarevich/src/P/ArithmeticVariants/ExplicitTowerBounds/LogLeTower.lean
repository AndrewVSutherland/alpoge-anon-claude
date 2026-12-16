import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition2

noncomputable section
namespace Arithmetic.PointsImpl.UnivGcdCondition
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (tower)

private theorem towerIdentity_2 (h x : ℕ) : tower (h + 1) x = 2 ^ tower h x := rfl

private theorem monotoneTower : ∀ h : ℕ, Monotone (tower h)
  | 0 => fun _ _ hab => hab
  | h + 1 => fun a b hab => by
    rw [towerIdentity_2, towerIdentity_2]
    exact Nat.pow_le_pow_right (by norm_num) (monotoneTower h hab)

private theorem yLeTower : ∀ h x : ℕ, x ≤ tower h x
  | 0, _ => le_rfl
  | h + 1, x => by
    rw [towerIdentity_2]
    exact (yLeTower h x).trans (Nat.lt_two_pow_self).le

private theorem towerBoundInProof_35 {x : ℕ} (hx : 1 ≤ x) : 4 * (tower 3 x + 1) ≤ tower 3 (x + 1) := by
  have h3 : tower 3 (x + 1) = 2 ^ (tower 2 x) ^ 2 := by
    show 2 ^ 2 ^ 2 ^ (x + 1) = 2 ^ (2 ^ 2 ^ x) ^ 2
    rw [pow_succ 2 x, pow_mul]
  have h2 : tower 3 x = 2 ^ tower 2 x := rfl
  have hx2 : 2 ≤ 2 ^ x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have hT : 4 ≤ tower 2 x := by
    show 4 ≤ 2 ^ 2 ^ x
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx2
  have hsq : tower 2 x + 3 ≤ tower 2 x ^ 2 := by nlinarith
  have hpowImpl : 2 ^ (tower 2 x + 3) ≤ 2 ^ tower 2 x ^ 2 := Nat.pow_le_pow_right (by norm_num) hsq
  have h1 : 1 ≤ 2 ^ tower 2 x := Nat.one_le_two_pow
  rw [pow_add] at hpowImpl
  rw [h3, h2]
  norm_num at hpowImpl
  linarith

private theorem powBoundInProof_1806 {u v : ℕ} (h : u ≤ 5 * v) (hvImpl : 1 ≤ v) : u ^ 3 + 1 ≤ 126 * v ^ 3 := by
  have h1 : u ^ 3 ≤ (5 * v) ^ 3 := Nat.pow_le_pow_left h 3
  have h2 : 1 ≤ v ^ 3 := Nat.one_le_pow _ _ hvImpl
  nlinarith

private theorem powBoundInProof_1329 {p q : ℕ} (h : p ≤ 126 ^ 5 * q) (hq : 1 ≤ q) :
    10 ^ 15 * p + 1 ≤ 10 ^ 26 * q := by
  nlinarith

private theorem powBoundInProof_1250 (g : ℕ) :
    10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 + 1 ≤ 10 ^ 26 * (g + 1) ^ 30 := by
  have hvImpl : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have ha : (g + 2) ^ 2 + 1 ≤ 5 * (g + 1) ^ 2 := by nlinarith
  have hb := powBoundInProof_1806 ha hvImpl
  have hc : (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ 126 ^ 5 * (g + 1) ^ 30 := by
    calc (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ (126 * ((g + 1) ^ 2) ^ 3) ^ 5 := Nat.pow_le_pow_left hb 5
      _ = 126 ^ 5 * (g + 1) ^ 30 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact powBoundInProof_1329 hc (Nat.one_le_pow _ _ (by omega))

private theorem gLePow_4 (g : ℕ) : g ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
  calc g ≤ (g + 2) ^ 2 + 1 := by nlinarith
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 + 1 := Nat.le_succ _
    _ ≤ (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    _ ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_mul_of_pos_left _ (by norm_num)

theorem towerBoundInProof_9 (g : ℕ) :
    4 * (tower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) ≤ tower 3 (10 ^ 26 * (g + 1) ^ 30) := by
  have hx : 1 ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
    have : 0 < 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by positivity
    exact this
  exact (towerBoundInProof_35 hx).trans (monotoneTower 3 (powBoundInProof_1250 g))

private theorem mulBoundInProof_354 (hS : NumberFieldLogFinrankCondition) (F : Type) [Field F] [NumberField F] :
    (∀ B : ℕ, (B : ℝ) ≤ sizeMvPolynomial B F) ∧ (∀ B B' : ℕ, B ≤ B' → sizeMvPolynomial B F ≤ sizeMvPolynomial B' F) ∧
      ∀ B : ℕ, 4 * sizeMvPolynomial B F ≤ sizeMvPolynomial (4 * B) F := by
  obtain ⟨-, hL⟩ := hS F
  refine ⟨fun B => ?_, fun B B' hB => ?_, fun B => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hL B
    rw [h2]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  · obtain ⟨h1, h2, h3⟩ := hL B
    obtain ⟨-, h2', -⟩ := hL B'
    rw [h2, h2']
    exact mul_le_mul (by exact_mod_cast hB) (h3 B' hB) (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨-, h2, h3⟩ := hL B
    obtain ⟨-, h2', -⟩ := hL (4 * B)
    rw [h2, h2']
    push_cast
    have := mul_le_mul_of_nonneg_left (h3 (4 * B) (by omega)) (by positivity : (0 : ℝ) ≤ 4 * B)
    linarith

private theorem logBound_559 (hS : NumberFieldLogFinrankCondition) {n c C : ℕ} (hc : n + 1 ≤ c) (hC : 4 * c ≤ C) (F : Type)
    [Field F] [NumberField F] : 2 * Real.log (n + 1) + 2 * sizeMvPolynomial c F ≤ sizeMvPolynomial C F := by
  obtain ⟨hself, hmono, hmul⟩ := mulBoundInProof_354 hS F
  have differentiableOnEqExp : Real.log (n + 1) ≤ n + 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h1 : ((n : ℝ) + 1) ≤ c := by exact_mod_cast hc
  have h2 := hself c
  have h3 := hmul c
  have h4 := hmono _ _ hC
  linarith

theorem logLeTower (hS : NumberFieldLogFinrankCondition) {g n : ℕ} (hn : n ≤ g) (F : Type) [Field F]
    [NumberField F] :
    2 * Real.log (n + 1) + 2 * sizeMvPolynomial (tower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F ≤
      sizeMvPolynomial (tower 3 (10 ^ 26 * (g + 1) ^ 30)) F :=
  logBound_559 hS (Nat.add_le_add_right (hn.trans ((gLePow_4 g).trans (yLeTower 3 _))) 1)
    (towerBoundInProof_9 g) F

end Arithmetic.PointsImpl.UnivGcdCondition

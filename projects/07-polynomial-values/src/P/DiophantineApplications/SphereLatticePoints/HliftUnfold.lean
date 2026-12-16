module
public import P.DiophantineApplications.SphereLatticePoints.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
open Arithmetic.V.EffectiveForm

variable {G : ℕ → ℕ}

private lemma powBoundInProof_522 (hG : ValuationCondition G) (a b : ℕ) : a ^ b ≤ G (a + b) :=
  calc a ^ b ≤ (a + b + 2) ^ b := Nat.pow_le_pow_left (by omega) b
    _ ≤ (a + b + 2) ^ (a + b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (a + b) := hG.2 _

private lemma bBound_38 (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private lemma powBoundInProof_1875 (hG : ValuationCondition G) {M : ℕ} (hM : 2 ≤ M) : M ^ 4 ≤ G M :=
  calc M ^ 4 ≤ (M + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (M + 2) ^ (M + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G M := hG.2 M

private lemma monotoneGtPow_6 (hG : ValuationCondition G) (n : ℕ) : Monotone fun k => G^[k] n :=
  monotone_nat_of_le_succ fun k => by
    simp only [Function.iterate_succ_apply']
    exact bBound_38 hG _

private lemma powBoundInProof_1470 (hG : ValuationCondition G) (n : ℕ) : 1000 ≤ G^[2] n := by
  have h4 : 4 ≤ G n :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G n := hG.2 n
  show 1000 ≤ G (G n)
  calc 1000 ≤ 6 ^ 6 := by norm_num
    _ ≤ (G n + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    _ ≤ (G n + 2) ^ (G n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G n) := hG.2 _

private lemma addLePow_90 {M x : ℕ} (hM : 1000 ≤ M) (hx : x ≤ 1000 * M ^ 3) : x ≤ M ^ 4 :=
  calc x ≤ 1000 * M ^ 3 := hx
    _ ≤ M * M ^ 3 := Nat.mul_le_mul_right _ hM
    _ = M ^ 4 := by ring

private lemma expBound_83 (x : ℕ) : ⌈Real.exp x⌉₊ ≤ 3 ^ x := by
  rw [Nat.ceil_le, ← Real.exp_one_pow]
  push_cast
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) x

private lemma minEqAdd (n : ℕ) : min (1 / ((n : ℝ) + 1) / 8) (1 / 4) = 1 / ((n : ℝ) + 1) / 8 := by
  apply min_eq_left
  have h : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith

private lemma addIdentity_830 (n : ℕ) (c : ℝ) : c / (1 / ((n : ℝ) + 1) / 8) = c * (((n : ℝ) + 1) * 8) := by
  rw [div_div, div_div_eq_mul_div, div_one]

private lemma minEqAdd_2 (n : ℕ) : minInProof_8 (1 / ((n : ℝ) + 1) / 8) = 320 * (n + 1) + 40 := by
  unfold minInProof_8
  rw [minEqAdd, addIdentity_830]
  have h : (40 : ℝ) * (((n : ℝ) + 1) * 8) = ((320 * (n + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [h, Nat.ceil_natCast]

private lemma expMinLePow (n : ℕ) :
    expMin G (1 / ((n : ℝ) + 1) / 8) ≤
      3 ^ (32 * (1 + G (320 * (n + 1) + 40 + 1)) * (n + 1)) +
        (6 * G (G (320 * (n + 1) + 40) + (320 * (n + 1) + 40)) + 6) ^ (16 * (n + 1)) := by
  unfold expMin
  rw [minEqAdd_2, minEqAdd, addIdentity_830, addIdentity_830]
  apply Nat.add_le_add
  · have h : (4 + 4 * (G (320 * (n + 1) + 40 + 1) : ℝ)) * (((n : ℝ) + 1) * 8) =
        ((32 * (1 + G (320 * (n + 1) + 40 + 1)) * (n + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [h]
    exact expBound_83 _
  · have h : (2 : ℝ) * (((n : ℝ) + 1) * 8) = ((16 * (n + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [h, Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]

private lemma pairEqPow (n : ℕ) :
    Pair.factorialInProof_8 (1 / ((n : ℝ) + 1) / 8) = (((16 * (n + 1) + 1) ^ 2 ^ (8 * (n + 1)) : ℕ) : ℝ) := by
  unfold Pair.factorialInProof_8
  rw [addIdentity_830, addIdentity_830]
  have h₁ : (1 : ℝ) * (((n : ℝ) + 1) * 8) = ((8 * (n + 1) : ℕ) : ℝ) := by push_cast; ring
  have h₂ : (1 : ℝ) + 2 * (((n : ℝ) + 1) * 8) = ((16 * (n + 1) + 1 : ℕ) : ℝ) := by push_cast; ring
  have h₃ : (2 : ℝ) ^ (8 * (n + 1)) = ((2 ^ (8 * (n + 1)) : ℕ) : ℝ) := by norm_cast
  rw [h₁, h₂, Real.rpow_natCast, h₃, Real.rpow_natCast]
  exact (Nat.cast_pow _ _).symm

private lemma powBoundInProof_639 (hG : ValuationCondition G) (n T : ℕ)
    (hT : T ≤ 3 ^ (32 * (1 + G (320 * (n + 1) + 40 + 1)) * (n + 1)) +
        (6 * G (G (320 * (n + 1) + 40) + (320 * (n + 1) + 40)) + 6) ^ (16 * (n + 1))) :
    204 * (16 * (n + 1) + 1) ^ 2 ^ (8 * (n + 1)) * (2 * T + 1) ^ 3 ≤ G^[10] n := by
  have factorialBound : ∀ k, 2 ≤ k → 1000 ≤ G^[k] n := fun k hk =>
    (powBoundInProof_1470 hG n).trans (monotoneGtPow_6 hG n hk)
  have ge : ∀ k, n ≤ G^[k] n := fun k => monotoneGtPow_6 hG n (Nat.zero_le k)
  have mono : ∀ j k, j ≤ k → G^[j] n ≤ G^[k] n := fun j k h => monotoneGtPow_6 hG n h
  have expIdentity : ∀ k, 2 ≤ k → G^[k] n ≤ (G^[k] n) ^ 3 := fun k _ => Nat.le_self_pow (by norm_num) _
  have up : ∀ k x, 2 ≤ k → x ≤ 1000 * (G^[k] n) ^ 3 → x ≤ G^[k + 1] n := fun k x hk hx => by
    rw [Function.iterate_succ_apply']
    exact (addLePow_90 (factorialBound k hk) hx).trans (powBoundInProof_1875 hG (by linarith [factorialBound k hk]))
  have app : ∀ k x, x ≤ G^[k] n → G x ≤ G^[k + 1] n := fun k x hx => by
    rw [Function.iterate_succ_apply']
    exact hG.1 hx
  have hs : 320 * (n + 1) + 40 + 1 ≤ G^[3] n :=
    up 2 _ le_rfl (by linarith [ge 2, factorialBound 2 le_rfl, expIdentity 2 le_rfl])
  have ha : G (320 * (n + 1) + 40 + 1) ≤ G^[4] n := app 3 _ hs
  have hgs : G (320 * (n + 1) + 40) ≤ G^[4] n := app 3 _ (by omega)
  have hx : 3 + 32 * (1 + G (320 * (n + 1) + 40 + 1)) * (n + 1) ≤ G^[5] n := by
    apply up 4 _ (by norm_num)
    have h₁ := ge 4
    have h₂ := factorialBound 4 (by norm_num)
    have h₃ : (1 + G (320 * (n + 1) + 40 + 1)) * (n + 1) ≤ (2 * G^[4] n) * (2 * G^[4] n) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h₄ : G^[4] n * G^[4] n ≤ (G^[4] n) ^ 3 := by
      calc G^[4] n * G^[4] n = 1 * (G^[4] n) ^ 2 := by ring
        _ ≤ G^[4] n * (G^[4] n) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = (G^[4] n) ^ 3 := by ring
    nlinarith
  have hexpImpl : 3 ^ (32 * (1 + G (320 * (n + 1) + 40 + 1)) * (n + 1)) ≤ G^[6] n :=
    (powBoundInProof_522 hG _ _).trans (app 5 _ hx)
  have hb : G (G (320 * (n + 1) + 40) + (320 * (n + 1) + 40)) ≤ G^[6] n :=
    app 5 _ (up 4 _ (by norm_num) (by linarith [ge 4, factorialBound 4 (by norm_num), expIdentity 4 (by norm_num), hs, mono 3 4 (by norm_num)]))
  have hy : 6 * G (G (320 * (n + 1) + 40) + (320 * (n + 1) + 40)) + 6 + 16 * (n + 1) ≤ G^[7] n :=
    up 6 _ (by norm_num) (by linarith [ge 6, factorialBound 6 (by norm_num), expIdentity 6 (by norm_num)])
  have hpowImpl : (6 * G (G (320 * (n + 1) + 40) + (320 * (n + 1) + 40)) + 6) ^ (16 * (n + 1)) ≤ G^[8] n :=
    (powBoundInProof_522 hG _ _).trans (app 7 _ hy)
  have hT' : 2 * T + 1 ≤ 5 * G^[8] n := by
    have := mono 6 8 (by norm_num)
    have := factorialBound 8 (by norm_num)
    omega
  have toIntegerInProof : (2 * T + 1) ^ 3 ≤ G^[9] n := by
    apply up 8 _ (by norm_num)
    calc (2 * T + 1) ^ 3 ≤ (5 * G^[8] n) ^ 3 := Nat.pow_le_pow_left hT' 3
      _ = 125 * (G^[8] n) ^ 3 := by ring
      _ ≤ 1000 * (G^[8] n) ^ 3 := by omega
  have htwo : 2 ^ (8 * (n + 1)) ≤ G^[4] n :=
    (powBoundInProof_522 hG _ _).trans (app 3 _ (up 2 _ le_rfl (by linarith [ge 2, factorialBound 2 le_rfl, expIdentity 2 le_rfl])))
  have hdivImpl : (16 * (n + 1) + 1) ^ 2 ^ (8 * (n + 1)) ≤ G^[9] n :=
    ((powBoundInProof_522 hG _ _).trans (app 5 _ (up 4 _ (by norm_num)
      (by linarith [ge 4, factorialBound 4 (by norm_num), expIdentity 4 (by norm_num)])))).trans (mono 6 9 (by norm_num))
  apply up 9 _ (by norm_num)
  have h₉ := factorialBound 9 (by norm_num)
  calc 204 * (16 * (n + 1) + 1) ^ 2 ^ (8 * (n + 1)) * (2 * T + 1) ^ 3
      ≤ 204 * G^[9] n * G^[9] n := Nat.mul_le_mul (Nat.mul_le_mul_left _ hdivImpl) toIntegerInProof
    _ = 204 * (1 * (G^[9] n) ^ 2) := by ring
    _ ≤ 204 * (G^[9] n * (G^[9] n) ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ 1000 * (G^[9] n) ^ 3 := by ring_nf; omega

theorem hliftUnfold : LiftExpMinCondition := by
  intro G G' hlift n
  have hG := hlift.1
  unfold factorialInProof_91
  rw [pairEqPow]
  have hcast : ∀ D T : ℕ, (204 : ℝ) * (D : ℝ) * (2 * (T : ℝ) + 1) ^ 3 = ((204 * D * (2 * T + 1) ^ 3 : ℕ) : ℝ) := by
    intro D T
    push_cast
    ring
  rw [hcast, Nat.ceil_natCast]
  calc 204 * (16 * (n + 1) + 1) ^ 2 ^ (8 * (n + 1)) * (2 * expMin G (1 / ((n : ℝ) + 1) / 8) + 1) ^ 3
      ≤ G^[10] n := powBoundInProof_639 hG n _ (expMinLePow n)
    _ ≤ G^[99] n := monotoneGtPow_6 hG n (by norm_num)
    _ ≤ G' n := hlift.2 n

end Arithmetic.IntegerPointCounting.OrderLinearOrderCondition

module
public import P.DiophantineApplications.SphereLatticePoints.LiftCardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory

open Arithmetic.V.EffectiveForm

namespace LogCondition_10

private theorem addBound_4 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (hG.2 b)

private theorem idLeG {G : ℕ → ℕ} (hG : ValuationCondition G) : id ≤ G := fun b => by
  have := addBound_4 hG b
  simp only [id]
  omega

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (idLeG hG) hij b

private theorem addLePow_220 {G : ℕ → ℕ} (hG : ValuationCondition G) (n : ℕ) : G (2 * n + 2) ≤ G^[2] n := by
  have h : 2 * n + 2 ≤ G n := by
    refine le_trans ?_ (hG.2 n)
    calc 2 * n + 2 ≤ (n + 2) ^ 2 := by nlinarith
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  simpa [Function.iterate_succ_apply'] using hG.1 h

private theorem powBoundInProof_1720 {G : ℕ → ℕ} (hG : ValuationCondition G) (n : ℕ) :
    (44 * (n + 1)) ^ 7 ≤ G^[4] n := by
  set d := G^[2] n with hd
  have hd1Impl : n + 2 ≤ d := by
    have h1 := addBound_4 hG n
    have h2 : G^[1] n ≤ G^[2] n := powBoundInProof_6 hG (by norm_num) n
    simp only [Function.iterate_one] at h2
    omega
  have hd2Impl : 256 ≤ d := by
    have h1 : 2 ≤ G n := le_trans (by omega) (addBound_4 hG n)
    have h2 : G 2 ≤ G (G n) := hG.1 h1
    have h3 : (2 + 2) ^ (2 + 2) ≤ G 2 := hG.2 2
    simp only [hd, Function.iterate_succ_apply', Function.iterate_zero_apply] at *
    norm_num at h3
    omega
  have hG3 : (d + 2) ^ (d + 2) ≤ G^[3] n := by
    rw [Function.iterate_succ_apply']
    exact hG.2 d
  have ltTransPolynomialIdentityLt : G^[3] n ≤ G^[4] n := powBoundInProof_6 hG (by norm_num) n
  set e := d + 2 with he
  have hPowIdentity_968 : 44 * (n + 1) ≤ e ^ 2 := by nlinarith
  calc (44 * (n + 1)) ^ 7 ≤ (e ^ 2) ^ 7 := Nat.pow_le_pow_left hPowIdentity_968 7
    _ = e ^ 14 := by rw [← pow_mul]
    _ ≤ e ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[4] n := le_trans hG3 ltTransPolynomialIdentityLt

private theorem logLePow_2 (n : ℕ) : 28 * (n + 1) / Real.log 2 + 3 ≤ 44 * ((n : ℝ) + 1) := by
  have hl := Real.log_two_gt_d9
  have hAlgebraMapNeZero : (0 : ℝ) < Real.log 2 := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 28 * ((n : ℝ) + 1) / Real.log 2 ≤ 41 * ((n : ℝ) + 1) := by
    rw [div_le_iff₀ hAlgebraMapNeZero]
    nlinarith
  linarith

private theorem primitiveElementConstantBound_2 {G G' : ℕ → ℕ} (h : Lift G G') (n : ℕ) :
    (44 * (n + 1)) ^ 7 * G (2 * n + 2) ≤ G' n := by
  have hG := h.1
  set W := G^[4] n with hW
  have hM : G (2 * n + 2) ≤ W := le_trans (addLePow_220 hG n) (powBoundInProof_6 hG (by norm_num) n)
  have hK : (44 * (n + 1)) ^ 7 ≤ W := powBoundInProof_1720 hG n
  have h5 : G W = G^[5] n := (Function.iterate_succ_apply' G 4 n).symm
  calc (44 * (n + 1)) ^ 7 * G (2 * n + 2) ≤ W * W := Nat.mul_le_mul hK hM
    _ ≤ (W + 2) ^ 2 := by nlinarith
    _ ≤ (W + 2) ^ (W + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G W := hG.2 W
    _ = G^[5] n := h5
    _ ≤ G^[99] n := powBoundInProof_6 hG (by norm_num) n
    _ ≤ G' n := h.2 n

end LogCondition_10

theorem logInProof_46 : LogCondition_10 := by
  intro G G' h n
  have hA0Impl : (0 : ℝ) ≤ 28 * (n + 1) / Real.log 2 + 3 := by
    have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hA := pow_le_pow_left₀ hA0Impl (LogCondition_10.logLePow_2 n) 7
  have hN : (((44 * (n + 1)) ^ 7 * G (2 * n + 2) : ℕ) : ℝ) ≤ (G' n : ℝ) := by
    exact_mod_cast LogCondition_10.primitiveElementConstantBound_2 h n
  push_cast at hN
  calc (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ)
      ≤ (44 * ((n : ℝ) + 1)) ^ 7 * (G (2 * n + 2) : ℝ) :=
        mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
    _ ≤ G' n := hN

end Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory

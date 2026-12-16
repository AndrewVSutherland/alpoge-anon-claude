module
public import P.DiophantineApplications.SphereLatticePoints.ExpConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.IsAlgClosedValuationPrimesCondition
open UnitAddTorus MeasureTheory Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

namespace ExpConditionCondition_9

theorem cardIdentity_158 (d n : ℕ) : arithmeticInProof_42 d n (fun _ => 1) = (piFinsetIcc_2 d n).card := by
  simp [arithmeticInProof_42]

theorem cardLePow_57 {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : ArithmeticCondition_107 K)
    (hS : CardCondition_45) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ((piFinsetIcc_2 4 n).card : ℝ) ^ 2 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hS n hn
  have h2 := hE ε hε n (fun _ => 1) hn
  rw [cardIdentity_158] at h2
  set N : ℝ := ((piFinsetIcc_2 4 n).card : ℝ)
  have hrhs : 0 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) :=
    mul_nonneg (mul_nonneg (by norm_num) (hK ε hε)) (Real.rpow_nonneg hnpos.le _)
  have hsplit : (n : ℝ) ^ (2 + ε) = (n : ℝ) ^ 2 * (n : ℝ) ^ ε := by
    rw [Real.rpow_add hnpos, Real.rpow_two]
  rcases (sq_nonneg N).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hrhs
  · have h3 : N ^ 2 * N ^ 2 ≤ N ^ 2 * (625 * K ε * (n : ℝ) ^ (2 + ε)) := by
      have h4 : (625 : ℝ) * (n : ℝ) ^ 2 * ballDetIdentity 4 n (fun _ => 1) ≤
          625 * (n : ℝ) ^ 2 * (K ε * (n : ℝ) ^ ε * N ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      calc N ^ 2 * N ^ 2 = N ^ 4 := by ring
        _ ≤ _ := h1.trans h4
        _ = _ := by rw [hsplit]; ring
    exact le_of_mul_le_mul_left h3 hpos

theorem expLePow_35 {K : ℝ → ℝ} (hE : ArithmeticCondition_107 K) (h4 : ExpCondition_22) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) (a : (Fin 4 → ℤ) → ℂ) :
    ∫ t, ‖expInProof_30 4 n a t‖ ^ (4 : ℝ) ≤ K ε * (n : ℝ) ^ ε * arithmeticInProof_42 4 n a ^ 2 := by
  have h : (fun t => ‖expInProof_30 4 n a t‖ ^ (4 : ℝ)) = fun t => ‖expInProof_30 4 n a t‖ ^ (4 : ℕ) := by
    funext t
    exact_mod_cast Real.rpow_natCast ‖expInProof_30 4 n a t‖ 4
  rw [h]
  exact (h4 4 n a).trans (hE ε hε n a hn)

theorem sizeLeTower {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : ArithmeticCondition_107 K)
    (hS : CardCondition_45) {p : ℝ} (hp : 4 ≤ p) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (a : (Fin 4 → ℤ) → ℂ) :
    (((piFinsetIcc_2 4 n).card : ℝ) * arithmeticInProof_42 4 n a) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
        arithmeticInProof_42 4 n a ^ ((p - 4) / 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (piFinsetIcc_2 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ arithmeticInProof_42 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ (p - 4) / 4 := by linarith
  have hcard : ((piFinsetIcc_2 4 n).card : ℝ) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) := by
    have hsq : ((piFinsetIcc_2 4 n).card : ℝ) ^ ((p - 4) / 2) =
        (((piFinsetIcc_2 4 n).card : ℝ) ^ 2) ^ ((p - 4) / 4) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hN]
      congr 1; ring
    rw [hsq, Real.rpow_mul hnpos.le, ← Real.mul_rpow (mul_nonneg (by norm_num) (hK ε hε))
      (Real.rpow_nonneg hnpos.le _)]
    exact Real.rpow_le_rpow (sq_nonneg _) (cardLePow_57 hK hE hS hε hn) hq
  rw [Real.mul_rpow hN hm]
  exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hm _)

end ExpConditionCondition_9

open ExpConditionCondition_9 in
theorem hnposCard (h4 : ExpCondition_22) (hS : CardCondition_45) (hP : ExpCardCondition_2) : ExpConditionCondition_9 := by
  intro K hK hE p hp ε hε n a hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (piFinsetIcc_2 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ arithmeticInProof_42 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hValueNonneg_77 := hK ε hε
  have hJImpl : 0 ≤ K ε * (n : ℝ) ^ ε * arithmeticInProof_42 4 n a ^ 2 :=
    mul_nonneg (mul_nonneg hValueNonneg_77 (Real.rpow_nonneg hnpos.le _)) (sq_nonneg _)
  have hPowIdentity_887 : (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε =
      (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  have hPowIdentity_696 : arithmeticInProof_42 4 n a ^ ((p - 4) / 2) * arithmeticInProof_42 4 n a ^ 2 = arithmeticInProof_42 4 n a ^ (p / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add' hm (by linarith)]; congr 1; ring
  calc ∫ t, ‖expInProof_30 4 n a t‖ ^ p
      ≤ (((piFinsetIcc_2 4 n).card : ℝ) * arithmeticInProof_42 4 n a) ^ ((p - 4) / 2) *
          ∫ t, ‖expInProof_30 4 n a t‖ ^ (4 : ℝ) := hP p hp 4 n a
    _ ≤ (((piFinsetIcc_2 4 n).card : ℝ) * arithmeticInProof_42 4 n a) ^ ((p - 4) / 2) *
          (K ε * (n : ℝ) ^ ε * arithmeticInProof_42 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_left (expLePow_35 hE h4 hε hn a)
          (Real.rpow_nonneg (mul_nonneg hN hm) _)
    _ ≤ (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
          arithmeticInProof_42 4 n a ^ ((p - 4) / 2) * (K ε * (n : ℝ) ^ ε * arithmeticInProof_42 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_right (sizeLeTower hK hE hS hp hε hn a) hJImpl
    _ = (625 * K ε) ^ ((p - 4) / 4) * K ε *
          ((n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε) *
          (arithmeticInProof_42 4 n a ^ ((p - 4) / 2) * arithmeticInProof_42 4 n a ^ 2) := by ring
    _ = _ := by rw [hPowIdentity_887, hPowIdentity_696]

end Arithmetic.IntegerPointCounting.IsAlgClosedValuationPrimesCondition

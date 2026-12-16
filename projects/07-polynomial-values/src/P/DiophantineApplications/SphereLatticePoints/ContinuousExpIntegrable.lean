module
public import P.DiophantineApplications.SphereLatticePoints.ExpConditionCondition
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.IsAlgClosedValuationPrimesCondition
open UnitAddTorus MeasureTheory Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

namespace ExpCardCondition_2

theorem continuousExp_3 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : Continuous (expInProof_30 d n a) := by
  unfold expInProof_30
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (mFourier x).continuous

theorem normLeCard_4 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖expInProof_30 d n a t‖ ^ 2 ≤ (piFinsetIcc_2 d n).card * arithmeticInProof_42 d n a := by
  have h1 : ‖expInProof_30 d n a t‖ ≤ ∑ x ∈ piFinsetIcc_2 d n, ‖a x‖ := by
    unfold expInProof_30
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (((mFourier x).norm_coe_le_norm t).trans_eq mFourier_norm)
  have h2 := sq_sum_le_card_mul_sum_sq (s := piFinsetIcc_2 d n) (f := fun x => ‖a x‖)
  calc ‖expInProof_30 d n a t‖ ^ 2 ≤ (∑ x ∈ piFinsetIcc_2 d n, ‖a x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := by simpa [arithmeticInProof_42] using h2

theorem expLeCard_5 (p : ℝ) (hp : 4 ≤ p) (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖expInProof_30 d n a t‖ ^ p ≤
      ((piFinsetIcc_2 d n).card * arithmeticInProof_42 d n a) ^ ((p - 4) / 2) * ‖expInProof_30 d n a t‖ ^ (4 : ℝ) := by
  set r := ‖expInProof_30 d n a t‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hq : 0 ≤ (p - 4) / 2 := by linarith
  have hsplit : r ^ p = (r ^ (2 : ℝ)) ^ ((p - 4) / 2) * r ^ (4 : ℝ) := by
    rw [← Real.rpow_mul hr0, ← Real.rpow_add' hr0 (by linarith)]
    congr 1
    ring
  rw [hsplit]
  gcongr
  rw [Real.rpow_two]
  exact normLeCard_4 d n a t

end ExpCardCondition_2

open ExpCardCondition_2 in
theorem continuousExpIntegrable : ExpCardCondition_2 := by
  intro p hp d n a
  have hc := continuousExp_3 d n a
  have hint : Integrable fun t => ‖expInProof_30 d n a t‖ ^ (4 : ℝ) :=
    (hc.norm.rpow_const fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity)
    (hint.const_mul _) (Filter.Eventually.of_forall fun t => expLeCard_5 p hp d n a t)

end Arithmetic.IntegerPointCounting.IsAlgClosedValuationPrimesCondition

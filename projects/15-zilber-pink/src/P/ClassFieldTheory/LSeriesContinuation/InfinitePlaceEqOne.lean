import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma mulIdentity_1248 (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    modulusInProof (a * b) = modulusInProof a * modulusInProof b := by
  unfold modulusInProof
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with h' | h'
  · have hab : 0 < a * b := mul_pos_of_neg_of_neg h h'
    simp [hab, not_lt.mpr h.le, not_lt.mpr h'.le]
  · have hab : a * b < 0 := mul_neg_of_neg_of_pos h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h.le, h']
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h'.le, h]
  · have hab : 0 < a * b := mul_pos h h'
    simp [hab, h, h']

private lemma mulEqOne_76 (r : ℝ) : modulusInProof r * modulusInProof r = 1 := by
  unfold modulusInProof
  split_ifs <;> norm_num

private lemma normEqOne_47 (r : ℝ) : ‖modulusInProof r‖ = 1 := by
  unfold modulusInProof
  split_ifs <;> simp

theorem mulIdentity_607 (A : Finset {v : InfinitePlace K // v.IsReal}) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : embeddingOfIsReal A (x * y) = embeddingOfIsReal A x * embeddingOfIsReal A y := by
  unfold embeddingOfIsReal
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_mul]
  exact mulIdentity_1248 _ _ ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy)

theorem mulEqOne_38 (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    embeddingOfIsReal A x * embeddingOfIsReal A x = 1 := by
  unfold embeddingOfIsReal
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => mulEqOne_76 _

theorem normEqOne_14 (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    ‖embeddingOfIsReal A x‖ = 1 := by
  unfold embeddingOfIsReal
  rw [norm_prod]
  exact Finset.prod_eq_one fun v _ => normEqOne_47 _

theorem infinitePlaceEqOne (x : K) : embeddingOfIsReal (∅ : Finset {v : InfinitePlace K // v.IsReal}) x = 1 := by
  simp [embeddingOfIsReal]

end LSeriesContinuation

end DeductionImpl

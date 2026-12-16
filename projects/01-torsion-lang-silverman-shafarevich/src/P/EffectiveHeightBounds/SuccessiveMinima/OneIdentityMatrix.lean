import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition2
import P.EffectiveHeightBounds.SuccessiveMinima.AIdentityInlInr

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix

namespace ArithmeticFixedDegreeCondition_25

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

omit [NumberField F] in
theorem detIdentity_44 (d : F) (B : Matrix (Fin n) (Fin n) F) :
    (matrixInProof_251 d B).det = d * B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [matrixInProof_251, Fin.succAbove_zero, of_apply, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul]
  congr 1

theorem mulLeOne_10 (w : FinitePlace F) {A B : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i k, w (A i k) ≤ 1) (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) :
    w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine NumberFieldMatrixCondition_7.sumLeOne w _ _ fun j _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one

theorem oneIdentity_121 (w : FinitePlace F) (B : Matrix (Fin 0) (Fin 0) F) :
    equivFinInfinitePlace w B = 1 := by
  rw [equivFinInfinitePlace, AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
  intro a _ k
  exact k.elim0

end ArithmeticFixedDegreeCondition_25

open ArithmeticFixedDegreeCondition_25 in
theorem oneIdentityMatrix : ArithmeticFixedDegreeCondition_25 := by
  intro hP hU hB hE F _ _ n
  induction n with
  | zero =>
    intro w B _ _
    simp [oneIdentity_121, Matrix.det_isEmpty]
  | succ n ih =>
    intro w B hdetImpl hint
    obtain ⟨U, V, d, B', hU', hV', heq, hB'⟩ := hE F n w B hint
    have hidx : equivFinInfinitePlace w B = equivFinInfinitePlace w (U * B * V) := by
      rw [(hU F _ w V (U * B) hV').2, (hU F _ w U B hU').1]
    have hDetIdentity_18 : (U * B * V).det = U.det * B.det * V.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    have hU0Impl : U.det ≠ 0 := fun h => by simpa [h] using hU'.2
    have hV0 : V.det ≠ 0 := fun h => by simpa [h] using hV'.2
    have hEvalLeSingle : d * B'.det = U.det * B.det * V.det := by
      rw [← detIdentity_44, ← heq, hDetIdentity_18]
    have hprodImpl : d * B'.det ≠ 0 := by
      rw [hEvalLeSingle]; exact mul_ne_zero (mul_ne_zero hU0Impl hdetImpl) hV0
    have hd : d ≠ 0 := left_ne_zero_of_mul hprodImpl
    have hMulNonneg_3 : B'.det ≠ 0 := right_ne_zero_of_mul hprodImpl
    have hint' : ∀ i k, w ((U * B * V) i k) ≤ 1 :=
      mulLeOne_10 w (mulLeOne_10 w hU'.1 hint) hV'.1
    have hDistBound_9 : w d ≤ 1 := by
      have := hint' 0 0
      rwa [heq] at this
    have hDetIdentity_20 : w B.det = w d * w B'.det := by
      rw [← map_mul, hEvalLeSingle, map_mul, map_mul, hU'.2, hV'.2, one_mul, mul_one]
    rw [hidx, heq, hB, Nat.cast_mul, hP F w d hd hDistBound_9, ih w B' hMulNonneg_3 hB', hDetIdentity_20, mul_inv]

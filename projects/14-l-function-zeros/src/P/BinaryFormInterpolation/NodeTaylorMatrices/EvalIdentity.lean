module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeSub

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.TaylorMatrix.TaylorPowTaylorMulTheory

open Polynomial ArtinLSeries.NodeInterpolation.TaylorMatrix

variable {k : ℕ} (node : Fin k → ℤ)

def algebraMapIdentity_3 (m : ℕ) (v : Fin k) (j i : ℕ) : ℤ :=
  (taylor (node v) (X ^ i * polynomialNode_2 node ^ j)).coeff m

def evalIdentity_12 (s p : ℕ) (v : Fin k) : ℤ :=
  (taylor (node v) (polynomialNode_2 node ^ s)).coeff p

theorem polynomialNodeEqNode (v : Fin k) : polynomialNode_2 node = (X - C (node v)) * univErase_2 node v := by
  unfold polynomialNode_2 univErase_2
  exact (Finset.mul_prod_erase Finset.univ (fun w => X - C (node w)) (Finset.mem_univ v)).symm

theorem taylorIdentity_3 (v : Fin k) (s : ℕ) :
    taylor (node v) (polynomialNode_2 node ^ s) = X ^ s * taylor (node v) (univErase_2 node v) ^ s := by
  rw [taylor_pow, polynomialNodeEqNode node v, taylor_mul, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
    mul_pow]

theorem nodeEqZero_3 {m j : ℕ} (v : Fin k) (i : ℕ) (h : m < j) : algebraMapIdentity_3 node m v j i = 0 := by
  unfold algebraMapIdentity_3
  rw [taylor_mul, taylorIdentity_3, mul_left_comm, coeff_X_pow_mul', if_neg (by omega)]

theorem evalIdentityEqZero_3 {s p : ℕ} (v : Fin k) (h : p < s) : evalIdentity_12 node s p v = 0 := by
  unfold evalIdentity_12
  rw [taylorIdentity_3, coeff_X_pow_mul', if_neg (by omega)]

theorem evalIdentityEqUniv_2 (v : Fin k) (s : ℕ) :
    evalIdentity_12 node s s v = (∏ w ∈ Finset.univ.erase v, (node v - node w)) ^ s := by
  unfold evalIdentity_12
  rw [taylorIdentity_3, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← taylor_pow,
    taylor_coeff_zero, eval_pow]
  congr 1
  simp [univErase_2, eval_prod]

theorem evalIdentityNeZero_7 (hinj : Function.Injective node) (v : Fin k) (s : ℕ) :
    evalIdentity_12 node s s v ≠ 0 := by
  rw [evalIdentityEqUniv_2]
  refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_)
  exact (Finset.ne_of_mem_erase hw) (hinj h).symm

theorem nodeEqRange_2 (v : Fin k) (m j i s : ℕ) :
    algebraMapIdentity_3 node m v (j + s) i =
      ∑ p ∈ Finset.range (m + 1), evalIdentity_12 node s p v * algebraMapIdentity_3 node (m - p) v j i := by
  unfold algebraMapIdentity_3 evalIdentity_12
  rw [show (X ^ i * polynomialNode_2 node ^ (j + s) : ℤ[X]) = polynomialNode_2 node ^ s * (X ^ i * polynomialNode_2 node ^ j) by ring,
    taylor_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem nodeEqRange (v : Fin k) (m j i s : ℕ) :
    algebraMapIdentity_3 node (m + s) v (j + s) i =
      ∑ q ∈ Finset.range (m + 1), evalIdentity_12 node s (s + q) v * algebraMapIdentity_3 node (m - q) v j i := by
  rw [nodeEqRange_2, show m + s + 1 = s + (m + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun p hp => by rw [evalIdentityEqZero_3 node v (Finset.mem_range.mp hp), zero_mul]),
    zero_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show m + s - (s + q) = m - q by omega]

end ArtinLSeries.NodeInterpolation.TaylorMatrix.TaylorPowTaylorMulTheory

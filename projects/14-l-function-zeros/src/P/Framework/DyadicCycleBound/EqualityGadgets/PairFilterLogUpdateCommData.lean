module

public import P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure PairFilterLogUpdateCommData (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  inlInProof_11 : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma powBoundInProof_127 (c I : ℕ) : c ^ I ≤ 2 ^ (c * I) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le I

lemma sqrtBound {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    PairFilterLogUpdateCommData c d a I (2 ^ ((c + 3) * I)) := by
  set z := 2 ^ ((c + 3) * I) with hz
  have hMulNeMulNeZero : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact subInProof_7 (by nlinarith)
  have hc1 : c ^ I ≤ z ^ 1 :=
    (powBoundInProof_127 c I).trans (by rw [pow_one, hz]; exact subInProof_7 (by nlinarith))
  have h2 : 2 ≤ z ^ 1 := (subInProof_7 hI).trans hMulNeMulNeZero
  haveI : Fact (2 ≤ z) := ⟨z.pow_one ▸ h2⟩
  have hd2Impl : d * 2 ≤ z ^ (d + 1) := castMatrix_2 (aLePow_3 d) h2
  have top : ∀ {t i}, t ≤ z ^ i → (_ : i ≤ 2 * c + 2 * d + 20 := by omega) → t ≤ 2 ^ (a * I) :=
    fun h hi =>
    h.trans (by rw [hz, ← pow_mul]; exact subInProof_7 (by nlinarith [Nat.mul_le_mul_left (c + 3) hi]))
  refine ⟨this.out, fun α hα => ?_, z.pow_one ▸ hMulNeMulNeZero,
    top (castMatrix_2 (castMatrix_2 (castMatrix_2 (aLePow_3 c) (Nat.lt_two_pow_self.le.trans hMulNeMulNeZero)) hd2Impl) z.pow_one.ge),
    top (castMatrix_2 (castMatrix_2 (castMatrix_2 hc1 (aLePow_3 c)) hd2Impl) (addLePow_4 z.pow_one.ge le_rfl)),
    top (castMatrix_2 (castMatrix_2 (aLePow_3 c) hMulNeMulNeZero) z.pow_one.ge), top (castMatrix_2 (castMatrix_2 (aLePow_3 d) hd2Impl) z.pow_one.ge),
    top (addLePow_4 (addLePow_4 (addLePow_4 (castMatrix_2 hc1 (addLePow_4 z.pow_one.ge le_rfl)) z.pow_zero.ge)
      (castMatrix_2 (aLePow_3 d) (castMatrix_2 h2 z.pow_one.ge))) le_rfl)⟩
  calc c ^ I * (α + 2) ≤ 2 ^ (c * I) * 2 ^ (I + 1) :=
        Nat.mul_le_mul (powBoundInProof_127 c I) (by have := subInProof_7 hI; rw [pow_succ]; omega)
    _ ≤ z := by rw [hz, ← pow_add]; exact subInProof_7 (by nlinarith)

lemma logBound {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y)
    (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have hy0 : 0 < α * y := Nat.mul_pos (by omega) hy
  have hT : α ^ 2 * y * 2 ^ (c * I) * 2 ^ (f * I) ≤ 2 ^ T' := by
    rw [mul_assoc _ (2 ^ (c * I)), ← pow_add, ← add_mul]
    exact (Nat.mul_le_mul_left _ (subInProof_7 (Nat.mul_le_mul_right I ha))).trans h
  have hf : f * I ≤ T' := (pow_le_pow_iff_right₀ one_lt_two).1
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans hT)
  refine ⟨T' - f * I, by omega, ?_⟩
  calc c ^ I * (2 * α * y) ≤ 2 ^ (c * I) * (2 * α * y) :=
        Nat.mul_le_mul_right _ (powBoundInProof_127 c I)
    _ < α ^ 2 * y * 2 ^ (c * I) := by
      rw [mul_comm]; exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    _ ≤ _ := le_of_mul_le_mul_right (a := 2 ^ (f * I))
      (by rwa [← pow_add, Nat.sub_add_cancel hf]) (by positivity)
end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction

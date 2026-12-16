module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Regular
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Arithmetic.EffectiveAlgebra
open Arithmetic.V.EffectiveForm

variable {G : ℕ → ℕ}

theorem powBoundInProof_1892 (h : ValuationCondition G) (b : ℕ) : 10 * (b + 1) ^ 3 ≤ G^[4] b := by
  have h₁ : b + 1 ≤ G^[2] b := h.up (i := 1) (by simpa using h.valuationStrictBound_2 b) (by norm_num)
  have h₂ : 3 ≤ G^[2] b := le_trans (by norm_num) (h.powBoundInProof_7 b)
  have h₃ : 10 ≤ G^[3] b := h.up (le_trans (by norm_num) (h.powBoundInProof_7 b)) (by norm_num)
  exact h.mulLeMax h₃ (h.derivIdealSheafIterate_pow_le h₁ h₂)

theorem degreeBoundLePow (h : ValuationCondition G) (n g : ℕ) : degreeBoundImpl n g ≤ G^[5 * n] g := by
  induction n generalizing g with
  | zero => simp [degreeBoundImpl]
  | succ n ih =>
    have hs : degreeBoundImpl n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3 ≤ G^[5 * n + 1] (10 * (g + 1) ^ 3) :=
      h.add_memInProof (ih _) (h.bLePow _ _)
    exact h.up (hs.trans (h.powBoundInProof_32 (5 * n + 1) (powBoundInProof_1892 h g))) (by omega)

theorem leTransDegreeBound : LiftIsFieldCondition_4 := by
  intro G G' hJImpl n g hn
  have h := hJImpl.1
  have h₅ : 5 * g ≤ G^[99] g :=
    h.up (h.mulLeMax (i := 2) (le_trans (by norm_num) (h.powBoundInProof_7 g)) (h.bLePow 2 g)) (by norm_num)
  calc degreeBoundImpl n g ≤ G^[5 * n] g := degreeBoundLePow h n g
    _ ≤ G^[5 * g] g := h.powLeSize (by omega) le_rfl
    _ ≤ jump G g := h.powLeJump_2 h₅
    _ ≤ G' g := by simpa using hJImpl.2 g

end Arithmetic.EffectiveAlgebra

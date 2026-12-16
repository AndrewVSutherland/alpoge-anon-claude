import P.EffectiveAbelianVarieties.ThetaNullHeights.SlopeLePow
import P.EffectiveLogDerivatives.AckermannBounds.PowBound
import P.EffectiveLogDerivatives.AckermannBounds.ConstantZeroJump
import P.EffectiveLogDerivatives.AckermannBounds.VojtaBoundBlockSize

namespace Arithmetic.AckermannBounds.ComputableConstTheory

open Arithmetic.AbelianHeights Arithmetic.AbelianHeights.SizedThetaPresentations Arithmetic.AbelianHeights.SpecialLinearGroupData Arithmetic.V.EffectiveForm Arithmetic.AckermannBounds.PairFilterLogUpdateCommData ExplicitAbelianVarieties
open Arithmetic.EffectiveAlgebra (jumpInProof_3 ackBound_35)

variable {m m' c b x : ℕ}

theorem ackBound_41 (h : m ≤ m') (i b : ℕ) : (ack m)^[i] b ≤ (ack m')^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ack_mono_right m ih).trans (ack_mono_left _ h)

theorem valuationConditionAck (hm : 4 ≤ m) : ValuationCondition (ack m)^[5] :=
  ⟨(ack_mono_right m).iterate 5, fun b => (ackBound_35 b).trans (ackBound_41 hm 5 b)⟩

theorem xLeAck (hm : 4 ≤ m) (hx : x ≤ ((ack m)^[5])^[c] b) (hc : c ≤ 10 ^ 9) : x ≤ (ack (m + 1))^[5] b :=
  have h := valuationConditionAck hm
  hx.trans ((h.powLeJump_2 (h.up (hc.trans (h.powBoundInProof_54 b)) (by omega))).trans
    (jumpLeAck_2 hm (fun _ => le_rfl) b))

theorem finrankBound_8 (k : ℕ) : E.constantZero k ≤ (ack 5)^[5] k := by
  have h := valuationConditionAck (le_refl 4)
  have small : E.LamIdentityAbcStatementCondition.BelowInProof 0 (k + 20) 0 k :=
    E.LamIdentityAbcStatementCondition.belowInProof (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have h₁ : E.constantZero k ≤ ack 4 (8 + (k + 20 + 130)) :=
    le_trans (E.LamIdentityAbcStatementCondition.belowConstantZero (by omega) small) (towerLeAck 8 (k + 20 + 130))
  have h₂ : k + 158 ≤ ((ack 4)^[5])^[2 + 1] k := h.add_memInProof (h.bLePow 2 k) (xLePow_5 h (by omega) le_rfl)
  have h₃ : ∀ t, ack 4 t ≤ (ack 4)^[5] t := fun t => Function.id_le_iterate_of_id_le
    (fun s => (lt_ack_right 4 s).le) 4 (ack 4 t)
  refine xLeAck le_rfl (c := 2 + 1 + 1) (h₁.trans ?_) (by omega)
  rw [show 8 + (k + 20 + 130) = k + 158 by omega]
  exact arithmeticCondition_14 h h₃ h₂

theorem jumpLeAck_7 (t : ℕ) : jumpInProof_3 t ≤ (ack 10)^[5] t := jumpLeAck ackBound_35 6 t

theorem jumpRangeLeAck (t : ℕ) : jumpRange (rangeSlope arithmeticAbelianHeights_13) t ≤ (ack 14)^[5] t := by
  have h := valuationConditionAck (show 4 ≤ 10 by omega)
  have base : ∀ b, jumpInProof_3 b + ∑ j ∈ Finset.range (b + 1), rangeSlope arithmeticAbelianHeights_13 j ≤ (ack 11)^[5] b :=
    fun b => xLeAck (by omega) (h.add_memInProof (h.up (i := 1) (jumpLeAck_7 b) (by omega))
      (infinitePlaceLeLogHeight h (n := 2 + 1) 4992 (h.add_memInProof (h.bLePow 2 b) (xLePow_5 h (by omega) le_rfl)) fun _ hi =>
        slopeLePow h (fun _ _ _ hx hy => h.up (powBoundInProof_371 h hx hy) (by omega)) hi)) (by omega)
  have h₁ := jumpLeAck_2 (by omega) base
  have h₂ := jumpLeAck_2 (by omega) h₁
  have h₃ := jumpLeAck_2 (by omega) h₂ t
  rwa [jumpRange, Function.iterate_succ_apply' jump, Function.iterate_succ_apply' jump, Function.iterate_one]

section
variable {H S G G₁ : ℕ → ℕ} {n y z u : ℕ} (h : ValuationCondition H)
include h

theorem constantZeroLePow (hS : ArithmeticCondition_131 H b 4 S) (hB : ArithmeticCondition_131 H b 1 E.constantZero) (hG : ArithmeticCondition_131 H b 1 G) (hG₁ : ArithmeticCondition_131 H b 1 G₁)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    constantZeroInProof_4 S G G₁ x y z u ≤ H^[n + 6806] b := by
  unfold constantZeroInProof_4
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hS
    | apply hB | apply hG | apply hG₁ | apply powBoundInProof_748 h | apply powBoundInProof_406 h
    | apply powBoundInProof_698 h | apply powBoundInProof_932 h | apply powBoundInProof_381 h
    | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1672 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) : arithmeticDual x y ≤ H^[n + 604] b := by
  unfold arithmeticDual arithmeticInProof_12
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega)
    | apply powBoundInProof_682 h | apply powBoundInProof_478 h | apply powBoundInProof_399 h | apply h.add_memInProof | apply h.mulLeMax

end

theorem ackBound_42 (g n : ℕ) : arithmeticDual g n ≤ ack 6 (g + n + 5) := by
  rw [Nat.add_comm]
  exact (xLeAck le_rfl (powBoundInProof_1672 (valuationConditionAck le_rfl) (n := 0) (Nat.le_add_right g n)
    (Nat.le_add_left n g)) (by omega)).trans (ackBound_8 5 5 _)

theorem ackBound_40 (g n M d : ℕ) : constantZeroJump g n M d ≤ ack 16 (g + n + M + d + 5) := by
  have h := valuationConditionAck (show 4 ≤ 14 by omega)
  have le : ∀ {t : ℕ}, t ≤ g + n + M + d → t ≤ ((ack 14)^[5])^[0] (g + n + M + d) := id
  rw [Nat.add_comm]
  refine (xLeAck (by omega) (constantZeroLePow h (fun _ _ hx => ?_)
    (arithmeticCondition_14 h fun t => (finrankBound_8 t).trans (ackBound_41 (by omega) 5 t))
    (arithmeticCondition_14 h fun t => (jumpLeAck_7 t).trans (ackBound_41 (by omega) 5 t))
    (arithmeticCondition_14 h fun t => (jumpLeAck_2 (m := 11) (by omega) (jumpLeAck_2 (by omega) jumpLeAck_7) t).trans
      (ackBound_41 (by omega) 5 t))
    (le (by omega)) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)).trans (ackBound_8 15 5 _)
  exact h.mulLeMax (xLePow_5 h (by omega) (by omega)) (h.up (arithmeticCondition_14 h jumpRangeLeAck hx) (by omega))

theorem computableInProof_101 : Computable₂ arithmeticDual :=
  computableInProof_34 computableGtAdd_5 (.const 4) computableInProof_41

theorem ackGt_37 : MatrixSiegelCondition_21 arithmeticDual fun g n M d => ack 16 (g + n + M + d + 5) := fun g n =>
  ⟨(leRflConstantZero g n).1, fun M hM hd d τ hτ L _ _ i y hL hy =>
    ((leRflConstantZero g n).2 M hM hd d τ hτ L i y hL hy).trans
      (add_le_add le_rfl (Nat.cast_le.2 (ackBound_40 g n M d)))⟩

end Arithmetic.AckermannBounds.ComputableConstTheory
